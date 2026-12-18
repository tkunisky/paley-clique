/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.CliqueStateExtraction
public import Paley.Tree.FreeProductRealization
public import Mathlib.Probability.CDF
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic

/-!
# Quantile coupling and polynomial tests on a common space

A deterministic partition cannot pair all cells under reflection at zero.
For a symmetric law charging zero we join the innermost pair. Its mean is zero,
so joining it costs nothing in the uniform error bound.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.FreeProb

open MeasureTheory ProbabilityTheory Filter Set Topology

variable {μ : Measure ℝ} {R : ℝ} {m : ℕ}

/-! ## Generalized inverse on the open unit interval -/

/-- The generalized inverse, extended by zero outside the sampling interval. -/
def quantile (μ : Measure ℝ) (u : ℝ) : ℝ :=
  if u ∈ Ioo (0 : ℝ) 1 then sInf {x | u ≤ μ.real (Iic x)} else 0

/-- The common sampling law. -/
def uniform01 : Measure ℝ := volume.restrict (Ioo 0 1)

instance : IsProbabilityMeasure uniform01 := by
  constructor
  simp [uniform01, Real.volume_Ioo]

section Quantile

variable [IsProbabilityMeasure μ] {u : ℝ}

theorem quantile_le_iff (hu : u ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
    quantile μ u ≤ x ↔ u ≤ μ.real (Iic x) := by
  simp only [quantile, ite_eq_left hu, ← cdf_eq_real]
  obtain ⟨a, ha⟩ := ((tendsto_cdf_atBot μ).eventually (gt_mem_nhds hu.1)).exists
  obtain ⟨b, hb⟩ := ((tendsto_cdf_atTop μ).eventually (lt_mem_nhds hu.2)).exists
  have hne : {y | u ≤ cdf μ y}.Nonempty := ⟨b, le_of_lt hb⟩
  have hbd : BddBelow {y | u ≤ cdf μ y} :=
    ⟨a, fun y hy => le_of_not_gt fun h => (not_le_of_gt ha) (le_trans hy (monotone_cdf μ h.le))⟩
  refine ⟨fun hx => ?_, fun h => csInf_le hbd h⟩
  have hc := continuousWithinAt_Ioi_iff_Ici.mpr ((cdf μ).right_continuous x)
  apply ge_of_tendsto hc
  refine eventually_nhdsWithin_of_forall fun y hy => ?_
  obtain ⟨z, hz, hzy⟩ := exists_lt_of_csInf_lt hne (hx.trans_lt hy)
  exact le_trans hz (monotone_cdf μ hzy.le)

theorem monotoneOn_quantile (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MonotoneOn (quantile μ) (Ioo 0 1) := by
  intro u hu v hv huv
  exact (quantile_le_iff hu _).mpr (huv.trans ((quantile_le_iff hv _).mp le_rfl))

theorem measurable_quantile (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Measurable (quantile μ) := by
  refine measurable_of_Iic fun x => ?_
  have h : quantile μ ⁻¹' Iic x =
      (Ioo 0 1 ∩ Iic (μ.real (Iic x))) ∪ ((Ioo 0 1)ᶜ ∩ {u : ℝ | 0 ≤ x}) := by
    ext u
    by_cases hu : u ∈ Ioo (0 : ℝ) 1
    · simp only [mem_preimage, mem_Iic, quantile_le_iff hu, mem_union, mem_inter_iff,
        mem_compl_iff, mem_ofPred_eq, hu, not_true_eq_false, false_and, true_and, or_false]
    · simp [quantile, hu]
  rw [h]
  exact (measurableSet_Ioo.inter measurableSet_Iic).union
    (measurableSet_Ioo.compl.inter (measurableSet_le measurable_const measurable_const))

theorem quantile_map_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    uniform01.map (quantile μ) = μ := by
  apply Measure.ext_of_Iic
  intro x
  rw [Measure.map_apply (measurable_quantile μ) measurableSet_Iic, uniform01,
    Measure.restrict_apply (measurable_quantile μ measurableSet_Iic)]
  have h : (quantile μ ⁻¹' Iic x) ∩ Ioo 0 1 =ᵐ[volume] Ioc 0 (cdf μ x) := by
    filter_upwards [Ioo_ae_eq_Ioc (μ := volume) (a := (0 : ℝ)) (b := 1)] with u hu
    simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioc]
    refine ⟨fun ⟨hq, h⟩ => ⟨h.1, ?_⟩, fun h => ?_⟩
    · rw [cdf_eq_real]
      exact (quantile_le_iff h x).mp hq
    · have hi := hu.mpr ⟨h.1, h.2.trans (cdf_le_one μ x)⟩
      exact ⟨(quantile_le_iff hi x).mpr (by rw [← cdf_eq_real]; exact h.2), hi⟩
  rw [measure_congr h, Real.volume_Ioc, sub_zero, ofReal_cdf]

theorem quantile_mem_Icc {a b : ℝ} (hs : ∀ᵐ x ∂μ, x ∈ Icc a b) (hu : u ∈ Ioo (0 : ℝ) 1) :
    quantile μ u ∈ Icc a b := by
  constructor
  · by_contra! h
    have hz : μ (Iic (quantile μ u)) = 0 :=
      measure_eq_zero_iff_ae_notMem.mpr (hs.mono fun _ hx => not_le.mpr (h.trans_le hx.1))
    have hq := (quantile_le_iff (μ := μ) hu (quantile μ u)).mp le_rfl
    rw [measureReal_def, hz, ENNReal.toReal_zero] at hq
    exact hu.1.not_ge hq
  · have ht : μ (Iic b) = μ univ := measure_congr (hs.mono fun _ hx =>
      ⟨fun _ => mem_univ _, fun _ => hx.2⟩)
    rw [quantile_le_iff hu, measureReal_def, ht, measure_univ, ENNReal.toReal_one]
    exact hu.2.le

theorem quantile_mem (hs : ∀ᵐ x ∂μ, x ∈ Icc (-R) R) (hu : u ∈ Ioo (0 : ℝ) 1) :
    quantile μ u ∈ Icc (-R) R :=
  quantile_mem_Icc hs hu

end Quantile

/-! ## Uniform quantiles for other alphabet laws

The alphabets from the dilation argument need not be conditional means. Apply
this result separately on each interval of support, with conditional laws.
The limit may even have atoms, provided it charges every open subinterval.
-/

section Weak

variable {ν : ProbabilityMeasure ℝ} {νs : ℕ → ProbabilityMeasure ℝ} {a b : ℝ}

private theorem cdf_gap (hw : Tendsto νs atTop (𝓝 ν)) {c d : ℝ} (hcd : c < d)
    (h : (ν : Measure ℝ) (Ioo c d) ≠ 0) :
    ∀ᶠ n in atTop, (ν : Measure ℝ).real (Iic c) < (νs n : Measure ℝ).real (Iic d) ∧
      (νs n : Measure ℝ).real (Iic c) < (ν : Measure ℝ).real (Iic d) := by
  have hgap : (ν : Measure ℝ) (Iic c) < (ν : Measure ℝ) (Iio d) := by
    have hd : Disjoint (Iic c) (Ioo c d) :=
      disjoint_left.mpr fun _ hx hy => hy.1.not_ge hx
    rw [← Iic_union_Ioo_eq_Iio hcd, measure_union hd measurableSet_Ioo]
    exact ENNReal.lt_add_right (measure_ne_top _ _) h
  have hl := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hw (isOpen_Iio (a := d))
  have hu := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hw (isClosed_Iic (a := c))
  filter_upwards [eventually_lt_of_lt_liminf (hgap.trans_le hl),
    eventually_lt_of_limsup_lt (hu.trans_lt hgap)] with n hn hn'
  exact ⟨ENNReal.toReal_strict_mono (measure_ne_top _ _)
    (hn.trans_le (measure_mono Iio_subset_Iic_self)),
    ENNReal.toReal_strict_mono (measure_ne_top _ _)
      (hn'.trans_le (measure_mono Iio_subset_Iic_self))⟩

private theorem uniform_cdf_gap (hw : Tendsto νs atTop (𝓝 ν))
    (hfull : ∀ c d, a < c → c < d → d < b → (ν : Measure ℝ) (Ioo c d) ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ p ∈ (Icc a b ×ˢ Icc a b) ∩ {p : ℝ × ℝ | p.1 + ε ≤ p.2},
      (ν : Measure ℝ).real (Iic p.1) < (νs n : Measure ℝ).real (Iic p.2) ∧
      (νs n : Measure ℝ).real (Iic p.1) < (ν : Measure ℝ).real (Iic p.2) := by
  have hk : IsCompact ((Icc a b ×ˢ Icc a b) ∩ {p : ℝ × ℝ | p.1 + ε ≤ p.2}) :=
    (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le (continuous_fst.add continuous_const) continuous_snd)
  refine hk.induction_on (p := fun s => ∀ᶠ n in atTop, ∀ p ∈ s,
    (ν : Measure ℝ).real (Iic p.1) < (νs n : Measure ℝ).real (Iic p.2) ∧
    (νs n : Measure ℝ).real (Iic p.1) < (ν : Measure ℝ).real (Iic p.2)) ?_ ?_ ?_ ?_
  · simp
  · exact fun _ _ hst ht => ht.mono fun _ hn p hp => hn p (hst hp)
  · intro _ _ hs ht
    filter_upwards [hs, ht] with n hn hn'
    exact fun p hp => hp.elim (hn p) (hn' p)
  · intro p hp
    obtain ⟨c, hc, hc'⟩ := exists_between ((lt_add_of_pos_right p.1 hε).trans_le hp.2)
    obtain ⟨d, hcd, hd⟩ := exists_between hc'
    refine ⟨Iio c ×ˢ Ioi d, mem_nhdsWithin_of_mem_nhds
      ((isOpen_Iio.prod isOpen_Ioi).mem_nhds ⟨hc, hd⟩), ?_⟩
    have hm := hfull c d (hp.1.1.1.trans_lt hc) hcd (hd.trans_le hp.1.2.2)
    filter_upwards [cdf_gap hw hcd hm] with n hn
    intro q hq
    have hl : Iic q.1 ⊆ Iic c := Iic_subset_Iic.mpr (le_of_lt hq.1)
    have hu : Iic d ⊆ Iic q.2 := Iic_subset_Iic.mpr (le_of_lt hq.2)
    exact ⟨(measureReal_mono hl).trans_lt (hn.1.trans_le (measureReal_mono hu)),
      (measureReal_mono hl).trans_lt (hn.2.trans_le (measureReal_mono hu))⟩

/-- On a common compact interval, weak convergence to a law of full support
gives uniform convergence of the generalized inverses, even near 0 and 1. -/
theorem quantile_tendstoUniformlyOn (hw : Tendsto νs atTop (𝓝 ν))
    (hs : ∀ᵐ x ∂(ν : Measure ℝ), x ∈ Icc a b)
    (hsn : ∀ n, ∀ᵐ x ∂(νs n : Measure ℝ), x ∈ Icc a b)
    (hfull : ∀ c d, a < c → c < d → d < b → (ν : Measure ℝ) (Ioo c d) ≠ 0) :
    TendstoUniformlyOn (fun n => quantile (νs n)) (quantile ν) atTop (Ioo 0 1) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [uniform_cdf_gap hw hfull (half_pos hε)] with n hn
  intro u hu
  let x := quantile ν u
  let y := quantile (νs n) u
  have hx : x ∈ Icc a b := quantile_mem_Icc hs hu
  have hy : y ∈ Icc a b := quantile_mem_Icc (hsn n) hu
  have h₁ : y < x + ε := by
    by_contra! h
    have hc : x + ε / 2 ∈ Icc a b := ⟨by linarith [hx.1], by linarith [hy.2]⟩
    have hg := (hn (x, x + ε / 2) ⟨⟨hx, hc⟩, show x + ε / 2 ≤ x + ε / 2 from le_rfl⟩).1
    have hq : u ≤ (ν : Measure ℝ).real (Iic x) := (quantile_le_iff hu x).mp le_rfl
    have : y ≤ x + ε / 2 := (quantile_le_iff hu _).mpr (hq.trans hg.le)
    linarith
  have h₂ : x < y + ε := by
    by_contra! h
    have hc : y + ε / 2 ∈ Icc a b := ⟨by linarith [hy.1], by linarith [hx.2]⟩
    have hg := (hn (y, y + ε / 2) ⟨⟨hy, hc⟩, show y + ε / 2 ≤ y + ε / 2 from le_rfl⟩).2
    have hq : u ≤ (νs n : Measure ℝ).real (Iic y) := (quantile_le_iff hu y).mp le_rfl
    have : x ≤ y + ε / 2 := (quantile_le_iff hu _).mpr (hq.trans hg.le)
    linarith
  change dist x y < ε
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end Weak

/-! ## Reflected radial bins -/

/-- No disjoint covering with the proposed reversal can contain the origin. -/
theorem no_even_mirror_partition (B : Fin (2 * m) → Set ℝ)
    (hd : Pairwise (Function.onFun Disjoint B))
    (hr : ∀ i x, x ∈ B i ↔ -x ∈ B i.rev) : 0 ∉ ⋃ i, B i := by
  intro h
  obtain ⟨i, hi⟩ := mem_iUnion.mp h
  have hn : i ≠ i.rev := by
    intro e
    have := congrArg Fin.val e
    rw [Fin.val_rev] at this
    omega
  exact disjoint_left.mp (hd hn) hi (by simpa using (hr i 0).mp hi)

/-- The sign and the radial index, counted outwards from zero. -/
abbrev BinIndex (m : ℕ) := Bool × Fin (max m 1)

/-- Only the central pair can be joined. -/
def central (join : Bool) (k : ℕ) : Bool := join && decide (k = 0)

/-- Reflection interchanges the signs except on the joined pair. -/
def mirror (join : Bool) (i : BinIndex m) : BinIndex m :=
  (if central join i.2.val then i.1 else !i.1, i.2)

theorem mirror_mirror (join : Bool) (i : BinIndex m) :
    mirror join (mirror join i) = i := by
  simp only [mirror]
  split <;> simp

/-- The last radial index also gives an extension outside the support. -/
def radial (m n : ℕ) : Fin (max m 1) :=
  ⟨min (n - 1) (max m 1 - 1), by omega⟩

/-- At a positive grid point the bin closer to zero owns the endpoint. -/
def binIndex (join : Bool) (R : ℝ) (m : ℕ) (x : ℝ) : BinIndex m :=
  let k := radial m ⌈|x| / (R / m)⌉₊
  (central join k.val || decide (0 ≤ x), k)

/-- The bins are restricted to the prescribed compact interval. -/
def bin (join : Bool) (R : ℝ) (m : ℕ) (i : BinIndex m) : Set ℝ :=
  Icc (-R) R ∩ binIndex join R m ⁻¹' {i}

theorem measurable_binIndex (join : Bool) (R : ℝ) (m : ℕ) :
    Measurable (binIndex join R m) := by
  let g (p : ℕ × Bool) : BinIndex m :=
    (central join (radial m p.1).val || p.2, radial m p.1)
  have h : Measurable fun x : ℝ => decide (0 ≤ x) := by
    have he : (fun x : ℝ => decide (0 ≤ x)) = fun x => if 0 ≤ x then true else false := by
      funext x
      split <;> simp_all
    rw [he]
    exact Measurable.ite (measurableSet_le measurable_const measurable_id)
      measurable_const measurable_const
  exact (Measurable.of_discrete (f := g)).comp
    (((continuous_id.abs.div_const (R / m)).measurable).nat_ceil.prodMk h)

theorem measurableSet_bin (join : Bool) (R : ℝ) (m : ℕ) (i : BinIndex m) :
    MeasurableSet (bin join R m i) :=
  measurableSet_Icc.inter (measurable_binIndex join R m (measurableSet_singleton i))

theorem disjoint_bin (join : Bool) (R : ℝ) (m : ℕ) :
    Pairwise (Function.onFun Disjoint (bin join R m)) := by
  intro i j hij
  exact disjoint_left.mpr fun _ hi hj => hij (Eq.trans (Eq.symm hi.2) hj.2)

theorem iUnion_bin (join : Bool) (R : ℝ) (m : ℕ) :
    ⋃ i, bin join R m i = Icc (-R) R := by
  ext x
  exact ⟨fun h => (mem_iUnion.mp h).elim fun _ hx => hx.1,
    fun h => mem_iUnion.mpr ⟨_, h, rfl⟩⟩

theorem binIndex_neg {join : Bool} {x : ℝ} (hx : x ≠ 0 ∨ join = true) :
    binIndex join R m (-x) = mirror join (binIndex join R m x) := by
  by_cases h : x = 0
  · subst x
    simp [binIndex, mirror, central, radial, hx.resolve_left (not_not.mpr rfl)]
  simp only [binIndex, mirror, abs_neg]
  have aux (b : Bool) : (b || decide (0 ≤ -x)) =
      (if b then b || decide (0 ≤ x) else !(b || decide (0 ≤ x))) := by
    cases b
    · rcases lt_or_gt_of_ne h with ht | ht <;> simp [ht.le, ht.not_ge]
    · simp
  exact Prod.ext (aux _) rfl

theorem mem_bin_iff_neg {join : Bool} {x : ℝ} (hx : x ≠ 0 ∨ join = true) (i : BinIndex m) :
    x ∈ bin join R m i ↔ -x ∈ bin join R m (mirror join i) := by
  simp only [bin, mem_inter_iff, mem_Icc, mem_preimage, mem_singleton_iff, binIndex_neg hx]
  have hinj := Function.LeftInverse.injective (mirror_mirror (m := m) join)
  rw [hinj.eq_iff]
  constructor <;> rintro ⟨⟨h, h'⟩, he⟩ <;> exact ⟨⟨by linarith, by linarith⟩, he⟩

/-- Midpoint, with zero for the central cell in the joined partition. -/
def midpoint (join : Bool) (R : ℝ) (i : BinIndex m) : ℝ :=
  let c := (i.2.val + (1 / 2 : ℝ)) * (R / m)
  if central join i.2.val then 0 else if i.1 then c else -c

/-- Half the cell width. -/
def binRadius (join : Bool) (R : ℝ) (i : BinIndex m) : ℝ :=
  if central join i.2.val then R / m else R / m / 2

private theorem radial_bounds (hR : 0 < R) (hm : 1 ≤ m) {x : ℝ} (hx : |x| ≤ R) :
    let k := radial m ⌈|x| / (R / m)⌉₊
    (k.val : ℝ) * (R / m) ≤ |x| ∧ |x| ≤ (k.val + 1 : ℝ) * (R / m) := by
  have hm' : 0 < (m : ℝ) := by positivity
  have hw : 0 < R / m := by positivity
  let y := |x| / (R / m)
  have hy : 0 ≤ y := by unfold y; positivity
  have hn : ⌈y⌉₊ ≤ m := Nat.ceil_le.mpr (by
    rw [div_le_iff₀ hw, mul_div_cancel₀ _ hm'.ne']
    exact hx)
  have he : (radial m ⌈y⌉₊).val = ⌈y⌉₊ - 1 := min_eq_left (by omega)
  dsimp only
  rw [he, ← le_div_iff₀ hw, ← div_le_iff₀ hw]
  change ((⌈y⌉₊ - 1 : ℕ) : ℝ) ≤ y ∧ y ≤ ((⌈y⌉₊ - 1 : ℕ) : ℝ) + 1
  constructor
  · by_cases h : 1 ≤ ⌈y⌉₊
    · rw [Nat.cast_sub h, Nat.cast_one]
      linarith [Nat.ceil_lt_add_one hy]
    · simpa [show ⌈y⌉₊ - 1 = 0 by omega]
  · exact (Nat.le_ceil y).trans (by exact_mod_cast (show ⌈y⌉₊ ≤ ⌈y⌉₊ - 1 + 1 by omega))

theorem bin_bounds (hR : 0 < R) (hm : 1 ≤ m) {join : Bool} {i : BinIndex m} {x : ℝ}
    (hx : x ∈ bin join R m i) : |x - midpoint join R i| ≤ binRadius join R i := by
  obtain ⟨hx, hi⟩ := hx
  change binIndex join R m x = i at hi
  subst i
  obtain ⟨hl, hu⟩ := radial_bounds hR hm (abs_le.mpr hx)
  simp only [midpoint, binRadius, binIndex]
  by_cases h : central join (radial m ⌈|x| / (R / m)⌉₊).val = true
  · simp only [h, ↓reduceIte]
    have he := (Bool.and_eq_true _ _).mp h
    have hz := of_decide_eq_true he.2
    rw [sub_zero]
    simpa [hz] using hu
  · simp only [Bool.eq_false_iff.mpr h, Bool.false_or, decide_eq_true_eq,
      Bool.false_eq_true, ↓reduceIte]
    split
    next hp =>
      rw [abs_of_nonneg hp] at hl hu ⊢
      rw [abs_le]
      constructor <;> linarith
    next hp =>
      rw [abs_of_neg (lt_of_not_ge hp)] at hl hu ⊢
      rw [abs_le]
      constructor <;> linarith

/-- Number the unjoined bins from left to right. -/
def binNumber (hm : 1 ≤ m) (i : BinIndex m) : Fin (2 * m) :=
  ⟨if i.1 then m + i.2.val else m - 1 - i.2.val, by
    have := i.2.isLt
    split <;> omega⟩

theorem binNumber_bijective (hm : 1 ≤ m) : Function.Bijective (binNumber hm) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp [BinIndex, max_eq_left hm]⟩
  rintro ⟨b, i⟩ ⟨c, j⟩ he
  have h := congrArg Fin.val he
  cases b <;> cases c <;> simp [binNumber] at h ⊢ <;> omega

theorem binNumber_mirror (hm : 1 ≤ m) (i : BinIndex m) :
    binNumber hm (mirror false i) = (binNumber hm i).rev := by
  apply Fin.ext
  rw [Fin.val_rev]
  obtain ⟨b, i⟩ := i
  cases b <;> simp [binNumber, mirror, central] <;> omega

/-- The ordinary partition has mesh `R / m` and reverses under negation off zero.
The bin numbered `m` owns zero. -/
theorem ordered_partition (hR : 0 < R) (hm : 1 ≤ m) :
    ∃ e : Fin (2 * m) ≃ BinIndex m,
      (∀ k, MeasurableSet (bin false R m (e k))) ∧
      Pairwise (Function.onFun Disjoint (bin false R m ∘ e)) ∧
      (⋃ k, bin false R m (e k)) = Icc (-R) R ∧
      (∀ k x, x ∈ bin false R m (e k) → |x - midpoint false R (e k)| ≤ R / m / 2) ∧
      ∀ k x, x ≠ 0 → (x ∈ bin false R m (e k) ↔ -x ∈ bin false R m (e k.rev)) := by
  let e := (Equiv.ofBijective (binNumber hm) (binNumber_bijective hm)).symm
  refine ⟨e, fun k => measurableSet_bin _ _ _ _, fun _ _ h =>
    disjoint_bin _ _ _ (e.injective.ne h), ?_, ?_, ?_⟩
  · rw [e.surjective.iUnion_comp (bin false R m), iUnion_bin]
  · intro k x hx
    exact bin_bounds hR hm hx
  · intro k x hx
    have he : mirror false (e k) = e k.rev := by
      apply e.symm.injective
      change binNumber hm (mirror false (e k)) = _
      rw [binNumber_mirror, e.symm_apply_apply]
      exact congrArg Fin.rev (e.symm_apply_apply k)
    rw [← he]
    exact mem_bin_iff_neg (.inl hx) _

/-! ## Conditional means and symmetry -/

open scoped Classical in
/-- Join exactly when a symmetric law has an atom at zero. -/
def joinZero (μ : Measure ℝ) : Bool :=
  decide (μ.map Neg.neg = μ ∧ μ {0} ≠ 0)

/-- The value assigned to one bin, including the convention for null bins. -/
def binMean (μ : Measure ℝ) (R : ℝ) (i : BinIndex m) : ℝ :=
  let s := bin (joinZero μ) R m i
  if μ s = 0 then midpoint (joinZero μ) R i else ⨍ x in s, x ∂μ

/-- Conditional expectation on the partition, extended by the outer bin values. -/
def stepApprox (μ : Measure ℝ) (R : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  binMean μ R (binIndex (joinZero μ) R m x)

theorem stepApprox_on_bin {i : BinIndex m} {x : ℝ}
    (hx : x ∈ bin (joinZero μ) R m i) : stepApprox μ R m x = binMean μ R i :=
  congrArg (binMean μ R) hx.2

theorem stepApprox_eq_mean {i : BinIndex m} {x : ℝ}
    (hx : x ∈ bin (joinZero μ) R m i) (h : μ (bin (joinZero μ) R m i) ≠ 0) :
    stepApprox μ R m x = (μ (bin (joinZero μ) R m i)).toReal⁻¹ *
      ∫ t in bin (joinZero μ) R m i, t ∂μ := by
  rw [stepApprox_on_bin hx, binMean]
  dsimp only
  rw [ite_eq_right h, setAverage_eq, measureReal_def, smul_eq_mul]

theorem measurable_stepApprox (μ : Measure ℝ) (R : ℝ) (m : ℕ) :
    Measurable (stepApprox μ R m) :=
  Measurable.of_discrete.comp (measurable_binIndex (joinZero μ) R m)

/-- A single finite alphabet works even off the support. -/
theorem stepApprox_finite (μ : Measure ℝ) (R : ℝ) (hm : 1 ≤ m) :
    ∃ S : Finset ℝ, S.card ≤ 2 * m ∧ ∀ x, stepApprox μ R m x ∈ S := by
  classical
  refine ⟨Finset.univ.image (binMean μ R (m := m)), Finset.card_image_le.trans ?_,
    fun x => Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩
  simp [BinIndex, max_eq_left hm]

private theorem reflection_ae (hsym : μ.map Neg.neg = μ) :
    ∀ᵐ x ∂μ, x ≠ 0 ∨ joinZero μ = true := by
  by_cases h : μ {0} = 0
  · exact (measure_eq_zero_iff_ae_notMem.mp h).mono fun _ hx => Or.inl hx
  · exact Eventually.of_forall fun _ => Or.inr (by simp [joinZero, hsym, h])

theorem binMean_mirror (hsym : μ.map Neg.neg = μ) (R : ℝ) (i : BinIndex m) :
    binMean μ R (mirror (joinZero μ) i) = -binMean μ R i := by
  let j := joinZero μ
  let s := bin j R m i
  let t := bin j R m (mirror j i)
  have ht : MeasurableSet t := measurableSet_bin _ _ _ _
  have he : Neg.neg ⁻¹' t =ᵐ[μ] s :=
    (reflection_ae hsym).mono fun _ hx => (mem_bin_iff_neg hx i).symm
  have hm : μ t = μ s := calc
    _ = μ.map Neg.neg t := by rw [hsym]
    _ = _ := (Measure.map_apply measurable_neg ht).trans (measure_congr he)
  have hi : (∫ x in t, x ∂μ) = -(∫ x in s, x ∂μ) := calc
    _ = ∫ x in t, x ∂μ.map Neg.neg := by rw [hsym]
    _ = ∫ x in Neg.neg ⁻¹' t, -x ∂μ :=
      setIntegral_map ht measurable_id.aestronglyMeasurable measurable_neg.aemeasurable
    _ = _ := by rw [setIntegral_congr_set he, integral_neg]
  have hc : midpoint j R (mirror j i) = -midpoint j R i := by
    simp only [midpoint, mirror]
    split <;> cases hsign : i.1 <;> simp_all
  unfold binMean
  dsimp only
  rw [hc, hm, setAverage_eq, setAverage_eq, measureReal_def, measureReal_def, hm, hi]
  split <;> simp [s, j]

theorem stepApprox_neg_ae (hsym : μ.map Neg.neg = μ) (R : ℝ) (m : ℕ) :
    ∀ᵐ x ∂μ, stepApprox μ R m (-x) = -stepApprox μ R m x := by
  filter_upwards [reflection_ae hsym] with x hx
  rw [stepApprox, binIndex_neg hx, binMean_mirror hsym, stepApprox]

theorem stepApprox_symmetric (hsym : μ.map Neg.neg = μ) (R : ℝ) (m : ℕ) :
    (μ.map (stepApprox μ R m)).map Neg.neg = μ.map (stepApprox μ R m) := by
  have hf := measurable_stepApprox μ R m
  have he : Neg.neg ∘ stepApprox μ R m =ᵐ[μ] stepApprox μ R m ∘ Neg.neg :=
    (stepApprox_neg_ae hsym R m).mono fun _ h => h.symm
  rw [Measure.map_map measurable_neg hf, Measure.map_congr he,
    ← Measure.map_map hf measurable_neg, hsym]

theorem stepApprox_odd_moment (hsym : μ.map Neg.neg = μ) (R : ℝ) (m n : ℕ) :
    ∫ x, stepApprox μ R m x ^ (2 * n + 1) ∂μ = 0 := by
  let f (x : ℝ) := stepApprox μ R m x ^ (2 * n + 1)
  have hf : Measurable f := (measurable_stepApprox μ R m).pow_const _
  have he : (∫ x, f x ∂μ) = -(∫ x, f x ∂μ) := calc
    _ = ∫ x, f x ∂μ.map Neg.neg := by rw [hsym]
    _ = ∫ x, f (-x) ∂μ := integral_map measurable_neg.aemeasurable hf.aestronglyMeasurable
    _ = ∫ x, -f x ∂μ := by
      apply integral_congr_ae
      filter_upwards [stepApprox_neg_ae hsym R m] with x hx
      simp only [f, hx, Odd.neg_pow (odd_two_mul_add_one n)]
    _ = _ := integral_neg f
  change (∫ x, f x ∂μ) = 0
  linarith

section Approximation

variable [IsProbabilityMeasure μ]

private theorem bin_integrable {join : Bool} {i : BinIndex m} {f : ℝ → ℝ}
    (hf : Continuous f) : IntegrableOn f (bin join R m i) μ :=
  (hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set inter_subset_left

private theorem binMean_bounds (hR : 0 < R) (hm : 1 ≤ m) (i : BinIndex m) :
    |binMean μ R i - midpoint (joinZero μ) R i| ≤ binRadius (joinZero μ) R i := by
  unfold binMean
  dsimp only
  split
  · rw [sub_self, abs_zero]
    unfold binRadius
    split <;> positivity
  next h =>
    rw [← Real.dist_eq, ← Metric.mem_closedBall]
    refine (convex_closedBall _ _).set_average_mem Metric.isClosed_closedBall h
      (measure_ne_top _ _) ?_ (bin_integrable continuous_id)
    filter_upwards [ae_restrict_mem (measurableSet_bin _ _ _ _)] with x hx
    rw [Metric.mem_closedBall, Real.dist_eq]
    exact bin_bounds hR hm hx

private theorem midpoint_mem (hR : 0 < R) (hm : 1 ≤ m) (join : Bool) (i : BinIndex m) :
    midpoint join R i ∈ Icc (-R) R := by
  have hw : 0 < R / m := by positivity
  have hi : (i.2.val : ℝ) + 1 ≤ m := by
    exact_mod_cast (show i.2.val + 1 ≤ m by have := i.2.isLt; omega)
  have hb := mul_le_mul_of_nonneg_right hi hw.le
  rw [mul_div_cancel₀ _ (by positivity : (m : ℝ) ≠ 0)] at hb
  have h0 : 0 ≤ (i.2.val : ℝ) * (R / m) := by positivity
  simp only [midpoint, mem_Icc]
  split_ifs <;> constructor <;> linarith

theorem stepApprox_mem (hR : 0 < R) (hm : 1 ≤ m) (x : ℝ) :
    stepApprox μ R m x ∈ Icc (-R) R := by
  unfold stepApprox binMean
  dsimp only
  split
  · exact midpoint_mem hR hm _ _
  next h =>
    refine (convex_Icc _ _).set_average_mem isClosed_Icc h (measure_ne_top _ _) ?_
      (bin_integrable continuous_id)
    exact (ae_restrict_mem (measurableSet_bin _ _ _ _)).mono fun _ hx => hx.1

theorem stepApprox_error (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hR : 0 < R) (hm : 1 ≤ m) {x : ℝ} (hx : x ∈ Icc (-R) R) :
    |x - stepApprox μ R m x| ≤ R / m := by
  let i := binIndex (joinZero μ) R m x
  have hb := bin_bounds hR hm (show x ∈ bin (joinZero μ) R m i from ⟨hx, rfl⟩)
  have hc := binMean_bounds (μ := μ) hR hm i
  change |x - binMean μ R i| ≤ _
  by_cases h : central (joinZero μ) i.2.val = true
  · have hj := (Bool.and_eq_true _ _).mp h |>.1
    simp only [joinZero, decide_eq_true_eq] at hj
    have hs := hj.1
    have he := binMean_mirror hs R i
    rw [show mirror (joinZero μ) i = i by simp [mirror, h]] at he
    rw [show binMean μ R i = 0 by linarith]
    simpa [midpoint, binRadius, h] using hb
  · simp only [binRadius, h, Bool.false_eq_true, ↓reduceIte, abs_le] at hb hc
    rw [abs_le]
    constructor <;> linarith

theorem stepApprox_error_ae (hR : 0 < R) (hm : 1 ≤ m)
    (hs : ∀ᵐ x ∂μ, x ∈ Icc (-R) R) :
    ∀ᵐ x ∂μ, |x - stepApprox μ R m x| ≤ R / m :=
  hs.mono fun _ hx => stepApprox_error μ hR hm hx

omit [IsProbabilityMeasure μ] in
private theorem integral_bins (hs : ∀ᵐ x ∂μ, x ∈ Icc (-R) R) (m : ℕ)
    {f : ℝ → ℝ} (hf : ∀ i, IntegrableOn f (bin (joinZero μ) R m i) μ) :
    ∫ x, f x ∂μ = ∑ i, ∫ x in bin (joinZero μ) R m i, f x ∂μ := by
  rw [← integral_iUnion_fintype (measurableSet_bin _ _ _) (disjoint_bin _ _ _) hf,
    iUnion_bin, Measure.restrict_eq_self_of_ae_mem hs]

/-- Integration against the alphabet law, for arbitrary scalar tests. -/
theorem integral_stepApprox_comp (hs : ∀ᵐ x ∂μ, x ∈ Icc (-R) R) (m : ℕ) (f : ℝ → ℝ) :
    ∫ x, f (stepApprox μ R m x) ∂μ =
      ∑ i, μ.real (bin (joinZero μ) R m i) • f (binMean μ R i) := by
  have he (i : BinIndex m) :
      EqOn (fun x => f (stepApprox μ R m x)) (fun _ => f (binMean μ R i))
        (bin (joinZero μ) R m i) := fun _ h => congrArg f (stepApprox_on_bin h)
  rw [integral_bins hs m]
  · apply Finset.sum_congr rfl
    intro i _
    rw [setIntegral_congr_fun (measurableSet_bin _ _ _ _) (he i), setIntegral_const]
  · intro i
    exact (integrable_const _).congr
      ((ae_restrict_mem (measurableSet_bin _ _ _ i)).mono fun _ hx => (he i hx).symm)

theorem integral_stepApprox (hs : ∀ᵐ x ∂μ, x ∈ Icc (-R) R) (m : ℕ) :
    ∫ x, stepApprox μ R m x ∂μ = ∫ x, x ∂μ := by
  refine (integral_stepApprox_comp hs m id).trans ?_
  rw [integral_bins hs m (f := fun x => x) (fun _ => bin_integrable continuous_id)]
  apply Finset.sum_congr rfl
  intro i _
  simp only [id, binMean]
  split
  next h => simp [measureReal_def, h, Measure.restrict_eq_zero.mpr h]
  next => exact measure_smul_setAverage _ (measure_ne_top _ _)

theorem integral_stepApprox_sq_le (hs : ∀ᵐ x ∂μ, x ∈ Icc (-R) R) (m : ℕ) :
    ∫ x, stepApprox μ R m x ^ 2 ∂μ ≤ ∫ x, x ^ 2 ∂μ := by
  have hf : Continuous fun x : ℝ => x ^ 2 := by fun_prop
  rw [integral_stepApprox_comp hs m (fun x => x ^ 2),
    integral_bins hs m (fun _ => bin_integrable hf)]
  apply Finset.sum_le_sum
  intro i _
  let s := bin (joinZero μ) R m i
  by_cases h : μ s = 0
  · change μ.real s • _ ≤ ∫ x in s, x ^ 2 ∂μ
    simp [measureReal_def, h, Measure.restrict_eq_zero.mpr h]
  have hj := (Even.convexOn_pow (𝕜 := ℝ) even_two).map_set_average_le
    hf.continuousOn isClosed_univ h (measure_ne_top _ _) (f := id)
    (Eventually.of_forall fun _ => mem_univ _) (bin_integrable continuous_id)
    (bin_integrable hf)
  have he : binMean μ R i = ⨍ x in s, x ∂μ := by
    unfold binMean
    exact ite_eq_right h
  rw [he, ← measure_smul_setAverage (fun x : ℝ => x ^ 2) (measure_ne_top μ s)]
  exact smul_le_smul_of_nonneg_left hj measureReal_nonneg

theorem mesh_tendsto (R : ℝ) :
    Tendsto (fun n : ℕ => R / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
  simpa [div_eq_mul_inv] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul R

theorem stepApprox_tendsto (μ : Measure ℝ) [IsProbabilityMeasure μ] (hR : 0 < R)
    {x : ℝ} (hx : x ∈ Icc (-R) R) :
    Tendsto (fun m => stepApprox μ R (m + 1) x) atTop (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (mesh_tendsto R)
  rw [norm_sub_rev, Real.norm_eq_abs]
  exact stepApprox_error μ hR (Nat.succ_pos n) hx

theorem integral_stepApprox_tendsto (hR : 0 < R) (hs : ∀ᵐ x ∂μ, x ∈ Icc (-R) R)
    {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun m => ∫ x, f (stepApprox μ R (m + 1) x) ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-R) R) hf.continuousOn
  refine tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun m => (hf.measurable.comp (measurable_stepApprox _ _ _)).aestronglyMeasurable)
    (integrable_const _) (fun m => Eventually.of_forall fun x =>
      hC _ (stepApprox_mem hR (Nat.succ_pos m) x)) ?_
  exact hs.mono fun _ hx => hf.continuousAt.tendsto.comp (stepApprox_tendsto μ hR hx)

theorem stepApprox_moment_tendsto (hR : 0 < R) (hs : ∀ᵐ x ∂μ, x ∈ Icc (-R) R)
    (p : Polynomial ℝ) :
    Tendsto (fun m => ∫ x, p.eval (stepApprox μ R (m + 1) x) ∂μ)
      atTop (𝓝 (∫ x, p.eval x ∂μ)) :=
  integral_stepApprox_tendsto hR hs p.continuous

end Approximation

/-! ## Coupling on one probability space -/

/-- All resolutions use the same uniform sample. -/
def coupledStep (μ : Measure ℝ) (R : ℝ) (m : ℕ) : ℝ → ℝ :=
  stepApprox μ R (m + 1) ∘ quantile μ

theorem coupledStep_finite (μ : Measure ℝ) (R : ℝ) (m : ℕ) :
    ∃ S : Finset ℝ, S.card ≤ 2 * (m + 1) ∧ ∀ u, coupledStep μ R m u ∈ S := by
  obtain ⟨S, hS, hx⟩ := stepApprox_finite μ R (Nat.succ_pos m)
  exact ⟨S, hS, fun _ => hx _⟩

section Coupling

variable [IsProbabilityMeasure μ]

theorem coupledStep_map_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] (R : ℝ) (m : ℕ) :
    uniform01.map (coupledStep μ R m) = μ.map (stepApprox μ R (m + 1)) := by
  rw [coupledStep, ← Measure.map_map (measurable_stepApprox _ _ _) (measurable_quantile μ),
    quantile_map_eq]

theorem integral_coupledStep (hs : ∀ᵐ x ∂μ, x ∈ Icc (-R) R) (m : ℕ) :
    ∫ u, coupledStep μ R m u ∂uniform01 = ∫ x, x ∂μ := by
  have he := integral_map (μ := uniform01) (measurable_quantile μ).aemeasurable
    (measurable_stepApprox μ R (m + 1)).aestronglyMeasurable
  rw [quantile_map_eq] at he
  exact he.symm.trans (integral_stepApprox hs _)

theorem integral_coupledStep_sq_le (hs : ∀ᵐ x ∂μ, x ∈ Icc (-R) R) (m : ℕ) :
    ∫ u, coupledStep μ R m u ^ 2 ∂uniform01 ≤ ∫ x, x ^ 2 ∂μ := by
  have he := integral_map (μ := uniform01) (measurable_quantile μ).aemeasurable
    ((measurable_stepApprox μ R (m + 1)).pow_const 2).aestronglyMeasurable
  rw [quantile_map_eq] at he
  exact he.symm.le.trans (integral_stepApprox_sq_le hs _)

theorem coupledStep_error (hR : 0 < R) (hs : ∀ᵐ x ∂μ, x ∈ Icc (-R) R) (m : ℕ)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    |quantile μ u - coupledStep μ R m u| ≤ R / (m + 1 : ℝ) := by
  simpa only [Nat.cast_succ, coupledStep, Function.comp_apply] using
    stepApprox_error μ hR (Nat.succ_pos m) (quantile_mem hs hu)

/-- The limiting coordinate as an element of the commutative factor. -/
def quantileLp {a b : ℝ} (hs : ∀ᵐ x ∂μ, x ∈ Icc a b) : Lp ℝ ⊤ uniform01 :=
  (MemLp.of_bound (measurable_quantile μ).aestronglyMeasurable (max (-a) b)
    (μ := uniform01) ((ae_restrict_mem measurableSet_Ioo).mono fun _ hu => by
      obtain ⟨hl, hr⟩ := quantile_mem_Icc hs hu
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨neg_le.mpr (le_max_of_le_left (neg_le_neg hl)), le_max_of_le_right hr⟩)).toLp _

/-- The finite-alphabet coordinate in the same factor. -/
def coupledStepLp (μ : Measure ℝ) [IsProbabilityMeasure μ] (hR : 0 < R) (m : ℕ) :
    Lp ℝ ⊤ uniform01 :=
  (MemLp.of_bound ((measurable_stepApprox μ R (m + 1)).comp
    (measurable_quantile μ)).aestronglyMeasurable R (μ := uniform01)
    (Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr (stepApprox_mem hR (Nat.succ_pos m) _))).toLp _

theorem quantileLp_ae {a b : ℝ} (hs : ∀ᵐ x ∂μ, x ∈ Icc a b) :
    ⇑(quantileLp hs) =ᵐ[uniform01] quantile μ :=
  MemLp.coeFn_toLp _

theorem quantileLp_tendsto {ν : ProbabilityMeasure ℝ} {νs : ℕ → ProbabilityMeasure ℝ}
    {a b : ℝ} (hw : Tendsto νs atTop (𝓝 ν))
    (hs : ∀ᵐ x ∂(ν : Measure ℝ), x ∈ Icc a b)
    (hsn : ∀ n, ∀ᵐ x ∂(νs n : Measure ℝ), x ∈ Icc a b)
    (hfull : ∀ c d, a < c → c < d → d < b → (ν : Measure ℝ) (Ioo c d) ≠ 0) :
    Tendsto (fun n => quantileLp (hsn n)) atTop (𝓝 (quantileLp hs)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have ht := quantile_tendstoUniformlyOn hw hs hsn hfull
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht _ (half_pos hε)] with n hn
  rw [dist_comm, dist_eq_norm]
  refine lt_of_le_of_lt (Lp.norm_le_of_ae_bound_top (half_pos hε).le ?_) (half_lt_self hε)
  have hu : ∀ᵐ u ∂uniform01, u ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  filter_upwards [hu, Lp.coeFn_sub (quantileLp hs) (quantileLp (hsn n)),
    quantileLp_ae hs, quantileLp_ae (hsn n)] with u h he hx hy
  rw [he, Pi.sub_apply, hx, hy, ← dist_eq_norm]
  exact (hn u h).le

theorem coupledStepLp_ae (μ : Measure ℝ) [IsProbabilityMeasure μ] (hR : 0 < R) (m : ℕ) :
    ⇑(coupledStepLp μ hR m) =ᵐ[uniform01] coupledStep μ R m :=
  MemLp.coeFn_toLp _

theorem coupledStep_norm_sub_le (hR : 0 < R) (hs : ∀ᵐ x ∂μ, x ∈ Icc (-R) R) (m : ℕ) :
    ‖coupledStepLp μ hR m - quantileLp hs‖ ≤ R / (m + 1 : ℝ) := by
  refine Lp.norm_le_of_ae_bound_top (by positivity) ?_
  have hu : ∀ᵐ u ∂uniform01, u ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  filter_upwards [hu, Lp.coeFn_sub (coupledStepLp μ hR m) (quantileLp hs),
    coupledStepLp_ae μ hR m, quantileLp_ae hs] with u h hsub hm hq
  rw [hsub, Pi.sub_apply, hm, hq, norm_sub_rev, Real.norm_eq_abs]
  exact coupledStep_error hR hs m h

theorem coupledStep_norm_tendsto (hR : 0 < R) (hs : ∀ᵐ x ∂μ, x ∈ Icc (-R) R) :
    Tendsto (fun m => ‖coupledStepLp μ hR m - quantileLp hs‖) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => norm_nonneg _) (coupledStep_norm_sub_le hR hs) ?_
  simpa only [Nat.cast_add, Nat.cast_one] using mesh_tendsto R

end Coupling

/-- Multiplication by bounded random variables on real $L^2$. -/
def multiplicationL2 (μ : Measure ℝ) :
    Lp ℝ ⊤ μ →L[ℝ] Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL μ ⊤ 2 2

theorem multiplicationL2_ae (f : Lp ℝ ⊤ μ) (v : Lp ℝ 2 μ) :
    ⇑(multiplicationL2 μ f v) =ᵐ[μ] fun x => f x * v x :=
  (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder f v

theorem multiplicationL2_norm_le (μ : Measure ℝ) : ‖multiplicationL2 μ‖ ≤ 1 :=
  (ContinuousLinearMap.norm_holderL_le _).trans (ContinuousLinearMap.opNorm_mul_le ℝ ℝ)

theorem multiplicationL2_error [IsProbabilityMeasure μ] (hR : 0 < R)
    (hs : ∀ᵐ x ∂μ, x ∈ Icc (-R) R) (m : ℕ) :
    ‖multiplicationL2 uniform01 (coupledStepLp μ hR m) -
      multiplicationL2 uniform01 (quantileLp hs)‖ ≤ R / (m + 1 : ℝ) := by
  rw [← map_sub]
  exact ((multiplicationL2 uniform01).le_of_opNorm_le
    (multiplicationL2_norm_le _) _).trans (by rw [one_mul]; exact coupledStep_norm_sub_le hR hs m)

/-! ## Noncommutative polynomial tests -/

/-- The letter `none` denotes the moving coordinate. -/
abbrev NCWord (r : ℕ) := List (Option (Fin r))

/-- A real polynomial is a finite linear combination of words. -/
abbrev NCPoly (r : ℕ) := NCWord r →₀ ℝ

variable {r : ℕ} {𝒜 : Type*} [NormedRing 𝒜]

/-- Substitute the operators, respecting the order of the letters. -/
def evalWord (A : Fin r → 𝒜) (V : 𝒜) (w : NCWord r) : 𝒜 :=
  (w.map (fun i => i.elim V A)).prod

/-- The finite product norm on `A` is the maximum of the fixed generator norms,
with value zero when there are no fixed generators. -/
def generatorBound (A : Fin r → 𝒜) (V W : 𝒜) : ℝ :=
  max ‖A‖ (max ‖V‖ ‖W‖)

private theorem letter_bound {A : Fin r → 𝒜} {V : 𝒜} {M : ℝ}
    (ha : ‖A‖ ≤ M) (hv : ‖V‖ ≤ M) (i : Option (Fin r)) : ‖i.elim V A‖ ≤ M := by
  cases i with
  | none => exact hv
  | some j => exact (norm_le_pi_norm A j).trans ha

private theorem letter_diff (A : Fin r → 𝒜) (V W : 𝒜) (i : Option (Fin r)) :
    ‖i.elim V A - i.elim W A‖ ≤ ‖V - W‖ := by
  cases i <;> simp

private theorem evalWord_cons (A : Fin r → 𝒜) (V : 𝒜) (i : Option (Fin r)) (w : NCWord r) :
    evalWord A V (i :: w) = i.elim V A * evalWord A V w := by
  simp [evalWord]

/-- Starting with one letter avoids any assumption on the norm of the unit. -/
theorem evalWord_norm_le {A : Fin r → 𝒜} {V : 𝒜} {M : ℝ}
    (ha : ‖A‖ ≤ M) (hv : ‖V‖ ≤ M) {w : NCWord r} (hw : w ≠ []) :
    ‖evalWord A V w‖ ≤ M ^ w.length := by
  have hm := (norm_nonneg _).trans hv
  induction w with
  | nil => contradiction
  | cons i w ih =>
    by_cases h : w = []
    · subst w
      simpa [evalWord] using letter_bound ha hv i
    rw [evalWord_cons, List.length_cons, pow_succ']
    exact (norm_mul_le _ _).trans (mul_le_mul (letter_bound ha hv i) (ih h)
      (norm_nonneg _) hm)

theorem evalWord_norm_sub_le_of_le {A : Fin r → 𝒜} {V W : 𝒜} {M : ℝ}
    (ha : ‖A‖ ≤ M) (hv : ‖V‖ ≤ M) (hw : ‖W‖ ≤ M) (w : NCWord r) :
    ‖evalWord A V w - evalWord A W w‖ ≤
      w.length * M ^ (w.length - 1) * ‖V - W‖ := by
  have hm := (norm_nonneg _).trans hv
  induction w with
  | nil => simp [evalWord]
  | cons i w ih =>
    by_cases h : w = []
    · subst w
      simpa [evalWord] using letter_diff A V W i
    have he : M * M ^ (w.length - 1) = M ^ w.length := by
      rw [← pow_succ', Nat.sub_add_cancel (List.length_pos_of_ne_nil h)]
    rw [evalWord_cons, evalWord_cons, List.length_cons, Nat.add_sub_cancel, Nat.cast_add,
      Nat.cast_one]
    calc
      _ = ‖i.elim V A * (evalWord A V w - evalWord A W w) +
            (i.elim V A - i.elim W A) * evalWord A W w‖ := by
          rw [mul_sub, sub_mul, sub_add_sub_cancel]
      _ ≤ M * (w.length * M ^ (w.length - 1) * ‖V - W‖) + ‖V - W‖ * M ^ w.length := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · exact (norm_mul_le _ _).trans (mul_le_mul (letter_bound ha hv i) ih
              (norm_nonneg _) hm)
          · exact (norm_mul_le _ _).trans (mul_le_mul (letter_diff A V W i)
              (evalWord_norm_le ha hw h) (norm_nonneg _) (norm_nonneg _))
      _ = _ := by
          linear_combination (w.length : ℝ) * ‖V - W‖ * he

/-- Telescoping estimate, valid for a noncommutative normed ring. -/
theorem evalWord_norm_sub_le (A : Fin r → 𝒜) (V W : 𝒜) (w : NCWord r) :
    ‖evalWord A V w - evalWord A W w‖ ≤
      w.length * generatorBound A V W ^ (w.length - 1) * ‖V - W‖ :=
  evalWord_norm_sub_le_of_le (le_max_left _ _)
    (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _)) w

variable [NormedAlgebra ℝ 𝒜]

/-- Evaluation is linear in the polynomial, as required for state extraction. -/
def evalPoly (A : Fin r → 𝒜) (V : 𝒜) : NCPoly r →ₗ[ℝ] 𝒜 :=
  Finsupp.linearCombination ℝ (evalWord A V)

/-- A Lipschitz constant on the ball of generator radius `M`. -/
def ncPolyLip (P : NCPoly r) (M : ℝ) : ℝ :=
  ∑ w ∈ P.support, |P w| * (w.length * M ^ (w.length - 1))

theorem ncPoly_norm_sub_le_of_le {A : Fin r → 𝒜} {V W : 𝒜} {M : ℝ}
    (ha : ‖A‖ ≤ M) (hv : ‖V‖ ≤ M) (hw : ‖W‖ ≤ M) (P : NCPoly r) :
    ‖evalPoly A V P - evalPoly A W P‖ ≤ ncPolyLip P M * ‖V - W‖ := by
  simp only [evalPoly, Finsupp.linearCombination_apply, Finsupp.sum, ncPolyLip,
    ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => ?_)
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (evalWord_norm_sub_le_of_le ha hv hw w) (abs_nonneg _)

theorem ncPoly_norm_sub_le (A : Fin r → 𝒜) (V W : 𝒜) (P : NCPoly r) :
    ‖evalPoly A V P - evalPoly A W P‖ ≤ ncPolyLip P (generatorBound A V W) * ‖V - W‖ :=
  ncPoly_norm_sub_le_of_le (le_max_left _ _)
    (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _)) P

theorem continuous_evalPoly (A : Fin r → 𝒜) (P : NCPoly r) :
    Continuous fun V => evalPoly A V P := by
  have hc (w : NCWord r) : Continuous fun V => evalWord A V w := by
    induction w with
    | nil => exact continuous_const
    | cons i w ih =>
      simp only [evalWord_cons]
      cases i
      · exact continuous_id.mul ih
      · exact continuous_const.mul ih
  simp only [evalPoly, Finsupp.linearCombination_apply, Finsupp.sum]
  exact continuous_finsetSum _ fun w _ => continuous_const.smul (hc w)

/-- Reduced norms converge simultaneously on the common polynomial space. -/
theorem ncPoly_norm_tendsto (A : Fin r → 𝒜) {V : 𝒜} {U : ℕ → 𝒜}
    (h : Tendsto (fun m => ‖U m - V‖) atTop (𝓝 0)) (P : NCPoly r) :
    Tendsto (fun m => ‖evalPoly A (U m) P‖) atTop (𝓝 ‖evalPoly A V P‖) :=
  ((continuous_evalPoly A P).continuousAt.tendsto.comp
    (tendsto_iff_norm_sub_tendsto_zero.mpr h)).norm

/-- Any continuous linear representation of the coupled coordinates works.
In particular one may use `multiplicationL2 uniform01`. -/
theorem coupled_reduced_norm_tendsto [IsProbabilityMeasure μ] (hR : 0 < R)
    (hs : ∀ᵐ x ∂μ, x ∈ Icc (-R) R) (A : Fin r → 𝒜) (Z : Lp ℝ ⊤ uniform01 →L[ℝ] 𝒜)
    (P : NCPoly r) :
    Tendsto (fun m => ‖evalPoly A (Z (coupledStepLp μ hR m)) P‖) atTop
      (𝓝 ‖evalPoly A (Z (quantileLp hs)) P‖) := by
  apply ncPoly_norm_tendsto
  exact tendsto_iff_norm_sub_tendsto_zero.mp (Z.continuous.continuousAt.tendsto.comp
    (tendsto_iff_norm_sub_tendsto_zero.mpr (coupledStep_norm_tendsto hR hs)))

/-- The same norm limit for independently chosen alphabet laws on one component. -/
theorem weak_reduced_norm_tendsto {ν : ProbabilityMeasure ℝ} {νs : ℕ → ProbabilityMeasure ℝ}
    {a b : ℝ} (hw : Tendsto νs atTop (𝓝 ν))
    (hs : ∀ᵐ x ∂(ν : Measure ℝ), x ∈ Icc a b)
    (hsn : ∀ n, ∀ᵐ x ∂(νs n : Measure ℝ), x ∈ Icc a b)
    (hfull : ∀ c d, a < c → c < d → d < b → (ν : Measure ℝ) (Ioo c d) ≠ 0)
    (A : Fin r → 𝒜) (Z : Lp ℝ ⊤ uniform01 →L[ℝ] 𝒜) (P : NCPoly r) :
    Tendsto (fun n => ‖evalPoly A (Z (quantileLp (hsn n))) P‖) atTop
      (𝓝 ‖evalPoly A (Z (quantileLp hs)) P‖) :=
  ((continuous_evalPoly A P).comp Z.continuous).continuousAt.tendsto.comp
    (quantileLp_tendsto hw hs hsn hfull) |>.norm

theorem evalPoly_separable (A : Fin r → 𝒜) (V : 𝒜) :
    TopologicalSpace.SeparableSpace (LinearMap.range (evalPoly A V)) := by
  rw [evalPoly, Finsupp.range_linearCombination]
  exact ((countable_range (evalWord A V)).isSeparable.span (R := ℝ)).separableSpace

/-! ## Reduced product and extraction -/

section Reduced

open Paley.Tree.Realization

theorem transport_amplify_le {E F I : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (U : E ≃ₗᵢ[ℝ] Blocks I F) (T : F →L[ℝ] F) :
    ‖transport U (amplify I T)‖ ≤ ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  rw [← U.norm_map (transport U (amplify I T) x), transport_apply]
  refine (lp.norm_mono (y := ‖T‖ • U x) (by norm_num) (block_le T (U x))).trans_eq ?_
  rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _), U.norm_map]

variable (ν : Measure ℝ) [IsProbabilityMeasure ν]

/-- Extend the vertex action to essentially bounded functions by using the same
rotation and the same block diagonal amplification as `Paley.Tree.Realization.Z`. -/
def reducedMultiplier : Lp ℝ ⊤ ν →L[ℝ] (H ν →L[ℝ] H ν) :=
  let U := rotate (vertexBasis ν) (emptyLetter ν)
  let L := ((transport U).comp (amplify _)).toLinearMap.comp (multiplicationL2 ν).toLinearMap
  L.mkContinuous 1 fun f =>
    (transport_amplify_le U (multiplicationL2 ν f)).trans
      ((multiplicationL2 ν).le_of_opNorm_le (multiplicationL2_norm_le ν) f)

theorem reducedMultiplier_norm_le (f : Lp ℝ ⊤ ν) : ‖reducedMultiplier ν f‖ ≤ ‖f‖ := by
  refine (transport_amplify_le (rotate (vertexBasis ν) (emptyLetter ν))
    (multiplicationL2 ν f)).trans ?_
  simpa using (multiplicationL2 ν).le_of_opNorm_le (multiplicationL2_norm_le ν) f

theorem reducedMultiplier_eq_Z (f : Lp ℝ ⊤ ν) (g : Paley.Tree.VertexAlgebra)
    (hg : ∀ᵐ x ∂ν, f x = g (clip x)) : reducedMultiplier ν f = Z ν g := by
  have he : multiplicationL2 ν f = multiplication ν g := by
    refine ContinuousLinearMap.ext fun v => Lp.ext ?_
    filter_upwards [multiplicationL2_ae f v, multiplication_ae g v, hg] with x hx hy hz
    exact hx.trans (by rw [hz, hy])
  exact congrArg ((transport (rotate (vertexBasis ν) (emptyLetter ν))).comp (amplify _)) he

theorem reducedMultiplier_error [IsProbabilityMeasure μ] (hR : 0 < R)
    (hs : ∀ᵐ x ∂μ, x ∈ Icc (-R) R) (m : ℕ) :
    ‖reducedMultiplier uniform01 (coupledStepLp μ hR m) -
      reducedMultiplier uniform01 (quantileLp hs)‖ ≤ R / (m + 1 : ℝ) := by
  rw [← map_sub]
  exact (reducedMultiplier_norm_le _ _).trans (coupledStep_norm_sub_le hR hs m)

theorem reducedPoly_norm_tendsto [IsProbabilityMeasure μ] (hR : 0 < R)
    (hs : ∀ᵐ x ∂μ, x ∈ Icc (-R) R) (A : Fin r → H uniform01 →L[ℝ] H uniform01)
    (P : NCPoly r) :
    Tendsto (fun m => ‖evalPoly A (reducedMultiplier uniform01 (coupledStepLp μ hR m)) P‖)
      atTop (𝓝 ‖evalPoly A (reducedMultiplier uniform01 (quantileLp hs)) P‖) :=
  coupled_reduced_norm_tendsto hR hs A (reducedMultiplier uniform01) P

end Reduced

/-- The constant polynomial one, represented by the empty word. -/
def unitPoly (r : ℕ) : NCPoly r := Finsupp.single [] 1

theorem evalPoly_unit (A : Fin r → 𝒜) (V : 𝒜) : evalPoly A V (unitPoly r) = 1 := by
  simp [evalPoly, unitPoly, Finsupp.linearCombination_single, evalWord]

open TopologicalSpace in
/-- Apply both extractions to all words. Norm convergence of the single moving
generator suffices, even if evaluations have nontrivial kernels. -/
theorem exists_iterated_limit_state_of_norm_tendsto
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {l : Filter ℕ} (A : Fin r → H →L[ℝ] H) {V : H →L[ℝ] H} {U : ℕ → H →L[ℝ] H}
    (hv : Tendsto (fun m => ‖U m - V‖) atTop (𝓝 0))
    (D : ℕ → MatrixFrames (NCPoly r))
    (h : ∀ m, (D m).MomentBounds l (unitPoly r) (evalPoly A (U m)))
    (hl : l ≤ atTop) {p : ℕ → ℕ} (hp : Tendsto p atTop l) :
    ∃ (σ : ℕ → ℕ → ℕ) (τ : ℕ → ℕ) (a : ℕ → NCPoly r → ℝ) (ρ : (H →L[ℝ] H) →L[ℝ] ℝ),
      (∀ m, StrictMono (σ m)) ∧ StrictMono τ ∧ ρ 1 = 1 ∧ ‖ρ‖ ≤ 1 ∧
      (∀ T : H →L[ℝ] H, Paley.Tree.PosOp T → 0 ≤ ρ T) ∧
      (∀ m x, Tendsto (fun k => (D m).sample (p (σ m k)) x) atTop (𝓝 (a m x))) ∧
      ∀ x, Tendsto (fun k => a (τ k) x) atTop (𝓝 (ρ (evalPoly A V x))) := by
  let : SeparableSpace (LinearMap.range (evalPoly A V)) := evalPoly_separable _ _
  let : ∀ m, SeparableSpace (LinearMap.range (evalPoly A (U m))) :=
    fun _ => evalPoly_separable _ _
  exact MatrixFrames.exists_iterated_limit_state (G := fun _ => H)
    (fun m => evalPoly A (U m)) (evalPoly_unit A V) (ncPoly_norm_tendsto A hv) D h hl hp

open TopologicalSpace in
/-- Direct composition of weak-convergence quantile coupling with iterated state
extraction on a common ambient Hilbert space. -/
theorem exists_iterated_limit_state_of_weak_tendsto
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {l : Filter ℕ} {ν : ProbabilityMeasure ℝ} {νs : ℕ → ProbabilityMeasure ℝ}
    {a b : ℝ} (hw : Tendsto νs atTop (𝓝 ν))
    (hs : ∀ᵐ x ∂(ν : Measure ℝ), x ∈ Icc a b)
    (hsn : ∀ n, ∀ᵐ x ∂(νs n : Measure ℝ), x ∈ Icc a b)
    (hfull : ∀ c d, a < c → c < d → d < b → (ν : Measure ℝ) (Ioo c d) ≠ 0)
    (A : Fin r → H →L[ℝ] H) (Z : Lp ℝ ⊤ uniform01 →L[ℝ] (H →L[ℝ] H))
    (D : ℕ → MatrixFrames (NCPoly r))
    (h : ∀ m, (D m).MomentBounds l (unitPoly r) (evalPoly A (Z (quantileLp (hsn m)))))
    (hl : l ≤ atTop) {p : ℕ → ℕ} (hp : Tendsto p atTop l) :
    ∃ (σ : ℕ → ℕ → ℕ) (τ : ℕ → ℕ) (val : ℕ → NCPoly r → ℝ) (ρ : (H →L[ℝ] H) →L[ℝ] ℝ),
      (∀ m, StrictMono (σ m)) ∧ StrictMono τ ∧ ρ 1 = 1 ∧ ‖ρ‖ ≤ 1 ∧
      (∀ T : H →L[ℝ] H, Paley.Tree.PosOp T → 0 ≤ ρ T) ∧
      (∀ m x, Tendsto (fun k => (D m).sample (p (σ m k)) x) atTop (𝓝 (val m x))) ∧
      ∀ x, Tendsto (fun k => val (τ k) x) atTop (𝓝 (ρ (evalPoly A (Z (quantileLp hs)) x))) := by
  let : SeparableSpace (LinearMap.range (evalPoly A (Z (quantileLp hs)))) :=
    evalPoly_separable _ _
  let : ∀ m, SeparableSpace (LinearMap.range (evalPoly A (Z (quantileLp (hsn m))))) :=
    fun _ => evalPoly_separable _ _
  exact MatrixFrames.exists_iterated_limit_state (G := fun _ => H)
    (fun m => evalPoly A (Z (quantileLp (hsn m)))) (evalPoly_unit A _)
    (weak_reduced_norm_tendsto hw hs hsn hfull A Z) D h hl hp

end Paley.FreeProb
