/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Tree.TwoCopiesLimitingMoments
public import Paley.FreeProb.FiveFaceCliqueBridge
public import Paley.Higher.CliqueLimitBridge
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Sequences

/-!
# Empirical row measures, Prokhorov compactness, and the `5 / 8` finite-clique bridge

Connects finite-field independent-mark clique statistics in `Paley.Tree.TwoCopiesLimitingMoments`
directly to `TwoCopies.RowLimit`, `fiveEighths_clique_family_contradiction`, and
`Paley.FreeProb.FiveFaceCliqueBridge.PrimeCliqueSeq`:

* `PointwiseBounds`: unconditional Hasse bound `|quartetV| ≤ 2` on all four pairwise distinct
 points of `ℙ¹(ZMod p)` (`p ≡ 1 (mod 4)`), pointwise bound `|TwoCopies.outside i j k z| ≤ 2`
 including all coincidences among `i, j, k`, exact classification of `TwoCopies.face` and
 `TwoCopies.vertex` on paired vs. non-paired coincidences, the uniform conditional-mean bound
 `|TwoCopies.mean S i j k| ≤ 7`, and the `O(1 / √p)` clamping error on `innerRows`.
* `EmpiricalMeasures`: compactly supported empirical interior measure `innerRowMeasure` on
 `[-2, 2] × [-7, 7]` and degree-2 energy-weighted exterior measure `outerEnergyMeasure` on
 `[-2, 2] × [-1, 1]²`, with exact integral identities reproducing all eight `RowLimit`
 observables and both `fiveCertEnergy` terms.
* `ProkhorovExtraction`: uniform total-mass bounds `outerTotalMass ∈ [1/16, 24]` along any
 `5 / 8` prime-clique sequence with vanishing positive quartet mean-square excess, and
 unconditional Prokhorov extraction of `TwoCopies.RowLimit` and limiting `fiveCertEnergy`
 integrals (`exists_rowLimit_subseq`).
* `FiveEighthsBridge`: end-to-end Row 12 (`5 / 8`) contradiction for finite prime-clique sequences
 (`fiveEighths_clique_seq_contradiction`, `fiveEighths_no_primeCliqueSeq_of_quartet_and_energy`)
 and conditional `paleyCliqueConst < 5 / 8`
 (`paleyCliqueConst_lt_fiveEighths_of_quartet_and_energy`).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.FreeProb.TwoCopiesRowLimitBridge

open Finset Filter Matrix MeasureTheory Topology
open Paley.Tree Paley.FreeProb.FiveFaceCliqueBridge
open scoped BigOperators ENNReal MatrixGroups

/-! ## Pointwise Hasse bounds and coincidence classification -/

section PointwiseBounds

private lemma abs_projConfR_eq_one_of_ne {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) {x y : Option K} (hxy : x ≠ y) :
    |Spectral.projConfR K x y| = 1 := by
  rcases sq_eq_one_iff.mp (Spectral.projConfR_sq_eq_one_of_ne hq hxy) with h | h <;> simp [h]

private lemma abs_projConfR_le_one {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) (x y : Option K) :
    |Spectral.projConfR K x y| ≤ 1 := by
  by_cases h : x = y
  · subst h
    simp [Spectral.projConfR_diag hq]
  · exact (abs_projConfR_eq_one_of_ne hq h).le

/-- Hasse bound `|quartetV (ZMod p) none (some 0) (some 1) (some x)| ≤ 2` for every `x ≠ 0, 1`
in a prime field `ZMod p` with `p ≡ 1 (mod 4)`. -/
theorem abs_quartetV_std_le_two {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    {x : ZMod p} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    |Quartet.quartetV (ZMod p) none (some 0) (some 1) (some x)| ≤ 2 := by
  have hq : Fintype.card (ZMod p) % 4 = 1 := by rwa [ZMod.card]
  have hp : 5 ≤ p := by
    simpa only [ZMod.card] using Basic.card_ge_five_of_card_mod_four hq
  have he : Quartet.quartetV (ZMod p) none (some 0) (some 1) (some x) =
      (1 / Real.sqrt p) * ∑ z : ZMod p,
        (quadraticChar (ZMod p) (z * (z - 1) * (z - x)) : ℝ) := by
    rw [Quartet.quartetV, Fintype.sum_option, ZMod.card]
    simp only [Spectral.projConfR_diag hq, zero_mul, zero_add]
    congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Spectral.projConfR_none_some hq, Spectral.projConfR_some_some hq,
      Spectral.projConfR_some_some hq, Spectral.projConfR_some_some hq,
      Basic.quadraticChar_sub_comm hq 0 z, Basic.quadraticChar_sub_comm hq 1 z,
      Basic.quadraticChar_sub_comm hq x z, sub_zero, one_mul, map_mul, map_mul,
      Int.cast_mul, Int.cast_mul]
  have hs : 0 < Real.sqrt p := by positivity
  rw [he, abs_mul, abs_of_pos (one_div_pos.mpr hs), one_div, inv_mul_le_iff₀ hs, mul_comm]
  exact Arithmetic.legendre_hasse hp x hx0 hx1

/-- Hasse bound `|quartetV (ZMod p) i j k l| ≤ 2` for any four pairwise distinct points of
`ℙ¹(ZMod p)` when `p` is prime with `p ≡ 1 (mod 4)`. -/
theorem abs_quartetV_le_two_of_distinct {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    {i j k l : Option (ZMod p)} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hil : i ≠ l) (hjl : j ≠ l) (hkl : k ≠ l) :
    |Quartet.quartetV (ZMod p) i j k l| ≤ 2 := by
  have hq : Fintype.card (ZMod p) % 4 = 1 := by rwa [ZMod.card]
  let g := Spectral.tripleChart hij hik hjk
  obtain ⟨G, hG⟩ := Matrix.ProjGenLinGroup.mk_surjective g
  have hsw := Quartet.quartetV_switching hq G i j k l
  dsimp only at hsw
  rw [hG] at hsw
  have habs (u : Option (ZMod p)) :
      |(quadraticChar (ZMod p) (Spectral.switchScale G u : ZMod p) : ℝ)| = 1 := by
    have hsq : (quadraticChar (ZMod p) (Spectral.switchScale G u : ZMod p) : ℝ) ^ 2 = 1 := by
      exact_mod_cast quadraticChar_sq_one (Spectral.switchScale G u).ne_zero
    rcases sq_eq_one_iff.mp hsq with h | h <;> rw [h] <;> norm_num
  have heq :
      |Quartet.quartetV (ZMod p) (Spectral.pgl2Act g i) (Spectral.pgl2Act g j)
          (Spectral.pgl2Act g k) (Spectral.pgl2Act g l)| =
        |Quartet.quartetV (ZMod p) i j k l| := by
    rw [hsw]
    simp only [abs_mul, habs, one_mul]
  rw [← heq]
  obtain ⟨hgi, hgj, hgk⟩ := Spectral.tripleChart_spec hij hik hjk
  cases hl : Spectral.pgl2Act g l with
  | none =>
      exact absurd ((Spectral.pgl2Act_bijective g).1 (hl.trans hgi.symm)) hil.symm
  | some x =>
      have hx0 : x ≠ 0 := fun h =>
        hjl ((Spectral.pgl2Act_bijective g).1 (hgj.trans (h ▸ hl).symm))
      have hx1 : x ≠ 1 := fun h =>
        hkl ((Spectral.pgl2Act_bijective g).1 (hgk.trans (h ▸ hl).symm))
      rw [hgi, hgj, hgk]
      exact abs_quartetV_std_le_two hp4 hx0 hx1

private lemma abs_quartetV_pair_eq_le_two {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) {a b z : Option K} (hbz : b ≠ z) :
    |Quartet.quartetV K a a b z| ≤ 2 := by
  have hp : 5 ≤ Fintype.card K := Basic.card_ge_five_of_card_mod_four hq
  have h1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card K : ℝ) :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast (by omega : 1 ≤ Fintype.card K))
  have hs : 0 < Real.sqrt (Fintype.card K : ℝ) := lt_of_lt_of_le zero_lt_one h1
  have hsum_eq :
      ∑ u : Option K,
        Spectral.projConfR K a u * Spectral.projConfR K a u *
          Spectral.projConfR K b u * Spectral.projConfR K z u =
        -(Spectral.projConfR K b a * Spectral.projConfR K z a) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
    simp only [Spectral.projConfR_diag hq, zero_mul, zero_add]
    have hrew : ∀ u ∈ Finset.univ.erase a,
        Spectral.projConfR K a u * Spectral.projConfR K a u *
          Spectral.projConfR K b u * Spectral.projConfR K z u =
        Spectral.projConfR K b u * Spectral.projConfR K z u := by
      intro u hu
      have hau : a ≠ u := (Finset.mem_erase.mp hu).1.symm
      have hsq : Spectral.projConfR K a u * Spectral.projConfR K a u = 1 := by
        simpa only [sq] using Spectral.projConfR_sq_eq_one_of_ne hq hau
      rw [hsq, one_mul]
    rw [Finset.sum_congr rfl hrew]
    have horth := sum_projConfR_mul hq b z
    rw [ite_eq_right hbz, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)] at horth
    linarith
  rw [Quartet.quartetV, hsum_eq, abs_mul, abs_neg, abs_mul,
    abs_of_pos (one_div_pos.mpr hs)]
  have hinv : 1 / Real.sqrt (Fintype.card K : ℝ) ≤ 1 := (div_le_one hs).mpr h1
  have hb : |Spectral.projConfR K b a| ≤ 1 := abs_projConfR_le_one hq b a
  have hz : |Spectral.projConfR K z a| ≤ 1 := abs_projConfR_le_one hq z a
  have hprod : |Spectral.projConfR K b a| * |Spectral.projConfR K z a| ≤ 1 := by
    calc |Spectral.projConfR K b a| * |Spectral.projConfR K z a|
        ≤ 1 * 1 := mul_le_mul hb hz (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hle1 : 1 / Real.sqrt (Fintype.card K : ℝ) *
      (|Spectral.projConfR K b a| * |Spectral.projConfR K z a|) ≤ 1 := by
    calc _ ≤ 1 * 1 := mul_le_mul hinv hprod (by positivity) zero_le_one
      _ = 1 := one_mul 1
  linarith

/-- For every prime `p ≡ 1 (mod 4)`, any set `S`, any `i, j, k ∈ S`, and any `z ∈ Sᶜ`,
`|TwoCopies.outside i j k z| ≤ 2`, including all coincidences among `i, j, k`. -/
theorem abs_outside_le_two {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    {S : Finset (Option (ZMod p))} {i j k z : Option (ZMod p)}
    (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (hz : z ∈ Sᶜ) :
    |TwoCopies.outside i j k z| ≤ 2 := by
  have hq : Fintype.card (ZMod p) % 4 = 1 := by rwa [ZMod.card]
  have hiz : i ≠ z := ne_of_mem_of_not_mem hi (Finset.mem_compl.mp hz)
  have hjz : j ≠ z := ne_of_mem_of_not_mem hj (Finset.mem_compl.mp hz)
  have hkz : k ≠ z := ne_of_mem_of_not_mem hk (Finset.mem_compl.mp hz)
  rw [TwoCopies.outside_eq hq, abs_mul, abs_mul, abs_mul,
    abs_projConfR_eq_one_of_ne hq hiz.symm, abs_projConfR_eq_one_of_ne hq hjz.symm,
    abs_projConfR_eq_one_of_ne hq hkz.symm, one_mul, one_mul, one_mul]
  by_cases hij : i = j
  · subst hij
    exact abs_quartetV_pair_eq_le_two hq hkz
  by_cases hik : i = k
  · subst hik
    have hcomm : Quartet.quartetV (ZMod p) i j i z = Quartet.quartetV (ZMod p) i i j z := by
      unfold Quartet.quartetV
      congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hcomm]
    exact abs_quartetV_pair_eq_le_two hq hjz
  by_cases hjk : j = k
  · subst hjk
    have hcomm : Quartet.quartetV (ZMod p) i j j z = Quartet.quartetV (ZMod p) j j i z := by
      unfold Quartet.quartetV
      congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hcomm]
    exact abs_quartetV_pair_eq_le_two hq hiz
  exact abs_quartetV_le_two_of_distinct hp4 hij hik hjk hiz hjz hkz

/-- Paired coincidence of a quadruple `(i, j, k, a)`: the four indices split into two equal pairs
(including the case where all four coincide). -/
def IsPaired {α : Type*} (i j k a : α) : Prop :=
  (i = j ∧ k = a) ∨ (i = k ∧ j = a) ∨ (i = a ∧ j = k)

instance instDecidableIsPaired {α : Type*} [DecidableEq α] (i j k a : α) :
    Decidable (IsPaired i j k a) := by
  unfold IsPaired
  infer_instance

/-- For any fixed triple `(i, j, k)`, at most one `a` makes `(i, j, k, a)` paired. -/
theorem isPaired_unique {α : Type*} {i j k a b : α}
    (ha : IsPaired i j k a) (hb : IsPaired i j k b) : a = b := by
  rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    simp_all

private lemma card_compl_option {K : Type*} [Fintype K] [DecidableEq K]
    (S : Finset (Option K)) :
    (Sᶜ.card : ℝ) = (Fintype.card K : ℝ) + 1 - (S.card : ℝ) := by
  have hle : S.card ≤ Fintype.card (Option K) := Finset.card_le_univ S
  rw [Finset.card_compl, Nat.cast_sub hle, Fintype.card_option, Nat.cast_add, Nat.cast_one]

private lemma sum_compl_projConfR_mul_of_ne {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {S : Finset (Option K)} (hq : Fintype.card K % 4 = 1)
    (hc : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Spectral.projConfR K a b = 1)
    {x y : Option K} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
    ∑ z ∈ Sᶜ, Spectral.projConfR K z x * Spectral.projConfR K z y = -((S.card : ℝ) - 2) := by
  have hy' : y ∈ S.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
  have hcard2 : 2 ≤ S.card := by
    have hpos : 0 < (S.erase x).card := Finset.card_pos.mpr ⟨y, hy'⟩
    rw [Finset.card_erase_of_mem hx] at hpos
    omega
  have hS : ∑ z ∈ S, Spectral.projConfR K z x * Spectral.projConfR K z y = (S.card : ℝ) - 2 := by
    rw [← Finset.add_sum_erase _ _ hx, ← Finset.add_sum_erase _ _ hy']
    simp only [Spectral.projConfR_diag hq, zero_mul, mul_zero, zero_add]
    have h1 : ∀ z ∈ (S.erase x).erase y,
        Spectral.projConfR K z x * Spectral.projConfR K z y = 1 := by
      intro z hz
      obtain ⟨hzy, hz'⟩ := Finset.mem_erase.mp hz
      obtain ⟨hzx, hzS⟩ := Finset.mem_erase.mp hz'
      rw [hc z hzS x hx hzx, hc z hzS y hy hzy, one_mul]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_erase_of_mem hy', Finset.card_erase_of_mem hx,
      Nat.cast_sub (by omega : 1 ≤ S.card - 1), Nat.cast_sub (by omega : 1 ≤ S.card),
      Nat.cast_one]
    ring
  have horth : ∑ z : Option K, Spectral.projConfR K z x * Spectral.projConfR K z y = 0 := by
    have h := sum_projConfR_mul hq x y
    rw [ite_eq_right hxy] at h
    refine (Finset.sum_congr rfl fun z _ => ?_).trans h
    rw [Spectral.projConfR_symm hq z x, Spectral.projConfR_symm hq z y]
  rw [← Finset.sum_add_sum_compl S, hS] at horth
  linarith

private lemma face_eq_of_isPaired {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {S : Finset (Option K)} (hq : Fintype.card K % 4 = 1)
    {i j k a : Option K} (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (ha : a ∈ S)
    (hp : IsPaired i j k a) :
    TwoCopies.face S i j k a =
      ((Fintype.card K : ℝ) + 1 - (S.card : ℝ)) / Real.sqrt (Fintype.card K : ℝ) := by
  have h1 : ∀ z ∈ Sᶜ, Spectral.projConfR K z i * Spectral.projConfR K z j *
      Spectral.projConfR K z k * Spectral.projConfR K z a = 1 := by
    intro z hz
    have hsq {u : Option K} (hu : u ∈ S) :
        Spectral.projConfR K z u * Spectral.projConfR K z u = 1 := by
      simpa only [sq] using Spectral.projConfR_sq_eq_one_of_ne hq
        (ne_of_mem_of_not_mem hu (Finset.mem_compl.mp hz)).symm
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · calc Spectral.projConfR K z i * Spectral.projConfR K z i *
              Spectral.projConfR K z k * Spectral.projConfR K z k
          = (Spectral.projConfR K z i * Spectral.projConfR K z i) *
              (Spectral.projConfR K z k * Spectral.projConfR K z k) := by ring
        _ = 1 := by rw [hsq hi, hsq hk, one_mul]
    · calc Spectral.projConfR K z i * Spectral.projConfR K z j *
              Spectral.projConfR K z i * Spectral.projConfR K z j
          = (Spectral.projConfR K z i * Spectral.projConfR K z i) *
              (Spectral.projConfR K z j * Spectral.projConfR K z j) := by ring
        _ = 1 := by rw [hsq hi, hsq hj, one_mul]
    · calc Spectral.projConfR K z i * Spectral.projConfR K z j *
              Spectral.projConfR K z j * Spectral.projConfR K z i
          = (Spectral.projConfR K z i * Spectral.projConfR K z i) *
              (Spectral.projConfR K z j * Spectral.projConfR K z j) := by ring
        _ = 1 := by rw [hsq hi, hsq hj, one_mul]
  rw [TwoCopies.face, Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one,
    card_compl_option]

private lemma vertex_eq_of_isPaired {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {S : Finset (Option K)} (hq : Fintype.card K % 4 = 1)
    {i j k a : Option K} (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (ha : a ∈ S)
    (hp : IsPaired i j k a) :
    TwoCopies.vertex S i j k a = Real.sqrt (Fintype.card K : ℝ) := by
  rw [TwoCopies.vertex, Higher.cliqueCp, face_eq_of_isPaired hq hi hj hk ha hp, ← add_div]
  have hnum : ((S.card : ℝ) - 1) + ((Fintype.card K : ℝ) + 1 - (S.card : ℝ)) =
      (Fintype.card K : ℝ) := by ring
  rw [hnum, Real.div_sqrt]

private lemma face_eq_of_pair_ne {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {S : Finset (Option K)} (hq : Fintype.card K % 4 = 1)
    (hc : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Spectral.projConfR K a b = 1)
    {x u v : Option K} (hx : x ∈ S) (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v) :
    TwoCopies.face S x x u v = -((S.card : ℝ) - 2) / Real.sqrt (Fintype.card K : ℝ) := by
  unfold TwoCopies.face
  have hrew : ∀ z ∈ Sᶜ,
      Spectral.projConfR K z x * Spectral.projConfR K z x *
        Spectral.projConfR K z u * Spectral.projConfR K z v =
      Spectral.projConfR K z u * Spectral.projConfR K z v := by
    intro z hz
    have hsq : Spectral.projConfR K z x * Spectral.projConfR K z x = 1 := by
      simpa only [sq] using Spectral.projConfR_sq_eq_one_of_ne hq
        (ne_of_mem_of_not_mem hx (Finset.mem_compl.mp hz)).symm
    rw [hsq, one_mul]
  rw [Finset.sum_congr rfl hrew, sum_compl_projConfR_mul_of_ne hq hc hu hv huv]

private lemma face_eq_of_not_distinct_not_isPaired {K : Type*} [Field K] [Fintype K]
    [DecidableEq K] {S : Finset (Option K)} (hq : Fintype.card K % 4 = 1)
    (hc : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Spectral.projConfR K a b = 1)
    {i j k a : Option K} (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (ha : a ∈ S)
    (hnd : ¬ (i ≠ j ∧ i ≠ k ∧ i ≠ a ∧ j ≠ k ∧ j ≠ a ∧ k ≠ a))
    (hnp : ¬ IsPaired i j k a) :
    TwoCopies.face S i j k a = -((S.card : ℝ) - 2) / Real.sqrt (Fintype.card K : ℝ) := by
  have hsymm (x y u v : Option K) (h : ∀ z ∈ Sᶜ,
      Spectral.projConfR K z i * Spectral.projConfR K z j *
        Spectral.projConfR K z k * Spectral.projConfR K z a =
      Spectral.projConfR K z x * Spectral.projConfR K z y *
        Spectral.projConfR K z u * Spectral.projConfR K z v) :
      TwoCopies.face S i j k a = TwoCopies.face S x y u v := by
    unfold TwoCopies.face
    rw [Finset.sum_congr rfl h]
  by_cases hij : i = j
  · have hka : k ≠ a := fun h => hnp (Or.inl ⟨hij, h⟩)
    subst hij
    exact face_eq_of_pair_ne hq hc hi hk ha hka
  by_cases hik : i = k
  · have hja : j ≠ a := fun h => hnp (Or.inr (Or.inl ⟨hik, h⟩))
    subst hik
    rw [hsymm i i j a fun _ _ => by ring]
    exact face_eq_of_pair_ne hq hc hi hj ha hja
  by_cases hia : i = a
  · have hjk : j ≠ k := fun h => hnp (Or.inr (Or.inr ⟨hia, h⟩))
    subst hia
    rw [hsymm i i j k fun _ _ => by ring]
    exact face_eq_of_pair_ne hq hc hi hj hk hjk
  by_cases hjk : j = k
  · have hia' : i ≠ a := hia
    subst hjk
    rw [hsymm j j i a fun _ _ => by ring]
    exact face_eq_of_pair_ne hq hc hj hi ha hia'
  by_cases hja : j = a
  · have hik' : i ≠ k := hik
    subst hja
    rw [hsymm j j i k fun _ _ => by ring]
    exact face_eq_of_pair_ne hq hc hj hi hk hik'
  by_cases hka : k = a
  · have hij' : i ≠ j := hij
    subst hka
    rw [hsymm k k i j fun _ _ => by ring]
    exact face_eq_of_pair_ne hq hc hk hi hj hij'
  exact absurd ⟨hij, hik, hia, hjk, hja, hka⟩ hnd

private lemma vertex_eq_of_not_distinct_not_isPaired {K : Type*} [Field K] [Fintype K]
    [DecidableEq K] {S : Finset (Option K)} (hq : Fintype.card K % 4 = 1)
    (hc : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Spectral.projConfR K a b = 1)
    {i j k a : Option K} (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (ha : a ∈ S)
    (hnd : ¬ (i ≠ j ∧ i ≠ k ∧ i ≠ a ∧ j ≠ k ∧ j ≠ a ∧ k ≠ a))
    (hnp : ¬ IsPaired i j k a) :
    TwoCopies.vertex S i j k a = 1 / Real.sqrt (Fintype.card K : ℝ) := by
  rw [TwoCopies.vertex, Higher.cliqueCp,
    face_eq_of_not_distinct_not_isPaired hq hc hi hj hk ha hnd hnp]
  ring

private lemma abs_clamp2_add_sub_le {x δ : ℝ} (hx : x ∈ Set.Icc (-2 : ℝ) 2) (hδ : 0 ≤ δ) :
    |clamp2 (x + δ) - (x + δ)| ≤ δ := by
  unfold clamp2
  rcases le_total 2 (x + δ) with hle | hle
  · rw [min_eq_left hle, max_eq_right (by norm_num : (-2 : ℝ) ≤ 2), abs_sub_comm,
      abs_of_nonneg (by linarith)]
    linarith [hx.2]
  · rw [min_eq_right hle, max_eq_right (by linarith [hx.1]), sub_self, abs_zero]
    exact hδ

/-- On every non-paired quadruple `(i, j, k, a) ∈ S⁴`, clamping `TwoCopies.vertex` to `[-2, 2]`
changes its value by at most `3 / √p`. -/
theorem abs_clamp2_vertex_sub_le_of_not_isPaired {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    {S : Finset (Option (ZMod p))}
    (hc : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Spectral.projConfR (ZMod p) a b = 1)
    {i j k a : Option (ZMod p)} (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (ha : a ∈ S)
    (hnp : ¬ IsPaired i j k a) :
    |clamp2 (TwoCopies.vertex S i j k a) - TwoCopies.vertex S i j k a| ≤
      3 / Real.sqrt (p : ℝ) := by
  have hq : Fintype.card (ZMod p) % 4 = 1 := by rwa [ZMod.card]
  have hp5 : 5 ≤ p := by
    simpa only [ZMod.card] using Basic.card_ge_five_of_card_mod_four hq
  by_cases hdist : i ≠ j ∧ i ≠ k ∧ i ≠ a ∧ j ≠ k ∧ j ≠ a ∧ k ≠ a
  · obtain ⟨hij, hik, hia, hjk, hja, hka⟩ := hdist
    have hj' : j ∈ S.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
    have hk' : k ∈ (S.erase i).erase j :=
      Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_erase.mpr ⟨hik.symm, hk⟩⟩
    have ha' : a ∈ ((S.erase i).erase j).erase k :=
      Finset.mem_erase.mpr
        ⟨hka.symm, Finset.mem_erase.mpr ⟨hja.symm, Finset.mem_erase.mpr ⟨hia.symm, ha⟩⟩⟩
    have hv := TwoCopies.vertex_eq hq hc hi hj' hk' ha'
    rw [ZMod.card] at hv
    rw [hv]
    exact abs_clamp2_add_sub_le
      (abs_le.mp (abs_quartetV_le_two_of_distinct hp4 hij hik hjk hia hja hka))
      (by positivity)
  · have hv := vertex_eq_of_not_distinct_not_isPaired hq hc hi hj hk ha hdist hnp
    rw [ZMod.card] at hv
    have h1 : (1 : ℝ) ≤ Real.sqrt (p : ℝ) :=
      Real.le_sqrt_of_sq_le (by exact_mod_cast (by omega : 1 ≤ p))
    have hmem : (1 / Real.sqrt (p : ℝ)) ∈ Set.Icc (-2 : ℝ) 2 := by
      have hpos : 0 < Real.sqrt (p : ℝ) := lt_of_lt_of_le zero_lt_one h1
      have hle : 1 / Real.sqrt (p : ℝ) ≤ 1 := (div_le_one hpos).mpr h1
      exact ⟨by linarith [div_nonneg zero_le_one hpos.le], by linarith⟩
    rw [hv, clamp2_eq_self hmem, sub_self, abs_zero]
    positivity

/-- On every paired quadruple `(i, j, k, a) ∈ S⁴`, clamping `TwoCopies.vertex` to `[-2, 2]`
changes its value by at most `√p`. -/
theorem abs_clamp2_vertex_sub_le_of_isPaired {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    {S : Finset (Option (ZMod p))}
    {i j k a : Option (ZMod p)} (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (ha : a ∈ S)
    (hp : IsPaired i j k a) :
    |clamp2 (TwoCopies.vertex S i j k a) - TwoCopies.vertex S i j k a| ≤ Real.sqrt (p : ℝ) := by
  have hq : Fintype.card (ZMod p) % 4 = 1 := by rwa [ZMod.card]
  have hp5 : 5 ≤ p := by
    simpa only [ZMod.card] using Basic.card_ge_five_of_card_mod_four hq
  have hv := vertex_eq_of_isPaired hq hi hj hk ha hp
  rw [ZMod.card] at hv
  have h2 : (2 : ℝ) ≤ Real.sqrt (p : ℝ) :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast (by omega : 4 ≤ p))
  rw [hv]
  have hcl : clamp2 (Real.sqrt (p : ℝ)) = 2 := by
    unfold clamp2
    rw [min_eq_left h2, max_eq_right (by norm_num : (-2 : ℝ) ≤ 2)]
  rw [hcl, abs_sub_comm, abs_of_nonneg (by linarith)]
  linarith

private lemma abs_face_le_of_not_isPaired {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    {S : Finset (Option (ZMod p))} (hn : 2 ≤ S.card)
    (hc : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Spectral.projConfR (ZMod p) a b = 1)
    {i j k a : Option (ZMod p)} (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (ha : a ∈ S)
    (hnp : ¬ IsPaired i j k a) :
    |TwoCopies.face S i j k a| ≤ 4 + TwoCopies.scale S := by
  have hq : Fintype.card (ZMod p) % 4 = 1 := by rwa [ZMod.card]
  have hp5 : 5 ≤ p := by
    simpa only [ZMod.card] using Basic.card_ge_five_of_card_mod_four hq
  have hs_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < p))
  have h2 : (2 : ℝ) ≤ Real.sqrt (p : ℝ) :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast (by omega : 4 ≤ p))
  have h3s : 3 / Real.sqrt (p : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hs_pos]
    linarith
  have hn2 : (2 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hn
  have hscale_eq : TwoCopies.scale S = (S.card : ℝ) / Real.sqrt (p : ℝ) := by
    simp [TwoCopies.scale, ZMod.card]
  by_cases hdist : i ≠ j ∧ i ≠ k ∧ i ≠ a ∧ j ≠ k ∧ j ≠ a ∧ k ≠ a
  · obtain ⟨hij, hik, hia, hjk, hja, hka⟩ := hdist
    have hj' : j ∈ S.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
    have hk' : k ∈ (S.erase i).erase j :=
      Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_erase.mpr ⟨hik.symm, hk⟩⟩
    have ha' : a ∈ ((S.erase i).erase j).erase k :=
      Finset.mem_erase.mpr
        ⟨hka.symm, Finset.mem_erase.mpr ⟨hja.symm, Finset.mem_erase.mpr ⟨hia.symm, ha⟩⟩⟩
    have hv := TwoCopies.vertex_eq hq hc hi hj' hk' ha'
    rw [TwoCopies.vertex, ZMod.card] at hv
    have hf : TwoCopies.face S i j k a =
        Quartet.quartetV (ZMod p) i j k a + 3 / Real.sqrt (p : ℝ) - Higher.cliqueCp S := by
      linarith
    have hcp : |Higher.cliqueCp S| ≤ TwoCopies.scale S := by
      rw [Higher.cliqueCp, ZMod.card, hscale_eq,
        abs_of_nonneg (div_nonneg (by linarith) hs_pos.le)]
      exact div_le_div_of_nonneg_right (by linarith) hs_pos.le
    have hq2 := abs_quartetV_le_two_of_distinct hp4 hij hik hjk hia hja hka
    rw [hf]
    have htri :
        |Quartet.quartetV (ZMod p) i j k a + 3 / Real.sqrt (p : ℝ) - Higher.cliqueCp S| ≤
          |Quartet.quartetV (ZMod p) i j k a| + |3 / Real.sqrt (p : ℝ)| +
            |Higher.cliqueCp S| := by
      calc _ ≤ |Quartet.quartetV (ZMod p) i j k a + 3 / Real.sqrt (p : ℝ)| +
              |Higher.cliqueCp S| := abs_sub _ _
        _ ≤ (|Quartet.quartetV (ZMod p) i j k a| + |3 / Real.sqrt (p : ℝ)|) +
              |Higher.cliqueCp S| := by
            linarith [abs_add_le (Quartet.quartetV (ZMod p) i j k a) (3 / Real.sqrt (p : ℝ))]
    rw [abs_of_nonneg (by positivity : 0 ≤ 3 / Real.sqrt (p : ℝ))] at htri
    linarith
  · have hf := face_eq_of_not_distinct_not_isPaired hq hc hi hj hk ha hdist hnp
    rw [ZMod.card] at hf
    rw [hf, abs_div, abs_neg, abs_of_nonneg (by linarith), abs_of_pos hs_pos, hscale_eq]
    have hle : ((S.card : ℝ) - 2) / Real.sqrt (p : ℝ) ≤ (S.card : ℝ) / Real.sqrt (p : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hs_pos.le
    linarith

/-- Uniform pointwise bound on `TwoCopies.mean S i j k` for every `(i, j, k) ∈ S³` in a prime
field `ZMod p` (`p ≡ 1 (mod 4)`). -/
theorem abs_mean_le {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    {S : Finset (Option (ZMod p))} (hn : 2 ≤ S.card)
    (hc : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Spectral.projConfR (ZMod p) a b = 1)
    {i j k : Option (ZMod p)} (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) :
    |TwoCopies.mean S i j k| ≤ (TwoCopies.scale S)⁻¹ + 4 + TwoCopies.scale S := by
  have hq : Fintype.card (ZMod p) % 4 = 1 := by rwa [ZMod.card]
  have hp5 : 5 ≤ p := by
    simpa only [ZMod.card] using Basic.card_ge_five_of_card_mod_four hq
  have hn_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (by omega : 0 < S.card)
  have hs_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < p))
  have hscale_eq : TwoCopies.scale S = (S.card : ℝ) / Real.sqrt (p : ℝ) := by
    simp [TwoCopies.scale, ZMod.card]
  rw [TwoCopies.mean, Finset.expect_eq_sum_div_card, abs_div, Nat.abs_cast,
    div_le_iff₀ hn_pos]
  calc |∑ a ∈ S, TwoCopies.face S i j k a|
      ≤ ∑ a ∈ S, |TwoCopies.face S i j k a| := Finset.abs_sum_le_sum_abs _ _
    _ = (∑ a ∈ S.filter (IsPaired i j k), |TwoCopies.face S i j k a|) +
          (∑ a ∈ S.filter (fun a => ¬ IsPaired i j k a), |TwoCopies.face S i j k a|) :=
        (Finset.sum_filter_add_sum_filter_not S (IsPaired i j k) _).symm
    _ ≤ Real.sqrt (p : ℝ) + (S.card : ℝ) * (4 + TwoCopies.scale S) := by
        refine add_le_add ?_ ?_
        · have hcard1 : (S.filter (IsPaired i j k)).card ≤ 1 :=
            Finset.card_le_one.mpr fun a ha b hb =>
              isPaired_unique (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
          have hterm : ∀ a ∈ S.filter (IsPaired i j k),
              |TwoCopies.face S i j k a| ≤ Real.sqrt (p : ℝ) := by
            intro a ha
            obtain ⟨haS, haP⟩ := Finset.mem_filter.mp ha
            rw [face_eq_of_isPaired hq hi hj hk haS haP, ZMod.card]
            have hle_univ : (S.card : ℝ) ≤ (p : ℝ) + 1 := by
              have h := Finset.card_le_univ S
              rw [Fintype.card_option, ZMod.card] at h
              exact_mod_cast h
            rw [abs_of_nonneg (div_nonneg (by linarith) hs_pos.le)]
            have hnum : (p : ℝ) + 1 - (S.card : ℝ) ≤ (p : ℝ) := by
              have : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast (by omega : 1 ≤ S.card)
              linarith
            calc ((p : ℝ) + 1 - (S.card : ℝ)) / Real.sqrt (p : ℝ)
                ≤ (p : ℝ) / Real.sqrt (p : ℝ) := div_le_div_of_nonneg_right hnum hs_pos.le
              _ = Real.sqrt (p : ℝ) := Real.div_sqrt
          calc ∑ a ∈ S.filter (IsPaired i j k), |TwoCopies.face S i j k a|
              ≤ ∑ _a ∈ S.filter (IsPaired i j k), Real.sqrt (p : ℝ) := Finset.sum_le_sum hterm
            _ = ((S.filter (IsPaired i j k)).card : ℝ) * Real.sqrt (p : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ 1 * Real.sqrt (p : ℝ) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hcard1) hs_pos.le
            _ = Real.sqrt (p : ℝ) := one_mul _
        · have hterm : ∀ a ∈ S.filter (fun a => ¬ IsPaired i j k a),
              |TwoCopies.face S i j k a| ≤ 4 + TwoCopies.scale S := by
            intro a ha
            obtain ⟨haS, haNP⟩ := Finset.mem_filter.mp ha
            exact abs_face_le_of_not_isPaired hp4 hn hc hi hj hk haS haNP
          have hcard_le : ((S.filter (fun a => ¬ IsPaired i j k a)).card : ℝ) ≤ (S.card : ℝ) := by
            exact_mod_cast Finset.card_filter_le S _
          calc ∑ a ∈ S.filter (fun a => ¬ IsPaired i j k a), |TwoCopies.face S i j k a|
              ≤ ∑ _a ∈ S.filter (fun a => ¬ IsPaired i j k a), (4 + TwoCopies.scale S) :=
                Finset.sum_le_sum hterm
            _ = ((S.filter (fun a => ¬ IsPaired i j k a)).card : ℝ) * (4 + TwoCopies.scale S) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (S.card : ℝ) * (4 + TwoCopies.scale S) :=
                mul_le_mul_of_nonneg_right hcard_le (by rw [hscale_eq]; positivity)
    _ = ((TwoCopies.scale S)⁻¹ + 4 + TwoCopies.scale S) * (S.card : ℝ) := by
        rw [hscale_eq, inv_div]
        field_simp [hn_pos.ne', hs_pos.ne']
        ring

/-- Whenever `1 / 2 ≤ TwoCopies.scale S ≤ 1`, the conditional mean satisfies `|mean S i j k| ≤ 7`
for every `(i, j, k) ∈ S³`. -/
theorem abs_mean_le_seven {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    {S : Finset (Option (ZMod p))} (hn : 2 ≤ S.card)
    (hc : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Spectral.projConfR (ZMod p) a b = 1)
    (hlo : 1 / 2 ≤ TwoCopies.scale S) (hhi : TwoCopies.scale S ≤ 1)
    {i j k : Option (ZMod p)} (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) :
    |TwoCopies.mean S i j k| ≤ 7 := by
  have hinv : (TwoCopies.scale S)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  linarith [abs_mean_le hp4 hn hc hi hj hk]

private lemma sum_prod4_eq {α : Type*} (S : Finset α) (f : α → α → α → α → ℝ) :
    ∑ q ∈ S ×ˢ S ×ˢ S ×ˢ S, f q.1 q.2.1 q.2.2.1 q.2.2.2 =
      ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ a ∈ S, f i j k a := by
  simp only [Finset.sum_product]

private lemma marks_expect_eq_div {α : Type*} (S : Finset α) (f : α → α → α → α → ℝ) :
    (𝔼 i ∈ S, 𝔼 j ∈ S, 𝔼 k ∈ S, 𝔼 a ∈ S, f i j k a) =
      ((S.card : ℝ) ^ 4)⁻¹ * ∑ q ∈ S ×ˢ S ×ˢ S ×ˢ S, f q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  rw [sum_prod4_eq, ← inv_pow]
  simp only [Finset.expect_eq_sum_div_card, div_eq_inv_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => ?_
  ring

private lemma card_filter_isPaired_le {α : Type*} [DecidableEq α] (S : Finset α) :
    ((S ×ˢ S ×ˢ S ×ˢ S).filter fun q => IsPaired q.1 q.2.1 q.2.2.1 q.2.2.2).card ≤
      3 * S.card ^ 2 := by
  let A₁ : Finset (α × α × α × α) := (S ×ˢ S).image fun p => (p.1, p.1, p.2, p.2)
  let A₂ : Finset (α × α × α × α) := (S ×ˢ S).image fun p => (p.1, p.2, p.1, p.2)
  let A₃ : Finset (α × α × α × α) := (S ×ˢ S).image fun p => (p.1, p.2, p.2, p.1)
  have hsub :
      (S ×ˢ S ×ˢ S ×ˢ S).filter (fun q => IsPaired q.1 q.2.1 q.2.2.1 q.2.2.2) ⊆
        (A₁ ∪ A₂) ∪ A₃ := by
    intro q hq
    obtain ⟨hmem, hp⟩ := Finset.mem_filter.mp hq
    simp only [Finset.mem_product] at hmem
    obtain ⟨h1, h2, h3, _⟩ := hmem
    simp only [Finset.mem_union, A₁, A₂, A₃, Finset.mem_image, Finset.mem_product]
    rcases hp with ⟨h12, h34⟩ | ⟨h13, h24⟩ | ⟨h14, h23⟩
    · left; left
      refine ⟨(q.1, q.2.2.1), ⟨h1, h3⟩, ?_⟩
      ext <;> simp [h12, h34]
    · left; right
      refine ⟨(q.1, q.2.1), ⟨h1, h2⟩, ?_⟩
      ext <;> simp [h13, h24]
    · right
      refine ⟨(q.1, q.2.1), ⟨h1, h2⟩, ?_⟩
      ext <;> simp [h14, h23]
  have hle1 : A₁.card ≤ S.card ^ 2 := by
    calc A₁.card ≤ (S ×ˢ S).card := Finset.card_image_le
      _ = S.card ^ 2 := by rw [Finset.card_product, sq]
  have hle2 : A₂.card ≤ S.card ^ 2 := by
    calc A₂.card ≤ (S ×ˢ S).card := Finset.card_image_le
      _ = S.card ^ 2 := by rw [Finset.card_product, sq]
  have hle3 : A₃.card ≤ S.card ^ 2 := by
    calc A₃.card ≤ (S ×ˢ S).card := Finset.card_image_le
      _ = S.card ^ 2 := by rw [Finset.card_product, sq]
  calc ((S ×ˢ S ×ˢ S ×ˢ S).filter fun q => IsPaired q.1 q.2.1 q.2.2.1 q.2.2.2).card
      ≤ ((A₁ ∪ A₂) ∪ A₃).card := Finset.card_le_card hsub
    _ ≤ (A₁ ∪ A₂).card + A₃.card := Finset.card_union_le _ _
    _ ≤ A₁.card + A₂.card + A₃.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ 3 * S.card ^ 2 := by omega

/-- `L¹` clamping error on `TwoCopies.vertex` across all `(i, j, k, a) ∈ S⁴`:
bounded by `3 / √p + 3 / (scale S ^ 2 * √p)`. -/
theorem marks_expect_abs_clamp2_vertex_sub_le {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    {S : Finset (Option (ZMod p))} (hn : 2 ≤ S.card)
    (hc : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Spectral.projConfR (ZMod p) a b = 1) :
    TwoCopies.marks S (fun i j k =>
      𝔼 a ∈ S, |clamp2 (TwoCopies.vertex S i j k a) - TwoCopies.vertex S i j k a|) ≤
      3 / Real.sqrt (p : ℝ) + 3 / (TwoCopies.scale S ^ 2 * Real.sqrt (p : ℝ)) := by
  have hq : Fintype.card (ZMod p) % 4 = 1 := by rwa [ZMod.card]
  have hp5 : 5 ≤ p := by
    simpa only [ZMod.card] using Basic.card_ge_five_of_card_mod_four hq
  have hn_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (by omega : 0 < S.card)
  have hs_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < p))
  have hscale_eq : TwoCopies.scale S = (S.card : ℝ) / Real.sqrt (p : ℝ) := by
    simp [TwoCopies.scale, ZMod.card]
  unfold TwoCopies.marks
  rw [marks_expect_eq_div]
  let P : (Option (ZMod p) × Option (ZMod p) × Option (ZMod p) × Option (ZMod p)) → Prop :=
    fun q => IsPaired q.1 q.2.1 q.2.2.1 q.2.2.2
  let f : (Option (ZMod p) × Option (ZMod p) × Option (ZMod p) × Option (ZMod p)) → ℝ :=
    fun q => |clamp2 (TwoCopies.vertex S q.1 q.2.1 q.2.2.1 q.2.2.2) -
      TwoCopies.vertex S q.1 q.2.1 q.2.2.1 q.2.2.2|
  change ((S.card : ℝ) ^ 4)⁻¹ * ∑ q ∈ S ×ˢ S ×ˢ S ×ˢ S, f q ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not (S ×ˢ S ×ˢ S ×ˢ S) P f]
  have hsumP : ∑ q ∈ (S ×ˢ S ×ˢ S ×ˢ S).filter P, f q ≤
      3 * (S.card : ℝ) ^ 2 * Real.sqrt (p : ℝ) := by
    have hterm : ∀ q ∈ (S ×ˢ S ×ˢ S ×ˢ S).filter P, f q ≤ Real.sqrt (p : ℝ) := by
      intro q hqm
      obtain ⟨hm, hqp⟩ := Finset.mem_filter.mp hqm
      simp only [Finset.mem_product] at hm
      exact abs_clamp2_vertex_sub_le_of_isPaired hp4 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2 hqp
    have hcard : (((S ×ˢ S ×ˢ S ×ˢ S).filter P).card : ℝ) ≤ 3 * (S.card : ℝ) ^ 2 := by
      exact_mod_cast card_filter_isPaired_le S
    calc _ ≤ ∑ _q ∈ (S ×ˢ S ×ˢ S ×ˢ S).filter P, Real.sqrt (p : ℝ) := Finset.sum_le_sum hterm
      _ = (((S ×ˢ S ×ˢ S ×ˢ S).filter P).card : ℝ) * Real.sqrt (p : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 3 * (S.card : ℝ) ^ 2 * Real.sqrt (p : ℝ) :=
          mul_le_mul_of_nonneg_right hcard hs_pos.le
  have hsumNP : ∑ q ∈ (S ×ˢ S ×ˢ S ×ˢ S).filter (fun q => ¬ P q), f q ≤
      (S.card : ℝ) ^ 4 * (3 / Real.sqrt (p : ℝ)) := by
    have hterm : ∀ q ∈ (S ×ˢ S ×ˢ S ×ˢ S).filter (fun q => ¬ P q),
        f q ≤ 3 / Real.sqrt (p : ℝ) := by
      intro q hqm
      obtain ⟨hm, hqnp⟩ := Finset.mem_filter.mp hqm
      simp only [Finset.mem_product] at hm
      exact abs_clamp2_vertex_sub_le_of_not_isPaired hp4 hc hm.1 hm.2.1 hm.2.2.1 hm.2.2.2 hqnp
    have hcard : (((S ×ˢ S ×ˢ S ×ˢ S).filter (fun q => ¬ P q)).card : ℝ) ≤ (S.card : ℝ) ^ 4 := by
      have hle := Finset.card_filter_le (S ×ˢ S ×ˢ S ×ˢ S) (fun q => ¬ P q)
      have hc4 : ((S ×ˢ S ×ˢ S ×ˢ S).card : ℝ) = (S.card : ℝ) ^ 4 := by
        simp only [Finset.card_product, Nat.cast_mul]
        ring
      exact (Nat.cast_le.mpr hle).trans_eq hc4
    calc _ ≤ ∑ _q ∈ (S ×ˢ S ×ˢ S ×ˢ S).filter (fun q => ¬ P q), (3 / Real.sqrt (p : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = (((S ×ˢ S ×ˢ S ×ˢ S).filter (fun q => ¬ P q)).card : ℝ) * (3 / Real.sqrt (p : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (S.card : ℝ) ^ 4 * (3 / Real.sqrt (p : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
  calc ((S.card : ℝ) ^ 4)⁻¹ *
        ((∑ q ∈ (S ×ˢ S ×ˢ S ×ˢ S).filter P, f q) +
          (∑ q ∈ (S ×ˢ S ×ˢ S ×ˢ S).filter (fun q => ¬ P q), f q))
      ≤ ((S.card : ℝ) ^ 4)⁻¹ *
          (3 * (S.card : ℝ) ^ 2 * Real.sqrt (p : ℝ) +
            (S.card : ℝ) ^ 4 * (3 / Real.sqrt (p : ℝ))) :=
        mul_le_mul_of_nonneg_left (add_le_add hsumP hsumNP) (by positivity)
    _ = 3 / Real.sqrt (p : ℝ) + 3 / (TwoCopies.scale S ^ 2 * Real.sqrt (p : ℝ)) := by
        rw [hscale_eq, div_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
        have hsq : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) :=
          Real.mul_self_sqrt (Nat.cast_nonneg p)
        field_simp [hn_pos.ne', hs_pos.ne']
        ring_nf
        nlinarith [hsq]

end PointwiseBounds

/-! ## Compactly supported empirical interior and exterior measures -/

section EmpiricalMeasures

/-- The compact interior support box `[-2, 2] × [-7, 7]` in `ℝ × ℝ`. -/
def innerBox : Set (ℝ × ℝ) := Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-7 : ℝ) 7

/-- The compact exterior support box `[-2, 2] × [-1, 1] × [-1, 1]` in `ℝ × ℝ × ℝ`. -/
def outerBox : Set (ℝ × ℝ × ℝ) :=
  Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1

theorem isCompact_innerBox : IsCompact innerBox :=
  isCompact_Icc.prod isCompact_Icc

theorem isCompact_outerBox : IsCompact outerBox :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

/-- Finite-field interior two-copy energy, with the interior vertex clamped to `[-2, 2]`
(matching `quartetV` up to `3 / √q` on distinct quadruples). -/
def finiteInteriorEnergy {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (S : Finset (Option K)) : ℝ :=
  TwoCopies.innerRows S fun t m =>
    fiveCertEnergy (clamp2 t) ![1, clamp2 t - 5 / 8, 5 / 8, 5 / 8 * m]

/-- Finite-field exterior two-copy energy across all independent-mark exterior rows. -/
def finiteExteriorEnergy {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (S : Finset (Option K)) : ℝ :=
  TwoCopies.outerRows S fun s w w' => fiveCertEnergy s ![0, 0, w, w']

/-- Interior row sample point `(clamp2 (vertex S i j k a), mean S i j k) ∈ ℝ × ℝ`. -/
def innerPoint {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (S : Finset (Option K)) (i j k a : Option K) : ℝ × ℝ :=
  (clamp2 (TwoCopies.vertex S i j k a), TwoCopies.mean S i j k)

/-- Empirical interior row measure on `ℝ × ℝ`, uniformly averaging over `(i, j, k, a) ∈ S⁴`. -/
def innerRowMeasure {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (S : Finset (Option K)) : Measure (ℝ × ℝ) :=
  ((S.card : ℝ≥0∞) ^ 4)⁻¹ •
    ∑ q ∈ S ×ˢ S ×ˢ S ×ˢ S, Measure.dirac (innerPoint S q.1 q.2.1 q.2.2.1 q.2.2.2)

theorem innerRowMeasure_isProbabilityMeasure {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {S : Finset (Option K)} (hS : S.Nonempty) :
    IsProbabilityMeasure (innerRowMeasure S) := by
  have hne : (S.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  have hpow_ne : (S.card : ℝ≥0∞) ^ 4 ≠ 0 := pow_ne_zero 4 hne
  have hpow_top : (S.card : ℝ≥0∞) ^ 4 ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top S.card)
  have hcard : ((S ×ˢ S ×ˢ S ×ˢ S).card : ℝ≥0∞) = (S.card : ℝ≥0∞) ^ 4 := by
    simp only [Finset.card_product, Nat.cast_mul]
    rw [show (4 : ℕ) = 1 + 1 + 1 + 1 from rfl, pow_add, pow_add, pow_add, pow_one]
    simp only [mul_assoc]
  constructor
  rw [innerRowMeasure, smul_apply, smul_eq_mul]
  have hsum :
      (∑ q ∈ S ×ˢ S ×ˢ S ×ˢ S,
        Measure.dirac (innerPoint S q.1 q.2.1 q.2.2.1 q.2.2.2)) Set.univ =
      ((S ×ˢ S ×ˢ S ×ˢ S).card : ℝ≥0∞) := by simp
  rw [hsum, hcard, ENNReal.inv_mul_cancel hpow_ne hpow_top]

/-- `innerRowMeasure S` packaged as a `ProbabilityMeasure (ℝ × ℝ)` whenever `S.Nonempty`. -/
def innerRowProbMeasure {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (S : Finset (Option K)) (hS : S.Nonempty) : ProbabilityMeasure (ℝ × ℝ) :=
  ⟨innerRowMeasure S, innerRowMeasure_isProbabilityMeasure hS⟩

/-- Exact integral identity for `innerRowMeasure S`. -/
theorem integral_innerRowMeasure {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (S : Finset (Option K)) (g : ℝ × ℝ → ℝ) :
    ∫ p, g p ∂innerRowMeasure S = TwoCopies.innerRows S (fun t m => g (clamp2 t, m)) := by
  rw [innerRowMeasure, integral_smul_measure,
    integral_finsetSum_measure (fun _ _ => integrable_dirac (by simp))]
  simp only [integral_dirac, smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_natCast, innerPoint]
  rw [TwoCopies.innerRows, TwoCopies.marks, marks_expect_eq_div]

theorem integral_innerRowMeasure_snd {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (S : Finset (Option K)) :
    ∫ p, p.2 ∂innerRowMeasure S = TwoCopies.innerRows S (fun _ m => m) :=
  integral_innerRowMeasure S Prod.snd

theorem integral_innerRowMeasure_innerNorm {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (S : Finset (Option K)) :
    ∫ p, (1 + p.2 ^ 2) ∂innerRowMeasure S = TwoCopies.innerRows S (fun _ m => 1 + m ^ 2) :=
  integral_innerRowMeasure S (fun p => 1 + p.2 ^ 2)

theorem integral_innerRowMeasure_energy {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (S : Finset (Option K)) :
    ∫ p, fiveCertEnergy p.1 ![1, p.1 - 5 / 8, 5 / 8, 5 / 8 * p.2] ∂innerRowMeasure S =
      finiteInteriorEnergy S :=
  integral_innerRowMeasure S (fun p => fiveCertEnergy p.1 ![1, p.1 - 5 / 8, 5 / 8, 5 / 8 * p.2])

/-- Support of `innerRowMeasure S` on `innerBox = [-2, 2] × [-7, 7]` whenever
`1 / 2 ≤ scale S ≤ 1`. -/
theorem innerRowMeasure_ae_mem_innerBox {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    {S : Finset (Option (ZMod p))} (hn : 2 ≤ S.card)
    (hc : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Spectral.projConfR (ZMod p) a b = 1)
    (hlo : 1 / 2 ≤ TwoCopies.scale S) (hhi : TwoCopies.scale S ≤ 1) :
    ∀ᵐ x ∂innerRowMeasure S, x ∈ innerBox := by
  rw [innerRowMeasure]
  refine Measure.ae_smul_measure (ae_finsetSum_measure_iff.mpr fun q hq => ?_) _
  simp only [Finset.mem_product] at hq
  simp only [ae_dirac_eq, Filter.eventually_pure, innerBox, Set.mem_prod, innerPoint]
  exact ⟨clamp2_mem_Icc _,
    abs_le.mp (abs_mean_le_seven hp4 hn hc hlo hhi hq.1 hq.2.1 hq.2.2.1)⟩

/-- Squared two-column energy weight `w² + (w')²` at an exterior row `(i, j, k, z)`. -/
def outerWeightSq {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (S : Finset (Option K)) (i j k z : Option K) : ℝ :=
  TwoCopies.weight S i j k z ^ 2 + TwoCopies.weight' S i j k z ^ 2

theorem outerWeightSq_nonneg {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (S : Finset (Option K)) (i j k z : Option K) :
    0 ≤ outerWeightSq S i j k z := by
  unfold outerWeightSq
  positivity

/-- Normalized exterior row point `(s, w / r, w' / r) ∈ ℝ × ℝ × ℝ`, with `r = √(w² + (w')²)`.
When `r = 0`, Lean's division gives `(s, 0, 0) ∈ outerBox`. -/
def outerPoint {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (S : Finset (Option K)) (i j k z : Option K) : ℝ × ℝ × ℝ :=
  let r := Real.sqrt (outerWeightSq S i j k z)
  (TwoCopies.outside i j k z, TwoCopies.weight S i j k z / r, TwoCopies.weight' S i j k z / r)

/-- Total mass of the energy-weighted exterior measure: `outerRows (w² + (w')²)`. -/
def outerTotalMass {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (S : Finset (Option K)) : ℝ :=
  TwoCopies.outerRows S (fun _ y y' => y ^ 2 + y' ^ 2)

theorem outerTotalMass_eq_add {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (S : Finset (Option K)) :
    outerTotalMass S =
      TwoCopies.outerRows S (fun _ y _ => y ^ 2) +
        TwoCopies.outerRows S (fun _ _ y' => y' ^ 2) := by
  simp only [outerTotalMass, TwoCopies.outerRows, TwoCopies.marks,
    Finset.sum_add_distrib, Finset.expect_add_distrib]

theorem outerTotalMass_nonneg {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (S : Finset (Option K)) :
    0 ≤ outerTotalMass S := by
  unfold outerTotalMass TwoCopies.outerRows TwoCopies.marks
  exact Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ =>
    Finset.expect_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

/-- Energy-weighted finite exterior measure on `ℝ × ℝ × ℝ`. -/
def outerEnergyMeasure {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (S : Finset (Option K)) : Measure (ℝ × ℝ × ℝ) :=
  ((S.card : ℝ≥0∞) ^ 3)⁻¹ •
    ∑ q ∈ (S ×ˢ S ×ˢ S) ×ˢ Sᶜ,
      ENNReal.ofReal (outerWeightSq S q.1.1 q.1.2.1 q.1.2.2 q.2) •
        Measure.dirac (outerPoint S q.1.1 q.1.2.1 q.1.2.2 q.2)

private lemma sum_prod3_compl_eq {α : Type*} (S T : Finset α) (f : α → α → α → α → ℝ) :
    ∑ q ∈ (S ×ˢ S ×ˢ S) ×ˢ T, f q.1.1 q.1.2.1 q.1.2.2 q.2 =
      ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ z ∈ T, f i j k z := by
  simp only [Finset.sum_product]

private lemma marks_sum_eq_div {α : Type*} (S T : Finset α) (f : α → α → α → α → ℝ) :
    (𝔼 i ∈ S, 𝔼 j ∈ S, 𝔼 k ∈ S, ∑ z ∈ T, f i j k z) =
      ((S.card : ℝ) ^ 3)⁻¹ * ∑ q ∈ (S ×ˢ S ×ˢ S) ×ˢ T, f q.1.1 q.1.2.1 q.1.2.2 q.2 := by
  rw [sum_prod3_compl_eq, ← inv_pow]
  simp only [Finset.expect_eq_sum_div_card, div_eq_inv_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun z _ => ?_
  ring

theorem outerEnergyMeasure_univ {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {S : Finset (Option K)} (hS : S.Nonempty) :
    outerEnergyMeasure S Set.univ = ENNReal.ofReal (outerTotalMass S) := by
  have hn : 0 < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hsum :
      (∑ q ∈ (S ×ˢ S ×ˢ S) ×ˢ Sᶜ,
        ENNReal.ofReal (outerWeightSq S q.1.1 q.1.2.1 q.1.2.2 q.2) •
          Measure.dirac (outerPoint S q.1.1 q.1.2.1 q.1.2.2 q.2)) Set.univ =
      ∑ q ∈ (S ×ˢ S ×ˢ S) ×ˢ Sᶜ,
        ENNReal.ofReal (outerWeightSq S q.1.1 q.1.2.1 q.1.2.2 q.2) := by
    simp
  rw [outerEnergyMeasure, smul_apply, smul_eq_mul, hsum,
    ← ENNReal.ofReal_sum_of_nonneg (fun q _ => outerWeightSq_nonneg S _ _ _ _)]
  have hinv : ((S.card : ℝ≥0∞) ^ 3)⁻¹ = ENNReal.ofReal (((S.card : ℝ) ^ 3)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos (pow_pos hn 3), ENNReal.ofReal_pow hn.le,
      ENNReal.ofReal_natCast]
  rw [hinv, ← ENNReal.ofReal_mul (by positivity),
    ← marks_sum_eq_div S Sᶜ (outerWeightSq S)]
  rfl

theorem outerEnergyMeasure_isFiniteMeasure {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {S : Finset (Option K)} (hS : S.Nonempty) :
    IsFiniteMeasure (outerEnergyMeasure S) :=
  ⟨by rw [outerEnergyMeasure_univ hS]; exact ENNReal.ofReal_lt_top⟩

/-- Exact integral identity for `outerEnergyMeasure S`. -/
theorem integral_outerEnergyMeasure {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (S : Finset (Option K)) (g : ℝ × ℝ × ℝ → ℝ) :
    ∫ p, g p ∂outerEnergyMeasure S =
      TwoCopies.marks S fun i j k =>
        ∑ z ∈ Sᶜ, outerWeightSq S i j k z * g (outerPoint S i j k z) := by
  rw [outerEnergyMeasure, integral_smul_measure,
    integral_finsetSum_measure (fun _ _ =>
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_inv,
    ENNReal.toReal_pow, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (outerWeightSq_nonneg S _ _ _ _)]
  rw [TwoCopies.marks, marks_sum_eq_div]

/-- Master degree-2 homogeneity identity: for every observable `f(s, w, w')` homogeneous of
degree 2 in `(w, w')`, integrating against `outerEnergyMeasure S` reproduces
`TwoCopies.outerRows S f` exactly. -/
theorem integral_outerEnergyMeasure_homog {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (S : Finset (Option K)) (f : ℝ → ℝ → ℝ → ℝ)
    (hf : ∀ s t y y', f s (t * y) (t * y') = t ^ 2 * f s y y') :
    ∫ p, f p.1 p.2.1 p.2.2 ∂outerEnergyMeasure S = TwoCopies.outerRows S f := by
  rw [integral_outerEnergyMeasure S (fun p => f p.1 p.2.1 p.2.2)]
  unfold TwoCopies.outerRows TwoCopies.marks
  refine Finset.expect_congr rfl fun i _ => Finset.expect_congr rfl fun j _ =>
    Finset.expect_congr rfl fun k _ => Finset.sum_congr rfl fun z _ => ?_
  dsimp only [outerPoint]
  by_cases h0 : outerWeightSq S i j k z = 0
  · rw [h0, zero_mul]
    have hw : TwoCopies.weight S i j k z = 0 ∧ TwoCopies.weight' S i j k z = 0 := by
      unfold outerWeightSq at h0
      have h1 : TwoCopies.weight S i j k z ^ 2 = 0 := by
        nlinarith [sq_nonneg (TwoCopies.weight S i j k z),
          sq_nonneg (TwoCopies.weight' S i j k z)]
      have h2 : TwoCopies.weight' S i j k z ^ 2 = 0 := by
        nlinarith [sq_nonneg (TwoCopies.weight S i j k z),
          sq_nonneg (TwoCopies.weight' S i j k z)]
      exact ⟨sq_eq_zero_iff.mp h1, sq_eq_zero_iff.mp h2⟩
    rw [hw.1, hw.2]
    have hf0 := hf (TwoCopies.outside i j k z) 0 0 0
    simpa using hf0.symm
  · have hpos : 0 < outerWeightSq S i j k z :=
      lt_of_le_of_ne (outerWeightSq_nonneg S i j k z) (Ne.symm h0)
    set r := Real.sqrt (outerWeightSq S i j k z)
    have hr : 0 < r := Real.sqrt_pos.mpr hpos
    have hrsq : r ^ 2 = outerWeightSq S i j k z := Real.sq_sqrt hpos.le
    rw [div_eq_inv_mul, div_eq_inv_mul, hf, ← hrsq, inv_pow,
      mul_inv_cancel_left₀ (pow_ne_zero 2 hr.ne')]

theorem integral_outerEnergyMeasure_mass {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (S : Finset (Option K)) :
    ∫ p, p.2.1 ^ 2 ∂outerEnergyMeasure S = TwoCopies.outerRows S (fun _ y _ => y ^ 2) :=
  integral_outerEnergyMeasure_homog S (fun _ y _ => y ^ 2) fun _ _ _ _ => by ring

theorem integral_outerEnergyMeasure_cross {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (S : Finset (Option K)) :
    ∫ p, p.2.1 * p.2.2 ∂outerEnergyMeasure S = TwoCopies.outerRows S (fun _ y y' => y * y') :=
  integral_outerEnergyMeasure_homog S (fun _ y y' => y * y') fun _ _ _ _ => by ring

theorem integral_outerEnergyMeasure_cubic {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (S : Finset (Option K)) :
    ∫ p, p.1 * p.2.1 ^ 2 ∂outerEnergyMeasure S = TwoCopies.outerRows S (fun x y _ => x * y ^ 2) :=
  integral_outerEnergyMeasure_homog S (fun x y _ => x * y ^ 2) fun _ _ _ _ => by ring

theorem integral_outerEnergyMeasure_secondCol {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (S : Finset (Option K)) :
    ∫ p, p.2.2 ^ 2 ∂outerEnergyMeasure S = TwoCopies.outerRows S (fun _ _ y' => y' ^ 2) :=
  integral_outerEnergyMeasure_homog S (fun _ _ y' => y' ^ 2) fun _ _ _ _ => by ring

theorem integral_outerEnergyMeasure_energy {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (S : Finset (Option K)) :
    ∫ p, fiveCertEnergy p.1 ![0, 0, p.2.1, p.2.2] ∂outerEnergyMeasure S =
      finiteExteriorEnergy S := by
  refine integral_outerEnergyMeasure_homog S (fun s y y' => fiveCertEnergy s ![0, 0, y, y']) ?_
  intro s t y y'
  have hv : ![0, 0, t * y, t * y'] = t • ![0, 0, y, y'] := by
    ext i
    fin_cases i <;> simp
  unfold fiveCertEnergy
  rw [hv, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  ring

theorem outerPoint_mem_outerBox {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    {S : Finset (Option (ZMod p))} {i j k z : Option (ZMod p)}
    (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (hz : z ∈ Sᶜ) :
    outerPoint S i j k z ∈ outerBox := by
  refine ⟨abs_le.mp (abs_outside_le_two hp4 hi hj hk hz), ?_, ?_⟩
  · dsimp only [outerPoint]
    set r := Real.sqrt (outerWeightSq S i j k z)
    by_cases hr : r = 0
    · simp [hr]
    · have hr_pos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr)
      apply abs_le.mp
      rw [abs_div, abs_of_pos hr_pos, div_le_one hr_pos]
      calc |TwoCopies.weight S i j k z|
          = Real.sqrt (TwoCopies.weight S i j k z ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ r := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  · dsimp only [outerPoint]
    set r := Real.sqrt (outerWeightSq S i j k z)
    by_cases hr : r = 0
    · simp [hr]
    · have hr_pos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr)
      apply abs_le.mp
      rw [abs_div, abs_of_pos hr_pos, div_le_one hr_pos]
      calc |TwoCopies.weight' S i j k z|
          = Real.sqrt (TwoCopies.weight' S i j k z ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ r := Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

theorem outerEnergyMeasure_ae_mem_outerBox {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    (S : Finset (Option (ZMod p))) :
    ∀ᵐ x ∂outerEnergyMeasure S, x ∈ outerBox := by
  rw [outerEnergyMeasure]
  refine Measure.ae_smul_measure (ae_finsetSum_measure_iff.mpr fun q hq => ?_) _
  simp only [Finset.mem_product] at hq
  refine Measure.ae_smul_measure ?_ _
  simp only [ae_dirac_eq, Filter.eventually_pure]
  exact outerPoint_mem_outerBox hp4 hq.1.1 hq.1.2.1 hq.1.2.2 hq.2

/-- Normalized exterior probability measure obtained by dividing `outerEnergyMeasure S` by
its positive total mass `outerTotalMass S`. -/
def outerProbMeasure {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (S : Finset (Option K)) (hS : S.Nonempty) (hmass : 0 < outerTotalMass S) :
    ProbabilityMeasure (ℝ × ℝ × ℝ) :=
  ⟨(ENNReal.ofReal (outerTotalMass S))⁻¹ • outerEnergyMeasure S, by
    constructor
    rw [smul_apply, smul_eq_mul, outerEnergyMeasure_univ hS,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hmass).ne' ENNReal.ofReal_ne_top]⟩

theorem outerProbMeasure_ae_mem_outerBox {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    {S : Finset (Option (ZMod p))} (hS : S.Nonempty) (hmass : 0 < outerTotalMass S) :
    ∀ᵐ x ∂(outerProbMeasure S hS hmass : Measure (ℝ × ℝ × ℝ)), x ∈ outerBox :=
  Measure.ae_smul_measure (outerEnergyMeasure_ae_mem_outerBox hp4 S) _

theorem outerTotalMass_mul_integral_outerProbMeasure {K : Type*} [Field K] [Fintype K]
    [DecidableEq K] {S : Finset (Option K)} (hS : S.Nonempty) (hmass : 0 < outerTotalMass S)
    (g : ℝ × ℝ × ℝ → ℝ) :
    outerTotalMass S * ∫ p, g p ∂(outerProbMeasure S hS hmass : Measure (ℝ × ℝ × ℝ)) =
      ∫ p, g p ∂outerEnergyMeasure S := by
  change outerTotalMass S *
      ∫ p, g p ∂((ENNReal.ofReal (outerTotalMass S))⁻¹ • outerEnergyMeasure S) = _
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hmass.le, smul_eq_mul,
    mul_inv_cancel_left₀ hmass.ne']

end EmpiricalMeasures

/-! ## Compact clamping, continuity of `fiveCertEnergy`, and Prokhorov extraction -/

section ProkhorovExtraction

private def clampIcc (a b x : ℝ) : ℝ := max a (min b x)

private lemma clampIcc_continuous (a b : ℝ) : Continuous (clampIcc a b) :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma clampIcc_mem {a b : ℝ} (hab : a ≤ b) (x : ℝ) : clampIcc a b x ∈ Set.Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

private lemma clampIcc_eq_self {a b x : ℝ} (hx : x ∈ Set.Icc a b) : clampIcc a b x = x := by
  simp only [clampIcc, min_eq_right hx.2, max_eq_right hx.1]

private def clampInner (p : ℝ × ℝ) : ℝ × ℝ := (clamp2 p.1, clampIcc (-7) 7 p.2)

private lemma clampInner_continuous : Continuous clampInner :=
  (clamp2_continuous.comp continuous_fst).prodMk
    ((clampIcc_continuous (-7) 7).comp continuous_snd)

private lemma clampInner_mem (p : ℝ × ℝ) : clampInner p ∈ innerBox :=
  ⟨clamp2_mem_Icc p.1, clampIcc_mem (by norm_num) p.2⟩

private lemma clampInner_eq_self {p : ℝ × ℝ} (hp : p ∈ innerBox) : clampInner p = p :=
  Prod.ext (clamp2_eq_self hp.1) (clampIcc_eq_self hp.2)

private def extendOnInnerBox (φ : ℝ × ℝ → ℝ) (hφ : ContinuousOn φ innerBox) :
    BoundedContinuousFunction (ℝ × ℝ) ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun p => φ (clampInner p))
    (hφ.comp_continuous clampInner_continuous clampInner_mem)
    (isCompact_innerBox.exists_bound_of_continuousOn hφ).choose
    (fun p =>
      (isCompact_innerBox.exists_bound_of_continuousOn hφ).choose_spec
        (clampInner p) (clampInner_mem p))

private lemma integral_extendOnInnerBox_eq {μ : Measure (ℝ × ℝ)}
    (hs : ∀ᵐ p ∂μ, p ∈ innerBox) (φ : ℝ × ℝ → ℝ) (hφ : ContinuousOn φ innerBox) :
    ∫ p, extendOnInnerBox φ hφ p ∂μ = ∫ p, φ p ∂μ := by
  refine integral_congr_ae ?_
  filter_upwards [hs] with p hp
  change φ (clampInner p) = φ p
  rw [clampInner_eq_self hp]

private def clampOuter (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (clamp2 p.1, clampIcc (-1) 1 p.2.1, clampIcc (-1) 1 p.2.2)

private lemma clampOuter_continuous : Continuous clampOuter :=
  (clamp2_continuous.comp continuous_fst).prodMk
    (((clampIcc_continuous (-1) 1).comp (continuous_fst.comp continuous_snd)).prodMk
      ((clampIcc_continuous (-1) 1).comp (continuous_snd.comp continuous_snd)))

private lemma clampOuter_mem (p : ℝ × ℝ × ℝ) : clampOuter p ∈ outerBox :=
  ⟨clamp2_mem_Icc p.1, clampIcc_mem (by norm_num) p.2.1, clampIcc_mem (by norm_num) p.2.2⟩

private lemma clampOuter_eq_self {p : ℝ × ℝ × ℝ} (hp : p ∈ outerBox) : clampOuter p = p :=
  Prod.ext (clamp2_eq_self hp.1) (Prod.ext (clampIcc_eq_self hp.2.1) (clampIcc_eq_self hp.2.2))

private def extendOnOuterBox (φ : ℝ × ℝ × ℝ → ℝ) (hφ : ContinuousOn φ outerBox) :
    BoundedContinuousFunction (ℝ × ℝ × ℝ) ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun p => φ (clampOuter p))
    (hφ.comp_continuous clampOuter_continuous clampOuter_mem)
    (isCompact_outerBox.exists_bound_of_continuousOn hφ).choose
    (fun p =>
      (isCompact_outerBox.exists_bound_of_continuousOn hφ).choose_spec
        (clampOuter p) (clampOuter_mem p))

private lemma integral_extendOnOuterBox_eq {μ : Measure (ℝ × ℝ × ℝ)}
    (hs : ∀ᵐ p ∂μ, p ∈ outerBox) (φ : ℝ × ℝ × ℝ → ℝ) (hφ : ContinuousOn φ outerBox) :
    ∫ p, extendOnOuterBox φ hφ p ∂μ = ∫ p, φ p ∂μ := by
  refine integral_congr_ae ?_
  filter_upwards [hs] with p hp
  change φ (clampOuter p) = φ p
  rw [clampOuter_eq_self hp]

private lemma tendsto_integral_innerBox {μs : ℕ → ProbabilityMeasure (ℝ × ℝ)}
    {μ : ProbabilityMeasure (ℝ × ℝ)} (htend : Tendsto μs atTop (𝓝 μ))
    (hs : ∀ k, ∀ᵐ p ∂(μs k : Measure (ℝ × ℝ)), p ∈ innerBox)
    (hμ : ∀ᵐ p ∂(μ : Measure (ℝ × ℝ)), p ∈ innerBox)
    {φ : ℝ × ℝ → ℝ} (hφ : ContinuousOn φ innerBox) :
    Tendsto (fun k => ∫ p, φ p ∂(μs k : Measure (ℝ × ℝ))) atTop
      (𝓝 (∫ p, φ p ∂(μ : Measure (ℝ × ℝ)))) := by
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp htend)
    (extendOnInnerBox φ hφ)
  rw [integral_extendOnInnerBox_eq hμ φ hφ] at h
  exact h.congr fun k => integral_extendOnInnerBox_eq (hs k) φ hφ

private lemma tendsto_integral_outerBox {νs : ℕ → ProbabilityMeasure (ℝ × ℝ × ℝ)}
    {ν : ProbabilityMeasure (ℝ × ℝ × ℝ)} (htend : Tendsto νs atTop (𝓝 ν))
    (hs : ∀ k, ∀ᵐ p ∂(νs k : Measure (ℝ × ℝ × ℝ)), p ∈ outerBox)
    (hν : ∀ᵐ p ∂(ν : Measure (ℝ × ℝ × ℝ)), p ∈ outerBox)
    {φ : ℝ × ℝ × ℝ → ℝ} (hφ : ContinuousOn φ outerBox) :
    Tendsto (fun k => ∫ p, φ p ∂(νs k : Measure (ℝ × ℝ × ℝ))) atTop
      (𝓝 (∫ p, φ p ∂(ν : Measure (ℝ × ℝ × ℝ)))) := by
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp htend)
    (extendOnOuterBox φ hφ)
  rw [integral_extendOnOuterBox_eq hν φ hφ] at h
  exact h.congr fun k => integral_extendOnOuterBox_eq (hs k) φ hφ

private lemma exists_weakLimit_of_compact_support {X : Type*} [MetricSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {K : Set X} (hK : IsCompact K)
    (μs : ℕ → ProbabilityMeasure X) (hsupp : ∀ k, ∀ᵐ x ∂(μs k : Measure X), x ∈ K) :
    ∃ (σ : ℕ → ℕ) (μ : ProbabilityMeasure X),
      StrictMono σ ∧
      Tendsto (fun k => μs (σ k)) atTop (𝓝 μ) ∧
      (∀ᵐ x ∂(μ : Measure X), x ∈ K) := by
  let T : Set (ProbabilityMeasure X) := {μ | ∀ _ : ℕ, μ Kᶜ ≤ 0}
  have hcomp : IsCompact T :=
    isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
      (u := fun _ : ℕ => (0 : NNReal))
      (K := fun _ : ℕ => K)
      tendsto_const_nhds
      (fun _ => hK)
      (Or.inr fun _ _ _ => Set.Subset.rfl)
  have hmem : ∀ k : ℕ, μs k ∈ T := fun k _ => by
    refine le_of_eq ((ProbabilityMeasure.null_iff_toMeasure_null _ _).mpr ?_)
    exact ae_iff.mp (hsupp k)
  obtain ⟨μ, hμT, σ, hσ, htend⟩ := hcomp.isSeqCompact hmem
  have hμ_supp : ∀ᵐ x ∂(μ : Measure X), x ∈ K := by
    have hzero : (μ : Measure X) Kᶜ = 0 :=
      (ProbabilityMeasure.null_iff_toMeasure_null μ Kᶜ).mp (le_antisymm (hμT 0) bot_le)
    exact ae_iff.mpr hzero
  exact ⟨σ, μ, hσ, htend, hμ_supp⟩

private lemma chebHalf_continuous (k : ℕ) : Continuous (chebHalf k) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 =>
      rw [show chebHalf 0 = fun _ => 1 from funext fun _ => by rw [chebHalf]]
      exact continuous_const
    | 1 =>
      rw [show chebHalf 1 = fun t => t / 2 from funext fun _ => by rw [chebHalf]]
      exact continuous_id.div_const 2
    | k + 2 =>
      rw [show chebHalf (k + 2) = fun t => t * chebHalf (k + 1) t - chebHalf k t
        from funext fun _ => by rw [chebHalf]]
      exact (continuous_id.mul (ih _ (by omega))).sub (ih _ (by omega))

private lemma fiveCertCoeff_continuous :
    Continuous (fun x : Set.Icc (-2 : ℝ) 2 =>
      twoCopiesG fiveCertR (fiveCertQ x)⁻¹ - fiveCertH) := by
  have hQ : Continuous fiveCertQ := by
    unfold fiveCertQ chebMatrix
    exact continuous_finsetSum _ fun k _ => (chebHalf_continuous k).smul continuous_const
  have hinv : Continuous (fun x : Set.Icc (-2 : ℝ) 2 => (fiveCertQ x)⁻¹) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    exact (continuousAt_matrix_inv (fiveCertQ x) (by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ (fiveCertQ_posDef x.property.1 x.property.2).det_pos.ne')).comp
        (f := fun z : Set.Icc (-2 : ℝ) 2 => fiveCertQ z) (x := x)
        (hQ.comp continuous_subtypeVal).continuousAt
  unfold twoCopiesG
  exact (continuous_const.sub
    ((continuous_const.matrix_mul hinv).matrix_mul continuous_const)).sub continuous_const

private lemma continuousOn_fiveCertEnergy {X : Type*} [TopologicalSpace X] {K : Set X}
    {t : X → ℝ} {v : X → Fin 4 → ℝ}
    (ht : ContinuousOn t K) (hmem : ∀ x ∈ K, t x ∈ Set.Icc (-2 : ℝ) 2)
    (hv : ∀ i : Fin 4, ContinuousOn (fun x => v x i) K) :
    ContinuousOn (fun x => fiveCertEnergy (t x) (v x)) K := by
  have hM : ∀ i j : Fin 4,
      ContinuousOn (fun x => (twoCopiesG fiveCertR (fiveCertQ (t x))⁻¹ - fiveCertH) i j) K := by
    intro i j
    have hc : ContinuousOn
        (fun x => (twoCopiesG fiveCertR (fiveCertQ x)⁻¹ - fiveCertH) i j) (Set.Icc (-2 : ℝ) 2) :=
      continuousOn_iff_continuous_domRestrict.mpr (fiveCertCoeff_continuous.matrix_elem i j)
    exact hc.comp ht hmem
  have heq : (fun x => fiveCertEnergy (t x) (v x)) =
      fun x => ∑ i : Fin 4, v x i *
        ∑ j : Fin 4, (twoCopiesG fiveCertR (fiveCertQ (t x))⁻¹ - fiveCertH) i j * v x j := by
    funext x
    simp only [fiveCertEnergy, dotProduct, Matrix.mulVec]
  rw [heq]
  simp only [Fin.sum_univ_four]
  refine ((((hv 0).mul ?_).add ((hv 1).mul ?_)).add ((hv 2).mul ?_)).add ((hv 3).mul ?_) <;>
    exact ((((hM _ 0).mul (hv 0)).add ((hM _ 1).mul (hv 1))).add
      ((hM _ 2).mul (hv 2))).add ((hM _ 3).mul (hv 3))

private lemma continuousOn_innerEnergy :
    ContinuousOn
      (fun p : ℝ × ℝ => fiveCertEnergy p.1 ![1, p.1 - 5 / 8, 5 / 8, 5 / 8 * p.2]) innerBox := by
  refine continuousOn_fiveCertEnergy continuous_fst.continuousOn (fun _ hp => hp.1) fun i => ?_
  fin_cases i
  · exact continuousOn_const
  · exact continuous_fst.continuousOn.sub continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const.mul continuous_snd.continuousOn

private lemma continuousOn_outerEnergy :
    ContinuousOn
      (fun p : ℝ × ℝ × ℝ => fiveCertEnergy p.1 ![0, 0, p.2.1, p.2.2]) outerBox := by
  refine continuousOn_fiveCertEnergy continuous_fst.continuousOn (fun _ hp => hp.1) fun i => ?_
  fin_cases i
  · exact continuousOn_const
  · exact continuousOn_const
  · exact (continuous_fst.comp continuous_snd).continuousOn
  · exact (continuous_snd.comp continuous_snd).continuousOn

private lemma abs_expect_le {α : Type*} (s : Finset α) (f : α → ℝ) :
    |𝔼 x ∈ s, f x| ≤ 𝔼 x ∈ s, |f x| := by
  simp only [Finset.expect_eq_sum_div_card, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

/-- Eventual uniform bounds on `TwoCopies.scale` and `outerTotalMass` along any prime-clique
sequence at ratio `5 / 8` with vanishing positive quartet mean-square excess. -/
theorem eventually_scale_and_outerTotalMass_bounds
    {p : ℕ → ℕ} [∀ k, Fact (p k).Prime] (hp4 : ∀ k, p k % 4 = 1)
    (S : ∀ k, Finset (Option (ZMod (p k))))
    (hn : ∀ k, 2 ≤ (S k).card)
    (hc : ∀ k, ∀ a ∈ S k, ∀ b ∈ S k, a ≠ b → Spectral.projConfR (ZMod (p k)) a b = 1)
    (hinf : Tendsto (fun k => (p k : ℝ)) atTop atTop)
    (hr : Tendsto (fun k => TwoCopies.scale (S k)) atTop (𝓝 (5 / 8)))
    (hquart : Tendsto (fun k => max (Higher.quartetMeanSq (S k) - 4) 0) atTop (𝓝 0)) :
    ∀ᶠ k in atTop,
      (1 / 2 ≤ TwoCopies.scale (S k) ∧ TwoCopies.scale (S k) ≤ 1) ∧
      outerTotalMass (S k) ∈ Set.Icc (1 / 16 : ℝ) 24 := by
  have hq : ∀ k, Fintype.card (ZMod (p k)) % 4 = 1 := fun k => by
    simpa [ZMod.card] using hp4 k
  have hinf' : Tendsto (fun k => (Fintype.card (ZMod (p k)) : ℝ)) atTop atTop := by
    simpa only [ZMod.card] using hinf
  have hf := (TwoCopies.fourth_limits hq hn hinf' hr hquart).1
  have hlo := hr.eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 5 / 8 by norm_num))
  have hhi := hr.eventually (gt_mem_nhds (show (5 / 8 : ℝ) < 1 by norm_num))
  have hcp_hi := (TwoCopies.scales hinf' hr).2.eventually
    (gt_mem_nhds (show (5 / 8 : ℝ) < 3 / 4 by norm_num))
  filter_upwards [hf, hlo, hhi, hcp_hi] with k hfk hlok hhik hcpk
  have hS : (S k).Nonempty := Finset.card_pos.mp (by have := hn k; omega)
  have hcp_nn : 0 ≤ Higher.cliqueCp (S k) := by
    unfold Higher.cliqueCp
    have h1 : (1 : ℝ) ≤ ((S k).card : ℝ) := by exact_mod_cast (by have := hn k; omega : 1 ≤ _)
    exact div_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hbias_nn : 0 ≤ TwoCopies.scale (S k) * TwoCopies.first (S k) := by
    rw [← TwoCopies.bias_eq hS, extBiasMoment]
    exact div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
  have hfirst_le : TwoCopies.first (S k) ≤ 7 := by
    unfold TwoCopies.first TwoCopies.marks
    calc (𝔼 i ∈ S k, 𝔼 j ∈ S k, 𝔼 k' ∈ S k, TwoCopies.mean (S k) i j k')
        ≤ 𝔼 _i ∈ S k, 𝔼 _j ∈ S k, 𝔼 _k' ∈ S k, (7 : ℝ) :=
          Finset.expect_le_expect fun i hi => Finset.expect_le_expect fun j hj =>
            Finset.expect_le_expect fun k' hk' =>
              (abs_le.mp (abs_mean_le_seven (hp4 k) (hn k) (hc k) hlok.le hhik.le hi hj hk')).2
      _ = 7 := by simp only [Finset.expect_const hS]
  have hmass_eq := TwoCopies.exterior_mass (hq k) (hc k) hS
  have hmass_lo : 1 / 16 ≤ TwoCopies.outerRows (S k) (fun _ y _ => y ^ 2) := by
    rw [hmass_eq]
    nlinarith [hcp_nn, hcpk.le, hbias_nn]
  have hmass_hi : TwoCopies.outerRows (S k) (fun _ y _ => y ^ 2) ≤ 6 := by
    rw [hmass_eq]
    have hmul : TwoCopies.scale (S k) * TwoCopies.first (S k) ≤ 7 := by
      have h1 : TwoCopies.scale (S k) * TwoCopies.first (S k) ≤ TwoCopies.scale (S k) * 7 :=
        mul_le_mul_of_nonneg_left hfirst_le (by linarith)
      linarith
    nlinarith [sq_nonneg (Higher.cliqueCp (S k)), hmul]
  have hcol_nn : 0 ≤ TwoCopies.outerRows (S k) (fun _ _ y' => y' ^ 2) := by
    unfold TwoCopies.outerRows TwoCopies.marks
    exact Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ =>
      Finset.expect_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcol_hi : TwoCopies.outerRows (S k) (fun _ _ y' => y' ^ 2) ≤ 18 := by
    refine (TwoCopies.column_bound (S := S k) (hq k)).trans ?_
    have hp_pos : 0 < (Fintype.card (ZMod (p k)) : ℝ) := by positivity
    have h2 : 2 * (Fintype.card (ZMod (p k)) : ℝ) / ((S k).card : ℝ) ^ 2 ≤ 8 := by
      have hn_pos : 0 < ((S k).card : ℝ) := Nat.cast_pos.mpr hS.card_pos
      rw [div_le_iff₀ (by positivity)]
      have e := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hlok.le 2
      rw [TwoCopies.scale, div_pow, div_pow, Real.sq_sqrt hp_pos.le, le_div_iff₀ hp_pos] at e
      linarith only [e]
    linarith only [hfk, h2]
  refine ⟨⟨hlok.le, hhik.le⟩, ?_, ?_⟩
  · rw [outerTotalMass_eq_add]
    linarith
  · rw [outerTotalMass_eq_add]
    linarith

private lemma tendsto_centered_and_mixed_diff
    {p : ℕ → ℕ} [∀ k, Fact (p k).Prime] (hp4 : ∀ k, p k % 4 = 1)
    (S : ∀ k, Finset (Option (ZMod (p k))))
    (hn : ∀ k, 2 ≤ (S k).card)
    (hc : ∀ k, ∀ a ∈ S k, ∀ b ∈ S k, a ≠ b → Spectral.projConfR (ZMod (p k)) a b = 1)
    {φ : ℕ → ℕ}
    (hinf_φ : Tendsto (fun k => (p (φ k) : ℝ)) atTop atTop)
    (hr_φ : Tendsto (fun k => TwoCopies.scale (S (φ k))) atTop (𝓝 (5 / 8)))
    (hbd : ∀ k, 1 / 2 ≤ TwoCopies.scale (S (φ k)) ∧ TwoCopies.scale (S (φ k)) ≤ 1) :
    Tendsto (fun k =>
      TwoCopies.innerRows (S (φ k)) (fun x _ => x - Higher.cliqueCp (S (φ k))) -
        ∫ a, (a.1 - 5 / 8) ∂innerRowMeasure (S (φ k))) atTop (𝓝 0) ∧
    Tendsto (fun k =>
      TwoCopies.innerRows (S (φ k)) (fun x y => y * (x - Higher.cliqueCp (S (φ k)))) -
        ∫ a, a.2 * (a.1 - 5 / 8) ∂innerRowMeasure (S (φ k))) atTop (𝓝 0) := by
  have hS_ne : ∀ k, (S k).Nonempty := fun k => Finset.card_pos.mp (by have := hn k; omega)
  have hinf_card : Tendsto (fun k => (Fintype.card (ZMod (p (φ k))) : ℝ)) atTop atTop :=
    hinf_φ.congr fun k => by simp [ZMod.card]
  have hcp_φ : Tendsto (fun k => Higher.cliqueCp (S (φ k))) atTop (𝓝 (5 / 8)) :=
    (TwoCopies.scales hinf_card hr_φ).2
  have hsqrt_top : Tendsto (fun k => Real.sqrt (p (φ k) : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hinf_φ
  have hclamp_zero :
      Tendsto (fun k =>
        TwoCopies.marks (S (φ k)) (fun i j k' =>
          𝔼 a ∈ S (φ k),
            |clamp2 (TwoCopies.vertex (S (φ k)) i j k' a) -
              TwoCopies.vertex (S (φ k)) i j k' a|)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => 3 / Real.sqrt (p (φ k) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsqrt_top
    have h2 : Tendsto (fun k =>
        3 / (TwoCopies.scale (S (φ k)) ^ 2 * Real.sqrt (p (φ k) : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((hr_φ.pow 2).pos_mul_atTop (by norm_num : (0 : ℝ) < (5 / 8) ^ 2) hsqrt_top)
    have hupper : Tendsto (fun k =>
        3 / Real.sqrt (p (φ k) : ℝ) +
          3 / (TwoCopies.scale (S (φ k)) ^ 2 * Real.sqrt (p (φ k) : ℝ))) atTop (𝓝 0) := by
      simpa only [add_zero] using h1.add h2
    refine squeeze_zero (fun k => by
        unfold TwoCopies.marks
        exact Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ =>
          Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => abs_nonneg _)
      (fun k => marks_expect_abs_clamp2_vertex_sub_le (hp4 (φ k)) (hn (φ k)) (hc (φ k)))
      hupper
  have hcp_err : Tendsto (fun k => |Higher.cliqueCp (S (φ k)) - 5 / 8|) atTop (𝓝 0) := by
    simpa only [sub_self, abs_zero] using (hcp_φ.sub_const (5 / 8)).abs
  refine ⟨?_, ?_⟩
  · refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_)
      (by simpa only [add_zero] using hclamp_zero.add hcp_err)
    rw [Real.norm_eq_abs, integral_innerRowMeasure]
    have hsub :
        TwoCopies.innerRows (S (φ k)) (fun x _ => x - Higher.cliqueCp (S (φ k))) -
          TwoCopies.innerRows (S (φ k)) (fun x _ => clamp2 x - 5 / 8) =
        TwoCopies.marks (S (φ k)) fun i j k' =>
          𝔼 a ∈ S (φ k),
            ((TwoCopies.vertex (S (φ k)) i j k' a -
              clamp2 (TwoCopies.vertex (S (φ k)) i j k' a)) +
              (5 / 8 - Higher.cliqueCp (S (φ k)))) := by
      simp only [TwoCopies.innerRows, TwoCopies.marks, ← Finset.expect_sub_distrib]
      refine Finset.expect_congr rfl fun _ _ => Finset.expect_congr rfl fun _ _ =>
        Finset.expect_congr rfl fun _ _ => Finset.expect_congr rfl fun _ _ => by ring
    rw [hsub]
    calc |TwoCopies.marks (S (φ k)) fun i j k' =>
            𝔼 a ∈ S (φ k),
              ((TwoCopies.vertex (S (φ k)) i j k' a -
                clamp2 (TwoCopies.vertex (S (φ k)) i j k' a)) +
                (5 / 8 - Higher.cliqueCp (S (φ k))))|
        ≤ TwoCopies.marks (S (φ k)) fun i j k' =>
            𝔼 a ∈ S (φ k),
              |(TwoCopies.vertex (S (φ k)) i j k' a -
                clamp2 (TwoCopies.vertex (S (φ k)) i j k' a)) +
                (5 / 8 - Higher.cliqueCp (S (φ k)))| :=
          (abs_expect_le _ _).trans (Finset.expect_le_expect fun _ _ =>
            (abs_expect_le _ _).trans (Finset.expect_le_expect fun _ _ =>
              (abs_expect_le _ _).trans (Finset.expect_le_expect fun _ _ =>
                abs_expect_le _ _)))
      _ ≤ TwoCopies.marks (S (φ k)) fun i j k' =>
            𝔼 a ∈ S (φ k),
              (|clamp2 (TwoCopies.vertex (S (φ k)) i j k' a) -
                TwoCopies.vertex (S (φ k)) i j k' a| +
                |Higher.cliqueCp (S (φ k)) - 5 / 8|) := by
          refine Finset.expect_le_expect fun _ _ => Finset.expect_le_expect fun _ _ =>
            Finset.expect_le_expect fun _ _ => Finset.expect_le_expect fun _ _ => ?_
          rw [abs_sub_comm (clamp2 _) _, abs_sub_comm (Higher.cliqueCp _) _]
          exact abs_add_le _ _
      _ = (TwoCopies.marks (S (φ k)) fun i j k' =>
            𝔼 a ∈ S (φ k),
              |clamp2 (TwoCopies.vertex (S (φ k)) i j k' a) -
                TwoCopies.vertex (S (φ k)) i j k' a|) +
            |Higher.cliqueCp (S (φ k)) - 5 / 8| := by
          simp only [TwoCopies.marks, Finset.expect_add_distrib, Finset.expect_const (hS_ne (φ k))]
  · refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_)
      (by simpa only [add_zero, mul_zero] using (hclamp_zero.add hcp_err).const_mul 7)
    rw [Real.norm_eq_abs, integral_innerRowMeasure]
    have hsub :
        TwoCopies.innerRows (S (φ k)) (fun x y => y * (x - Higher.cliqueCp (S (φ k)))) -
          TwoCopies.innerRows (S (φ k)) (fun x y => y * (clamp2 x - 5 / 8)) =
        TwoCopies.marks (S (φ k)) fun i j k' =>
          𝔼 a ∈ S (φ k),
            TwoCopies.mean (S (φ k)) i j k' *
              ((TwoCopies.vertex (S (φ k)) i j k' a -
                clamp2 (TwoCopies.vertex (S (φ k)) i j k' a)) +
                (5 / 8 - Higher.cliqueCp (S (φ k)))) := by
      simp only [TwoCopies.innerRows, TwoCopies.marks, ← Finset.expect_sub_distrib]
      refine Finset.expect_congr rfl fun _ _ => Finset.expect_congr rfl fun _ _ =>
        Finset.expect_congr rfl fun _ _ => Finset.expect_congr rfl fun _ _ => by ring
    rw [hsub]
    have hbd_k := hbd k
    calc |TwoCopies.marks (S (φ k)) fun i j k' =>
            𝔼 a ∈ S (φ k),
              TwoCopies.mean (S (φ k)) i j k' *
                ((TwoCopies.vertex (S (φ k)) i j k' a -
                  clamp2 (TwoCopies.vertex (S (φ k)) i j k' a)) +
                  (5 / 8 - Higher.cliqueCp (S (φ k))))|
        ≤ TwoCopies.marks (S (φ k)) fun i j k' =>
            𝔼 a ∈ S (φ k),
              |TwoCopies.mean (S (φ k)) i j k' *
                ((TwoCopies.vertex (S (φ k)) i j k' a -
                  clamp2 (TwoCopies.vertex (S (φ k)) i j k' a)) +
                  (5 / 8 - Higher.cliqueCp (S (φ k))))| :=
          (abs_expect_le _ _).trans (Finset.expect_le_expect fun _ _ =>
            (abs_expect_le _ _).trans (Finset.expect_le_expect fun _ _ =>
              (abs_expect_le _ _).trans (Finset.expect_le_expect fun _ _ =>
                abs_expect_le _ _)))
      _ ≤ TwoCopies.marks (S (φ k)) fun i j k' =>
            𝔼 a ∈ S (φ k),
              7 * (|clamp2 (TwoCopies.vertex (S (φ k)) i j k' a) -
                TwoCopies.vertex (S (φ k)) i j k' a| +
                |Higher.cliqueCp (S (φ k)) - 5 / 8|) := by
          refine Finset.expect_le_expect fun i hi => Finset.expect_le_expect fun j hj =>
            Finset.expect_le_expect fun k' hk' => Finset.expect_le_expect fun a _ => ?_
          rw [abs_mul]
          have hm7 := abs_mean_le_seven (hp4 (φ k)) (hn (φ k)) (hc (φ k)) hbd_k.1 hbd_k.2 hi hj hk'
          have htri :
              |(TwoCopies.vertex (S (φ k)) i j k' a -
                clamp2 (TwoCopies.vertex (S (φ k)) i j k' a)) +
                (5 / 8 - Higher.cliqueCp (S (φ k)))| ≤
              |clamp2 (TwoCopies.vertex (S (φ k)) i j k' a) -
                TwoCopies.vertex (S (φ k)) i j k' a| +
                |Higher.cliqueCp (S (φ k)) - 5 / 8| := by
            rw [abs_sub_comm (clamp2 _) _, abs_sub_comm (Higher.cliqueCp _) _]
            exact abs_add_le _ _
          exact mul_le_mul hm7 htri (abs_nonneg _) (by norm_num)
      _ = 7 * ((TwoCopies.marks (S (φ k)) fun i j k' =>
            𝔼 a ∈ S (φ k),
              |clamp2 (TwoCopies.vertex (S (φ k)) i j k' a) -
                TwoCopies.vertex (S (φ k)) i j k' a|) +
            |Higher.cliqueCp (S (φ k)) - 5 / 8|) := by
          simp only [TwoCopies.marks, ← Finset.mul_expect, Finset.expect_add_distrib,
            Finset.expect_const (hS_ne (φ k))]

/-- Unconditional Prokhorov extraction of `TwoCopies.RowLimit` and limiting `fiveCertEnergy`
integrals along any sequence of prime-field projective cliques at asymptotic ratio `5 / 8` with
vanishing positive quartet mean-square excess. -/
theorem exists_rowLimit_subseq
    {p : ℕ → ℕ} [∀ k, Fact (p k).Prime] (hp4 : ∀ k, p k % 4 = 1)
    (S : ∀ k, Finset (Option (ZMod (p k))))
    (hn : ∀ k, 2 ≤ (S k).card)
    (hc : ∀ k, ∀ a ∈ S k, ∀ b ∈ S k, a ≠ b → Spectral.projConfR (ZMod (p k)) a b = 1)
    (hinf : Tendsto (fun k => (p k : ℝ)) atTop atTop)
    (hr : Tendsto (fun k => TwoCopies.scale (S k)) atTop (𝓝 (5 / 8)))
    (hquart : Tendsto (fun k => max (Higher.quartetMeanSq (S k) - 4) 0) atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (μ : ProbabilityMeasure (ℝ × ℝ)) (ν : Measure (ℝ × ℝ × ℝ)),
      StrictMono φ ∧
      IsFiniteMeasure ν ∧
      TwoCopies.RowLimit atTop (fun k => S (φ k)) (μ : Measure (ℝ × ℝ)) ν
        Prod.fst Prod.snd Prod.fst (fun q => q.2.1) (fun q => q.2.2) ∧
      (∀ᵐ a ∂(μ : Measure (ℝ × ℝ)), a.1 ∈ Set.Icc (-2 : ℝ) 2) ∧
      (∀ᵐ z ∂ν, z.1 ∈ Set.Icc (-2 : ℝ) 2) ∧
      Tendsto (fun k => finiteInteriorEnergy (S (φ k))) atTop
        (𝓝 (∫ a, fiveCertEnergy a.1 ![1, a.1 - 5 / 8, 5 / 8, 5 / 8 * a.2]
          ∂(μ : Measure (ℝ × ℝ)))) ∧
      Tendsto (fun k => finiteExteriorEnergy (S (φ k))) atTop
        (𝓝 (∫ z, fiveCertEnergy z.1 ![0, 0, z.2.1, z.2.2] ∂ν)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (eventually_scale_and_outerTotalMass_bounds hp4 S hn hc hinf hr hquart)
  have hS_ne : ∀ k, (S k).Nonempty := fun k => Finset.card_pos.mp (by have := hn k; omega)
  have hmass_pos : ∀ k, 0 < outerTotalMass (S (k + N)) := fun k =>
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 16) (hN (k + N) (Nat.le_add_left N k)).2.1
  let μSeq : ℕ → ProbabilityMeasure (ℝ × ℝ) := fun k => innerRowProbMeasure (S (k + N)) (hS_ne _)
  have hμSeq_supp : ∀ k, ∀ᵐ x ∂(μSeq k : Measure (ℝ × ℝ)), x ∈ innerBox := fun k =>
    innerRowMeasure_ae_mem_innerBox (hp4 (k + N)) (hn (k + N)) (hc (k + N))
      (hN (k + N) (Nat.le_add_left N k)).1.1 (hN (k + N) (Nat.le_add_left N k)).1.2
  obtain ⟨σ₁, μ, hσ₁, hμ_tend₁, hμ_box⟩ :=
    exists_weakLimit_of_compact_support isCompact_innerBox μSeq hμSeq_supp
  let νSeq : ℕ → ProbabilityMeasure (ℝ × ℝ × ℝ) := fun k =>
    outerProbMeasure (S (σ₁ k + N)) (hS_ne _) (hmass_pos (σ₁ k))
  have hνSeq_supp : ∀ k, ∀ᵐ x ∂(νSeq k : Measure (ℝ × ℝ × ℝ)), x ∈ outerBox := fun k =>
    outerProbMeasure_ae_mem_outerBox (hp4 (σ₁ k + N)) (hS_ne _) (hmass_pos (σ₁ k))
  obtain ⟨σ₂, ν₀, hσ₂, hν₀_tend₂, hν₀_box⟩ :=
    exists_weakLimit_of_compact_support isCompact_outerBox νSeq hνSeq_supp
  have hM_mem : ∀ k, outerTotalMass (S (σ₁ (σ₂ k) + N)) ∈ Set.Icc (1 / 16 : ℝ) 24 := fun k =>
    (hN (σ₁ (σ₂ k) + N) (Nat.le_add_left N _)).2
  obtain ⟨M, hM_box, σ₃, hσ₃, hM_tend⟩ := isCompact_Icc.isSeqCompact hM_mem
  have hM_nn : 0 ≤ M := le_trans (by norm_num : (0 : ℝ) ≤ 1 / 16) hM_box.1
  let φ : ℕ → ℕ := fun k => σ₁ (σ₂ (σ₃ k)) + N
  have hφ : StrictMono φ := fun a b hab => Nat.add_lt_add_right (hσ₁ (hσ₂ (hσ₃ hab))) N
  let ν : Measure (ℝ × ℝ × ℝ) := ENNReal.ofReal M • (ν₀ : Measure (ℝ × ℝ × ℝ))
  have hν_fin : IsFiniteMeasure ν := ⟨by
    rw [smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.ofReal_lt_top⟩
  have hμ_tend : Tendsto (fun k => innerRowProbMeasure (S (φ k)) (hS_ne _)) atTop (𝓝 μ) :=
    hμ_tend₁.comp (hσ₂.comp hσ₃).tendsto_atTop
  have hμ_supp_k : ∀ k, ∀ᵐ x ∂(innerRowProbMeasure (S (φ k)) (hS_ne _) : Measure (ℝ × ℝ)),
      x ∈ innerBox := fun k => hμSeq_supp (σ₁ (σ₂ (σ₃ k)))
  have hν₀_tend : Tendsto (fun k =>
      outerProbMeasure (S (φ k)) (hS_ne _) (hmass_pos (σ₁ (σ₂ (σ₃ k))))) atTop (𝓝 ν₀) :=
    hν₀_tend₂.comp hσ₃.tendsto_atTop
  have hν₀_supp_k : ∀ k,
      ∀ᵐ x ∂(outerProbMeasure (S (φ k)) (hS_ne _) (hmass_pos (σ₁ (σ₂ (σ₃ k)))) :
        Measure (ℝ × ℝ × ℝ)), x ∈ outerBox := fun k => hνSeq_supp (σ₂ (σ₃ k))
  have hinner_conv : ∀ {g : ℝ × ℝ → ℝ}, ContinuousOn g innerBox →
      Tendsto (fun k => ∫ x, g x ∂innerRowMeasure (S (φ k))) atTop
        (𝓝 (∫ x, g x ∂(μ : Measure (ℝ × ℝ)))) :=
    fun hg => tendsto_integral_innerBox hμ_tend hμ_supp_k hμ_box hg
  have houter_conv : ∀ {g : ℝ × ℝ × ℝ → ℝ}, ContinuousOn g outerBox →
      Tendsto (fun k => ∫ x, g x ∂outerEnergyMeasure (S (φ k))) atTop
        (𝓝 (∫ x, g x ∂ν)) := by
    intro g hg
    have h1 := hM_tend.mul (tendsto_integral_outerBox hν₀_tend hν₀_supp_k hν₀_box hg)
    have hlim : M * ∫ x, g x ∂(ν₀ : Measure (ℝ × ℝ × ℝ)) = ∫ x, g x ∂ν := by
      rw [integral_smul_measure, ENNReal.toReal_ofReal hM_nn, smul_eq_mul]
    rw [hlim] at h1
    exact h1.congr fun k =>
      outerTotalMass_mul_integral_outerProbMeasure (hS_ne (φ k)) (hmass_pos (σ₁ (σ₂ (σ₃ k)))) g
  -- Clamping + cliqueCp error tends to zero along `φ`
  obtain ⟨hcentered_diff, hmixed_diff⟩ :=
    tendsto_centered_and_mixed_diff hp4 S hn hc (hinf.comp hφ.tendsto_atTop)
      (hr.comp hφ.tendsto_atTop) (fun k => (hN (φ k) (Nat.le_add_left N _)).1)
  -- Assemble all eight `RowLimit` convergence fields
  have hcentered :
      Tendsto (fun k => TwoCopies.innerRows (S (φ k)) (fun x _ => x - Higher.cliqueCp (S (φ k))))
        atTop (𝓝 (∫ a, a.1 - 5 / 8 ∂(μ : Measure (ℝ × ℝ)))) := by
    have hbase := hinner_conv (g := fun a : ℝ × ℝ => a.1 - 5 / 8)
      (continuous_fst.continuousOn.sub continuousOn_const)
    simpa only [zero_add, sub_add_cancel] using hcentered_diff.add hbase
  have haverage :
      Tendsto (fun k => TwoCopies.innerRows (S (φ k)) (fun _ y => y))
        atTop (𝓝 (∫ a, a.2 ∂(μ : Measure (ℝ × ℝ)))) :=
    (hinner_conv continuous_snd.continuousOn).congr fun k => integral_innerRowMeasure_snd (S (φ k))
  have hmixed :
      Tendsto (fun k =>
          TwoCopies.innerRows (S (φ k)) (fun x y => y * (x - Higher.cliqueCp (S (φ k)))))
        atTop (𝓝 (∫ a, a.2 * (a.1 - 5 / 8) ∂(μ : Measure (ℝ × ℝ)))) := by
    have hbase := hinner_conv (g := fun a : ℝ × ℝ => a.2 * (a.1 - 5 / 8))
      (continuous_snd.continuousOn.mul (continuous_fst.continuousOn.sub continuousOn_const))
    simpa only [zero_add, sub_add_cancel] using hmixed_diff.add hbase
  have hinnerNorm :
      Tendsto (fun k => TwoCopies.innerRows (S (φ k)) (fun _ y => 1 + y ^ 2))
        atTop (𝓝 (∫ a, 1 + a.2 ^ 2 ∂(μ : Measure (ℝ × ℝ)))) :=
    (hinner_conv (continuousOn_const.add (continuous_snd.continuousOn.pow 2))).congr
      fun k => integral_innerRowMeasure_innerNorm (S (φ k))
  have hmass :
      Tendsto (fun k => TwoCopies.outerRows (S (φ k)) (fun _ y _ => y ^ 2))
        atTop (𝓝 (∫ z, z.2.1 ^ 2 ∂ν)) :=
    (houter_conv ((continuous_fst.comp continuous_snd).continuousOn.pow 2)).congr
      fun k => integral_outerEnergyMeasure_mass (S (φ k))
  have hcross :
      Tendsto (fun k => TwoCopies.outerRows (S (φ k)) (fun _ y y' => y * y'))
        atTop (𝓝 (∫ z, z.2.1 * z.2.2 ∂ν)) :=
    (houter_conv ((continuous_fst.comp continuous_snd).continuousOn.mul
      (continuous_snd.comp continuous_snd).continuousOn)).congr
      fun k => integral_outerEnergyMeasure_cross (S (φ k))
  have hcubic :
      Tendsto (fun k => TwoCopies.outerRows (S (φ k)) (fun x y _ => x * y ^ 2))
        atTop (𝓝 (∫ z, z.1 * z.2.1 ^ 2 ∂ν)) :=
    (houter_conv (continuous_fst.continuousOn.mul
      ((continuous_fst.comp continuous_snd).continuousOn.pow 2))).congr
      fun k => integral_outerEnergyMeasure_cubic (S (φ k))
  have hsecondCol :
      Tendsto (fun k => TwoCopies.outerRows (S (φ k)) (fun _ _ y' => y' ^ 2))
        atTop (𝓝 (∫ z, z.2.2 ^ 2 ∂ν)) :=
    (houter_conv ((continuous_snd.comp continuous_snd).continuousOn.pow 2)).congr
      fun k => integral_outerEnergyMeasure_secondCol (S (φ k))
  have hlower :
      (∫⁻ z, ENNReal.ofReal (z.2.2 ^ 2) ∂ν) ≤
        liminf (fun k =>
          ENNReal.ofReal (TwoCopies.outerRows (S (φ k)) (fun _ _ y' => y' ^ 2))) atTop := by
    have hint0 : Integrable (fun z : ℝ × ℝ × ℝ => z.2.2 ^ 2) (ν₀ : Measure (ℝ × ℝ × ℝ)) := by
      refine (integrable_const (1 : ℝ)).mono'
        ((continuous_snd.comp continuous_snd).pow 2).aestronglyMeasurable ?_
      filter_upwards [hν₀_box] with z hz
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 : |z.2.2| ≤ 1 := abs_le.mpr hz.2.2
      nlinarith [sq_abs z.2.2, abs_nonneg z.2.2]
    have hint : Integrable (fun z : ℝ × ℝ × ℝ => z.2.2 ^ 2) ν :=
      hint0.smul_measure ENNReal.ofReal_ne_top
    have hlhs : (∫⁻ z, ENNReal.ofReal (z.2.2 ^ 2) ∂ν) =
        ENNReal.ofReal (∫ z, z.2.2 ^ 2 ∂ν) :=
      (ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => sq_nonneg _)).symm
    have hlim : Tendsto
        (fun k => ENNReal.ofReal (TwoCopies.outerRows (S (φ k)) (fun _ _ y' => y' ^ 2)))
        atTop (𝓝 (ENNReal.ofReal (∫ z, z.2.2 ^ 2 ∂ν))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsecondCol
    exact le_of_eq (hlhs.trans hlim.liminf_eq.symm)
  have hlaw :
      TwoCopies.RowLimit atTop (fun k => S (φ k)) (μ : Measure (ℝ × ℝ)) ν
        Prod.fst Prod.snd Prod.fst (fun q => q.2.1) (fun q => q.2.2) :=
    { mt := measurable_fst
      mm := measurable_snd
      ms := measurable_fst
      mw := measurable_fst.comp measurable_snd
      mw' := measurable_snd.comp measurable_snd
      centered := hcentered
      average := haverage
      mixed := hmixed
      innerNorm := hinnerNorm
      mass := hmass
      cross := hcross
      cubic := hcubic
      lower := hlower }
  have hint_energy :
      Tendsto (fun k => finiteInteriorEnergy (S (φ k))) atTop
        (𝓝 (∫ a, fiveCertEnergy a.1 ![1, a.1 - 5 / 8, 5 / 8, 5 / 8 * a.2]
          ∂(μ : Measure (ℝ × ℝ)))) :=
    (hinner_conv continuousOn_innerEnergy).congr fun k => integral_innerRowMeasure_energy (S (φ k))
  have hext_energy :
      Tendsto (fun k => finiteExteriorEnergy (S (φ k))) atTop
        (𝓝 (∫ z, fiveCertEnergy z.1 ![0, 0, z.2.1, z.2.2] ∂ν)) :=
    (houter_conv continuousOn_outerEnergy).congr
      fun k => integral_outerEnergyMeasure_energy (S (φ k))
  exact ⟨φ, μ, ν, hφ, hν_fin, hlaw, hμ_box.mono fun _ h => h.1,
    Measure.ae_smul_measure (hν₀_box.mono fun _ h => h.1) _, hint_energy, hext_energy⟩

end ProkhorovExtraction

/-! ## End-to-end Row 12 (`5 / 8`) finite-clique contradiction and upper bound -/

section FiveEighthsBridge

/-- No sequence of prime-field projective cliques at asymptotic ratio `5 / 8` can satisfy both
vanishing positive quartet mean-square excess and nonpositive limiting two-copy energy. -/
theorem fiveEighths_clique_seq_contradiction
    {p : ℕ → ℕ} [∀ k, Fact (p k).Prime] (hp4 : ∀ k, p k % 4 = 1)
    (S : ∀ k, Finset (Option (ZMod (p k))))
    (hn : ∀ k, 2 ≤ (S k).card)
    (hc : ∀ k, ∀ a ∈ S k, ∀ b ∈ S k, a ≠ b → Spectral.projConfR (ZMod (p k)) a b = 1)
    (hinf : Tendsto (fun k => (p k : ℝ)) atTop atTop)
    (hr : Tendsto (fun k => TwoCopies.scale (S k)) atTop (𝓝 (5 / 8)))
    (hquart : Tendsto (fun k => max (Higher.quartetMeanSq (S k) - 4) 0) atTop (𝓝 0))
    (henergy : Tendsto (fun k =>
      max (finiteInteriorEnergy (S k) + finiteExteriorEnergy (S k)) 0) atTop (𝓝 0)) :
    False := by
  obtain ⟨φ, μ, ν, hφ, _, hlaw, hμ_supp, hν_supp, hint_tend, hext_tend⟩ :=
    exists_rowLimit_subseq hp4 S hn hc hinf hr hquart
  have hsum_tend := hint_tend.add hext_tend
  have hmax_eq :
      max ((∫ a, fiveCertEnergy a.1 ![1, a.1 - 5 / 8, 5 / 8, 5 / 8 * a.2]
            ∂(μ : Measure (ℝ × ℝ))) +
          (∫ z, fiveCertEnergy z.1 ![0, 0, z.2.1, z.2.2] ∂ν)) 0 = 0 :=
    tendsto_nhds_unique (hsum_tend.max tendsto_const_nhds) (henergy.comp hφ.tendsto_atTop)
  have htotal :
      (∫ a, fiveCertEnergy a.1 ![1, a.1 - 5 / 8, 5 / 8, 5 / 8 * a.2] ∂(μ : Measure (ℝ × ℝ))) +
        (∫ z, fiveCertEnergy z.1 ![0, 0, z.2.1, z.2.2] ∂ν) ≤ 0 :=
    (le_max_left _ _).trans_eq hmax_eq
  exact fiveEighths_clique_family_contradiction
    (fun k => by simpa [ZMod.card] using hp4 (φ k))
    (fun k => hn (φ k))
    (fun k => hc (φ k))
    ((hinf.comp hφ.tendsto_atTop).congr fun k => by simp [ZMod.card])
    (hr.comp hφ.tendsto_atTop)
    (hquart.comp hφ.tendsto_atTop)
    hlaw hμ_supp hν_supp htotal

/-- No `PrimeCliqueSeq` with `p_k → ∞` and asymptotic density `5 / 8` can satisfy both vanishing
positive quartet mean-square excess and nonpositive limiting two-copy energy. -/
theorem fiveEighths_no_primeCliqueSeq_of_quartet_and_energy (seq : PrimeCliqueSeq)
    (hp_top : Tendsto seq.p atTop atTop)
    (hratio : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ))
      atTop (𝓝 (5 / 8)))
    (hquart : Tendsto (fun k =>
      have : Fact (seq.p k).Prime := seq.prime k
      max (Higher.quartetMeanSq (seq.S k) - 4) 0) atTop (𝓝 0))
    (henergy : Tendsto (fun k =>
      have : Fact (seq.p k).Prime := seq.prime k
      max (finiteInteriorEnergy (seq.S k) + finiteExteriorEnergy (seq.S k)) 0) atTop (𝓝 0)) :
    False := by
  have : ∀ k, Fact (seq.p k).Prime := seq.prime
  have hinf : Tendsto (fun k => (seq.p k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hp_top
  have hr : Tendsto (fun k => TwoCopies.scale (seq.S k)) atTop (𝓝 (5 / 8)) := by
    simpa only [TwoCopies.scale, ZMod.card] using hratio
  exact fiveEighths_clique_seq_contradiction seq.mod_four seq.S
    (fun k => le_trans (by decide : 2 ≤ 5) (seq.card_ge_five k))
    seq.clique hinf hr hquart henergy

/-- End-to-end Row 12 (`5 / 8`) upper bound `paleyCliqueConst < 5 / 8` from the finite-field
quartet mean-square and two-copy energy hypotheses on prime clique sequences at ratio `5 / 8`. -/
theorem paleyCliqueConst_lt_fiveEighths_of_quartet_and_energy
    (h : ∀ seq : PrimeCliqueSeq,
      StrictMono seq.p →
      Tendsto seq.p atTop atTop →
      Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 (5 / 8)) →
      Tendsto (fun k =>
        have : Fact (seq.p k).Prime := seq.prime k
        max (Higher.quartetMeanSq (seq.S k) - 4) 0) atTop (𝓝 0) ∧
      Tendsto (fun k =>
        have : Fact (seq.p k).Prime := seq.prime k
        max (finiteInteriorEnergy (seq.S k) + finiteExteriorEnergy (seq.S k)) 0)
          atTop (𝓝 0)) :
    paleyCliqueConst < ((5 / 8 : ℝ) : EReal) := by
  by_contra! hle
  obtain ⟨seq, hmono, hp_top, hratio⟩ :=
    Higher.SignedChainBridge.exists_primeCliqueSeq_of_le_paleyCliqueConst (by norm_num) hle
  obtain ⟨hquart, henergy⟩ := h seq hmono hp_top hratio
  exact fiveEighths_no_primeCliqueSeq_of_quartet_and_energy seq hp_top hratio hquart henergy

/-- Subsequence variant of `paleyCliqueConst_lt_fiveEighths_of_quartet_and_energy`: it suffices
that every `5 / 8` prime clique sequence admits a strictly increasing subsequence satisfying the
quartet mean-square and two-copy energy bounds. -/
theorem paleyCliqueConst_lt_fiveEighths_of_subseq_quartet_and_energy
    (h : ∀ seq : PrimeCliqueSeq,
      StrictMono seq.p →
      Tendsto seq.p atTop atTop →
      Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 (5 / 8)) →
      ∃ (σ : ℕ → ℕ), StrictMono σ ∧
        Tendsto (fun k =>
          have : Fact (seq.p (σ k)).Prime := seq.prime (σ k)
          max (Higher.quartetMeanSq (seq.S (σ k)) - 4) 0) atTop (𝓝 0) ∧
        Tendsto (fun k =>
          have : Fact (seq.p (σ k)).Prime := seq.prime (σ k)
          max (finiteInteriorEnergy (seq.S (σ k)) + finiteExteriorEnergy (seq.S (σ k))) 0)
            atTop (𝓝 0)) :
    paleyCliqueConst < ((5 / 8 : ℝ) : EReal) := by
  by_contra! hle
  obtain ⟨seq, hmono, hp_top, hratio⟩ :=
    Higher.SignedChainBridge.exists_primeCliqueSeq_of_le_paleyCliqueConst (by norm_num) hle
  obtain ⟨σ, hσ, hquart, henergy⟩ := h seq hmono hp_top hratio
  let seq' := Higher.SignedChainBridge.subseqPrimeCliqueSeq seq σ hσ
  exact fiveEighths_no_primeCliqueSeq_of_quartet_and_energy seq'
    (hp_top.comp hσ.tendsto_atTop) (hratio.comp hσ.tendsto_atTop) hquart henergy

end FiveEighthsBridge

end Paley.FreeProb.TwoCopiesRowLimitBridge

end
