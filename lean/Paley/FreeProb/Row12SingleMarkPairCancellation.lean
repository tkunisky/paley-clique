/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.Row12CenteredCycleExpansion
public import Paley.Arithmetic.Toolkit.MultiStepDilatedChains
public import Paley.FreeProb.Row5RuleAndCenterClosing
import all Paley.Arithmetic.Toolkit.MultiStepDilatedChains
import all Paley.Arithmetic.Toolkit.DilatedLegendreChains
import all Paley.Arithmetic.Toolkit.SheafPairingAndChains
import all Paley.Arithmetic.Toolkit.TameFourierLisseness
import all Paley.Arithmetic.NecklaceKatzSealing
import all Paley.Arithmetic.NecklaceLocalFourier
import all Paley.Arithmetic.MellinModTwoEuler
import all Paley.Arithmetic.MellinParityAndKatzMonodromy
import all Paley.Quartet.PairChartMixed

/-!
# Pointwise cancellation for a pair of marked edges

Reflection turns the first two ratios into dilations of the same coordinate.
An isomorphism up to a quadratic twist would make the squared traces proportional.
For large fields we rule this out by testing their difference against each square.
The two tests have opposite signs because the untwisted second symmetric powers
have distinct boundary ranks. For small fields the second moments suffice.
Permuting the anchors then gives all three squares and all three cross terms.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.FreeProb.Row12SingleMarkPairCancellationPush

open Paley.Arithmetic Paley.Arithmetic.LegendreSymPower
open Finset

variable {K : Type} [Field K] [Fintype K]
local notation "q" => (Fintype.card K : ℝ)
local notation "R" => Real.sqrt q
local notation "V" => legendreV K
local notation "χ" => quadraticChar K

section Geometry

open AlgebraicGeometry CategoryTheory WeilSheaf FiniteField
open TameCurveBound LegendreSheaf QuadraticGauss QuadraticKummer
open AppendixAAdmissible AppendixASheaf AppendixAS3 AppendixAL2 AppendixATameFourier
open AppendixAColumnL2 NecklaceMC NecklaceLocalFourier NecklaceSealing MellinModTwoEuler

local notation "E" => PadicAlgCl 2
local notation "L" n:max => galoisExtension K n

attribute [local instance] extensionFintype extensionDecidableEq

variable [Fact (ringChar K ≠ 2)] {S : Finset K}

open scoped Classical in
omit [Fintype K] [Fact (ringChar K ≠ 2)] in
private lemma reduceOpen [Finite K] (S : Finset K) :
    Reduction (K := K) (fun _ x ↦ if Good S x then 1 else 0)
      (fun _ x ↦ if Good S x then 1 else 0) := by
  induction S using Finset.induction_on with
  | empty => simpa [Good] using (Reduction.one (K := K))
  | insert a S _ ih =>
    refine ((reduction_off a).mul ih).congr ?_ ?_ <;>
      intro n _ x <;> simp [Good, ite_not, ite_and] <;> congr 2

open scoped Classical in
omit [Fintype K] in
private lemma sumOpen [Finite K] {F : WeilSheaf K 2 (puncturedAffineLine K S)} {n : ℕ}
    (hn : n ≠ 0) (f : L n → E)
    (he : ∀ y, F.traceFunction n y =
      f (puncturedAffineLinePointsEquiv K S (L n) y).val) :
    altTrace F n = ∑ x, (if Good S x then 1 else 0) * f x := by
  refine alt_sum hn _ (fun y ↦ ?_) fun x hx ↦ by rw [ite_eq_right hx, zero_mul]
  have hy : Good S (puncturedAffineLinePointsEquiv K S (L n) y).val :=
    (puncturedAffineLinePointsEquiv K _ _ y).property
  rw [he, ite_eq_left hy, one_mul]

/-- Interpolate the trace identity at exponent zero. The reduced trace is constant on
the open, so evaluation at one point supplies its contribution to the Euler characteristic. -/
private lemma pairedEuler {F : WeilSheaf K 2 (puncturedAffineLine K S)}
    {r : ℕ} (hF : F.IsLisse) (hr : ∀ x, Module.finrank E (F.stalk x).carrier = r)
    (hf : Paired F) {z : K} (hz : z ∉ S) :
    compactlySupportedEulerChar F =
      compactlySupportedEulerChar (adicConstant K 2 (puncturedAffineLine K S)) * r := by
  classical
  obtain ⟨f, ⟨g, a, h, ha⟩, he⟩ := hf
  let C := adicConstant K 2 (puncturedAffineLine K S)
  have hs : Vanishes fun n ↦ altTrace F n - altTrace C n * a n := by
    refine ((reduceOpen S).mul h).sum.congr fun n hn ↦ ?_
    rw [sumOpen hn _ (he n hn), sumOpen hn (fun _ ↦ 1)
      (fun y ↦ traceFunction_adicConstant _ _ _ _ _), Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun x _ ↦ by
      split
      next hx => rw [ha n hn x hx, one_mul, one_mul, one_mul]
      next => rw [zero_mul, zero_mul, zero_mul]
  let D := (puncturedDatum _ F hF).directImage
  let b := fun n ↦ D.affineLineTraceFunction n (algebraMap K (L n) z)
  have hb (n : ℕ) : Good S (algebraMap K (L n) z) :=
    fun x hx e ↦ hz ((algebraMap K (L n)).injective e ▸ hx)
  have hp : Vanishes fun n ↦ b n - a n := by
    refine (vanish_point h z).congr fun n hn ↦ ?_
    let e := puncturedAffineLinePointsEquiv K S (L n)
    let y := e.symm ⟨_, hb n⟩
    have hy := (direct_trace hF n y).trans (he n hn y)
    rw [show puncturedAffineLinePointsEquiv K _ _ y = _ from e.apply_symm_apply _] at hy
    exact congrArg₂ (· - ·) hy.symm (ha n hn _ (hb n))
  obtain ⟨v, hv, hv₀, hvn⟩ := hs.sub (hp.mul (geometric_series C))
  have hzero := ((geometric_series F).sub
    (mul_series (geometric_series C) (rational_series D z))).eq_zero hv
      (fun n hn ↦ by rw [hvn n hn]; dsimp only [b]; ring)
  have h₀ : b 0 = (r : E) := by
    let e := puncturedAffineLinePointsEquiv K S (L 0)
    let y := e.symm ⟨_, hb 0⟩
    have hy := direct_trace hF 0 y
    rw [show puncturedAffineLinePointsEquiv K _ _ y = _ from e.apply_symm_apply _,
      traceFunction_eq_trace, Nat.zero_div, pow_zero, LinearMap.trace_one, hr] at hy
    exact hy
  change altTrace F 0 - altTrace C 0 * b 0 = v 0 at hzero
  rw [hv₀, sub_eq_zero, h₀, altTrace_zero, altTrace_zero] at hzero
  apply Int.cast_injective (α := E)
  simpa only [Int.cast_mul, Int.cast_natCast] using hzero

private lemma pairedDual {F : WeilSheaf K 2 (puncturedAffineLine K S)}
    {ι : E →+* ℂ} (hl : F.IsLisse) (hw : F.IsPunctuallyPureOfWeight ι 0)
    (h : Paired F) : Paired (F.dual hl) := by
  obtain ⟨σ, hσ⟩ := conjugating_aut ι
  obtain ⟨f, ⟨g, a, h, ha⟩, he⟩ := h
  refine ⟨_, ⟨_, fun n ↦ σ (a n), map_reduction h σ,
    fun n hn x hx ↦ congrArg σ (ha n hn x hx)⟩, fun n hn y ↦ ?_⟩
  rw [← he n hn y]
  exact (hσ _ _ (map_traceFunction_dual hl hw n y)).symm

variable [DecidableEq K] {ι : E →+* ℂ}
local notation "Y" => puncturedAffineLine K S
local notation "Ω" S:max => (univ.filter (· ∉ S))

private structure Column (ι : E →+* ℂ) (F : WeilSheaf K 2 Y) (r : ℕ) (f : K → ℝ) : Prop where
  geom : F.IsGeometricallyIrreducible
  pure : F.IsPunctuallyPureOfWeight ι 0
  rank : ∀ z, Module.finrank E (F.stalk z).carrier = r
  paired : Paired F
  value : ∀ x (hx : x ∉ S), ι (F.traceFunction 1 (puncturedAffineLinePoint K S x hx)) = f x

private lemma Column.twist {F : WeilSheaf K 2 Y} {r : ℕ} {f : K → ℝ}
    (hf : Column ι F r f) {Z : Finset K} (hz : Z ⊆ S) :
    Column ι (maskTwistOnPunctured S Z hz F) r (fun x ↦ mask Z x * f x) :=
  ⟨isGeometricallyIrreducible_maskTwistOnPunctured _ _ hz hf.geom,
   isPunctuallyPureOfWeight_maskTwistOnPunctured _ _ hz hf.pure,
   fun z ↦ (finrank_stalk_maskTwistOnPunctured _ _ hz F z).trans (hf.rank z),
   hf.paired.mask Z hz, fun x hx ↦ by
     rw [map_traceFunction_maskTwistOnPunctured, hf.value, Complex.ofReal_mul]⟩

private lemma Column.bound {F G : WeilSheaf K 2 Y} {r t : ℕ} {f g : K → ℝ}
    (hf : Column ι F r f) (hg : Column ι G t g)
    (hs : S.card = 3) (hq : 3 < Fintype.card K)
    (hn : ¬ Nonempty (F.obj.carrier ≅ G.obj.carrier)) :
    |∑ x ∈ Ω S, f x * g x| ≤ (2 * (r * t : ℕ) : ℝ) * R := by
  obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show S.card < (univ : Finset K).card by rwa [card_univ, hs])
  have hl : F.IsLisse := hf.geom.1
  have hm : G.IsLisse := hg.geom.1
  let A := F.tensorObj (G.dual hm) hl
  have ha : A.IsPunctuallyPureOfWeight ι 0 := by
    simpa only [neg_zero, add_zero] using hf.pure.tensorObj hl (hg.pure.dual hm)
  have hr (x) : Module.finrank E (A.stalk x).carrier = r * t := by
    rw [KatzMC.finrank_stalk_tensorObj, hf.rank]
    exact congrArg (r * ·) ((finrankStalk_dual hm x).trans (hg.rank x))
  have hp : Paired A := by
    obtain ⟨_, u, e⟩ := hf.paired
    obtain ⟨_, v, d⟩ := pairedDual hm hg.pure hg.paired
    exact ⟨_, v.mul u, fun n h y ↦ by rw [traceFunction_tensorObj, d n h, e n h]⟩
  have h := norm_sum_puncturedAffineLine_le_of_eulerChar
    (Finset.card_pos.mp (show 0 < S.card by omega))
    (hl.tensorObj hm.dual) (moving_coinvariants_dual hf.geom hg.geom hn) ha
    (pairedEuler (hl.tensorObj hm.dual) hr hp hz)
  rw [hs, Nat.card_eq_fintype_card, zero_add, ← Real.sqrt_eq_rpow, Nat.cast_mul,
    show ((↑(3 + 1 - 2 : ℕ)) : ℝ) = 2 by norm_num] at h
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sum]
  refine le_trans (le_of_eq (congrArg norm (sum_congr rfl fun x hx ↦ ?_))) h
  rw [dite_eq_left (mem_filter.mp hx).2, traceFunction_tensorObj, map_mul,
    map_traceFunction_dual hm hg.pure, hf.value, hg.value, Complex.ofReal_mul,
    Complex.conj_ofReal, mul_comm]

omit [DecidableEq K] in
private lemma Column.iso {F G : WeilSheaf K 2 Y} {r t : ℕ} {f g : K → ℝ}
    (hf : Column ι F r f) (hg : Column ι G t g)
    (e : F.obj.carrier ≅ G.obj.carrier) :
    ∃ b : Eˣ, Nonempty (F ≅ G.constantTwist b) := by
  have : IrreducibleSpace (Y ↘ Spec (.of K)).geometricFiber :=
    (puncturedDatum S F hf.geom.1).irreducibleSpace_geometricFiber
  refine MellinMultConv.geometric_twist_iso hf.geom hg.geom e.hom ?_
  intro h
  apply hf.geom.2.1
  exact (Limits.IsZero.iff_id_eq_zero _).mpr (by rw [← e.hom_inv_id, h, Limits.zero_comp])

private def u (s : ℕ) (z : ℝ) : ℝ :=
  (-1 : ℝ) ^ s * (Polynomial.Chebyshev.U ℝ s).eval (z / 2)

variable (ι : E →+* ℂ) {a b : Kˣ}

omit [DecidableEq K] in
private lemma covers (ha : (0 : K) ∈ S) (h : a.val ∈ S) (s : ℕ) :
    Set.range (puncturedAffineLineIncl K S) ⊆ Set.range (dilatedLegendreDatum ι a s).j := by
  classical
  rw [range_puncturedAffineLineIncl, range_dilatedLegendreDatum]
  exact puncturedAffineLineOpen_antitone K S {0, a.val}
    (insert_subset_iff.mpr ⟨ha, singleton_subset_iff.mpr h⟩)

private def col (a : Kˣ) (ha : (0 : K) ∈ S) (h : a.val ∈ S) (s : ℕ) :=
  columnSheaf (dilatedLegendreDatum ι a s) S (covers ι ha h s)

open MvPolynomial in
omit [DecidableEq K] in
private lemma pairedCol (ha : (0 : K) ∈ S) (h : a.val ∈ S) (s : ℕ) :
    Paired (col ι a ha h s) := by
  let H := normSymPower (K := K) ι s
  let hl : H.IsLisse := (dilatedLegendreDatum ι a s).lisse
  let D := puncturedDatum (punctures K) H hl
  have hu : UniformTrace H := (uniform_sym s).twist _
  obtain ⟨g, c, p, hc⟩ := hu.direct hl
  obtain ⟨f', g', r, hr⟩ := graph_pair p (X (some ()) - X none * C a.val⁻¹)
  have he (n : ℕ) (x : L n) := hr n x (x / algebraMap K _ a.val) (fun t ↦ by
    rw [map_sub, map_mul, aeval_X, aeval_X, aeval_C, map_inv₀, sub_eq_zero, div_eq_mul_inv]
    rfl)
  refine ⟨_, ⟨_, c, r, fun n hn x hx ↦ ?_⟩, fun n _ z ↦ ?_⟩
  · have hy : algebraMap K (L n) a.val ≠ 0 := (map_ne_zero _).mpr a.ne_zero
    rw [(he n x).2]
    apply hc n hn
    intro b hb
    rw [ne_eq, div_eq_iff hy]
    rw [mem_punctures_iff] at hb
    rcases hb with rfl | rfl
    · simpa using hx 0 ha
    · simpa using hx a h
  · rw [col, column_all, (he _ _).1]
    have hy : algebraMap K (L n) a.val ≠ 0 := (map_ne_zero _).mpr a.ne_zero
    symm
    exact (dilateDatum_trace a D n (_ / algebraMap K _ a.val)).symm.trans
      (by rw [mul_div_cancel₀ _ hy]; rfl)

private lemma column (ha : (0 : K) ∈ S) (h : a.val ∈ S) (s : ℕ) :
    Column ι (col ι a ha h s) (s + 1) (fun x ↦ u s (V (x / a.val))) := by
  obtain ⟨_, hg, hw, hr⟩ := dilatedLegendreDatum_properties ι a s
  obtain ⟨he, hp, ht⟩ := columnSheaf_properties _ _ (covers ι ha h s) hg hw hr
  refine ⟨he, hp, ht, pairedCol ι ha h s, fun x hx ↦ ?_⟩
  let y := Units.mk0 x (show x ≠ 0 from fun e ↦ hx (e.symm ▸ ha))
  have hn : y ≠ a := fun e ↦ hx (by rw [show x = a.val from congrArg Units.val e]; exact h)
  rw [col, columnSheaf_trace, NecklaceMC.lineValue, dilatedLegendreDatum,
    ← show y.val = x from rfl]
  erw [dilateDatum_trace_ratio a y hn (normSymPower ι s) (dilatedLegendreDatum ι a s).lisse,
    normSymPower, traceFunction_constantTwist, pow_one,
    map_mul, ← legendreBasePoint_eq (ratio_not_mem hn),
    map_traceFunction_legendreSymPower_signed, Units.val_pow_eq_pow_val, map_pow,
    MellinMultConv.map_halfTwist]
  have hs : R ^ s = q ^ ((s : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  rw [← Complex.ofReal_inv, ← Complex.ofReal_pow, ← hs, ← Complex.ofReal_mul,
    Units.val_mul, Units.val_inv_eq_inv_val, ← div_eq_mul_inv]
  apply congrArg Complex.ofReal
  change _ * (_ * _ * (Polynomial.Chebyshev.U ℝ s).eval (V (x / a.val) / 2)) = _
  unfold u
  field_simp
  rw [← mul_pow, one_div, inv_mul_cancel₀ (by positivity), one_pow, one_mul]
  rfl

omit [DecidableEq K] in
private lemma recoverCol (D : LisseOnDenseOpen K 2)
    (h : Set.range (puncturedAffineLineIncl K S) ⊆ Set.range D.j) :
    Nonempty (D.directImage ≅
      (directImage (puncturedAffineLineIncl K S)).obj (columnSheaf D S h)) := by
  let j := columnInclusion D S h
  have he : j ≫ D.j = puncturedAffineLineIncl K S := columnInclusion_comp _ _ _
  have : QuasiCompact (j ≫ D.j) := by rw [he]; infer_instance
  have : QuasiCompact j := QuasiCompact.of_comp j D.j
  exact NecklaceLocalFourier.recover (K := K) (l := 2) (puncturedAffineLineIncl K S)
    D.j j (j.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _))
    (F := (upperStar j).obj D.sheaf) he D.lisse (Iso.refl _)

omit [DecidableEq K] [Fintype K] in
private lemma liftIso [Finite K] {A B : WeilSheaf K 2 Y} {c : Eˣ}
    {P Q : WeilSheaf K 2 (affineLine K)}
    (p : P ≅ (directImage (puncturedAffineLineIncl K S)).obj A)
    (v : Q ≅ (directImage (puncturedAffineLineIncl K S)).obj B)
    (u : A ≅ B.constantTwist c) : Nonempty (P.obj.carrier ≅ Q.obj.carrier) := by
  let j := puncturedAffineLineIncl K S
  let w := p ≪≫ (directImage j).mapIso u ≪≫ directImageConstantTwistIso j B c
  let H := WeilSheaf.carrierFunctor K 2 (affineLine K)
  let l : P.obj.carrier ≅ ((directImage j).obj B).obj.carrier := H.mapIso w
  exact ⟨l ≪≫ (H.mapIso v).symm⟩

omit [DecidableEq K] in
private lemma separated (h₀ : (0 : K) ∈ S) (ha : a.val ∈ S) (hb : b.val ∈ S)
    (hne : a ≠ b) :
    ¬ Nonempty ((col ι a h₀ ha 2).obj.carrier ≅ (col ι b h₀ hb 2).obj.carrier) := by
  classical
  rintro ⟨e⟩
  obtain ⟨c, ⟨u⟩⟩ := (column ι h₀ ha 2).iso (column ι h₀ hb 2) e
  obtain ⟨p⟩ := recoverCol _ (covers ι h₀ ha 2)
  obtain ⟨v⟩ := recoverCol _ (covers ι h₀ hb 2)
  exact dilatedLegendreDatum_not_geom_iso ι hne (s := 2) (by decide) (liftIso p v u)

open Polynomial.Chebyshev

private lemma uZero (z : ℝ) : u 0 z = 1 := by simp [u]
private lemma uOne (z : ℝ) : u 1 z = -z := by norm_num [u]; ring
private lemma uTwo (z : ℝ) : u 2 z = z ^ 2 - 1 := by norm_num [u, U_two]; ring
private lemma uFour (z : ℝ) : u 4 z = z ^ 4 - 3 * z ^ 2 + 1 := by
  have e : U ℝ 4 = 2 * Polynomial.X * (2 * Polynomial.X * U ℝ 2 - U ℝ 1) - U ℝ 2 := by
    rw [show (4 : ℤ) = 2 + 2 by norm_num, U_add_two, show (2 : ℤ) + 1 = 1 + 2 by norm_num,
      U_add_two, show (1 : ℤ) + 1 = 2 by norm_num]
  norm_num [u, e, U_two]
  ring

variable {Z : Finset K}

private lemma single (h₀ : (0 : K) ∈ S) (ha : a.val ∈ S) (hz : Z ⊆ S)
    (hs : S.card = 3) (hq : 3 < Fintype.card K) (s : ℕ) (hp : 0 < s) :
    |∑ x ∈ Ω S, mask Z x * u s (V (x / a.val))| ≤ 2 * ((s : ℝ) + 1) * R := by
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  have hf := (column ι h₀ ha s).twist hz
  have hg := column ι h₀ ha 0
  simpa only [uZero, Nat.zero_add, mul_one, Nat.cast_add, Nat.cast_one] using
    hf.bound hg hs hq (moving_not_iso_of_rank_ne hf.rank hg.rank (by omega))

/-- The centered square is the trace of the second symmetric power. -/
theorem abs_sum_mask_sq_sub_one_le (h₀ : (0 : K) ∈ S) (ha : a.val ∈ S) (hz : Z ⊆ S)
    (hs : S.card = 3) (hq : 3 < Fintype.card K) :
    |∑ x ∈ Ω S, mask Z x * (V (x / a.val) ^ 2 - 1)| ≤ 6 * R := by
  simpa only [uTwo, Nat.cast_ofNat, show (2 : ℝ) * (2 + 1) = 6 by norm_num] using
    single h₀ ha hz hs hq 2 (by decide)

omit [Fact (ringChar K ≠ 2)] [Field K] in
private lemma cardOpen (hs : S.card = 3) (hq : 3 < Fintype.card K) :
    ((Ω S).card : ℝ) = q - 3 := by
  rw [show Ω S = univ \ S by ext; simp, card_sdiff_of_subset (subset_univ _),
    card_univ, hs, Nat.cast_sub hq.le, Nat.cast_ofNat]

/-- Writing the two traces as A and B, the sum of (A² - B²) A² has main term q.
The four error terms come from the fourth and second symmetric powers and their pairing. -/
private lemma contrast (h₀ : (0 : K) ∈ S) (ha : a.val ∈ S) (hb : b.val ∈ S)
    (hne : a ≠ b) (hs : S.card = 3) (hq : 3 < Fintype.card K) (hl : 48 ≤ R) :
    0 < ∑ x ∈ Ω S, (V (x / a.val) ^ 2 - V (x / b.val) ^ 2) * V (x / a.val) ^ 2 := by
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  have h := (column ι h₀ ha 2).bound (column ι h₀ hb 2) hs hq (separated ι h₀ ha hb hne)
  have h₁ := single h₀ ha (empty_subset S) hs hq 2 (by decide)
  have h₂ := single h₀ hb (empty_subset S) hs hq 2 (by decide)
  have h₄ := single h₀ ha (empty_subset S) hs hq 4 (by decide)
  norm_num [mask, abs_le] at h h₁ h₂ h₄
  have e (z w : ℝ) : (z ^ 2 - w ^ 2) * z ^ 2 =
      u 4 z + 2 * u 2 z - u 2 w - u 2 z * u 2 w + 1 := by
    rw [uFour, uTwo, uTwo]
    ring
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul,
    mul_one, cardOpen hs hq]
  linarith only [h, h₁, h₂, h₄, hl, Real.sq_sqrt (by positivity : 0 ≤ q),
    mul_le_mul_of_nonneg_right hl (Real.sqrt_nonneg q)]

omit [Fact (ringChar K ≠ 2)] in
private lemma maskSq (hz : Z ⊆ S) {x : K} (hx : x ∉ S) : mask Z x ^ 2 = 1 := by
  rw [mask, ← prod_pow]
  refine prod_eq_one fun y hy ↦ ?_
  exact_mod_cast quadraticChar_sq_one (sub_ne_zero.mpr (show x ≠ y from
    fun e ↦ hx (e.symm ▸ hz hy)))

omit [DecidableEq K] in
private lemma maskedSeparated (ι : E →+* ℂ) (h₀ : (0 : K) ∈ S) (ha : a.val ∈ S)
    (hb : b.val ∈ S) (hne : a ≠ b) (hz : Z ⊆ S) (hs : S.card = 3)
    (hq : 3 < Fintype.card K) (hl : 48 ≤ R) :
    ¬ Nonempty ((maskTwistOnPunctured S Z hz (col ι a h₀ ha 1)).obj.carrier ≅
      (col ι b h₀ hb 1).obj.carrier) := by
  classical
  rintro ⟨e⟩
  have hf := (column ι h₀ ha 1).twist hz
  have hg := column ι h₀ hb 1
  obtain ⟨c, ⟨w⟩⟩ := hf.iso hg e
  have ht (x : K) (hx : x ∉ S) :
      V (x / a.val) ^ 2 = (ι c).re ^ 2 * V (x / b.val) ^ 2 := by
    have k := congrArg ι (traceFunction_eq_of_iso w 1 (puncturedAffineLinePoint K S x hx))
    rw [traceFunction_constantTwist, pow_one, map_mul, hf.value, hg.value, uOne, uOne] at k
    have d := congrArg Complex.re k
    rw [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero] at d
    have t := congrArg (· ^ 2) d
    rwa [mul_pow, maskSq hz hx, one_mul, neg_sq, mul_pow, neg_sq] at t
  have h := contrast h₀ ha hb hne hs hq hl
  have k := mul_nonneg (sq_nonneg (ι c).re) (contrast h₀ hb ha hne.symm hs hq hl).le
  rw [mul_sum] at k
  refine (not_le.mpr h) ?_
  rw [← neg_nonneg, ← sum_neg_distrib]
  refine k.trans (sum_le_sum fun x hx ↦ le_of_eq ?_)
  rw [ht x (mem_filter.mp hx).2]
  ring

private lemma energy (h₀ : (0 : K) ∈ S) (ha : a.val ∈ S)
    (hs : S.card = 3) (hq : 3 < Fintype.card K) :
    ∑ x ∈ Ω S, V (x / a.val) ^ 2 ≤ q + 6 * R := by
  have h := abs_sum_mask_sq_sub_one_le h₀ ha (empty_subset S) hs hq
  simp only [mask, prod_empty, one_mul, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one,
    cardOpen hs hq] at h
  linarith [(abs_le.mp h).2]

/-- Distinct dilations on a common three-punctured affine line, with any quadratic mask. -/
theorem abs_sum_mask_cross_le (h₀ : (0 : K) ∈ S) (ha : a.val ∈ S) (hb : b.val ∈ S)
    (hne : a ≠ b) (hz : Z ⊆ S) (hs : S.card = 3) (hq : 3 < Fintype.card K) :
    |∑ x ∈ Ω S, mask Z x * (V (x / a.val) * V (x / b.val))| ≤ 54 * R := by
  by_cases hl : 48 ≤ R
  · obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
    have h := ((column ι h₀ ha 1).twist hz).bound (column ι h₀ hb 1) hs hq
      (maskedSeparated ι h₀ ha hb hne hz hs hq hl)
    norm_num [uOne, mul_assoc] at h
    exact h.trans (by linarith [Real.sqrt_nonneg q])
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have pt (x : K) (_hx : x ∈ Ω S) :
      |mask Z x * (V (x / a.val) * V (x / b.val))| ≤
        (V (x / a.val) ^ 2 + V (x / b.val) ^ 2) / 2 := by
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (abs_mask_le_one Z x)).trans ?_
    rw [abs_le]
    constructor
    · linarith [sq_nonneg (V (x / a.val) + V (x / b.val))]
    · linarith [sq_nonneg (V (x / a.val) - V (x / b.val))]
  refine (sum_le_sum pt).trans ?_
  rw [← sum_div, sum_add_distrib]
  linarith only [energy h₀ ha hs hq, energy h₀ hb hs hq,
    mul_le_mul_of_nonneg_right (le_of_not_ge hl) (Real.sqrt_nonneg q),
    Real.sq_sqrt (by positivity : 0 ≤ q)]

end Geometry

open Paley.Spectral Paley.Quartet AppendixAS3
open Row5RuleAndCenterClosing Row5PunctureAndRuleCombinatorics

variable [DecidableEq K]
local notation "Ω" S:max => (univ.filter (· ∉ S))
local notation "D₀" => localSet K

private lemma nz {x : K} (h : χ x = 1) : x ≠ 0 := by
  rintro rfl
  simp at h

private def poles (x : K) : Finset K := {0, -x, 1 - x}

omit [Fintype K] [DecidableEq K] in
private lemma distinct (x : K) : -x ≠ 1 - x := by
  intro e
  exact one_ne_zero (by linear_combination -e)

section Ratios

private def MaskBound (S : Finset K) (f : K → ℝ) : Prop :=
  ∀ Z ⊆ S, |∑ y ∈ Ω S, mask Z y * f y| ≤ 54 * R

variable {S T : Finset K} {f g : K → ℝ} {x : K}

private lemma MaskBound.congr (h : MaskBound S f)
    (e : ∀ y ∉ S, f y = g y) : MaskBound S g := by
  intro Z hz
  refine le_trans (le_of_eq (congrArg abs (sum_congr rfl fun y hy ↦ ?_))) (h Z hz)
  rw [e y (mem_filter.mp hy).2]

private lemma MaskBound.scale (h : MaskBound S f) (a : K) :
    MaskBound S fun y ↦ (χ a : ℝ) * f y := by
  intro Z hz
  simp only [mul_left_comm (mask Z _) (χ a : ℝ), ← mul_sum, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_quadraticChar_le_one a)).trans (h Z hz)

private lemma MaskBound.shift (h : MaskBound S f) {a : K} (ha : a ∈ S) :
    MaskBound S fun y ↦ (χ (y - a) : ℝ) * f y := by
  intro Z hz
  let W := if a ∈ Z then Z.erase a else insert a Z
  have hw : W ⊆ S := by
    unfold W
    split
    · exact (erase_subset _ _).trans hz
    exact insert_subset_iff.mpr ⟨ha, hz⟩
  refine le_trans (le_of_eq (congrArg abs (sum_congr rfl fun y hy ↦ ?_))) (h W hw)
  have hn : y ∉ insert a S := by rw [insert_eq_of_mem ha]; exact (mem_filter.mp hy).2
  rw [← mul_assoc, NecklaceSealing.mask_times_shift a hn]

private lemma MaskBound.pull (e : K ≃ K) (he : ∀ y, e y ∈ S ↔ y ∈ T)
    (hm : ∀ a ∈ S, ∀ v : K → ℝ, MaskBound T v →
      MaskBound T fun y ↦ (χ (e y - a) : ℝ) * v y)
    (hf : MaskBound T fun y ↦ f (e y)) : MaskBound S f := by
  intro Z hz
  have h : MaskBound T fun y ↦ mask Z (e y) * f (e y) := by
    induction Z using Finset.induction_on with
    | empty => simpa only [mask, prod_empty, one_mul] using hf
    | insert a Z ha ih =>
      obtain ⟨ha', hz'⟩ := insert_subset_iff.mp hz
      simpa only [mask, prod_insert ha, mul_assoc] using hm a ha' _ (ih hz')
  have k := h ∅ (empty_subset _)
  simp only [mask, prod_empty, one_mul] at k
  refine le_trans (le_of_eq (congrArg abs ?_)) k
  symm
  refine sum_nbij' e e.symm ?_ ?_ (fun y _ ↦ e.symm_apply_apply y)
    (fun y _ ↦ e.apply_symm_apply y) (fun _ _ ↦ rfl)
  · simp [he]
  · simp [← he]

private lemma invV {z : K} (hz : z ≠ 0) : V z⁻¹ = (χ z : ℝ) * V z := by
  rw [legendreV, legendreV, ← mul_div_assoc, mul_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft₀ z hz) _ _ fun t ↦ ?_
  change _ = (χ z : ℝ) * χ (z * t * (z * t - 1) * (z * t - z))
  have e : z * t * (z * t - 1) * (z * t - z) = z ^ 3 * (t * (t - 1) * (t - z⁻¹)) := by
    field_simp
  rw [e, map_mul χ (z ^ 3), map_pow, ← Int.cast_mul, ← mul_assoc, ← pow_succ',
    show (3 : ℕ) + 1 = 2 * 2 by rfl, pow_mul, quadraticChar_sq_one hz, one_pow, one_mul]

private def base (x : K) : Finset K := {0, 1, x}

private lemma dilationPair (hq : Fintype.card K % 4 = 1) (hx : x ≠ 0) (hx' : x ≠ 1) :
    MaskBound (poles x) fun t ↦ V (t / -x) * V (t / (1 - x)) := by
  let _ : Fact (ringChar K ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
  have ha := neg_ne_zero.mpr hx
  have hb := sub_ne_zero.mpr hx'.symm
  have hs : (poles x).card = 3 := by simp [poles, ha.symm, hb.symm, distinct]
  let a := Units.mk0 _ ha
  let b := Units.mk0 _ hb
  have hn : a ≠ b := fun e ↦ distinct x (congrArg Units.val e)
  intro Z hz
  have ht := Fintype.one_lt_card (α := K)
  have h := abs_sum_mask_cross_le (a := a) (b := b) (S := poles x) (by simp [poles])
    (by simp [a, poles]) (by simp [b, poles]) hn hz hs (by omega)
  simpa only [a, b, Units.val_mk0] using h

private lemma firstTwo (hq : Fintype.card K % 4 = 1) (hx : x ≠ 0) (hx' : x ≠ 1) :
    MaskBound (base x) fun y ↦ V (y / x) * V ((1 - y) / (1 - x)) := by
  have hg := dilationPair hq hx hx'
  have hb := sub_ne_zero.mpr hx'.symm
  refine MaskBound.pull (T := poles x) (Equiv.addRight x) ?_ ?_ (hg.congr ?_)
  · intro y
    simp only [Equiv.coe_addRight, base, poles, mem_insert, mem_singleton,
      ← eq_sub_iff_add_eq, zero_sub, sub_self]
    tauto
  · intro z hz v hv
    have hm : z - x ∈ poles x := by
      simp only [base, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> simp [poles]
    simpa only [Equiv.coe_addRight, sub_sub_eq_add_sub] using hv.shift hm
  · intro y _
    simp only [Equiv.coe_addRight]
    rw [show y / -x = 1 - (y + x) / x by rw [one_sub_div hx, div_neg]; ring,
      show y / (1 - x) = 1 - (1 - (y + x)) / (1 - x) by rw [one_sub_div hb]; ring,
      legendreV_one_sub hq, legendreV_one_sub hq]

private lemma ratioTwist (hq : Fintype.card K % 4 = 1)
    (h : MaskBound (base x) f) :
    MaskBound (base x) fun y ↦ (χ (y / x) : ℝ) * χ ((1 - y) / (1 - x)) * f y := by
  have k := (((h.shift (a := 0) (by simp [base])).shift (a := 1) (by simp [base])).scale
    x⁻¹).scale (1 - x)⁻¹
  refine k.congr fun y _ ↦ ?_
  simp only [sub_zero, div_eq_mul_inv, map_mul, Int.cast_mul, Basic.quadraticChar_sub_comm hq 1 y]
  ring

private lemma firstThird (hq : Fintype.card K % 4 = 1) (hx : x ≠ 0) (hx' : x ≠ 1) :
    MaskBound (base x) fun y ↦ V (y / x) * V ((y / x) / ((1 - y) / (1 - x))) := by
  have ha := inv_ne_zero hx
  have hb : x⁻¹ ≠ 1 := by simpa using hx'
  have h := ratioTwist hq (firstTwo hq ha hb)
  refine MaskBound.pull (T := base x⁻¹) (Equiv.inv K) ?_ ?_ (h.congr ?_)
  · simp [base, inv_eq_iff_eq_inv]
  · intro a ha' v hv
    by_cases h₀ : a = 0
    · subst a
      refine (hv.shift (a := 0) (by simp [base])).congr fun y hy ↦ ?_
      have hy₀ : y ≠ 0 := fun e ↦ hy (by simp [base, e])
      simp only [Equiv.inv_apply, sub_zero, quadraticChar_inv_real _ hy₀]
    have hi : a⁻¹ ∈ base x⁻¹ := by
      simp only [base, mem_insert, mem_singleton] at ha'
      rcases ha' with e | e | e <;> simp [e, base]
    refine (((hv.shift hi).shift (a := 0) (by simp [base])).scale (-a)).congr fun y hy ↦ ?_
    have hy₀ : y ≠ 0 := fun e ↦ hy (by simp [base, e])
    simp only [Equiv.inv_apply, sub_zero,
      show y⁻¹ - a = -a * (y - a⁻¹) * y⁻¹ by field_simp; ring, map_mul, Int.cast_mul,
      quadraticChar_inv_real _ hy₀]
    ring
  · intro y hy
    have hy₀ : y ≠ 0 := fun e ↦ hy (by simp [base, e])
    have hy₁ : 1 - y ≠ 0 := sub_ne_zero.mpr fun e ↦ hy (by simp [base, ← e])
    have hx₁ := sub_ne_zero.mpr hx'.symm
    simp only [Equiv.inv_apply]
    rw [show (y⁻¹ / x) / ((1 - y⁻¹) / (1 - x)) = ((1 - y) / (1 - x⁻¹))⁻¹ by
          have hy' := sub_ne_zero.mp hy₁
          field_simp
          ring,
      show y⁻¹ / x = (y / x⁻¹)⁻¹ by simp [div_eq_mul_inv, mul_comm],
      invV (div_ne_zero hy₀ ha), invV (div_ne_zero hy₁ (sub_ne_zero.mpr hb.symm))]
    ring

private lemma lastTwo (hq : Fintype.card K % 4 = 1) (hx : x ≠ 0) (hx' : x ≠ 1) :
    MaskBound (base x) fun y ↦ V ((1 - y) / (1 - x)) *
      V ((y / x) / ((1 - y) / (1 - x))) := by
  have ha := sub_ne_zero.mpr hx'.symm
  have hb : 1 - x ≠ 1 := by simpa using hx
  have h := ratioTwist hq (firstThird hq ha hb)
  refine MaskBound.pull (T := base (1 - x)) (Equiv.subLeft 1) ?_ ?_ (h.congr ?_)
  · intro y
    simp only [Equiv.subLeft_apply, base, mem_insert, mem_singleton, sub_eq_zero,
      sub_eq_self, show 1 - y = x ↔ y = 1 - x by rw [eq_comm (a := y), sub_eq_iff_eq_add,
        sub_eq_iff_eq_add, add_comm x],
      show 1 = y ↔ y = 1 from eq_comm]
    tauto
  · intro z hz v hv
    have hm : 1 - z ∈ base (1 - x) := by
      simp only [base, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> simp [base]
    refine (hv.shift hm).congr fun y _ ↦ ?_
    rw [Equiv.subLeft_apply, Basic.quadraticChar_sub_comm hq y (1 - z),
      show 1 - z - y = 1 - y - z by ring]
  · intro y hy
    have hy₀ : y ≠ 0 := fun e ↦ hy (by simp [base, e])
    have hy₁ : 1 - y ≠ 0 := sub_ne_zero.mpr fun e ↦ hy (by simp [base, ← e])
    have hz := div_ne_zero (div_ne_zero hy₀ ha) (div_ne_zero hy₁ hx)
    simp only [Equiv.subLeft_apply, sub_sub_cancel]
    rw [← inv_div (y / (1 - x)) ((1 - y) / x), invV hz, div_eq_mul_inv (y / (1 - x)),
      map_mul, Int.cast_mul,
      quadraticChar_inv_real _ (div_ne_zero hy₁ hx)]
    ring

/-- All three off-diagonal correlations on the full punctured line.
The mask may use any subset of the roots zero, one and the fixed parameter. -/
theorem abs_sum_mask_ratios_le (hq : Fintype.card K % 4 = 1) (hx : x ≠ 0) (hx' : x ≠ 1)
    {Z : Finset K} (hz : Z ⊆ {0, 1, x}) :
    let A := fun y : K ↦ y / x
    let B := fun y : K ↦ (1 - y) / (1 - x)
    let U := univ.filter (· ∉ ({0, 1, x} : Finset K))
    |∑ y ∈ U, mask Z y * (V (A y) * V (B y))| ≤ 54 * R ∧
    |∑ y ∈ U, mask Z y * (V (A y) * V (A y / B y))| ≤ 54 * R ∧
    |∑ y ∈ U, mask Z y * (V (B y) * V (A y / B y))| ≤ 54 * R :=
  ⟨firstTwo hq hx hx' _ hz, firstThird hq hx hx' _ hz, lastTwo hq hx hx' _ hz⟩

end Ratios

private lemma poleData (x : D₀) :
    -x.val ≠ 0 ∧ 1 - x.val ≠ 0 ∧ (poles x.val).card = 3 := by
  obtain ⟨h, k⟩ := (mem_filter.mp x.property).2
  have a := neg_ne_zero.mpr (nz h)
  have b : 1 - x.val ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp (nz k)).symm
  exact ⟨a, b, by simp [poles, a.symm, b.symm, distinct]⟩

private def flag (s : Bool) (x : K) : ℝ := if s then χ x else 1

private def mainTerm (s : Bool) (c : ℝ) : ℝ := if s then 0 else c

/-- The coordinate is t = y - x. The optional sign uses the root zero, while the two
conditions on y add the roots -x and 1 - x independently. -/
private lemma localMasks (x : D₀) (s : Bool) (f : K → ℝ) (c B : ℝ)
    (h : ∀ Z ⊆ poles x.val, |(∑ t ∈ Ω(poles x.val), mask Z t * f t) -
      (if Z = ∅ then c else 0)| ≤ B) :
    |(∑ y ∈ univ.erase x, flag s (y.val - x.val) * f (y.val - x.val)) -
      mainTerm s (c / 4)| ≤ B := by
  let a := -x.val
  let b := 1 - x.val
  let S := poles x.val
  let Z : Finset K := if s then {0} else ∅
  let T := (Ω S).filter fun t ↦ χ (t - a) = 1 ∧ χ (t - b) = 1
  have mem (t : K) : t ∈ T ↔ t ≠ 0 ∧ t + x.val ∈ D₀ := by
    simp only [T, S, a, b, poles, mem_filter, mem_univ, true_and, mem_insert, mem_singleton,
      not_or, localSet, sub_neg_eq_add, show t - (1 - x.val) = t + x.val - 1 by ring]
    refine ⟨fun p ↦ ⟨p.1.1, p.2⟩, fun p ↦ ⟨⟨p.1, ?_, ?_⟩, p.2⟩⟩
    · intro e
      exact nz p.2.1 (by rw [e, neg_add_cancel])
    · intro e
      exact nz p.2.2 (by rw [e]; ring)
  have changeVar : (∑ y ∈ univ.erase x, flag s (y.val - x.val) * f (y.val - x.val)) =
      ∑ t ∈ T, mask Z t * f t := by
    refine sum_bij (fun y _ ↦ y.val - x.val) ?_ ?_ ?_ ?_
    · intro y hy
      exact (mem _).mpr ⟨sub_ne_zero.mpr (fun e ↦ (mem_erase.mp hy).1 (Subtype.ext e)),
        by rw [sub_add_cancel]; exact y.property⟩
    · intro y _ z _ e
      exact Subtype.ext (sub_left_inj.mp e)
    · intro t ht
      obtain ⟨hn, hm⟩ := (mem t).mp ht
      refine ⟨⟨_, hm⟩, mem_erase.mpr ⟨fun e ↦ hn ?_, mem_univ _⟩, add_sub_cancel_right _ _⟩
      exact add_right_cancel (show t + x.val = 0 + x.val by
        rw [zero_add]; exact congrArg Subtype.val e)
    · intro y _
      cases s <;> simp [flag, Z, mask]
  obtain ⟨ha, hb, _⟩ := poleData x
  have hn : a ∉ Z := by cases s <;> simp [Z, a, ha]
  have hm : b ∉ Z := by cases s <;> simp [Z, b, hb]
  have hd : a ∉ insert b Z := by simp [hn, show a ≠ b from distinct x.val]
  let M (A : Finset K) := ∑ t ∈ Ω S, mask A t * f t
  have he : 4 * (∑ t ∈ T, mask Z t * f t) =
      M Z + M (insert a Z) + M (insert b Z) + M (insert a (insert b Z)) := by
    unfold T M
    rw [sum_filter, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun t ht ↦ ?_
    have ht' := (mem_filter.mp ht).2
    have hta : t ≠ a := fun e ↦ ht' (by rw [e]; simp [S, poles, a])
    have htb : t ≠ b := fun e ↦ ht' (by rw [e]; simp [S, poles, b])
    rcases quadraticChar_dichotomy (sub_ne_zero.mpr hta) with h₁ | h₁ <;>
      rcases quadraticChar_dichotomy (sub_ne_zero.mpr htb) with h₂ | h₂ <;>
        simp only [mask, prod_insert hd, prod_insert hn, prod_insert hm, h₁, h₂] <;>
        norm_num
    ring
  have hz : Z ⊆ poles x.val := by cases s <;> simp [Z, poles]
  have ha' : a ∈ poles x.val := by simp [a, poles]
  have hb' : b ∈ poles x.val := by simp [b, poles]
  have e₀ : |M Z - mainTerm s c| ≤ B := by
    have u := h Z hz
    cases s <;> simpa [M, S, mainTerm, Z] using u
  have e₁ := h _ (insert_subset_iff.mpr ⟨ha', hz⟩)
  have e₂ := h _ (insert_subset_iff.mpr ⟨hb', hz⟩)
  have e₃ := h _ (insert_subset_iff.mpr ⟨ha', insert_subset_iff.mpr ⟨hb', hz⟩⟩)
  rw [changeVar, show mainTerm s (c / 4) = mainTerm s c / 4 by cases s <;> simp [mainTerm]]
  simp only [abs_le, (insert_nonempty _ _).ne_empty, ↓reduceIte, sub_zero, M, S] at e₀ e₁ e₂ e₃ he ⊢
  constructor <;> linarith only [he, e₀, e₁, e₂, e₃]

private lemma localSquare (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K)
    (x : D₀) (s : Bool) :
    |(∑ y ∈ univ.erase x, flag s (y.val - x.val) * V ((y.val - x.val) / -x.val) ^ 2) -
      mainTerm s (q / 4)| ≤ 9 * R := by
  let _ : Fact (ringChar K ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
  obtain ⟨ha, _, hs⟩ := poleData x
  let a := Units.mk0 _ ha
  have hl : 3 < Fintype.card K := by omega
  refine localMasks x s (fun t ↦ V (t / -x.val) ^ 2) q _ fun Z hz ↦ ?_
  have hu := abs_sum_mask_sq_sub_one_le (a := a) (by simp [poles])
    (by simp [a, poles]) hz hs hl
  have hv : |(∑ t ∈ Ω(poles x.val), mask Z t) - (if Z = ∅ then q else 0)| ≤ 3 * R := by
    split
    next e =>
      subst Z
      simp only [mask, prod_empty, sum_const, nsmul_eq_mul, mul_one, cardOpen hs hl,
        sub_right_comm q 3 q, sub_self, zero_sub, abs_neg, Nat.abs_ofNat]
      have hr := Real.one_le_sqrt.mpr (show 1 ≤ q by exact_mod_cast (by omega : 1 ≤ Fintype.card K))
      linarith
    next e =>
      rw [sub_zero, ← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sum]
      have k := TameEulerChar.norm_sum_mask_le (Basic.ringChar_ne_two_of_card_mod_four hq)
        hz (ne_empty_iff_nonempty.mp e)
      rw [hs] at k
      exact k.trans (by norm_num; linarith [Real.sqrt_nonneg q])
  simp only [a, Units.val_mk0, mul_sub, mul_one, sum_sub_distrib, abs_le] at hu hv ⊢
  constructor <;> linarith only [hu, hv]

private lemma localCross (hq : Fintype.card K % 4 = 1)
    (x : D₀) (s : Bool) :
    |∑ y ∈ univ.erase x, flag s (y.val - x.val) *
      (V ((y.val - x.val) / -x.val) * V ((y.val - x.val) / (1 - x.val)))| ≤ 54 * R := by
  obtain ⟨ha, hb⟩ := (mem_filter.mp x.property).2
  have h := localMasks x s (fun t ↦ V (t / -x.val) * V (t / (1 - x.val))) 0 (54 * R)
  simp only [ite_self, sub_zero, zero_div, mainTerm] at h
  exact h (dilationPair hq (nz ha) (sub_ne_zero.mp (nz hb)))

private def anchor (i j : Fin 3) (x y : localSet K) : ℝ :=
  quartetV K (refMark i) (refMark j) (some x.val) (some y.val)

private lemma anchor_affine (hq : Fintype.card K % 4 = 1) (u x y : K)
    (hx : χ (x - u) = 1) :
    quartetV K none (some u) (some x) (some y) = V ((y - u) / (x - u)) := by
  rw [quartetV, Fintype.sum_option, legendreV, one_div, div_eq_inv_mul]
  simp only [projConfR_diag hq, zero_mul, zero_add]
  congr 1
  symm
  refine Fintype.sum_equiv ((Equiv.mulLeft₀ (x - u) (nz hx)).trans (Equiv.addRight u)) _ _
    fun t => ?_
  let z := (x - u) * t + u
  change _ = projConfR K none (some z) * projConfR K (some u) (some z) *
    projConfR K (some x) (some z) * projConfR K (some y) (some z)
  rw [projConfR_none_some hq, projConfR_some_some hq, projConfR_some_some hq,
    projConfR_some_some hq, Basic.quadraticChar_sub_comm hq u z,
    Basic.quadraticChar_sub_comm hq x z, Basic.quadraticChar_sub_comm hq y z,
    show z - u = (x - u) * t by unfold z; ring,
    show z - x = (x - u) * (t - 1) by unfold z; ring,
    show z - y = (x - u) * (t - (y - u) / (x - u)) by
      rw [mul_sub, mul_div_cancel₀ _ (nz hx)]; unfold z; ring]
  simp only [map_mul, hx, one_mul, Int.cast_mul]

private lemma rotate (hq : Fintype.card K % 4 = 1) (σ : Equiv.Perm (Fin 3))
    (i j : Fin 3) (x y : localSet K) :
    anchor (σ i) (σ j) (permLocal hq σ x) (permLocal hq σ y) = anchor i j x y := by
  have hm (k : Fin 3) : refMark (K := K) k = none ∨ refMark k = some (0 : K) ∨
      refMark k = some (1 : K) ∨ ∃ z : localSet K, refMark k = some z.val := by
    fin_cases k <;> simp [refMark]
  have h := quartetV_perm_invariance hq σ (hm i) (hm j)
    (c := some x.val) (d := some y.val) (.inr (.inr (.inr ⟨x, rfl⟩)))
    (.inr (.inr (.inr ⟨y, rfl⟩)))
  simp only [pgl2Act_permPGL, permLocal_spec hq] at h
  exact h

private lemma affine (hq : Fintype.card K % 4 = 1) (x y : D₀) (z : K)
    (hz : χ (x.val - z) = 1) :
    quartetV K none (some z) (some x.val) (some y.val) =
      V ((y.val - x.val) / (z - x.val)) := by
  rw [anchor_affine hq _ _ _ hz, ← legendreV_one_sub hq ((y.val - z) / (x.val - z)),
    ← neg_sub x.val z, div_neg, one_sub_div (nz hz), ← neg_div]
  congr 2
  ring

private lemma first (hq : Fintype.card K % 4 = 1) (x y : D₀) :
    anchor 0 1 x y = V ((y.val - x.val) / -x.val) := by
  simpa only [anchor, refMark, zero_sub] using affine hq x y 0
    (by rw [sub_zero]; exact (mem_filter.mp x.property).2.1)

private lemma second (hq : Fintype.card K % 4 = 1) (x y : D₀) :
    anchor 0 2 x y = V ((y.val - x.val) / (1 - x.val)) :=
  affine hq x y 1 (mem_filter.mp x.property).2.2

private def moment (x : D₀) (s : Bool) (i j k l : Fin 3) : ℝ :=
  ∑ y ∈ univ.erase x, flag s (y.val - x.val) * (anchor i j x y * anchor k l x y)

private lemma momentPerm (hq : Fintype.card K % 4 = 1) (x : D₀) (s : Bool)
    (σ : Equiv.Perm (Fin 3)) (i j k l : Fin 3) :
    moment x s i j k l = moment (permLocal hq σ x) s (σ i) (σ j) (σ k) (σ l) := by
  let e := Equiv.ofBijective (permLocal hq σ)
    (Finite.injective_iff_bijective.mp (Row5FiniteFieldChart.permLocal_injective hq σ))
  have he (y : D₀) :
      flag s ((permLocal hq σ y).val - (permLocal hq σ x).val) = flag s (y.val - x.val) := by
    cases s
    · rfl
    · simpa only [flag, ↓reduceIte, projConfR_some_some hq] using Quartet.perm_conf hq σ y x
  unfold moment
  rw [sum_erase_eq_sub (mem_univ _), sum_erase_eq_sub (mem_univ _)]
  refine congrArg₂ (· - ·) (Fintype.sum_equiv e _ _ fun y ↦ ?_) ?_ <;>
    simp only [e, Equiv.ofBijective_apply, he, rotate hq]

private lemma flipAnchor (x y : D₀) (i j : Fin 3) : anchor i j x y = anchor j i x y := by
  unfold anchor quartetV
  simp only [mul_comm (projConfR K (refMark i) _) (projConfR K (refMark j) _)]

private lemma squareMoment (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K)
    (x : D₀) (s : Bool) : |moment x s 0 1 0 1 - mainTerm s (q / 4)| ≤ 9 * R := by
  simpa only [moment, first hq, sq] using localSquare hq h13 x s

private lemma crossMoment (hq : Fintype.card K % 4 = 1)
    (x : D₀) (s : Bool) : |moment x s 0 1 0 2| ≤ 54 * R := by
  simpa only [moment, first hq, second hq] using localCross hq x s

private lemma allMoments (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K)
    (x : D₀) (s : Bool) :
    |moment x s 0 1 0 1 + moment x s 0 2 0 2 + moment x s 1 2 1 2 +
      2 * moment x s 0 1 0 2 + 2 * moment x s 0 1 1 2 + 2 * moment x s 0 2 1 2 -
      3 * mainTerm s (q / 4)| ≤ 351 * R := by
  have b : |moment x s 0 2 0 2 - mainTerm s (q / 4)| ≤ 9 * R := by
    rw [momentPerm hq x s permR]
    exact squareMoment hq h13 _ _
  have c : |moment x s 1 2 1 2 - mainTerm s (q / 4)| ≤ 9 * R := by
    rw [momentPerm hq x s (permR * permJ)]
    exact squareMoment hq h13 _ _
  have e : |moment x s 0 1 1 2| ≤ 54 * R := by
    rw [momentPerm hq x s permJ]
    change |moment (permLocal hq permJ x) s 1 0 0 2| ≤ _
    simpa only [moment, show ∀ u v : D₀, anchor 1 0 u v = anchor 0 1 u v from
      fun u v ↦ flipAnchor u v 1 0] using crossMoment hq (permLocal hq permJ x) s
  have f : |moment x s 0 2 1 2| ≤ 54 * R := by
    rw [momentPerm hq x s (permJ * permR)]
    let y := permLocal hq (permJ * permR) x
    change |moment y s 1 0 2 0| ≤ _
    have flip (i : Fin 3) (z : D₀) := flipAnchor y z i 0
    simpa only [moment, flip] using crossMoment hq y s
  have a := squareMoment hq h13 x s
  have d := crossMoment hq x s
  simp only [abs_le] at a b c d e f ⊢
  constructor <;> linarith only [a, b, c, d, e, f]

private def rowSum (x : D₀) (s : Bool) : ℝ :=
  ∑ y : D₀, flag s (y.val - x.val) * opB0 K x y ^ 2

private lemma rowSumEq (x : D₀) (s : Bool) :
    rowSum x s = (moment x s 0 1 0 1 + moment x s 0 2 0 2 + moment x s 1 2 1 2 +
      2 * moment x s 0 1 0 2 + 2 * moment x s 0 1 1 2 + 2 * moment x s 0 2 1 2) /
        (16 * q) := by
  rw [rowSum, ← sum_erase_add _ _ (mem_univ x), show opB0 K x x = 0 by simp [opB0]]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
    moment, mul_sum, ← sum_add_distrib, sum_div]
  refine sum_congr rfl fun y hy ↦ ?_
  have hn := (mem_erase.mp hy).1.symm
  have h : opB0 K x y = 1 / (4 * R) *
      (anchor 0 1 x y + anchor 0 2 x y + anchor 1 2 x y) := by
    rw [opB0, Matrix.of_apply, ite_eq_right hn]
    rfl
  rw [h, mul_pow, div_pow, mul_pow, Real.sq_sqrt (by positivity)]
  ring

private lemma rowBound (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K)
    (x : D₀) (s : Bool) : |rowSum x s - mainTerm s (3 / 64)| ≤ 22 / R := by
  have hq' : 0 < q := by positivity
  have h : mainTerm s (3 / 64) = 3 * mainTerm s (q / 4) / (16 * q) := by
    cases s <;> simp [mainTerm]
    field_simp
    ring
  rw [rowSumEq, h, ← sub_div, abs_div, abs_of_pos (by positivity : 0 < 16 * q),
    div_le_div_iff₀ (by positivity) (by positivity)]
  refine (mul_le_mul_of_nonneg_right (allMoments hq h13 x s) (Real.sqrt_nonneg q)).trans ?_
  nlinarith only [Real.sq_sqrt hq'.le, hq']

theorem abs_opB0_sq_diag_sub_le (hq : Fintype.card K % 4 = 1)
    (h13 : 13 ≤ Fintype.card K) (x : D₀) :
    |(opB0 K * opB0 K) x x - 3 / 64| ≤ 22 / R := by
  have e : (opB0 K * opB0 K) x x = rowSum x false := by
    rw [Matrix.mul_apply, rowSum]
    exact sum_congr rfl fun y _ ↦ by simp [flag, (opB0_isSymm hq).apply y x, sq]
  rw [e]
  exact rowBound hq h13 x false

theorem abs_opB1_sq_diag_sub_le (hq : Fintype.card K % 4 = 1)
    (h13 : 13 ≤ Fintype.card K) (x : D₀) :
    |(opB1 K * opB1 K) x x - 3 / 64| ≤ 22 / R := by
  have e : (opB1 K * opB1 K) x x = (opB0 K * opB0 K) x x := by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [(opB1_isSymm hq).apply y x, (opB0_isSymm hq).apply y x, ← sq,
      opB1, Matrix.of_apply, projConfR_some_some hq, mul_pow]
    by_cases h : x = y
    · subst y
      simp [opB0]
    have hn : x.val ≠ y.val := fun e ↦ h (Subtype.ext e)
    have he : (χ (y.val - x.val) : ℝ) ^ 2 = 1 := by
      exact_mod_cast quadraticChar_sq_one (sub_ne_zero.mpr hn.symm)
    rw [he, one_mul, sq]
  rw [e]
  exact abs_opB0_sq_diag_sub_le hq h13 x

theorem abs_opB0_mul_opB1_diag_le (hq : Fintype.card K % 4 = 1)
    (h13 : 13 ≤ Fintype.card K) (x : D₀) :
    |(opB0 K * opB1 K) x x| ≤ 22 / R := by
  have e : (opB0 K * opB1 K) x x = rowSum x true := by
    rw [Matrix.mul_apply, rowSum]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [opB1, Matrix.of_apply, projConfR_some_some hq, (opB0_isSymm hq).apply y x]
    simp only [flag, ↓reduceIte]
    ring
  rw [e]
  simpa only [mainTerm, ↓reduceIte, sub_zero] using rowBound hq h13 x true

open Row12CenteredCycleExpansionPush Row12GrowingShiftedMomentsBridge
open Row12SecondMomentPush Row12FromOpenWordBridge ChartToOpenPathComparison
open FiveFaceCliqueBridge TwoCopiesRowLimitBridge Row12TwoCopyOperatorBridge
open Row12SpectralTailAndAnchorBridge Row12IndependentMarkBridge Row12DistinctTripleRepair
open CliqueFrameArithmeticBridge QuartetFreeMoments
open Filter Topology

/-- The maximum absolute value of the polynomial on the Hasse interval. -/
def markMax (p : Centered) : ℝ :=
  sSup ((fun t : ℝ ↦ |p.val.eval t|) '' Set.Icc (-2 : ℝ) 2)

private lemma abs_eval_le_markMax (p : Centered) {z : ℝ} (hz : |z| ≤ 2) :
    |p.val.eval z| ≤ markMax p := by
  have hc : Continuous fun t : ℝ ↦ |p.val.eval t| := p.val.continuous.abs
  exact le_csSup (isCompact_Icc.image hc).bddAbove ⟨z, abs_le.mp hz, rfl⟩

private lemma averageBound (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K)
    (f : D₀ → ℝ) {c : ℝ} (h : ∀ x, |f x| ≤ c) :
    |(∑ x, f x) / Fintype.card D₀| ≤ c := by
  have hp : 0 < Fintype.card D₀ := by
    rw [Fintype.card_coe]
    have := four_mul_card_localSet hq
    omega
  rw [abs_div, Nat.abs_cast, div_le_iff₀ (by positivity)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa only [sum_const, card_univ, nsmul_eq_mul, mul_comm c] using
    sum_le_sum (s := univ) (fun x _ ↦ h x)

private lemma weightedTrace (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K)
    (p : Centered) (A : Matrix D₀ D₀ ℝ) (m : ℝ) (ha : ∀ x, |A x x - m| ≤ 22 / R) :
    |normTrace (D K p * A)| ≤ (markMax p * 22 + |m| * err p) / R := by
  have e : normTrace (D K p * A) =
      (∑ x : D₀, p.val.eval (vertexV K x) * (A x x - m)) / Fintype.card D₀ +
        m * normTrace (D K p) := by
    simp only [D, normTrace, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul,
      Matrix.diagonal_apply_eq, mul_sub, sum_sub_distrib, ← sum_mul]
    ring
  have h (x : D₀) :
      |p.val.eval (vertexV K x) * (A x x - m)| ≤ markMax p * (22 / R) := by
    rw [abs_mul]
    have hp := abs_eval_le_markMax p (show |vertexV K x| ≤ 2 from
      abs_torusVertexV_le_two hq (localToUnit x))
    exact mul_le_mul hp (ha x) (abs_nonneg _) ((abs_nonneg _).trans hp)
  have ht := abs_trace_D hq h13 p.val
  rw [p.property, sub_zero] at ht
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, add_div, mul_div_assoc (markMax p), mul_div_assoc |m|]
  exact add_le_add (averageBound hq h13 _ h) (mul_le_mul_of_nonneg_left ht (abs_nonneg _))

/-- An error coefficient independent of the field. -/
def singleMarkPairCost (b c : ℝ) (p : Centered) : ℝ :=
  |sameWeight b c| * (markMax p * 22 + 3 / 64 * err p) +
    |crossWeight b c| * (markMax p * 22)

/-- Uniform cancellation for every centered polynomial and both interpolation parameters. -/
theorem abs_singleMarkPair_le (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K)
    (b c : ℝ) (p : Centered) :
    |evaluate K (.singleMarkPair b c p)| ≤ singleMarkPairCost b c p / R := by
  have h₀ := weightedTrace hq h13 p _ _ (abs_opB0_sq_diag_sub_le hq h13)
  have h₁ := weightedTrace hq h13 p (opB0 K * opB1 K) 0 (fun x ↦ by
    rw [sub_zero]; exact abs_opB0_mul_opB1_diag_le hq h13 x)
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 3 / 64)] at h₀
  rw [abs_zero, zero_mul, add_zero] at h₁
  have e := marks (K := K) hq b c p.val 1
  simp only [pairing, D_one, Matrix.mul_one, Matrix.mul_assoc] at e
  rw [evaluate, Matrix.mul_assoc, e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul (crossWeight b c), singleMarkPairCost, add_div,
    mul_div_assoc |sameWeight b c|, mul_div_assoc |crossWeight b c|]
  exact add_le_add (mul_le_mul_of_nonneg_left h₀ (abs_nonneg _))
    (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _))

section Limits

variable (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]

theorem tendsto_singleMarkPair_zero (hq : ∀ n, Fintype.card (F n) % 4 = 1)
    (hgrow : Tendsto (fun n => Fintype.card (F n)) atTop atTop) (b c : ℝ) (p : Centered) :
    Tendsto (fun n => evaluate (F n) (.singleMarkPair b c p)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => Real.sqrt (Fintype.card (F n))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hgrow)
  refine squeeze_zero_norm' ?_ (ht.const_div_atTop (singleMarkPairCost b c p))
  filter_upwards [hgrow.eventually (eventually_ge_atTop 13)] with n hn
  rw [Real.norm_eq_abs]
  exact abs_singleMarkPair_le (hq n) hn b c p

private lemma signedLimit (hq : ∀ n, Fintype.card (F n) % 4 = 1)
    (hgrow : Tendsto (fun n => Fintype.card (F n)) atTop atTop) :
    Tendsto (fun n => evaluate (F n) .signedPair) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => Real.sqrt (Fintype.card (F n))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hgrow)
  refine squeeze_zero_norm' ?_ (ht.const_div_atTop 22)
  filter_upwards [hgrow.eventually (eventually_ge_atTop 13)] with n hn
  rw [Real.norm_eq_abs, evaluate, normTrace, Matrix.trace]
  exact averageBound (hq n) hn _ (abs_opB0_mul_opB1_diag_le (hq n) hn)

/-- Only the words left after removing the signed pair and all singly marked pairs. -/
def PostWave59HCancellation : Prop :=
  ∀ w : CenteredWord, w ≠ .signedPair → (∀ b c p, w ≠ .singleMarkPair b c p) →
    Tendsto (fun n => evaluate (F n) w) atTop (𝓝 0)

theorem cancellation_of_postWave59HCancellation (hq : ∀ n, Fintype.card (F n) % 4 = 1)
    (hgrow : Tendsto (fun n => Fintype.card (F n)) atTop atTop)
    (h : PostWave59HCancellation F) : Cancellation F := by
  intro w
  by_cases hw : w = .signedPair
  · subst w
    exact signedLimit F hq hgrow
  by_cases he : ∃ b c p, w = .singleMarkPair b c p
  · obtain ⟨b, c, p, rfl⟩ := he
    exact tendsto_singleMarkPair_zero F hq hgrow b c p
  exact h w hw (fun b c p e ↦ he ⟨b, c, p, e⟩)

theorem centered_limsup_of_postWave59HCancellation (hq : ∀ n, Fintype.card (F n) % 4 = 1)
    (hgrow : Tendsto (fun n => Fintype.card (F n)) atTop atTop)
    (h : PostWave59HCancellation F) (b : ℝ) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ (G : ChebMat4) (δ : ℝ), 0 ≤ δ → δ ≤ 1 → Approximates G δ →
      (∀ i j, G i j = G j i) →
      limsup (fun n => |normTrace (chartCompressed (K := F n) chartShift b ^ 2) -
        (knownSquare G + centeredCorrection b G)|) atTop ≤ 2 * r * (64 * δ) :=
  centered_limsup F hq hgrow (cancellation_of_postWave59HCancellation F hq hgrow h) b

end Limits

end Paley.FreeProb.Row12SingleMarkPairCancellationPush

end
