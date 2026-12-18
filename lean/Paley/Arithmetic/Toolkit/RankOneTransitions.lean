/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.Toolkit.MultiStepDilatedChains
public import Paley.Arithmetic.Row5UnifiedClosureAndResidual
import all Paley.Arithmetic.Toolkit.ColumnObstructionAndTranslatedKernels
import all Paley.Arithmetic.Toolkit.DilatedLegendreChains
import all Paley.Arithmetic.Row5TwoUShiftedLegendre

/-!
# Rank-one returns in moving conference columns

The missing affine summand for the second mask and the cycles has size at most
one over the field size before column normalization. We retain it explicitly.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.Arithmetic.AppendixAColumnL2

open AlgebraicGeometry CategoryTheory WeilSheaf FiniteField Matrix
open TameCurveBound LegendreSheaf LegendreSymPower QuadraticGauss QuadraticKummer
open AppendixAAdmissible AppendixASheaf AppendixAS3 AppendixAL2 AppendixATameFourier
open NecklaceMC NecklaceLocalFourier NecklaceSealing
open Row5ExactFrozen Row5TwoUShiftedLegendre Row5TwoUCollapse
open Row5UnifiedClosureAndResidualPush AppendixAMellinMulti
open Paley.FreeProb.Row5PunctureAndRuleCombinatorics

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
local notation "E" => PadicAlgCl 2
local notation "q" => (Fintype.card K : ℝ)
local notation "N" => (Fintype.card Kˣ : ℝ)
local notation "χ" => fun z : K ↦ (quadraticChar K z : ℝ)
local notation "U" => confTorusOp K
local notation "D" => maskMat K true false
local notation "Q" => confTorusOp K * maskMat K true false * confTorusOp K
local notation "R" => permTorusMat K permRr
local notation "J" => permTorusMat K permRj

theorem conf_square_apply (hq : Fintype.card K % 4 = 1) (x y : Kˣ) :
    (U * U) x y = (if x = y then 1 else 0) - (1 + χ x * χ y) / q := by
  rw [confTorusOp_mul_self hq, Matrix.sub_apply, Matrix.one_apply]
  simp only [confRem, Matrix.add_apply, Matrix.vecMulVec_apply, punctCol, punctRow,
    Spectral.projU, Matrix.smul_apply, smul_eq_mul, Spectral.projConfR_some_none hq,
    Spectral.projConfR_none_some hq, Spectral.projConfR_some_some hq, sub_zero,
    Basic.quadraticChar_sub_comm hq 0 (y : K)]
  have hs : 0 < Real.sqrt q := by positivity
  congr 1
  field_simp
  rw [Real.sq_sqrt (by positivity)]
  ring

theorem conf_mul_conf_d0_conf_return (hq : Fintype.card K % 4 = 1) (x y : Kˣ) :
    prepCol (U * (Q)) y x = Real.sqrt (N / q) *
      (χ x * χ ((x : K) - y) + (1 + χ x * χ y) / q) := by
  have ha := sum_quadraticChar_affine hq (one_ne_zero : (1 : K) ≠ 0) (-(y : K))
  simp only [one_mul, ← sub_eq_add_neg] at ha
  have hb := sum_units_eq_sub (fun z : K ↦ χ (z - y))
  dsimp only at hb
  rw [ha, Basic.quadraticChar_sub_comm hq 0 (y : K), sub_zero, zero_sub] at hb
  have hc := sum_units_eq_sub (fun z : K ↦ χ (z * (z - y)))
  dsimp only at hc
  rw [sum_quadraticChar_mul_sub hq y.ne_zero, zero_mul] at hc
  simp only [quadraticChar_zero, Int.cast_zero, sub_zero] at hc
  rw [prepCol, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_apply]
  have he (z : Kˣ) :
      (U * U * D) x z * U z y = (Real.sqrt q)⁻¹ *
        ((if x = z then χ x * χ ((x : K) - y) else 0) -
        (χ ((z : K) * (z - y)) + χ x * χ ((z : K) - y)) / q) := by
    rw [maskMat, Matrix.mul_diagonal, conf_square_apply hq, AppendixASheaf.confTorusOp_apply hq]
    simp only [maskVal, ite_true, Bool.false_eq_true, ite_false, mul_one, map_mul, Int.cast_mul]
    split_ifs with h
    · subst z
      linear_combination -((Real.sqrt q)⁻¹ * χ x * χ ((x : K) - y) / q) *
        quadraticChar_mul_self_unit _ x.ne_zero
    · linear_combination -((Real.sqrt q)⁻¹ * χ x * χ ((z : K) - y) / q) *
        quadraticChar_mul_self_unit _ z.ne_zero
  simp_rw [he]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ x),
    ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, hb, hc,
    Real.sqrt_div (by positivity)]
  ring

private lemma scale_le : Real.sqrt (N / q) ≤ 1 := by
  apply Real.sqrt_le_one.mpr
  rw [div_le_iff₀ (by positivity), one_mul, Fintype.card_units,
    Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  linarith

private lemma pair_le (a b : K) : |χ a * χ b| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_mul (abs_quadraticChar_le_one a) (abs_quadraticChar_le_one b)
    (abs_nonneg _) zero_le_one).trans (one_mul _).le

theorem conf_return_l2 (hq : Fintype.card K % 4 = 1) (y : Kˣ) :
    torusL2 (prepCol (U * (Q)) y - maskVal K true false * transKummerVec K y) ≤ 3 / q := by
  apply torusL2_le_of_abs_le
  intro x
  rw [Pi.sub_apply, Pi.mul_apply, conf_mul_conf_d0_conf_return hq, transKummerVec]
  simp only [maskVal, ite_true, Bool.false_eq_true, ite_false, mul_one]
  rw [mul_add, add_sub_right_comm, ← sub_one_mul, add_comm]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_div, abs_of_pos (by positivity : 0 < q),
    abs_mul, abs_sub_comm]
  have h : |1 + χ x * χ y| ≤ 2 :=
    (abs_add_le _ _).trans (by rw [abs_one]; linarith [pair_le (x : K) y])
  refine (add_le_add (mul_le_mul (scale_le (K := K)) (div_le_div_of_nonneg_right h
    (by positivity)) (by positivity) zero_le_one) (mul_le_mul (scale_error K)
      (pair_le _ _) (abs_nonneg _) (by positivity))).trans_eq ?_
  ring

open Polynomial in
theorem quartic_transition (hq : Fintype.card K % 4 = 1) (x y : Kˣ) :
    (U * maskMat K true true * U) x y =
      q⁻¹ * ∑ z : K, χ (z * (1 - z) * (x - z) * (z - y)) ∧
    |(U * maskMat K true true * U) x y| ≤ 3 / Real.sqrt q := by
  let P : K[X] := X * (1 - X) * (C (x : K) - X) * (X - C (y : K))
  have he : (U * maskMat K true true * U) x y =
      q⁻¹ * ∑ z : K, χ (z * (1 - z) * (x - z) * (z - y)) := by
    have h := sum_units_eq_sub (fun z : K ↦ χ (z * (1 - z) * (x - z) * (z - y)))
    simp only [zero_mul, quadraticChar_zero, Int.cast_zero, sub_zero] at h
    rw [← h, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [maskMat, Matrix.mul_diagonal, AppendixASheaf.confTorusOp_apply hq,
      AppendixASheaf.confTorusOp_apply hq]
    simp only [maskVal, ite_true, map_mul, Int.cast_mul]
    rw [show q⁻¹ = (Real.sqrt q)⁻¹ ^ 2 by rw [inv_pow, Real.sq_sqrt (by positivity)]]
    ring
  refine ⟨he, ?_⟩
  have hn (c : K) (p : K[X]) : P ≠ C c * p ^ 2 := by
    intro e
    have hc : c ≠ 0 := by
      intro h
      subst c
      simp [P, sub_eq_zero, X_ne_C, Ne.symm (X_ne_C (x : K)),
        show (1 : K[X]) ≠ X by simpa using (X_ne_C (1 : K)).symm] at e
    have hp := congrArg (eval 0) e
    simp [P, hc] at hp
    have hd := congrArg (fun f : K[X] ↦ eval 0 (derivative f)) e
    simp [P, derivative_mul, derivative_pow, hp, x.ne_zero, y.ne_zero] at hd
  have hb := WeilQuadraticPolyBound.abs_sum_quadraticChar_poly_le
    (Basic.ringChar_ne_two_of_card_mod_four hq) hn
  have hd : P.natDegree ≤ 4 := by
    unfold P
    compute_degree!
  have hd' : ((P.natDegree - 1 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (by omega :
    P.natDegree - 1 ≤ 3)
  have h := hb.trans (mul_le_mul_of_nonneg_right hd' (Real.sqrt_nonneg _))
  simp only [P, eval_mul, eval_sub, eval_X, eval_C, eval_one] at h
  rw [he, abs_mul, abs_of_pos (by positivity : 0 < q⁻¹)]
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ q⁻¹)).trans_eq ?_
  field_simp
  rw [Real.sq_sqrt (by positivity)]

theorem reflection_return (hq : Fintype.card K % 4 = 1) :
    normFrob (U * R * U - R) ≤ 3 * 2 / Real.sqrt (q - 1) := by
  have s : CollapseSteps 2 [.confStep, .perm permRr, .confStep] [.perm permRr] :=
    .step' [.confStep] [] .rConf rfl rfl <|
    .step' [] [.perm permRr] (.base .conf) rfl rfl <| .refl' rfl
  simpa [evalOpenPath, evalOpenLetter, evalDetLetter, Matrix.mul_assoc] using
    normFrob_sub_le_of_collapseSteps hq s

theorem cross_return (hq : Fintype.card K % 4 = 1) :
    normFrob (U * permTorusMat K permRx * U - R * (U * J * U) * R) ≤
      3 * 4 / Real.sqrt (q - 1) := by
  have s : CollapseSteps 4 [.confStep, .perm permRx, .confStep]
      [.perm permRr, .confStep, .perm permRj, .confStep, .perm permRr] := by
    rw [show permRx = permRr * permRj * permRr by decide]
    exact .step' [.confStep] [.confStep] (.symm (.base (.perm _ _))) rfl rfl <|
      .step' [.confStep] [.perm permRr, .confStep] (.symm (.base (.perm _ _))) rfl rfl <|
      .step' [] [.perm permRj, .perm permRr, .confStep] (.symm .rConf) rfl rfl <|
      .step' [.perm permRr, .confStep, .perm permRj] [] .rConf rfl rfl <| .refl' rfl
  simpa [evalOpenPath, evalOpenLetter, evalDetLetter, Matrix.mul_assoc] using
    normFrob_sub_le_of_collapseSteps hq s

private lemma cubic_flip (z : K) (hz : z ≠ 0) :
    χ z * cubic z⁻¹ = cubic z := by
  unfold cubic
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight₀ z hz) _ _ fun t ↦ ?_
  simp only [Equiv.mulRight₀_apply]
  rw [show t * z * (t * z - 1) * (t * z - z) =
      z ^ 2 * z * (t * (t - 1) * (t - z⁻¹)) by field_simp,
    map_mul _ (z ^ 2 * z), map_mul _ (z ^ 2), quadraticChar_sq_one' hz]
  simp

private lemma cubic_origin (hq : Fintype.card K % 4 = 1) : cubic (0 : K) = -1 := by
  have h := sum_units_eq_sub (fun z : K ↦ χ (z * (z - 1) * (z - 0)))
  simp only [zero_mul, quadraticChar_zero, Int.cast_zero, sub_zero] at h
  unfold cubic
  simp only [sub_zero]
  rw [← h]
  have ha := sum_quadraticChar_affine hq (one_ne_zero : (1 : K) ≠ 0) (-(1 : K))
  simp only [one_mul, ← sub_eq_add_neg] at ha
  have hb := sum_units_eq_sub (fun z : K ↦ χ (z - 1))
  dsimp only at hb
  rw [ha, Basic.quadraticChar_sub_comm hq, sub_zero, map_one, Int.cast_one, zero_sub] at hb
  refine Eq.trans ?_ hb
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  simp only [map_mul, Int.cast_mul]
  linear_combination χ ((z : K) - 1) * quadraticChar_mul_self_unit _ z.ne_zero

theorem inversion_kernel (hq : Fintype.card K % 4 = 1) (x y : Kˣ) :
    (U * J * U) x y = q⁻¹ * cubic ((x : K) * y) := by
  rw [U_Rj_U_apply hq, mul_assoc, cubic_flip _ (mul_ne_zero x.ne_zero y.ne_zero)]

theorem cycle_kernel_affine (hq : Fintype.card K % 4 = 1) (x y : Kˣ) :
    cycleKernel x y =
      q⁻¹ * (cubic ((1 - (x : K)) * y) - χ x * χ (1 - (y : K))) := by
  unfold cycleKernel
  split_ifs with h
  · rw [h, sub_self, zero_mul, cubic_origin hq]
  · rw [cubic_flip _ (mul_ne_zero (sub_ne_zero.mpr (Ne.symm h)) y.ne_zero)]

variable [Fact (ringChar K ≠ 2)] (ι : E →+* ℂ)

/-- The sign and the dilation can be chosen independently. -/
def affineSeed (a b : Kˣ) : LisseOnDenseOpen K 2 :=
  dilateDatum a (puncturedDatum (punctures K)
    ((normSymPower ι 1).constantTwist (columnSign b))
    (isLisse_constantTwist.mpr (dilatedLegendreDatum ι a 1).lisse))

def columnReflection (K : Type) [Field K] : affineLine K ⟶ affineLine K :=
  affineLine.homOfSection K (1 - AffineSpace.coord (Spec (.of K)) PUnit.unit)

instance : (columnReflection K).IsOver (Spec (.of K)) := by
  unfold columnReflection
  infer_instance

instance : IsIso (columnReflection K) := by
  have he : columnReflection K ≫ columnReflection K = 𝟙 _ := by
    rw [columnReflection, affineLine.comp_homOfSection, map_sub, map_one,
      affineLine.homOfSection_appTop_coord, sub_sub_cancel, affineLine.homOfSection_coord]
  exact ⟨columnReflection K, he, he⟩

def reflectedSeed (a b : Kˣ) : LisseOnDenseOpen K 2 where
  «U» := (affineSeed ι a b).U
  j := (affineSeed ι a b).j ≫ columnReflection K
  sheaf := (affineSeed ι a b).sheaf
  lisse := (affineSeed ι a b).lisse

def affineColumn (r : Bool) (a b : Kˣ) :=
  if r then reflectedSeed ι a b else affineSeed ι a b

def columnCoord (r : Bool) (x : K) : K := if r then 1 - x else x

theorem affineColumn_properties (r : Bool) (a b : Kˣ) :
    let F := affineColumn ι r a b
    F.sheaf.IsLisse ∧ F.sheaf.IsGeometricallyIrreducible ∧
      F.sheaf.IsPunctuallyPureOfWeight ι 0 ∧
      ∀ z, Module.finrank E (F.sheaf.stalk z).carrier = 2 := by
  obtain ⟨_, _, hg, hw, hr⟩ := signedLegendreDatum_properties ι b
  cases r <;> exact ⟨(affineSeed ι a b).lisse, hg, hw, hr⟩

theorem reflectedSeed_range (a b : Kˣ) :
    Set.range (reflectedSeed ι a b).j =
      (puncturedAffineLineOpen K {1, 1 - (a : K)} : Set (affineLine K)) := by
  let i := columnReflection K
  have hi : Function.Bijective i := i.homeomorph.bijective
  have he (c : K) : i ⁻¹' Set.range (affineLineSection K (1 - c)) =
      Set.range (affineLineSection K c) := by
    have h : affineLineSection K c ≫ i = affineLineSection K (1 - c) := by
      change affineLine.homOfSection K ((Scheme.ΓSpecIso (.of K)).inv.hom c) ≫ i =
        affineLine.homOfSection K ((Scheme.ΓSpecIso (.of K)).inv.hom (1 - c))
      rw [show i = columnReflection K from rfl, columnReflection, affineLine.comp_homOfSection,
        map_sub, map_one, affineLine.homOfSection_appTop_coord, map_sub, map_one]
    rw [← h]
    change i ⁻¹' Set.range (i ∘ affineLineSection K c) = _
    rw [Set.range_comp, Set.preimage_image_eq _ hi.injective]
  have hd : (1 : K) ≠ 1 - (a : K) := by simpa using (show 1 - (a : K) ≠ 1 by simp).symm
  change Set.range (i ∘ (affineSeed ι a b).j) = _
  rw [Set.range_comp, affineSeed, range_dilateDatum_legendre,
    ← range_puncturedAffineLineIncl, show ({0, (a : K)} : Finset K) =
      Finset.cons 0 {a.val} (by simpa using a.ne_zero.symm) from
      (Finset.cons_eq_insert _ _ _).symm, two_punctures _ a.ne_zero]
  apply Set.preimage_injective.mpr hi.surjective
  rw [Set.preimage_image_eq _ hi.injective, show ({1, 1 - (a : K)} : Finset K) =
    Finset.cons 1 {1 - a.val} (by simpa using hd) from (Finset.cons_eq_insert _ _ _).symm]
  have h0 := he 0
  rw [sub_zero] at h0
  rw [← h0, ← he a, ← Set.preimage_compl, ← Set.preimage_compl, ← Set.preimage_inter]
  rw [range_affineLineSection, range_affineLineSection, compl_compl, compl_compl]
  simp only [puncturedAffineLineOpen, puncturePolynomial, Finset.prod_cons,
    Finset.prod_singleton, Scheme.basicOpen_mul]
  rfl

private lemma reflect_trace (a b : Kˣ) (x : K) :
    (reflectedSeed ι a b).directImage.affineLineTraceFunction 1 (algebraMap K _ x) =
    (affineSeed ι a b).directImage.affineLineTraceFunction 1 (algebraMap K _ (1 - x)) := by
  let L := galoisExtension K 1
  let e := AffineSpace.fieldPointsEquiv K L
  let z := e.symm (algebraMap K L (1 - x))
  have h : (columnReflection K).mapFieldPoints L z = e.symm (algebraMap K L x) := by
    apply (Equiv.eq_symm_apply _).mpr
    have hz : e z = algebraMap K L (1 - x) := e.apply_symm_apply _
    dsimp only [e] at hz ⊢
    rw [AffineSpace.fieldPointsEquiv_apply] at hz ⊢
    rw [Scheme.Hom.mapFieldPoints_coe, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      columnReflection, affineLine.homOfSection_appTop_coord, map_sub, map_one, map_sub,
      map_one, hz, map_sub, map_one, sub_sub_cancel]
  rw [affineLineTraceFunction, ← h]
  exact MellinMultConv.restrict_composite (i := columnReflection K)
    (f := (affineSeed ι a b).j) rfl (affineSeed ι a b).sheaf 1 z

def affineTrace (r : Bool) (a b : Kˣ) (x : Kˣ) : ℝ :=
  if columnCoord r (x : K) = 0 ∨ columnCoord r (x : K) = a then 0 else
    (ι ((affineColumn ι r a b).directImage.affineLineTraceFunction 1 (algebraMap K _ x))).re

theorem affineTrace_apply (hq : Fintype.card K % 4 = 1) (r : Bool) (a b x : Kˣ)
    (hz : columnCoord r (x : K) ≠ 0) (ha : columnCoord r (x : K) ≠ a) :
    affineTrace ι r a b x = χ b * legendreV K (columnCoord r (x : K) / a) := by
  let z := Units.mk0 _ hz
  have hn : z ≠ a := fun h ↦ ha (congrArg Units.val h)
  have he : (affineColumn ι r a b).directImage.affineLineTraceFunction 1 (algebraMap K _ x) =
      (affineSeed ι a b).directImage.affineLineTraceFunction 1 (algebraMap K _ z) := by
    cases r
    · rfl
    · exact reflect_trace ι a b x
  rw [affineTrace, ite_eq_right (not_or.mpr ⟨hz, ha⟩), he, affineSeed,
    dilateDatum_trace_ratio a z hn, traceFunction_constantTwist, pow_one, map_mul,
    map_columnSign, Complex.re_ofReal_mul]
  have e := dilatedLegendreVec_eq_trace ι hq hn
  rw [dilatedLegendreVec, realTrace, torusTrace_of_not_mem ι _ (ratio_not_mem hn)] at e
  have hne : χ a ≠ 0 := by
    intro h
    have hu := quadraticChar_mul_self_unit _ a.ne_zero
    dsimp only at h
    rw [h, zero_mul] at hu
    exact zero_ne_one hu
  apply mul_left_cancel₀ hne
  change _ = χ a * (χ b * legendreV K ((z : K) / a))
  linear_combination -(χ b) * e


omit [Fact (ringChar K ≠ 2)] in
private lemma point_cost (r : Bool) (c : K) (b : Kˣ) :
    torusL2 (fun x : Kˣ ↦ if columnCoord r (x : K) = c then
      Real.sqrt N * χ b / q else 0) ≤ 1 / q := by
  by_cases h : ∃ x : Kˣ, columnCoord r (x : K) = c
  · obtain ⟨x, rfl⟩ := h
    refine (torusL2_le_of_eq_zero_off x ?_).trans ?_
    · intro y hy
      apply ite_eq_right
      cases r <;> simp [columnCoord, show (y : K) ≠ x from fun e ↦ hy (Units.ext e)]
    rw [ite_eq_left rfl, abs_div, abs_mul, abs_of_pos (by positivity : 0 < q),
      abs_of_nonneg (Real.sqrt_nonneg _)]
    field_simp
    exact abs_quadraticChar_le_one _
  push Not at h
  apply torusL2_le_of_abs_le
  intro x
  rw [ite_eq_right (h x), abs_zero]
  positivity

def completedColumn (r : Bool) (a b : Kˣ) (x : Kˣ) : ℝ :=
  Real.sqrt N * (χ b / q * cubic (columnCoord r (x : K) / a))

theorem affineTrace_completed (hq : Fintype.card K % 4 = 1) (r : Bool) (a b : Kˣ) :
    torusL2 (affineTrace ι r a b - completedColumn r a b) ≤ 4 / q := by
  let f := affineTrace ι r a b
  let e (c : K) := fun x : Kˣ ↦ if columnCoord r (x : K) = c then
    Real.sqrt N * χ b / q else 0
  let g := fun x ↦ (1 - Real.sqrt (N / q)) * f x
  have hg : torusL2 g ≤ 2 / q := by
    apply torusL2_le_of_abs_le
    intro x
    have hf : |f x| ≤ 2 := by
      by_cases h : columnCoord r (x : K) = 0 ∨ columnCoord r (x : K) = a
      · simp [f, affineTrace, h]
      obtain ⟨hz, ha⟩ := not_or.mp h
      unfold f
      rw [affineTrace_apply ι hq _ _ _ _ hz ha, abs_mul]
      let t := Units.mk0 _ (div_ne_zero hz a.ne_zero)
      have ht := abs_torusVertexV_le_two hq t
      rw [torusVertexV_eq_legendreV hq] at ht
      exact (mul_le_mul (abs_quadraticChar_le_one _) ht (abs_nonneg _) zero_le_one).trans
        (one_mul _).le
    unfold g
    rw [abs_mul]
    exact (mul_le_mul (scale_error K) hf (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have he : affineTrace ι r a b - completedColumn r a b = g + (e 0 + e a) := by
    funext x
    simp only [Pi.sub_apply, Pi.add_apply, g, f, e, completedColumn]
    by_cases hz : columnCoord r (x : K) = 0
    · simp [affineTrace, hz, a.ne_zero.symm, cubic_origin hq]
      ring
    by_cases ha : columnCoord r (x : K) = a
    · have h1 : cubic (1 : K) / Real.sqrt q = -1 / Real.sqrt q := legendreV_one
      rw [div_left_inj₀ (by positivity : Real.sqrt q ≠ 0)] at h1
      simp [affineTrace, ha, h1]
      ring
    rw [ite_eq_right hz, ite_eq_right ha, affineTrace_apply ι hq _ _ _ _ hz ha,
      Real.sqrt_div (by positivity)]
    change χ b * (cubic _ / Real.sqrt q) - _ = _ * (χ b * (cubic _ / Real.sqrt q)) + _
    field_simp
    ring_nf
    simp [Real.sq_sqrt]
  rw [he]
  refine (torusL2_add_le _ _).trans ((add_le_add hg ((torusL2_add_le _ _).trans
    (add_le_add (point_cost r 0 b) (point_cost r (a : K) b)))).trans_eq ?_)
  ring

/-- The rank-one vector uses the natural character values at the marked points. -/
inductive MovingState : ℕ → (Kˣ → ℝ) → ℝ → Prop
  | rankOne (y : Kˣ) (i j : Bool) {v : Kˣ → ℝ} {ε : ℝ}
      (h : torusL2 (v - maskVal K i j * transKummerVec K y) ≤ ε) :
      MovingState 1 v ε
  | rankGeTwo {S : Finset K} {F : WeilSheaf K 2 (puncturedAffineLine K S)}
      {r : ℕ} {v : Kˣ → ℝ} {ε : ℝ} (hr : 2 ≤ r) (p : MovingStage ι F r v ε) :
      MovingState r v ε

theorem rankOne_start (hq : Fintype.card K % 4 = 1) (y : Kˣ) :
    MovingState ι 1 (prepCol U y) (1 / q) := by
  apply MovingState.rankOne y false false
  rw [torusL2_sub_comm, show maskVal K false false = 1 by ext; simp [maskVal], one_mul]
  exact torusL2_transKummerVec_sub_le hq y

theorem rankOne_dilation_return (hq : Fintype.card K % 4 = 1) (y : Kˣ) :
    MovingState ι 2 (prepCol (Q) y) (3 / q) ∧
    MovingState ι 1 (prepCol (U * (Q)) y) (3 / q) :=
  ⟨.rankGeTwo le_rfl (initialColumn_stage ι hq y),
    .rankOne y true false (conf_return_l2 hq y)⟩

theorem MovingConferenceChain.toState {ψ : AddChar K E} {hq : Fintype.card K % 4 = 1}
    {hψ : ψ ≠ 1} {A : LisseOnDenseOpen K 2} {S₀ S : Finset K}
    {h₀ : Set.range (puncturedAffineLineIncl K S₀) ⊆ Set.range A.j}
    {r₀ r : ℕ} {gs : List (List DetLetter)} {F : WeilSheaf K 2 (puncturedAffineLine K S)}
    {δ ε : ℝ} {v : Kˣ → ℝ} (c : MovingConferenceChain ι hq hψ A S₀ h₀ r₀ gs S F r δ)
    (hr : 2 ≤ r) (h : torusL2 (movingTrace ι (columnSheaf A S₀ h₀) - v) ≤ ε) :
    MovingState ι r (evalOpenPath K hq (chainPath gs) *ᵥ v) (ε + δ) :=
  .rankGeTwo hr (F := F)
    ⟨c.profile.geom, c.profile.pure, c.profile.rank, c.l2_error_le h⟩

private lemma affine_state (r : Bool) (a b : Kˣ) {v : Kˣ → ℝ} {ε : ℝ}
    (h : torusL2 (affineTrace ι r a b - v) ≤ ε) : MovingState ι 2 v ε := by
  let S : Finset K := if r then {1, 1 - (a : K)} else {0, (a : K)}
  let A := affineColumn ι r a b
  have hc : Set.range (puncturedAffineLineIncl K S) ⊆ Set.range A.j := by
    rw [range_puncturedAffineLineIncl]
    cases r
    · exact (range_dilateDatum_legendre a _ _).symm.subset
    · exact (reflectedSeed_range ι a b).symm.subset
  obtain ⟨_, hg, hw, hr⟩ := affineColumn_properties ι r a b
  apply MovingState.rankGeTwo le_rfl (F := columnSheaf A S hc)
  apply movingStage_of_datum ι A S hc hg hw hr
  have ht : movingTrace ι (columnSheaf A S hc) = affineTrace ι r a b := by
    funext x
    have he : (x : K) ∈ S ↔ columnCoord r (x : K) = 0 ∨ columnCoord r (x : K) = a := by
      cases r
      · simp [S, columnCoord]
      · simp only [S, columnCoord, ite_true, Finset.mem_insert, Finset.mem_singleton,
          sub_eq_zero, eq_comm (a := (1 : K)) (b := (x : K))]
        apply or_congr_right
        rw [eq_sub_iff_add_eq, sub_eq_iff_eq_add, add_comm, eq_comm]
    rw [movingTrace, h_raw, affineTrace]
    by_cases hx : (x : K) ∈ S
    · rw [dite_eq_right (not_not.mpr hx), ite_eq_left (he.mp hx)]
    rw [dite_eq_left hx, ite_eq_right (mt he.mpr hx), one_mul, columnSheaf_trace]
    rfl
  rwa [ht]


def reflectUnit (y : Kˣ) (hy : y ≠ 1) : Kˣ :=
  Units.mk0 (1 - (y : K)) (sub_ne_zero.mpr fun h ↦ hy (Units.ext h.symm))

local notation "M" => confTorusOp K * maskMat K false true * confTorusOp K

omit [Fact (ringChar K ≠ 2)] in
theorem d1_missing_term (hq : Fintype.card K % 4 = 1) (y : Kˣ) (hy : y ≠ 1) (x : Kˣ) :
    completedColumn true (reflectUnit y hy) (reflectUnit y hy) x - prepCol (M) y x =
      Real.sqrt N / q * (χ x * χ y) := by
  rw [completedColumn, prepCol, U_d1_U_apply hq x y hy]
  simp only [columnCoord, ite_true, reflectUnit, Units.val_mk0]
  ring

omit [Fact (ringChar K ≠ 2)] in
theorem d1_missing_norm (hq : Fintype.card K % 4 = 1) (y : Kˣ) (hy : y ≠ 1) :
    torusL2 (completedColumn true (reflectUnit y hy) (reflectUnit y hy) - prepCol (M) y) =
      Real.sqrt N / q := by
  have hs (x : Kˣ) : (χ x) ^ 2 = 1 := by
    rw [sq]
    exact quadraticChar_mul_self_unit _ x.ne_zero
  rw [torusL2, torusL2Sq]
  simp only [Pi.sub_apply, d1_missing_term hq y hy, mul_pow, hs, mul_one,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul,
    Real.sqrt_sq (by positivity)]

/-- The uncorrected error has a matching lower bound because the deleted term
survives column normalization. -/
theorem d1_column_bounds (hq : Fintype.card K % 4 = 1) (y : Kˣ) (hy : y ≠ 1) :
    let a := reflectUnit y hy
    let e := torusL2 (affineTrace ι true a a - prepCol (M) y)
    Real.sqrt N / q - 4 / q ≤ e ∧ e ≤ 4 / q + Real.sqrt N / q := by
  let a := reflectUnit y hy
  let f := affineTrace ι true a a
  let c := completedColumn true a a
  let v := prepCol (M) y
  have h : torusL2 (f - c) ≤ 4 / q := affineTrace_completed ι hq _ _ _
  have he : torusL2 (c - v) = Real.sqrt N / q := d1_missing_norm hq y hy
  have hl := torusL2_add_le (c - f) (f - v)
  have hu := torusL2_add_le (f - c) (c - v)
  rw [sub_add_sub_cancel, torusL2_sub_comm c f, he] at hl
  rw [sub_add_sub_cancel, he] at hu
  exact ⟨by change _ ≤ torusL2 (f - v); linarith, hu.trans (by gcongr)⟩

theorem rankOne_d1 (hq : Fintype.card K % 4 = 1) (y : Kˣ) (hy : y ≠ 1) :
    MovingState ι 2 (prepCol (M) y) (4 / q + Real.sqrt N / q) :=
  affine_state ι true (reflectUnit y hy) (reflectUnit y hy) (d1_column_bounds ι hq y hy).2

theorem rankOne_inversion (hq : Fintype.card K % 4 = 1) (y : Kˣ) :
    MovingState ι 2 (prepCol (U * J * U) y) (4 / q) := by
  have he : prepCol (U * J * U) y = completedColumn false y⁻¹ 1 := by
    funext x
    rw [prepCol, inversion_kernel hq, completedColumn]
    simp [columnCoord, Units.val_inv_eq_inv_val]
  rw [he]
  exact affine_state ι _ _ _ (affineTrace_completed ι hq _ _ _)

private lemma cycle_state (hq : Fintype.card K % 4 = 1) (r : Bool) (a : Kˣ)
    (v : Kˣ → ℝ) (e : Kˣ → ℝ) (he : ∀ x, |e x| ≤ 1)
    (hv : ∀ x, v x = completedColumn r a 1 x - Real.sqrt N / q * e x) :
    MovingState ι 2 v (4 / q + Real.sqrt N / q) := by
  apply affine_state ι r a 1
  rw [← sub_add_sub_cancel _ (completedColumn r a 1) v]
  refine (torusL2_add_le _ _).trans (add_le_add (affineTrace_completed ι hq _ _ _) ?_)
  apply torusL2_le_of_abs_le
  intro x
  rw [Pi.sub_apply, hv, sub_sub_cancel, abs_mul, abs_of_nonneg (by positivity :
    0 ≤ Real.sqrt N / q)]
  exact mul_le_of_le_one_right (by positivity) (he x)

theorem rankOne_rj (hq : Fintype.card K % 4 = 1) (y : Kˣ) :
    MovingState ι 2 (prepCol (U * permTorusMat K (permRr * permRj) * U) y)
      (4 / q + Real.sqrt N / q) := by
  apply cycle_state ι hq true y⁻¹ _ (fun x ↦ χ x * χ (1 - (y : K))) (fun _ ↦ pair_le _ _)
  intro x
  rw [prepCol, U_Rr_Rj_U_apply hq, cycle_kernel_affine hq, completedColumn]
  simp only [columnCoord, ite_true, Units.val_one, map_one, Int.cast_one,
    Units.val_inv_eq_inv_val, div_inv_eq_mul]
  ring

theorem rankOne_jr (hq : Fintype.card K % 4 = 1) (y : Kˣ) (hy : y ≠ 1) :
    MovingState ι 2 (prepCol (U * permTorusMat K (permRj * permRr) * U) y)
      (4 / q + Real.sqrt N / q) := by
  apply cycle_state ι hq false (reflectUnit y hy)⁻¹ _
    (fun x ↦ χ y * χ (1 - (x : K))) (fun _ ↦ pair_le _ _)
  intro x
  rw [prepCol, U_Rj_Rr_U_apply hq, cycle_kernel_affine hq, completedColumn]
  simp only [columnCoord, Bool.false_eq_true, ite_false, Units.val_one, map_one, Int.cast_one,
    Units.val_inv_eq_inv_val, div_inv_eq_mul, reflectUnit, Units.val_mk0]
  rw [mul_comm (1 - (y : K)) (x : K)]
  ring


omit [Fact (ringChar K ≠ 2)] in
theorem inversion_product (hq : Fintype.card K % 4 = 1) :
    U * J * U = (Q) * D * J := by
  rw [Matrix.mul_assoc, permRj_conf_eq hq]
  simp only [Matrix.mul_assoc]

omit [Fact (ringChar K ≠ 2)] in
theorem trivial_returns (hq : Fintype.card K % 4 = 1) :
    U * maskMat K false false * U = 1 - confRem K ∧
    U * permTorusMat K 1 * U = 1 - confRem K := by
  have h : maskMat K false false = 1 := by
    ext x y
    simp [maskMat, maskVal, Matrix.diagonal_apply, Matrix.one_apply]
  rw [h, permTorusMat_one_eq, Matrix.mul_one, confTorusOp_mul_self hq]
  exact ⟨rfl, rfl⟩

omit [Fact (ringChar K ≠ 2)] in
theorem rankOne_action (hq : Fintype.card K % 4 = 1) (A : Matrix Kˣ Kˣ ℝ) (y : Kˣ) :
    prepCol (U * A * U) y =
      U *ᵥ (A *ᵥ (Real.sqrt (N / q) • transKummerVec K y)) := by
  rw [← show prepCol U y = Real.sqrt (N / q) • transKummerVec K y from
    funext (prepCol_confTorusOp hq y), Matrix.mulVec_mulVec]
  funext x
  simp only [prepCol, Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ ↦ by ring

/-- On the marked open the rank-one state is a Klein twist of the translated character. -/
def rankOneDatum (y : Kˣ) (i j : Bool) : LisseOnDenseOpen K 2 :=
  maskedDatum {0, 1, (y : K)} (maskSet i j) (maskSet_subset_moving y i j)
    (shiftKummerOnPunctured K 2 _ y (by simp))
    (isLisse_shiftKummerOnPunctured K 2 _ y _)

theorem rankOneDatum_properties (y : Kˣ) (i j : Bool) :
    let A := rankOneDatum y i j
    A.sheaf.IsGeometricallyIrreducible ∧ A.sheaf.IsPunctuallyPureOfWeight ι 0 ∧
      ∀ z, Module.finrank E (A.sheaf.stalk z).carrier = 1 := by
  let S : Finset K := {0, 1, (y : K)}
  have hy : (y : K) ∈ S := by simp [S]
  have h := maskSet_subset_moving y i j
  exact ⟨isGeometricallyIrreducible_maskTwistOnPunctured S _ h
    (isGeometricallyIrreducible_shiftKummer K 2 S y hy),
    isPunctuallyPureOfWeight_maskTwistOnPunctured S _ h
      (isPunctuallyPureOfWeight_shiftKummerOnPunctured K 2 S y hy ι),
    fun z ↦ (finrank_stalk_maskTwistOnPunctured S _ h
      (shiftKummerOnPunctured K 2 S y hy) z).trans
        (finrank_stalk_shiftKummerOnPunctured K 2 S y hy z)⟩

theorem rankOneDatum_trace (hq : Fintype.card K % 4 = 1) (y x : Kˣ) (i j : Bool)
    (hx : (x : K) ∉ ({0, 1, (y : K)} : Finset K)) :
    (ι (lineValue (rankOneDatum y i j) x)).re = (maskVal K i j * transKummerVec K y) x := by
  unfold rankOneDatum maskedDatum
  rw [lineValue_puncturedDatum _ _ hx, map_traceFunction_maskTwistOnPunctured,
    traceFunction_shiftKummerOnPunctured, mask, prod_maskSet_eq_maskVal hq,
    Complex.re_ofReal_mul, map_intCast, Complex.intCast_re]
  rfl

def kummerStart (y : Kˣ) : WeilSheaf K 2 (puncturedAffineLine K {0, (y : K)}) :=
  shiftKummerOnPunctured K 2 _ y (by simp)

theorem kummerStart_stage (hq : Fintype.card K % 4 = 1) (y : Kˣ) :
    MovingStage ι (kummerStart y) 1 (prepCol U y) (1 / q) := by
  refine ⟨isGeometricallyIrreducible_shiftKummer K 2 _ y _,
    isPunctuallyPureOfWeight_shiftKummerOnPunctured K 2 _ y _ ι,
    finrank_stalk_shiftKummerOnPunctured K 2 _ y _, ?_⟩
  have he : movingTrace ι (kummerStart y) = transKummerVec K y := by
    funext x
    by_cases h : x = y
    · simp [movingTrace, h_raw, h, transKummerVec]
    have hx : (x : K) ∉ ({0, (y : K)} : Finset K) := by
      simp [show (x : K) ≠ y from fun e ↦ h (Units.ext e)]
    rw [movingTrace, h_raw, dite_eq_left hx, one_mul, kummerStart,
      traceFunction_shiftKummerOnPunctured, map_intCast, Complex.intCast_re]
    rfl
  rw [he]
  exact torusL2_transKummerVec_sub_le hq y

/-- Rank separation on the common open excludes both the direct and dual match. -/
theorem abs_openPathNormTrace_of_rankOne (hq : Fintype.card K % 4 = 1) (w : OpenPath)
    (Bad : Finset Kˣ) {ε B : ℝ} (hε : 0 ≤ ε) (hB : 0 ≤ B)
    (hc : ∀ y ∉ Bad, ∃ (S : Finset K) (G : WeilSheaf K 2 (puncturedAffineLine K S))
      (r : ℕ) (p : MovingStage ι G r (evalOpenPath K hq w *ᵥ prepCol U y) ε),
      let A := cutColumn (kummerStart y) (kummerStart_stage ι hq y).geom.1
        (show _ ⊆ _ ∪ S from Finset.subset_union_left)
      let H := cutColumn G p.geom.1
        (show _ ⊆ ({0, (y : K)} : Finset K) ∪ _ from Finset.subset_union_right)
      2 ≤ r ∧ ∃ (hA : A.IsLisse) (hH : H.IsLisse), movingBetti A H hA hH ≤ B) :
    |openPathNormTrace K hq w| ≤
      Bad.card * openPathNormBound w / (q - 1) +
        (openPathNormBound w * (1 / q) + (1 + 1 / q) * ε + B * Real.sqrt q / N) +
        openPathNormBound w * 2 / (q - 1) := by
  have hex : ∀ y : Kˣ, ∃ v : Kˣ → ℝ, y ∉ Bad →
      torusL2 (evalOpenPath K hq w *ᵥ prepCol U y - v) ≤ ε ∧
      |npair (movingTrace ι (kummerStart y)) v| ≤ B * Real.sqrt q / N := by
    intro y
    by_cases hy : y ∈ Bad
    · exact ⟨0, fun h ↦ absurd hy h⟩
    obtain ⟨S, G, r, p, hr, _, _, hb⟩ := hc y hy
    have u := kummerStart_stage ι hq y
    refine ⟨movingTrace ι G, fun _ ↦ ⟨by rw [torusL2_sub_comm]; exact p.approx, ?_⟩⟩
    rw [← npair_cutColumn ι u.geom.1 p.geom.1]
    obtain ⟨g₁, w₁, t₁⟩ := columnSheaf_properties _ _
      (covers_cut u.geom.1 (show _ ⊆ _ ∪ S from Finset.subset_union_left)) u.geom u.pure u.rank
    obtain ⟨g₂, w₂, t₂⟩ := columnSheaf_properties _ _
      (covers_cut p.geom.1
        (show _ ⊆ ({0, (y : K)} : Finset K) ∪ _ from Finset.subset_union_right))
      p.geom p.pure p.rank
    have hn : 1 ≠ r := by omega
    refine (abs_npair_movingTrace_le (by simp) g₁ g₂ w₁ w₂
      (moving_not_iso_of_rank_ne t₁ t₂ hn) (moving_not_iso_of_rank_ne t₁
        (fun z ↦ (finrankStalk_dual g₂.1 z).trans (t₂ z)) hn)).trans ?_
    gcongr
    exact hb
  choose f hf using hex
  exact abs_openPathNormTrace_le_of_sheaf_columns hq w (gramDefect_confTorusOp hq)
    Bad (fun y ↦ movingTrace ι (kummerStart y)) f (by positivity) hε (by positivity)
    (fun y _ ↦ by rw [torusL2_sub_comm]; exact (kummerStart_stage ι hq y).approx)
    (fun y hy ↦ (hf y hy).1) (fun y hy ↦ (hf y hy).2)


theorem d1_open (y : Kˣ) (hy : y ≠ 1) :
    let a := reflectUnit y hy
    Set.range (affineColumn ι true a a).j =
      (puncturedAffineLineOpen K {1, (y : K)} : Set (affineLine K)) := by
  let a := reflectUnit y hy
  change Set.range (reflectedSeed ι a a).j = _
  rw [reflectedSeed_range, show 1 - (a : K) = y from sub_sub_cancel _ _]

omit [Fact (ringChar K ≠ 2)] in
theorem cycle_bounds (hq : Fintype.card K % 4 = 1) (x y : Kˣ) :
    |(U * permTorusMat K (permRr * permRj) * U) x y| ≤ 2 / Real.sqrt q + 1 / q ∧
    |(U * permTorusMat K (permRj * permRr) * U) x y| ≤ 2 / Real.sqrt q + 1 / q := by
  rw [U_Rr_Rj_U_apply hq, U_Rj_Rr_U_apply hq]
  exact ⟨abs_cycleKernel_le hq x y, abs_cycleKernel_le hq y x⟩

omit [Fact (ringChar K ≠ 2)] in
theorem jr_exception (hq : Fintype.card K % 4 = 1) (x : Kˣ) :
    (U * permTorusMat K (permRj * permRr) * U) x 1 =
      q⁻¹ * (-1 - χ (1 - (x : K))) := by
  rw [U_Rj_Rr_U_apply hq, cycle_kernel_affine hq]
  simp [cubic_origin hq]

omit [Fact (ringChar K ≠ 2)] in
theorem quartic_column_le (hq : Fintype.card K % 4 = 1) (y : Kˣ) :
    torusL2 (fun x ↦ (U * maskMat K true true * U) x y) ≤ 3 / Real.sqrt q :=
  torusL2_le_of_abs_le fun x ↦ (quartic_transition hq x y).2

variable {ι}

theorem MovingState.transfer {r : ℕ} {s v : Kˣ → ℝ} {ε δ : ℝ}
    (p : MovingState ι r s ε) (h : torusL2 (s - v) ≤ δ) :
    MovingState ι r v (ε + δ) := by
  cases p with
  | rankOne y i j hp =>
    apply MovingState.rankOne y i j
    rw [torusL2_sub_comm] at h
    rw [← sub_add_sub_cancel _ s _, add_comm ε]
    exact (torusL2_add_le _ _).trans (add_le_add h hp)
  | @rankGeTwo S F r _ _ hr hp =>
    apply MovingState.rankGeTwo hr (F := F)
    refine ⟨hp.geom, hp.pure, hp.rank, ?_⟩
    rw [← sub_add_sub_cancel _ s v]
    exact (torusL2_add_le _ _).trans (add_le_add hp.approx h)

/-- Apply any of the prepared transitions directly to the unscaled Kummer vector. -/
theorem MovingState.onKummer (hq : Fintype.card K % 4 = 1) {A : Matrix Kˣ Kˣ ℝ}
    (hA : Quartet.matOpNormLe A 1) {y : Kˣ} {r : ℕ} {ε : ℝ}
    (p : MovingState ι r (prepCol (U * A * U) y) ε) :
    MovingState ι r (U *ᵥ (A *ᵥ transKummerVec K y)) (ε + 1 / q) := by
  apply p.transfer
  rw [rankOne_action hq, ← Matrix.mulVec_sub, ← Matrix.mulVec_sub]
  have h := torusL2_transKummerVec_sub_le hq y
  rw [torusL2_sub_comm, show prepCol U y = Real.sqrt (N / q) • transKummerVec K y from
    funext (prepCol_confTorusOp hq y)] at h
  refine (torusL2_mulVec_le (matOpNormLe_confTorusOp hq) _).trans ?_
  rw [one_mul]
  exact (torusL2_mulVec_le hA _).trans (by rwa [one_mul])

variable (ι)

/-- The remaining permutations after the two delta cases and the reflected
inversion case land in rank two on every good column. -/
theorem rankOne_permutation (hq : Fintype.card K % 4 = 1) (π : Equiv.Perm (Fin 3))
    (h₀ : π ≠ 1) (hr : π ≠ permRr) (hx : π ≠ permRx) (y : Kˣ) (hy : y ≠ 1) :
    MovingState ι 2 (U *ᵥ (permTorusMat K π *ᵥ transKummerVec K y))
      ((if π = permRj then 4 / q else 4 / q + Real.sqrt N / q) + 1 / q) := by
  apply MovingState.onKummer hq (matOpNormLe_permTorusMat K π)
  rcases Row5AllSingleUClosed.perm_cases π with h | h | h | h | h | h
  · exact (h₀ h).elim
  · rw [h, ite_eq_left rfl]
    exact rankOne_inversion ι hq y
  · exact (hr h).elim
  · rw [h, ite_eq_right (show permRj * permRr ≠ permRj by decide)]
    exact rankOne_jr ι hq y hy
  · rw [h, ite_eq_right (show permRr * permRj ≠ permRj by decide)]
    exact rankOne_rj ι hq y
  · exact (hx h).elim

theorem rankOne_masks (hq : Fintype.card K % 4 = 1) (y : Kˣ) (hy : y ≠ 1) :
    MovingState ι 2 (U *ᵥ (D *ᵥ transKummerVec K y)) (3 / q + 1 / q) ∧
    MovingState ι 2 (U *ᵥ (maskMat K false true *ᵥ transKummerVec K y))
      (4 / q + Real.sqrt N / q + 1 / q) :=
  ⟨(rankOne_dilation_return ι hq y).1.onKummer hq (matOpNormLe_maskMat K true false),
    (rankOne_d1 ι hq y hy).onKummer hq (matOpNormLe_maskMat K false true)⟩

/-- The no-mask return also holds when the input is the rank-two trace itself. -/
theorem rankTwo_trace_return (hq : Fintype.card K % 4 = 1) (y : Kˣ) :
    MovingState ι 1 (U *ᵥ movingTrace ι (initialColumn ι y)) (3 / q + 3 / q) := by
  apply (rankOne_dilation_return ι hq y).2.transfer
  have he : prepCol (U * (Q)) y = U *ᵥ prepCol (Q) y := by
    funext x
    rw [prepCol, Matrix.mul_apply, Finset.mul_sum, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun z _ ↦ by rw [prepCol]; ring
  rw [he, torusL2_sub_comm, ← Matrix.mulVec_sub]
  refine (torusL2_mulVec_le (matOpNormLe_confTorusOp hq) _).trans ?_
  rw [one_mul]
  exact (initialColumn_stage ι hq y).approx

end Paley.Arithmetic.AppendixAColumnL2
