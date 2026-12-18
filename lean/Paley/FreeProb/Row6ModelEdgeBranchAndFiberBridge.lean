/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.Row6AmalgArithmeticBridge
public import Paley.FreeProb.Row5SineSpaceModel
public import Paley.Tree.BranchTest
public import Paley.Tree.RootFiberTest
public import Paley.Tree.ConcreteBranchWiring
public import Paley.Tree.FreeProductRealization
public import Paley.FreeProb.Row6FromOpenWordOnly
public import Paley.FreeProb.Row5FromMellinOnlyOpenWord
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Data.List.TakeWhile

/-!
# The Row 6 operator on the amalgamated Hilbert space

We work on the full space and extend corner operators by zero on the orthogonal complement.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.FreeProb.Row6ModelEdgeBranchAndFiberBridge

open Row5SineSpaceModel Row5AmalgFreeProduct Row5ModelRealization
open Rows6And8And10ChartBridge Row6AmalgArithmeticBridge Row5FromMellinOnlyOpenWord
open scoped RealInnerProductSpace

local notation "H" => Row5Hilbert
local notation "Op" => H →L[ℝ] H

/-- Forget the subalgebra membership proof. -/
def reprOp : Row5AmalgAlg →ₐ[ℝ] (Op) := row5AmalgAlg.val

/-- Orthogonal projection onto the sign corner. -/
def row6P : Op := reprOp row6ModelP

/-- The full-space extension of the compressed operator. -/
def row6T : Op := reprOp row6ModelOp

/-- The symbol before compression, with the shared coordinate on the Mellin side. -/
def row6Symbol : MelAlg :=
  row5ScaleA row6B • melBaseEmbed baseT₂ + row6Lam • melBaseEmbed baseCoord +
    row5ScaleY row6B • melPhi10

theorem row6P_eq : row6P = piA quartetSymModel.projection := rfl

theorem row6P_sq : row6P * row6P = row6P :=
  (map_mul reprOp _ _).symm.trans (congrArg reprOp row6ModelP_mul_self)

theorem row6P_adjoint : row6P.adjoint = row6P := by
  have h : symAdj quartetSymModel.projection = quartetSymModel.projection :=
    Subtype.ext ((symOp_iff_adjoint_eq quartetP).mp quartetP_symm)
  exact (piAOp_adjoint _).trans (congrArg piAOp h)

theorem row6T_eq : row6T = row6P * piS row6Symbol * row6P := by
  have h : row6ModelOp = row6ModelP * row5AmalgSMap row6Symbol * row6ModelP := by
    rw [row6ModelOp_eq]
    simp only [quartetSymPT2P, row5AmalgU, row6Symbol, map_mul, map_add, map_smul,
      row5AmalgL_baseEmbed_eq_SMap, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    rfl
  rw [row6T, h, map_mul, map_mul]
  rfl

theorem row6T_adjoint : row6T.adjoint = row6T := by
  have adj (x y : Op) : (x * y).adjoint = y.adjoint * x.adjoint :=
    ContinuousLinearMap.adjoint_comp _ _
  rw [row6T_eq, adj, adj,
    row6P_adjoint, show (piS row6Symbol).adjoint = piS row6Symbol from piSOp_adjoint _,
    mul_assoc]

theorem row6Trace_eq (x : Row5AmalgAlg) :
    amalgTrace x = ⟪row5Vac, reprOp x row5Vac⟫ := row5Amalg_state_eq_vac x

theorem row6_first_moment : 6 * amalgTrace row6ModelOp = 0 := by
  have hm : melExpect melPhi10 = 0 := by
    rw [← melPhi_one_zero]
    exact melExpect_melPhi_of_ne (by decide)
  have hx : quartetTau baseCoord = 0 := quartetTau_chebT_succ 0
  have hy : quartetTau baseT₂ = 0 := chebT_two ▸ quartetTau_chebT_succ 1
  have he := quartetSymE_P_chebT_P 1
  simp only [chebT, one_ne_zero, ite_false, ite_true] at he
  rw [row6ModelOp_eq, mul_smul_comm, smul_mul_assoc, amalgTrace_apply]
  rw [map_add row5AmalgC, map_add row5AmalgC, map_smul row5AmalgC, map_smul row5AmalgC,
    map_smul row5AmalgC, row5AmalgC_L,
    row5AmalgC_bimod, row5AmalgC_bimod, row5AmalgC_L, row5AmalgPhi10, row5AmalgC_SMap,
    hm, map_zero, mul_zero, zero_mul]
  rw [map_add quartetSymModel.E, map_add quartetSymModel.E, map_smul quartetSymModel.E,
    map_smul quartetSymModel.E, map_smul quartetSymModel.E, quartetSymE_PT2P, he, map_zero]
  simp only [map_add, map_smul, hx, hy, smul_zero, add_zero, mul_zero]

theorem row6Symbol_norm : ‖row6Symbol‖ ≤ row6Radius := by
  refine (ContinuousMap.norm_le _ (signRadius_nonneg _ _ _ _)).mpr fun p => ?_
  let s := p.1.val
  have hs : -1 ≤ s ∧ s ≤ 1 := p.1.property
  have h₀ : -2 ≤ p.2.1.val ∧ p.2.1.val ≤ 2 := p.2.1.property
  have h₁ : -2 ≤ p.2.2.val ∧ p.2.2.val ≤ 2 := p.2.2.property
  change ‖row5ScaleA row6B * (2 * s ^ 2 - 1) + row6Lam * s +
    row5ScaleY row6B * (1 / 4 * (p.2.1.val + p.2.2.val))‖ ≤ _
  rw [Real.norm_eq_abs, abs_le]
  norm_num [row6Radius, signRadius, QuartetFreeMoments.signOpRadius, row5ScaleA,
    row5ScaleY, row6B, row6Lam]
  constructor <;> nlinarith [sq_nonneg s, mul_nonneg (sub_nonneg.mpr hs.2)
    (sub_nonneg.mpr hs.1)]

private theorem proj_inner (x y : H) : ⟪row6P x, y⟫ = ⟪x, row6P y⟫ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, row6P_adjoint]

private theorem proj_sq (x : H) : row6P (row6P x) = row6P x :=
  DFunLike.congr_fun row6P_sq x

private theorem proj_le (x : H) : ‖row6P x‖ ≤ ‖x‖ := by
  have h := real_inner_le_norm (row6P x) x
  have he : ‖row6P x‖ ^ 2 = ⟪row6P x, x⟫ := by
    rw [← real_inner_self_eq_norm_sq, proj_inner, proj_sq, proj_inner]
  nlinarith [norm_nonneg x, norm_nonneg (row6P x)]

private theorem corner_inner (x : H) : ⟪x, row6T x⟫ = ⟪row6P x, row6T (row6P x)⟫ := by
  simp only [row6T_eq, mul_apply_eq_comp, proj_sq, proj_inner]

theorem row6_lower_bound (x : H) : -row6Radius * ‖x‖ ^ 2 ≤ ⟪x, row6T x⟫ := by
  have hr : 0 ≤ row6Radius := signRadius_nonneg _ _ _ _
  have h : ‖row6T x‖ ≤ row6Radius * ‖x‖ := by
    simp only [row6T_eq, mul_apply_eq_comp]
    refine (proj_le _).trans (((piS row6Symbol).le_opNorm _).trans ?_)
    rw [norm_piS_eq]
    exact mul_le_mul row6Symbol_norm (proj_le x) (norm_nonneg _) hr
  have ha := (abs_real_inner_le_norm x (row6T x)).trans
    (mul_le_mul_of_nonneg_left h (norm_nonneg x))
  linarith [(abs_le.mp ha).1]

private theorem norm_from_form {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (T : E →L[ℝ] E) (hT : T.adjoint = T) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ x, |⟪x, T x⟫| ≤ c * ‖x‖ ^ 2) : ‖T‖ ≤ c := by
  have hs : T.IsSymmetric := by
    intro x y
    exact ((symOp_iff_adjoint_eq T).mpr hT) x y
  rw [T.norm_eq_iSup_rayleighQuotient hs]
  refine ciSup_le fun x => ?_
  change |⟪T x, x⟫ / ‖x‖ ^ 2| ≤ c
  rw [abs_div, abs_sq, real_inner_comm]
  by_cases hx : x = 0
  · simpa [hx] using hc
  exact (div_le_iff₀ (by positivity : 0 < ‖x‖ ^ 2)).mpr (h x)

private def shifted : Op := row6Radius • row6P + row6T

private theorem shifted_norm (upper : ∀ x : H, row6P x = x →
    ⟪x, row6T x⟫ ≤ row6Edge * ‖x‖ ^ 2) : ‖shifted‖ ≤ row6Radius + row6Edge := by
  have hc : 0 ≤ row6Radius + row6Edge :=
    add_nonneg (signRadius_nonneg _ _ _ _) (by norm_num)
  refine norm_from_form shifted ?_ _ hc fun x => ?_
  · rw [shifted, map_add, map_smul, row6P_adjoint, row6T_adjoint]
  have he : ⟪x, row6P x⟫ = ‖row6P x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, proj_inner, proj_sq]
  rw [shifted, add_apply, smul_apply,
    inner_add_right, real_inner_smul_right, he, corner_inner]
  have hl := row6_lower_bound (row6P x)
  rw [abs_of_nonneg (by linarith)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (proj_le x) 2) hc)
  linarith [upper (row6P x) (proj_sq x)]

private theorem shifted_support : row6P * shifted = shifted ∧ shifted * row6P = shifted := by
  simp only [shifted, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, row6P_sq]
  rw [row6T, row6P, ← map_mul, ← map_mul, row6ModelP_mul_row6ModelOp,
    row6ModelOp_mul_row6ModelP, and_self]

/-- The projected vacuum has squared length one sixth. -/
theorem row6Vac_norm_sq : ‖row6P row5Vac‖ ^ 2 = 1 / 6 := by
  rw [← real_inner_self_eq_norm_sq, proj_inner, proj_sq, row6P, ← row6Trace_eq,
    amalgTrace_row6ModelP]

private theorem shifted_state {k : ℕ} (hk : 1 ≤ k) :
    amalgTrace ((row6Radius • row6ModelP + row6ModelOp) ^ k) =
      ⟪row6P row5Vac, (shifted ^ k) (row6P row5Vac)⟫ := by
  rw [row6Trace_eq, map_pow, map_add, map_smul, proj_inner, ← mul_apply_eq_comp,
    ← mul_apply_eq_comp]
  change ⟪row5Vac, (shifted ^ k) row5Vac⟫ =
    ⟪row5Vac, (row6P * (shifted ^ k * row6P)) row5Vac⟫
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [pow_succ, mul_assoc, shifted_support.2, ← pow_succ, pow_succ', ← mul_assoc,
    shifted_support.1]

/-- An upper form bound on the range of the projection suffices for every positive moment. -/
theorem row6ModelEdgeStmt_of_op_upper_bound
    (upper : ∀ x : H, row6P x = x → ⟪x, row6T x⟫ ≤ row6Edge * ‖x‖ ^ 2) :
    Row6ModelEdgeStmt := by
  intro k hk
  rw [shifted_state hk]
  let v := row6P row5Vac
  have h := ((shifted ^ k).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right ((norm_pow_le' shifted hk).trans
      (pow_le_pow_left₀ (norm_nonneg _) (shifted_norm upper) k)) (norm_nonneg v))
  calc
    _ ≤ 6 * (‖v‖ * ((row6Radius + row6Edge) ^ k * ‖v‖)) :=
      mul_le_mul_of_nonneg_left ((real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left h (norm_nonneg v))) (by norm_num)
    _ = (row6Radius + row6Edge) ^ k := by
      have hv : ‖v‖ ^ 2 = 1 / 6 := row6Vac_norm_sq
      linear_combination 6 * (row6Radius + row6Edge) ^ k * hv

/-- The arithmetic comparison already derives the Mellin marginals from cancellation. -/
theorem cliqueBound_c68030_of_mellinOnly_and_op_upper_bound
    (hmel : MellinOnlyOpenWordCancellationStmt)
    (upper : ∀ x : H, row6P x = x → ⟪x, row6T x⟫ ≤ row6Edge * ‖x‖ ^ 2) :
    paleyCliqueConst < ((68030 / 100000 : ℝ) : EReal) :=
  paleyCliqueConst_lt_68030_of_mellinOnly_openWord_and_modelEdge hmel
    (row6ModelEdgeStmt_of_op_upper_bound upper)

/-- A form on finite linear combinations of alternating words suffices. -/
theorem row6ModelEdgeStmt_of_alternating_form
    (h : ∀ u : AltVec, let v := lambdaA quartetSymModel.projection u
      pairV v (lambdaS row6Symbol v) ≤ row6Edge * pairV v v) : Row6ModelEdgeStmt := by
  have aux (x : H) : ⟪row6P x, piS row6Symbol (row6P x)⟫ ≤
      row6Edge * ⟪row6P x, row6P x⟫ := by
    refine dense_vecH.induction_on x (isClosed_le (by fun_prop) (by fun_prop)) fun u => ?_
    change ⟪piAOp _ (vecH u), piSOp _ (piAOp _ (vecH u))⟫ ≤
      row6Edge * ⟪piAOp _ (vecH u), piAOp _ (vecH u)⟫
    rw [piAOp_vecH, piSOp_vecH, inner_vecH, inner_vecH]
    exact h u
  apply row6ModelEdgeStmt_of_op_upper_bound
  intro x hx
  rw [row6T_eq, mul_apply_eq_comp, mul_apply_eq_comp, ← proj_inner, ← real_inner_self_eq_norm_sq]
  rw [hx]
  simpa only [hx] using aux x

open Paley.Tree Row6FromOpenWordOnly Row6FromOpenWordOnly.Cert68030 Matrix

/-! ## Finite matrices for the degree-twenty tests -/

local notation "Word" => List (Fin 4)

/-- Entry of the tree kernel between two words separated by a translation. -/
def pathEntry (a b shift : Word) : ℝ :=
  let w := (treeStrip a (rightMulList rootWord (shift ++ b))).val
  if twoColors w ∧ w.length ≤ 20 then (coeff w.length : ℝ) else 0

def stiff (i j : ℕ) : ℝ := (stiffTable i j : ℝ) / 10 ^ 12

def weight (x y : FreeFourInv) : ℝ :=
  let w := (treeStrip x.val y).val
  if twoColors w ∧ w.length ≤ 20 then (coeff w.length : ℝ) else 0

def off (x y : FreeFourInv) : ℝ :=
  if x.val.head? = none ∨ x.val.head? ≠ y.val.head? then weight x y else 0

local notation "TestVec" => FreeFourInv →₀ ℝ

/-- The uncut degree-twenty form. -/
def treeForm (v : TestVec) : ℝ :=
  ∑ x ∈ v.support, ∑ y ∈ v.support, v x * (weight x y * v y)

/-- The retained coordinates in the branch with incoming color `i`. -/
def retained (i : Fin 4) (s : Fin 58) : FreeFourInv :=
  altWord (branchColor_ne i ⟨(s.val - 1) % 3, by omega⟩) ((s.val + 2) / 3)

theorem retained_range (i : Fin 4) :
    Set.range (retained i) = {w | isRetained i 20 w} := by
  ext w
  constructor
  · rintro ⟨s, rfl⟩
    by_cases hs : s.val = 0
    · obtain rfl : s = 0 := Fin.ext hs
      exact Or.inl rfl
    · exact Or.inr ⟨_, (s.val + 2) / 3, branchColor_ne i ⟨(s.val - 1) % 3, by omega⟩,
        by omega, by omega, rfl⟩
  · rintro (rfl | ⟨j, k, hj, hk, hk', he⟩)
    · exact ⟨0, rfl⟩
    have hex : ∀ a b : Fin 4, b ≠ a → ∃ c, branchColor a c = b := by decide +kernel
    obtain ⟨c, rfl⟩ := hex i j hj
    let s : Fin 58 := ⟨3 * (k - 1) + c.val + 1, by omega⟩
    have hd : (s.val + 2) / 3 = k := by unfold s; simp only; omega
    have hr : (⟨(s.val - 1) % 3, by omega⟩ : Fin 3) = c := by
      apply Fin.ext
      simp only [s]
      omega
    exact ⟨s, Subtype.ext (by simp only [retained, altWord, hr, hd, he])⟩

def cellWord (i : ℕ) : Word :=
  if i < 2 then List.replicate i 0 else
    let b := (i - 2) / 58
    let c : Fin 4 := ⟨2 + b % 2, by omega⟩
    let t : Fin 58 := ⟨(i - 2) % 58, by omega⟩
    List.replicate (b / 2) 0 ++ c :: (retained c t).val

/-- Nonnegative frequencies. Index 234 is the extra source coordinate. -/
def fiberCoeff (k : ℕ) : Matrix (Fin 235) (Fin 235) ℂ := .of fun i j =>
  let a := i.val
  let b' := j.val
  if b' = 234 then
    if (a = 0 ∧ k = 0) ∨ (a = 1 ∧ k = 1) then (scaleSource : ℂ) else 0
  else if a = 234 then
    if b' = 0 ∧ k = 0 then (scaleSource : ℂ) else 0
  else if k = 0 ∧ 2 ≤ a ∧ 2 ≤ b' ∧ (a - 2) / 58 = (b' - 2) / 58 then
    ↑(stiff ((a - 2) % 58) ((b' - 2) % 58) + if a = b' then (delta : ℝ) else 0)
  else if k % 2 = 0 then
    ↑(pathEntry (cellWord a) (cellWord b') (altWordList 0 1 k))
  else 0

/-- Frequencies are doubled for cell translations and unscaled for the source. -/
def fiberBand (k : ℤ) : Matrix (Fin 235) (Fin 235) ℂ :=
  if 22 < k.natAbs then 0 else
    if k < 0 then (fiberCoeff k.natAbs)ᴴ else fiberCoeff k.natAbs

/-- The scale of the average of the two semicircle coordinates. -/
def row6Beta : ℝ := 3 * row6B / 4

/-- The even moments of the average of two independent semicircle coordinates. -/
def evenMoment (j : ℕ) : ℝ :=
  row6Beta ^ (2 * j) * (Quartet.semicircleSumEvenMoment j : ℝ)

def cauchyPartial (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 60, evenMoment j / x ^ (2 * j + 1)

/-- Geometric tail estimate starting from the last retained moment. -/
def cauchyMajorant (x : ℝ) : ℝ :=
  let r := (row5ScaleY row6B / x) ^ 2
  cauchyPartial x + evenMoment 59 / x ^ 119 * r / (1 - r)

def selfEnergy (θ : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (20 + 1), (d j : ℝ) * Real.cos (j * θ)

def energyGuard : ℝ :=
  (∑ j ∈ Finset.range (20 + 1), |(d j : ℝ)| * (4 * (j : ℝ) ^ 2 + 2 * j)) /
    (8 * (448 : ℝ) ^ 2)

def sourceWeight : ℝ := 12 * (scaleSource : ℝ) ^ 2

/-- Rational coordinates on each half of the upper semicircle. -/
def nodePhase (s : ℤ) (t : ℝ) : ℂ :=
  ⟨s * ((1 - t ^ 2) / (1 + t ^ 2)), 2 * t / (1 + t ^ 2)⟩

def nodeEnergy (u : ℂ) : ℝ :=
  ∑ j ∈ Finset.range (20 + 1), (d j : ℝ) * (u ^ j).re

def nodeSymbol (u : ℂ) : Matrix (Fin 235) (Fin 235) ℂ :=
  ∑ k ∈ band 22, u ^ k • fiberBand k

/-- The scalar and matrix checks share the same sample of the Cauchy transform. -/
def fiberNode (M ε : ℝ) (u : ℂ) (g : ℝ) : Prop :=
  let x := 1 / g + (nodeEnergy u - energyGuard)
  0 < g ∧ g < cauchyPartial (21 * row6Beta / 10) ∧
  row5ScaleY row6B < x ∧ cauchyMajorant x < g ∧
  ∀ v : Fin 235 → ℂ,
    (ε + M / (8 * (448 : ℝ) ^ 2)) * cellNormSq v ≤
      (star v ⬝ᵥ (nodeSymbol u *ᵥ v)).re + sourceWeight * g * ‖v 234‖ ^ 2

private theorem phase_node {s : ℤ} (hs : s = 1 ∨ s = -1) (t : ℝ) (k : ℤ) :
    nodePhase s t ^ k = phase k (stereoTheta s t) := by
  rw [phase_eq_exp, Complex.exp_intCast_mul]
  congr 1
  have h := stereo_coordinates hs t
  exact Complex.ext (by simpa [nodePhase] using h.1.symm)
    (by simpa [nodePhase] using h.2.symm)

theorem nodeEnergy_eq {s : ℤ} (hs : s = 1 ∨ s = -1) (t : ℝ) :
    nodeEnergy (nodePhase s t) = selfEnergy (stereoTheta s t) := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← zpow_natCast, phase_node hs, phase, Complex.exp_ofReal_mul_I_re, Int.cast_natCast]

theorem nodeSymbol_eq {s : ℤ} (hs : s = 1 ∨ s = -1) (t : ℝ) :
    nodeSymbol (nodePhase s t) = Paley.Tree.symbol 22 fiberBand (stereoTheta s t) := by
  simp only [nodeSymbol, Paley.Tree.symbol, phase_node hs]

def retainedForm (i : Fin 4) (v : TestVec) : ℝ :=
  let u := fun s => v (retained i s)
  u ⬝ᵥ (stiffMat *ᵥ u)

/-- The 175 coordinates consist of the root and three attached separators. -/
def branchSet (i : Fin 4) : Finset FreeFourInv :=
  insert rootWord ((Finset.univ.filter (fun j => j ≠ i)).biUnion fun j =>
    Finset.univ.image fun s => leftMul j (retained j s))

def branchExtension (i : Fin 4) (v : ↥(branchSet i) → ℝ) : TestVec :=
  Finsupp.onFinset (branchSet i) (fun w => if h : w ∈ branchSet i then v ⟨w, h⟩ else 0)
    (fun w hw => by split at hw <;> simp_all)

def branchStepForm (i : Fin 4) (v : TestVec) : ℝ :=
  (∑ x ∈ branchSet i, ∑ y ∈ branchSet i, v x * (off x y * v y)) -
    (delta : ℝ) * v rootWord ^ 2 +
    (∑ j ∈ Finset.univ.filter (fun j => j ≠ i), retainedForm j (degree8Child i v j)) -
    retainedForm i v

/-- The two charts each use the endpoints and 447 interior nodes. -/
structure Row6BranchAndFiberCert : Prop where
  branch : ∀ i v, 0 ≤ branchStepForm i (branchExtension i v)
  constantHermitian : (fiberCoeff 0).IsHermitian
  fibers : ∃ (M ε : ℝ) (g : ℤ → ℕ → ℝ), 0 ≤ M ∧ 0 < ε ∧ g 1 448 = g (-1) 448 ∧
    (∀ i, curvatureRow 22 fiberBand i ≤ M) ∧
    ∀ s : ℤ, s = 1 ∨ s = -1 → ∀ i : ℕ, i ≤ 448 →
      fiberNode M ε (nodePhase s (i / (448 : ℝ))) (g s i)

theorem fiberBand_symm (hc : (fiberCoeff 0).IsHermitian) (k : ℤ) :
    fiberBand (-k) = (fiberBand k)ᴴ := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · simp [fiberBand, hk, not_lt.mpr hk.le, apply_ite Matrix.conjTranspose]
  · simpa [fiberBand] using hc.eq.symm
  · simp [fiberBand, hk, not_lt.mpr hk.le, apply_ite Matrix.conjTranspose]

/-- The guarded node tests imply the bordered form inequality at every angle on both charts. -/
theorem Row6BranchAndFiberCert.fiber_lower (cert : Row6BranchAndFiberCert) :
    ∃ (ε : ℝ) (g : ℤ → ℕ → ℝ), 0 < ε ∧ g 1 448 = g (-1) 448 ∧
      (∀ s : ℤ, s = 1 ∨ s = -1 → ∀ i : ℕ, i ≤ 448 →
        let x := 1 / g s i + (selfEnergy (stereoTheta s (i / (448 : ℝ))) - energyGuard)
        0 < g s i ∧ g s i < cauchyPartial (21 * row6Beta / 10) ∧
        row5ScaleY row6B < x ∧ cauchyMajorant x < g s i) ∧
      ∀ s : ℤ, s = 1 ∨ s = -1 → ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v : Fin 235 → ℂ,
        ε * cellNormSq v ≤
          (star v ⬝ᵥ (Paley.Tree.symbol 22 fiberBand (stereoTheta s t) *ᵥ v)).re +
            sourceWeight * gridInterp 448 (g s) t * ‖v 234‖ ^ 2 := by
  obtain ⟨M, ε, g, hM, hε, hj, hrow, hnode⟩ := cert.fibers
  refine ⟨ε, g, hε, hj, ?_, fun s hs t ht v => ?_⟩
  · intro s hs i hi
    obtain ⟨h₁, h₂, h₃, h₄, _⟩ := hnode s hs i hi
    rw [nodeEnergy_eq hs] at h₃ h₄
    exact ⟨h₁, h₂, h₃, h₄⟩
  exact bordered_symbol_posDef_of_affine_grid (by decide : 0 < 448)
    (fiberBand_symm cert.constantHermitian) hM hrow hs 234 sourceWeight (g s)
    (fun i hi => by rw [← nodeSymbol_eq hs]; exact (hnode s hs i hi).2.2.2.2) ht v

/-- Delete the source row and column, retaining the doubled frequency convention. -/
def cellBand (k : ℤ) : Matrix (Fin 234) (Fin 234) ℂ :=
  (fiberBand k).submatrix Fin.castSucc Fin.castSucc

theorem cellBand_support (k : ℤ) (hk : k ∉ band 22) : cellBand k = 0 := by
  simp only [band, Finset.mem_Icc] at hk
  have h : 22 < k.natAbs := by omega
  simp [cellBand, fiberBand, h]

open scoped ComplexConjugate

private theorem fiberCoeff_real (k : ℕ) (i j : Fin 235) :
    conj (fiberCoeff k i j) = fiberCoeff k i j := by
  simp only [fiberCoeff, of_apply]
  split_ifs <;> simp

private theorem cellBand_real (k : ℤ) (i j : Fin 234) :
    conj (cellBand k i j) = cellBand k i j := by
  simp only [cellBand, submatrix_apply, fiberBand]
  split_ifs <;> simp [fiberCoeff_real]

private theorem cell_curvature (i : Fin 234) :
    curvatureRow 22 cellBand i ≤ curvatureRow 22 fiberBand i.castSucc := by
  apply Finset.sum_le_sum
  intro k _
  apply mul_le_mul_of_nonneg_right _ (by unfold phaseCurvature; positivity)
  rw [Fin.sum_univ_castSucc (n := 234)]
  exact le_add_of_nonneg_right (norm_nonneg _)

private theorem cell_symbol (θ : ℝ) (i j : Fin 234) :
    Paley.Tree.symbol 22 cellBand θ i j =
      Paley.Tree.symbol 22 fiberBand θ i.castSucc j.castSucc := by
  simp only [Paley.Tree.symbol, Matrix.sum_apply, Matrix.smul_apply, cellBand, submatrix_apply]

private theorem cell_quad (θ : ℝ) (v : Fin 234 → ℂ) :
    let w : Fin 235 → ℂ := Fin.snoc v 0
    star w ⬝ᵥ (Paley.Tree.symbol 22 fiberBand θ *ᵥ w) =
      star v ⬝ᵥ (Paley.Tree.symbol 22 cellBand θ *ᵥ v) := by
  simp only [mulVec, dotProduct, Pi.star_apply, cell_symbol]
  simp only [Fin.sum_univ_castSucc (n := 234), Fin.snoc_castSucc, Fin.snoc_last, star_zero,
    mul_zero, zero_mul, add_zero]

/-- Coercivity on a whole cell follows by testing the bordered symbol at zero source. -/
theorem Row6BranchAndFiberCert.cell_lower (cert : Row6BranchAndFiberCert) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ θ : ℝ, ∀ v : Fin 234 → ℂ,
      ε * cellNormSq v ≤ (star v ⬝ᵥ (Paley.Tree.symbol 22 cellBand θ *ᵥ v)).re := by
  obtain ⟨M, ε, g, hM, hε, hj, hrow, hnode⟩ := cert.fibers
  have hsym (k : ℤ) : cellBand (-k) = (cellBand k)ᴴ := by
    rw [cellBand, fiberBand_symm cert.constantHermitian]
    rfl
  refine ⟨ε, hε, hermitian_posDef_of_grid_curvature (by decide : 0 < 448) hsym
    cellBand_real hM (fun i => (cell_curvature i).trans (hrow _)) ?_⟩
  intro s hs i hi v
  let w : Fin 235 → ℂ := Fin.snoc v 0
  have hn : cellNormSq w = cellNormSq v := by
    unfold cellNormSq
    rw [Fin.sum_univ_castSucc (n := 234)]
    simp only [w, Fin.snoc_castSucc, Fin.snoc_last, norm_zero, zero_pow (by decide : 2 ≠ 0),
      add_zero]
  have hz : w 234 = 0 := Fin.snoc_last _ _
  have h := (hnode s hs i hi).2.2.2.2 w
  rw [nodeSymbol_eq hs, hn, hz, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero,
    cell_quad _ v] at h
  exact h

/-- Parseval transfers the finite fiber checks to every finitely supported sequence. -/
theorem Row6BranchAndFiberCert.toeplitz_lower (cert : Row6BranchAndFiberCert) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u : ℤ →₀ (Fin 234 → ℂ),
      ε * (∑ x ∈ u.support, ∑ i, ‖u x i‖ ^ 2) ≤ (toeplitzQuad cellBand u).re := by
  obtain ⟨ε, hε, h⟩ := cert.cell_lower
  exact ⟨ε, hε, blockToeplitz_lower_bound_of_symbol cellBand_support (fun θ _ => h θ)⟩

/-! ## Branch induction and assembly -/

private lemma strip_inj (l : List (Fin 4)) : Function.Injective (treeStrip l) := by
  induction l with
  | nil => exact fun _ _ h => h
  | cons a l ih =>
    exact fun _ _ h => (Function.LeftInverse.injective (leftMul_invol a)) (ih h)

private lemma strip_self (x : FreeFourInv) : treeStrip x.val x = rootWord := by
  obtain ⟨l, hl⟩ := x
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [treeStrip, leftMul, ↓reduceDIte]
    exact ih _

private lemma strip_path (x : FreeFourInv) {l : List (Fin 4)} (hl : isReduced l = true) :
    treeStrip x.val (rightMulList x l) = ⟨l, hl⟩ := by
  have comm (a : Fin 4) (y : FreeFourInv) (p : List (Fin 4)) :
      leftMul a (rightMulList y p) = rightMulList (leftMul a y) p := by
    induction p generalizing y with
    | nil => rfl
    | cons b p ih => rw [rightMulList_cons, rightMulList_cons, ih, leftMul_rightMul_comm]
  have aux (p : List (Fin 4)) (y : FreeFourInv) :
      treeStrip p (rightMulList y l) = rightMulList (treeStrip p y) l := by
    induction p generalizing y with
    | nil => rfl
    | cons a p ih => rw [treeStrip, treeStrip, comm, ih]
  rw [aux, strip_self, rightMulList_root_eq hl]

private lemma alt_colors (a b : Fin 4) (k : ℕ) :
    ∀ c ∈ altWordList a b k, c = a ∨ c = b := by
  induction k generalizing a b with
  | zero => simp [altWordList]
  | succ k ih =>
    intro c hc
    rcases List.mem_cons.mp hc with h | h
    · exact Or.inl h
    · exact (ih b a c h).symm

private lemma reduced_alt {l : List (Fin 4)} (hl : isReduced l = true) {a b : Fin 4}
    (h : l.head? ≠ some b) (hc : ∀ c ∈ l, c = a ∨ c = b) :
    l = altWordList a b l.length := by
  induction l generalizing a b with
  | nil => rfl
  | cons d t ih =>
    have hd : d = a := (hc d (by simp)).resolve_right fun he => h (by simp [he])
    subst d
    have ht : t.head? ≠ some a := by
      cases t with
      | nil => simp
      | cons c t =>
        simp only [isReduced, Bool.and_eq_true, decide_eq_true_eq] at hl
        simpa using hl.1.symm
    exact congrArg (List.cons a) (ih (isReduced_tail hl) ht
      fun c hm => (hc c (List.mem_cons_of_mem _ hm)).symm)

private lemma twoColors_alt (w : FreeFourInv) (h : twoColors w.val) :
    ∃ a b : Fin 4, a ≠ b ∧ w.val = altWordList a b w.val.length := by
  obtain ⟨a, b, hab, hc⟩ := h
  by_cases hb : w.val.head? = some b
  · exact ⟨b, a, hab.symm, reduced_alt w.property
      (by rw [hb]; simpa using hab.symm) fun c hm => (hc c hm).symm⟩
  exact ⟨a, b, hab, reduced_alt w.property hb hc⟩

private lemma strip_disjoint (x y : FreeFourInv)
    (h : ∀ a, x.val.head? = some a → inBranch a y) :
    (treeStrip x.val y).val = x.val.reverse ++ y.val := by
  obtain ⟨l, hl⟩ := x
  induction l generalizing y with
  | nil => rfl
  | cons a l ih =>
    have hy := h a rfl
    have ht : ∀ b, l.head? = some b → inBranch b (leftMul a y) := by
      intro b hb
      cases l with
      | nil => contradiction
      | cons c l =>
        simp only [List.head?_cons, Option.some.injEq] at hb
        subst c
        simp only [isReduced, Bool.and_eq_true, decide_eq_true_eq] at hl
        simp [inBranch, leftMul_inBranch_head hy, hl.1]
    change (treeStrip l (leftMul a y)).val = (a :: l).reverse ++ y.val
    rw [ih _ (isReduced_tail hl) ht, leftMul_inBranch_head hy]
    simp

private lemma strip_reverse (x y : FreeFourInv) :
    (treeStrip y.val x).val = (treeStrip x.val y).val.reverse := by
  have aux (u v : FreeFourInv) (hd : ∀ a, u.val.head? = some a → inBranch a v) :
      (treeStrip v.val u).val = (treeStrip u.val v).val.reverse := by
    have hd' : ∀ a, v.val.head? = some a → inBranch a u :=
      fun a ha he => hd a he ha
    rw [strip_disjoint u v hd, strip_disjoint v u hd']
    simp
  obtain ⟨l, hl⟩ := x
  induction l generalizing y with
  | nil => exact aux _ _ (by simp)
  | cons a t ih =>
    obtain ⟨u, hu⟩ := y
    cases u with
    | nil => exact aux _ _ (by simp [inBranch])
    | cons b u =>
      by_cases hab : a = b
      · subst b
        simp only [treeStrip, leftMul, ↓reduceDIte]
        exact ih ⟨u, isReduced_tail hu⟩ (isReduced_tail hl)
      · exact aux _ _ (by simp [inBranch, Ne.symm hab])

private lemma child_mem {i j : Fin 4} {v : FreeFourInv →₀ ℝ} {w : FreeFourInv}
    (hw : w ∈ (degree8Child i v j).support) :
    inBranch j w ∧ leftMul j w ∈ v.support := by
  by_cases hj : j = i
  · simp [degree8Child, hj] at hw
  rw [Finsupp.mem_support_iff, degree8Child_apply hj] at hw
  split at hw
  · exact ⟨by assumption, Finsupp.mem_support_iff.mpr hw⟩
  · contradiction

private lemma tail_branch {j : Fin 4} {x : FreeFourInv} (hx : x.val.head? = some j) :
    inBranch j (leftMul j x) := by
  obtain ⟨l, hl⟩ := x
  cases l with
  | nil => contradiction
  | cons a t =>
    simp only [List.head?_cons, Option.some.injEq] at hx
    subst a
    cases t with
    | nil => simp [inBranch, leftMul]
    | cons b t =>
      simp only [isReduced, Bool.and_eq_true, decide_eq_true_eq] at hl
      simpa [inBranch, leftMul] using hl.1.symm

private lemma sum_child {i j : Fin 4} (hj : j ≠ i) (v : FreeFourInv →₀ ℝ)
    (f : FreeFourInv → ℝ) :
    ∑ x ∈ v.support with x.val.head? = some j, f x =
      ∑ w ∈ (degree8Child i v j).support, f (leftMul j w) := by
  symm
  apply Finset.sum_bij (fun w _ => leftMul j w)
  · intro w hw
    obtain ⟨hb, hm⟩ := child_mem hw
    exact Finset.mem_filter.mpr ⟨hm, by rw [leftMul_inBranch_head hb]; rfl⟩
  · exact fun _ _ _ _ he => Function.LeftInverse.injective (leftMul_invol j) he
  · intro x hx
    obtain ⟨hm, hh⟩ := Finset.mem_filter.mp hx
    refine ⟨leftMul j x, ?_, leftMul_invol j x⟩
    rwa [Finsupp.mem_support_iff, degree8Child_apply hj, ite_eq_left (tail_branch hh),
      leftMul_invol, ← Finsupp.mem_support_iff]
  · exact fun _ _ => rfl

private lemma sum_by_head {i : Fin 4} {v : FreeFourInv →₀ ℝ}
    (hv : ∀ w ∈ v.support, inBranch i w) (f : FreeFourInv → ℝ)
    (hf : v rootWord = 0 → f rootWord = 0) :
    ∑ x ∈ v.support, f x = f rootWord +
      ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
        ∑ x ∈ v.support with x.val.head? = some j, f x := by
  have hr : f rootWord = ∑ x ∈ v.support, if x = rootWord then f x else 0 := by
    rw [Finset.sum_ite_eq']
    split
    · rfl
    · apply hf; simpa [Finsupp.mem_support_iff] using ‹rootWord ∉ v.support›
  rw [hr]
  simp only [Finset.sum_filter (s := v.support)]
  rw [Finset.sum_comm (s := Finset.univ.filter _), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  cases he : x.val.head? with
  | none =>
    have heq : x = rootWord := Subtype.ext (List.head?_eq_none_iff.mp he)
    simp [heq]
  | some a =>
    have ha : a ≠ i := by simpa [inBranch, he] using hv _ hx
    have hn : x ≠ rootWord := fun eq => by rw [eq] at he; contradiction
    simp [hn, ha]

private lemma off_symm (x y : FreeFourInv) : off x y = off y x := by
  unfold off
  have hw : weight x y = weight y x := by
    have hr (l) : twoColors l.reverse ↔ twoColors l := by simp [twoColors]
    simp only [weight, strip_reverse x y, hr, List.length_reverse]
  rw [hw]
  by_cases h : x.val.head? = y.val.head? <;> simp [h, Ne.symm]

private lemma weight_child {j : Fin 4} {x : FreeFourInv} (hx : inBranch j x)
    (y : FreeFourInv) : weight (leftMul j x) (leftMul j y) = weight x y := by
  simp only [weight, leftMul_inBranch_head hx, treeStrip, leftMul_invol]

private lemma quad_off {i : Fin 4} {v : FreeFourInv →₀ ℝ}
    (hv : ∀ w ∈ v.support, inBranch i w) :
    treeForm v -
      ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), treeForm (degree8Child i v j) =
    ∑ x ∈ v.support, ∑ y ∈ v.support, v x * (off x y * v y) := by
  let f := fun x y => v x * (weight x y * v y)
  let g := fun x y => v x * (off x y * v y)
  let row := fun x => ∑ y ∈ v.support, (f x y - g x y)
  have hr : row rootWord = 0 := by simp [row, f, g, off, rootWord]
  rw [sub_eq_iff_eq_add, add_comm, ← sub_eq_iff_eq_add]
  change (∑ x ∈ v.support, ∑ y ∈ v.support, f x y) -
    (∑ x ∈ v.support, ∑ y ∈ v.support, g x y) = _
  simp only [← Finset.sum_sub_distrib]
  rw [sum_by_head hv row (fun _ => hr), hr, zero_add]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h := (Finset.mem_filter.mp hj).2
  rw [sum_child h]
  unfold treeForm
  refine Finset.sum_congr rfl fun x hx => ?_
  have hb := degree8Child_support hx
  have he : row (leftMul j x) =
      ∑ y ∈ v.support with y.val.head? = some j, f (leftMul j x) y := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : y.val.head? = some j
    · simp [f, g, off, leftMul_inBranch_head hb, hy]
    · simp [f, g, off, leftMul_inBranch_head hb, hy, Ne.symm hy]
  rw [he, sum_child h]
  refine Finset.sum_congr rfl fun y hy => ?_
  unfold f
  rw [weight_child hb, degree8Child_apply h, degree8Child_apply h,
    ite_eq_left hb, ite_eq_left (degree8Child_support hy)]

private theorem branch_root (i : Fin 4) : rootWord ∈ branchSet i :=
  Finset.mem_insert_self ..

private theorem branch_child {i j : Fin 4} (hj : j ≠ i) (s : Fin 58) :
    leftMul j (retained j s) ∈ branchSet i :=
  Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩,
      Finset.mem_image_of_mem _ (Finset.mem_univ s)⟩)

private theorem branch_parent (i : Fin 4) (s : Fin 58) : retained i s ∈ branchSet i := by
  have h : isRetained i 20 (retained i s) := by
    change retained i s ∈ {w | isRetained i 20 w}
    rw [← retained_range]
    exact Set.mem_range_self s
  rcases h with h | ⟨j, k, hj, hk, hk', he⟩
  · exact h.symm ▸ branch_root i
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  let w := altWord hj.symm n
  have hw : isRetained j 20 w := by
    cases n with
    | zero => exact Or.inl rfl
    | succ m => exact Or.inr ⟨i, m + 1, hj.symm, by omega, by omega, rfl⟩
  have hh : retained i s = leftMul j w := by
    have ht : inBranch j w := by
      unfold w
      cases n <;> simp [inBranch, altWord, altWordList, hj.symm]
    exact Subtype.ext (he.trans (leftMul_inBranch_head ht).symm)
  obtain ⟨u, hu⟩ := (show w ∈ Set.range (retained j) by rw [retained_range]; exact hw)
  rw [hh, ← hu]
  exact branch_child hj u

private lemma off_mem {i : Fin 4} {x y : FreeFourInv} (hx : inBranch i x)
    (hne : off x y ≠ 0) : x ∈ branchSet i := by
  cases hh : x.val.head? with
  | none =>
    have he : x = rootWord := Subtype.ext (List.head?_eq_none_iff.mp hh)
    rw [he]
    exact branch_root i
  | some j =>
    have hj : j ≠ i := by simpa [inBranch, hh] using hx
    have hy : inBranch j y := by
      intro he
      simp [off, hh, he] at hne
    have hw : weight x y ≠ 0 := by
      intro he
      simp [off, he] at hne
    have hc : twoColors (treeStrip x.val y).val ∧ (treeStrip x.val y).val.length ≤ 20 := by
      by_contra hn
      simp [weight, hn] at hw
    obtain ⟨a, b, hab, he⟩ := twoColors_alt _ hc.1
    let w := leftMul j x
    have hb : inBranch j w := tail_branch hh
    have heq : rightMulList w (altWordList a b (treeStrip x.val y).val.length) =
        leftMul j y := by
      apply strip_inj w.val
      rw [strip_path _ (isReduced_altWordList hab _)]
      apply Subtype.ext
      refine he.symm.trans ?_
      have hx' : x.val = j :: w.val := by
        rw [← leftMul_inBranch_head hb, leftMul_invol]
      rw [hx', treeStrip]
    have hr : isRetained j 20 w := altWord_cross_in_retained hab hc.2 hb (by
      rw [heq]
      simp [inBranch, leftMul_inBranch_head hy])
    obtain ⟨s, hs⟩ := (show w ∈ Set.range (retained j) by rw [retained_range]; exact hr)
    have h := branch_child hj s
    rw [hs, show leftMul j w = x from leftMul_invol j x] at h
    exact h

private theorem cross_sum (i : Fin 4) (v : TestVec) (hv : ∀ x ∈ v.support, inBranch i x) :
    (∑ x ∈ v.support, ∑ y ∈ v.support, v x * (off x y * v y)) =
      ∑ x ∈ branchSet i, ∑ y ∈ branchSet i, v x * (off x y * v y) := by
  have row (x : FreeFourInv) :
      (∑ y ∈ v.support, v x * (off x y * v y)) =
        ∑ y ∈ branchSet i, v x * (off x y * v y) := by
    apply Finset.sum_bij_ne_zero (fun y _ _ => y)
    · intro y hy hn
      apply off_mem (y := x) (hv y hy)
      intro he
      rw [off_symm] at he
      simp [he] at hn
    · exact fun _ _ _ _ _ _ h => h
    · intro y _ hn
      exact ⟨y, Finsupp.mem_support_iff.mpr (fun he => hn (by simp [he])), hn, rfl⟩
    · exact fun _ _ _ => rfl
  simp_rw [row]
  apply Finset.sum_bij_ne_zero (fun x _ _ => x)
  · intro x hx hn
    obtain ⟨y, _, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    exact off_mem (y := y) (hv x hx) (fun he => hy (by simp [he]))
  · exact fun _ _ _ _ _ _ h => h
  · intro x _ hn
    exact ⟨x, Finsupp.mem_support_iff.mpr (fun he => hn (by simp [he])), hn, rfl⟩
  · exact fun _ _ _ => rfl

private theorem branch_step (cert : Row6BranchAndFiberCert)
    (i : Fin 4) (v : TestVec) (hv : ∀ x ∈ v.support, inBranch i x) :
    (delta : ℝ) * v rootWord ^ 2 +
      (∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
        (treeForm (degree8Child i v j) - retainedForm j (degree8Child i v j))) +
      retainedForm i v ≤ treeForm v := by
  let u := branchExtension i (fun x => v x.val)
  have he (x : FreeFourInv) (hx : x ∈ branchSet i) : u x = v x := by
    simp [u, branchExtension, hx]
  have hp : retainedForm i u = retainedForm i v := by
    unfold retainedForm
    simp only [he _ (branch_parent i _)]
  have hc : (∑ j ∈ Finset.univ.filter (fun j => j ≠ i), retainedForm j (degree8Child i u j)) =
      ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), retainedForm j (degree8Child i v j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hn := (Finset.mem_filter.mp hj).2
    simp only [retainedForm, degree8Child_apply hn, he _ (branch_child hn _)]
  have hh := cert.branch i (fun x => v x.val)
  change 0 ≤ branchStepForm i u at hh
  unfold branchStepForm at hh
  rw [hp, hc, he _ (branch_root i)] at hh
  have hsum : (∑ x ∈ branchSet i, ∑ y ∈ branchSet i, u x * (off x y * u y)) =
      ∑ x ∈ branchSet i, ∑ y ∈ branchSet i, v x * (off x y * v y) := by
    refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
    rw [he x hx, he y hy]
  rw [hsum, ← cross_sum i v hv, ← quad_off hv] at hh
  rw [Finset.sum_sub_distrib]
  linarith

/-- The finite branch test controls every depth. -/
theorem Row6BranchAndFiberCert.branch_lower (cert : Row6BranchAndFiberCert)
    (i : Fin 4) (v : TestVec) (hv : ∀ w ∈ v.support, inBranch i w) :
    (delta : ℝ) * (∑ w ∈ v.support, v w ^ 2) + retainedForm i v ≤ treeForm v := by
  refine branch_depth_induction (fun _ => treeForm) retainedForm (delta : ℝ)
    (fun _ => by simp [treeForm]) (fun _ => by simp [retainedForm, dotProduct]) ?_ i v hv
  intro a u hu
  refine ⟨degree8Child a u, fun _ _ _ hw => degree8Child_support hw,
    fun _ _ _ hw => degree8Child_length hw, degree8Child_norm_split a u hu, ?_⟩
  exact branch_step cert a u hu

/-- The required identity for a labeling of the retained vertices along the spine. -/
def CellIdentity (label : FreeFourInv → ℤ × Fin 234) : Prop :=
  ∀ v : TestVec, treeForm v - (spinePieces v).sum (branchBlock fun _ => treeForm) +
    (spinePieces v).sum (retainedBlock 20 (delta : ℝ) retainedForm) =
      (toeplitzQuad cellBand (spineCells 20 label v)).re

theorem Row6BranchAndFiberCert.tree_lower (cert : Row6BranchAndFiberCert)
    {label : FreeFourInv → ℤ × Fin 234}
    (hinj : Set.InjOn label {w | inSpineCells 20 w}) (hcell : CellIdentity label) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : TestVec, c * (∑ w ∈ v.support, v w ^ 2) ≤ treeForm v := by
  obtain ⟨ε, hε, h⟩ := cert.cell_lower
  refine ⟨min (delta : ℝ) ε, lt_min (by norm_num [delta]) hε, ?_⟩
  exact tree_lower_bound_of_two_margins (Q := fun _ => treeForm) (cert.branch_lower)
    hinj cellBand_support hcell (fun θ _ => h θ)

open Paley.Tree.Realization.Packing (address address_eq_iff)

private theorem spine_empty (x : FreeFourInv) (hx : (spineAddress x).1.2 = none) :
    (spineAddress x).2 = rootWord := by
  change (x.val.dropWhile onLine).head? = none at hx
  apply Subtype.ext
  change (x.val.dropWhile onLine).tail = []
  rw [List.head?_eq_none_iff.mp hx]
  rfl

def branchSlot (a : Fin 2) (i : Fin 4) (s : Fin 58) : Fin 234 :=
  ⟨2 + (2 * a.val + i.val % 2) * 58 + s.val, by omega⟩

def cellSlot (a : Fin 2) (c : Option (Fin 4)) (u : FreeFourInv) : Fin 234 :=
  match c with
  | none => ⟨a.val, by omega⟩
  | some i =>
    branchSlot a i (Function.invFun (retained i) u)

/-- Two spine sites per cell, with two attached separators at each site. -/
def cellLabel (w : FreeFourInv) : ℤ × Fin 234 :=
  let (p, u) := spineAddress w
  let (m, a) := address p.1
  (2 * m, cellSlot a p.2 u)

private theorem slot_inj (x y : FreeFourInv) (hx : inSpineCells 20 x) (hy : inSpineCells 20 y)
    (a b : Fin 2) (he : cellSlot a (spineAddress x).1.2 (spineAddress x).2 =
      cellSlot b (spineAddress y).1.2 (spineAddress y).2) :
    a = b ∧ (spineAddress x).1.2 = (spineAddress y).1.2 ∧ (spineAddress x).2 =
      (spineAddress y).2 := by
  have hv := congrArg Fin.val he
  cases hi : (spineAddress x).1.2 with
  | none =>
    rw [hi] at hv
    cases hj : (spineAddress y).1.2 with
    | none =>
      rw [hj] at hv
      exact ⟨Fin.ext hv, rfl, (spine_empty x hi).trans (spine_empty y hj).symm⟩
    | some j =>
      rw [hj] at hv
      simp only [cellSlot, branchSlot] at hv
      omega
  | some i =>
    rw [hi] at hv
    cases hj : (spineAddress y).1.2 with
    | none =>
      rw [hj] at hv
      simp only [cellSlot, branchSlot] at hv
      omega
    | some j =>
      rw [hj] at hv
      simp only [cellSlot, branchSlot] at hv
      have hc := spineAddress_offLine x hi
      have hd := spineAddress_offLine y hj
      obtain rfl : i = j := by omega
      have hs : Function.invFun (retained i) (spineAddress x).2 =
          Function.invFun (retained i) (spineAddress y).2 := by omega
      have h₁ : (spineAddress x).2 ∈ Set.range (retained i) := by
        rw [retained_range]
        exact hx i hi
      have h₂ : (spineAddress y).2 ∈ Set.range (retained i) := by
        rw [retained_range]
        exact hy i hj
      exact ⟨by omega, rfl, (Function.invFun_eq h₁).symm.trans
        ((congrArg (retained i) hs).trans (Function.invFun_eq h₂))⟩

theorem cellLabel_inj : Set.InjOn cellLabel {w | inSpineCells 20 w} := by
  intro x hx y hy he
  have hm : 2 * (address (spineAddress x).1.1).1 =
      2 * (address (spineAddress y).1.1).1 := congrArg Prod.fst he
  obtain ⟨ha, hc, hu⟩ := slot_inj x y hx hy (address (spineAddress x).1.1).2
    (address (spineAddress y).1.1).2 (congrArg Prod.snd he)
  have hp := (address_eq_iff x y).mp (Prod.ext (by omega) ha)
  exact spineAddress_injective (Prod.ext (Prod.ext hp hc) hu)

/-! ## Combining inverse bounds on the two factors

Split a test vector according to the first letter of each reduced word. On words beginning
with a Mellin letter the deterministic inverse contributes only its conditional expectation.
On the complementary words the same holds with the roles reversed.
-/

local notation "B" => ContinuousMap Base ℝ
local notation "A" => quartetSymModel.dom

private def melPart : AltVec →ₗ[ℝ] AltVec :=
  Finsupp.lift AltVec ℝ AltMon fun w =>
    match w with
    | .consS f t => ket (.consS f t)
    | _ => 0

private def otherPart : AltVec →ₗ[ℝ] AltVec := LinearMap.id - melPart

set_option synthInstance.maxHeartbeats 100000 in
-- The subalgebra instance for the deterministic conditional expectation needs more search.
private theorem head_pair (r : A) (f : MelAlg) (g : B)
    (hr : quartetSymModel.E r = g) (hf : melExpect f = g) (u : AltVec) :
    pairV (melPart u) (lambdaA r (melPart u)) +
      pairV (otherPart u) (lambdaS f (otherPart u)) =
        pairV u (lambdaS (melBaseEmbed g) u) := by
  have h : pairV.compl₁₂ melPart ((lambdaA r).comp melPart) +
      pairV.compl₁₂ otherPart ((lambdaS f).comp otherPart) =
      pairV.compl₁₂ LinearMap.id (lambdaS (melBaseEmbed g)) := by
    apply lhom_ext_ket
    intro x
    apply lhom_ext_ket
    intro y
    have hm (w : AltMon) : melPart (ket w) =
        match w with
        | .consS a t => ket (.consS a t)
        | _ => 0 := by simp [ket, melPart]
    simp only [LinearMap.add_apply, LinearMap.compl₁₂_apply, LinearMap.comp_apply,
      otherPart, LinearMap.sub_apply, LinearMap.id_apply]
    have he : pairV (ket x) (lambdaS (melBaseEmbed g) (ket y)) =
        pairV (ket x) (lambdaA (ιA g) (ket y)) := by
      rw [pairV_symm, pairV_symm (ket x), pairV_apply, pairV_apply,
        lambdaA_iota_equiv_lambdaS_iota g y x]
    cases y with
    | consS a t =>
      rw [he]
      cases x <;> simp [hm, pairV_apply, lambdaA_ket, lambdaAMon_consS,
        EA_iota, hr, ipAltMon, centerA_iota, ipTailS_zero, EA_zero]
    | base _ | consA _ _ =>
      cases x <;> simp [hm, pairV_apply, lambdaS_ket, lambdaSMon_base, lambdaSMon_consA,
        melExpect_iota, hf, ipAltMon, centerS_iota, mulBS_val, ipTailA_zero]
  exact DFunLike.congr_fun (DFunLike.congr_fun h u) u

private theorem piS_nonneg (f : MelAlg) (hf : ∀ p, 0 ≤ f p) (x : H) :
    0 ≤ ⟪x, piS f x⟫ := by
  let a : MelAlg := ⟨fun p => Real.sqrt (f p), by fun_prop⟩
  have ha : a * a = f := by
    ext p
    exact Real.mul_self_sqrt (hf p)
  rw [← ha, map_mul, mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
    show (piS a).adjoint = piS a from piSOp_adjoint _, real_inner_self_eq_norm_sq]
  positivity

private theorem base_mono (a g : B) (ha : ∀ i, a i ≤ g i) (x : H) :
    ⟪x, piS (melBaseEmbed a) x⟫ ≤ ⟪x, piS (melBaseEmbed g) x⟫ := by
  have h := piS_nonneg (melBaseEmbed g - melBaseEmbed a) (fun p => sub_nonneg.mpr (ha p.1)) x
  rwa [map_sub, sub_apply, inner_sub_right, sub_nonneg] at h

private theorem dual_estimate (D R : Op) (x y : H)
    (hs : D.adjoint = D) (hp : ∀ v, 0 ≤ ⟪v, D v⟫)
    (hx : ⟪x, D (R y)⟫ = ⟪x, y⟫) (hy : ⟪R y, D (R y)⟫ = ⟪y, R y⟫) :
    2 * ⟪x, y⟫ ≤ ⟪x, D x⟫ + ⟪y, R y⟫ := by
  have h := hp (x - R y)
  have he : ⟪R y, D x⟫ = ⟪x, D (R y)⟫ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, hs, real_inner_comm]
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, he, hx, hy] at h
  linarith

private theorem combine_estimates (r : A) (f : MelAlg) (g l : B) (x : H) (a b : ℝ)
    (hr : ∀ i, quartetSymModel.E r i ≤ g i) (hf : ∀ i, melExpect f i ≤ g i)
    (hgl : g * l = 1)
    (ha : ∀ y, 2 * ⟪x, y⟫ ≤ a + ⟪y, piA r y⟫)
    (hb : ∀ y, 2 * ⟪x, y⟫ ≤ b + ⟪y, piS f y⟫) :
    ⟪x, piS (melBaseEmbed l) x⟫ ≤ a + b := by
  have h (y : H) : 2 * ⟪x, y⟫ ≤ a + b + ⟪y, piS (melBaseEmbed g) y⟫ := by
    refine dense_vecH.induction_on y (isClosed_le (by fun_prop) (by fun_prop)) fun u => ?_
    let v := vecH (melPart u)
    let w := vecH (otherPart u)
    have hsum : vecH u = v + w := by
      simp [v, w, otherPart]
    let r' := r + ιA (g - quartetSymModel.E r)
    let f' := f + melBaseEmbed (g - melExpect f)
    have hr' : quartetSymModel.E r' = g := by
      unfold r'
      rw [EA_add, EA_iota]
      abel
    have hf' : melExpect f' = g := by
      unfold f'
      rw [map_add, melExpect_iota]
      abel
    have he : ⟪v, piA r' v⟫ + ⟪w, piS f' w⟫ = ⟪vecH u, piS (melBaseEmbed g) (vecH u)⟫ := by
      change ⟪v, piAOp r' v⟫ + ⟪w, piSOp f' w⟫ = ⟪vecH u, piSOp _ (vecH u)⟫
      unfold v w
      rw [piAOp_vecH, piSOp_vecH, piSOp_vecH, inner_vecH, inner_vecH, inner_vecH]
      exact head_pair r' f' g hr' hf' u
    rw [← he, hsum, inner_add_right]
    unfold r' f'
    rw [piA_add, piA_baseEmbed_eq_piS, map_add,
      map_sub, map_sub, map_sub, map_sub, add_apply, add_apply, sub_apply, sub_apply,
      inner_add_right, inner_add_right, inner_sub_right, inner_sub_right]
    linarith [ha v, hb w, base_mono _ _ hr v, base_mono _ _ hf w]
  have ht := h (piS (melBaseEmbed l) x)
  rw [← mul_apply_eq_comp, ← map_mul, ← map_mul, hgl, map_one, map_one, one_apply_eq_self,
    real_inner_comm _ x] at ht
  rw [real_inner_comm]
  linarith

/-- Deterministic symbol before the Mellin perturbation. -/
def detSymbol : B := row5ScaleA row6B • baseT₂ + row6Lam • baseCoord

/-- The deterministic precision on the sign corner, extended by zero. -/
def detPrecision (q : B) : A :=
  quartetSymModel.projection * ιA (row6Edge • (1 : B) - detSymbol - q) *
    quartetSymModel.projection

/-- The Mellin precision, with reciprocal Cauchy bound `l`. -/
def melPrecision (q l : B) : MelAlg :=
  melBaseEmbed (l + q) - row5ScaleY row6B • melPhi10

private theorem det_nonneg (q : B)
    (hc : ∃ t : ℝ, 0 < t ∧ ‖(1 : A) - t • detPrecision q‖ ≤ 1) (v : H) :
    0 ≤ ⟪v, piA (detPrecision q) v⟫ := by
  obtain ⟨t, ht, hc⟩ := hc
  have hn : ‖piA (1 - t • detPrecision q)‖ ≤ 1 := (norm_piAOp_le _).trans hc
  have hv := (piA (1 - t • detPrecision q)).le_opNorm v
  have he := (real_inner_le_norm v _).trans (mul_le_mul_of_nonneg_left
    (hv.trans (mul_le_mul_of_nonneg_right hn (norm_nonneg v))) (norm_nonneg v))
  rw [map_sub, map_one, piA_smul, sub_apply, one_apply_eq_self, smul_apply, inner_sub_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq] at he
  exact nonneg_of_mul_nonneg_right (by nlinarith : 0 ≤ t * ⟪v, piA (detPrecision q) v⟫) ht

private theorem det_dual (q : B) (r : A)
    (hc : ∃ t : ℝ, 0 < t ∧ ‖(1 : A) - t • detPrecision q‖ ≤ 1)
    (hr : detPrecision q * r = quartetSymModel.projection)
    (hp : quartetSymModel.projection * r = r)
    (x : H) (hx : row6P x = x) (y : H) :
    2 * ⟪x, y⟫ ≤ ⟪x, piA (detPrecision q) x⟫ + ⟪y, piA r y⟫ := by
  have hs : symAdj quartetSymModel.projection = quartetSymModel.projection :=
    Subtype.ext ((symOp_iff_adjoint_eq quartetP).mp quartetP_symm)
  have hd : symAdj (detPrecision q) = detPrecision q := by
    simp only [detPrecision, symAdj_mul, symAdj_baseEmbed, hs, mul_assoc]
  have he : piA (detPrecision q) (piA r y) = row6P y := by
    rw [← mul_apply_eq_comp, ← map_mul, hr, row6P_eq]
  refine dual_estimate _ _ _ _ ((piAOp_adjoint _).trans (congrArg piAOp hd))
    (det_nonneg q hc) ?_ ?_
  · rw [he, ← proj_inner, hx]
  · rw [he, ← proj_inner, row6P_eq, ← mul_apply_eq_comp, ← map_mul, hp, real_inner_comm]

private theorem precision_sum (q l : B) (x : H) (hx : row6P x = x) :
    ⟪x, piA (detPrecision q) x⟫ + ⟪x, piS (melPrecision q l) x⟫ =
      ⟪x, piS (melBaseEmbed l) x⟫ + row6Edge * ‖x‖ ^ 2 - ⟪x, row6T x⟫ := by
  have he (T : Op) : ⟪x, (row6P * T * row6P) x⟫ = ⟪x, T x⟫ := by
    rw [mul_apply_eq_comp, mul_apply_eq_comp, ← proj_inner, hx]
  rw [detPrecision, map_mul, map_mul, piA_baseEmbed_eq_piS, ← row6P_eq, he, row6T_eq, he]
  simp only [melPrecision, detSymbol, row6Symbol, map_add, map_sub, map_smul, map_one,
    sub_apply, add_apply, smul_apply, one_apply_eq_self, inner_sub_right, inner_add_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq]
  ring

/-- Two inverse estimates in the original factor algebras give the upper edge.
The functions `g` and `l` are reciprocal. Both conditional inverse means must lie below `g`. -/
theorem row6_upper_of_factor_inverses (q g l : B) (r : A) (f : MelAlg)
    (hgl : g * l = 1)
    (hc : ∃ t : ℝ, 0 < t ∧ ‖(1 : A) - t • detPrecision q‖ ≤ 1)
    (hr : detPrecision q * r = quartetSymModel.projection)
    (hp : quartetSymModel.projection * r = r)
    (hrg : ∀ i, quartetSymModel.E r i ≤ g i)
    (hm : ∀ p, 0 ≤ melPrecision q l p)
    (hf : melPrecision q l * f = 1)
    (hfg : ∀ i, melExpect f i ≤ g i) :
    ∀ x : H, row6P x = x → ⟪x, row6T x⟫ ≤ row6Edge * ‖x‖ ^ 2 := by
  intro x hx
  have hb (y : H) : 2 * ⟪x, y⟫ ≤ ⟪x, piS (melPrecision q l) x⟫ + ⟪y, piS f y⟫ := by
    have he : piS (melPrecision q l) (piS f y) = y := by
      rw [← mul_apply_eq_comp, ← map_mul, hf, map_one, one_apply_eq_self]
    exact dual_estimate _ _ _ _ (piSOp_adjoint _) (piS_nonneg _ hm)
      (by rw [he]) (by rw [he, real_inner_comm])
  have h := combine_estimates r f g l x _ _ hrg hfg hgl (det_dual q r hc hr hp x hx) hb
  rw [precision_sum q l x hx] at h
  linarith

/-! ## The scalar inverse bound from the guarded Cauchy checks -/

private theorem beta_pos : 0 < row6Beta := by norm_num [row6Beta, row6B]

private theorem scale_eq : row5ScaleY row6B = 2 * row6Beta := by
  unfold row5ScaleY row6Beta
  ring

private theorem partial_le {x : ℝ} (hx : 2 * row6Beta < x) :
    cauchyPartial x ≤ Quartet.semicircleCauchy row6Beta x := by
  have hb := beta_pos
  have hx' : 0 < x := by linarith
  have h := hasSum_semicircleCauchy hb hx
  have hinj : Function.Injective (fun j : ℕ => 2 * j) := by
    intro i j hij
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hij
  rw [← h.tsum_eq]
  refine le_trans ?_ (h.summable.sum_le_tsum ((Finset.range 60).image (fun j => 2 * j))
    (fun i _ => div_nonneg (mul_nonneg (moment_nonneg _) (by positivity)) hx'.le))
  rw [Finset.sum_image hinj.injOn]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro j _
  rw [moment_even, evenMoment, div_pow, pow_succ]
  ring

private theorem cauchy_le {x : ℝ} (hx : row5ScaleY row6B < x) :
    Quartet.semicircleCauchy row6Beta x ≤ cauchyMajorant x := by
  rw [scale_eq] at hx
  refine (Quartet.semicircleCauchy_le_trunc beta_pos hx 59).trans_eq ?_
  unfold cauchyMajorant cauchyPartial evenMoment
  rw [scale_eq, ← mul_div_assoc]

def cauchyLimit : ℝ := Quartet.semicircleCauchy row6Beta (21 * row6Beta / 10)

private theorem limit_arg : 2 * row6Beta < 21 * row6Beta / 10 := by linarith [beta_pos]

theorem scalar_node {g e : ℝ} (hg : 0 < g) (hg' : g < cauchyPartial (21 * row6Beta / 10))
    (hx : row5ScaleY row6B < 1 / g + e) (hc : cauchyMajorant (1 / g + e) < g) :
    g ∈ Set.Ioc 0 cauchyLimit ∧ semicircleAvgRTransform row6Beta g < e := by
  have h : g ∈ Set.Ioc 0 cauchyLimit := ⟨hg, hg'.le.trans (partial_le limit_arg)⟩
  obtain ⟨ha, he⟩ := semicircleCauchy_rTransform beta_pos limit_arg h
  refine ⟨h, ?_⟩
  have hu := (cauchy_le hx).trans_lt hc
  rw [scale_eq] at hx
  by_contra! hr
  have hn := (Quartet.semicircleCauchy_strictAnti beta_pos).antitoneOn
    (Set.mem_Ioi.mpr hx) (Set.mem_Ioi.mpr ha) (add_le_add_right hr (1 / g))
  exact hu.not_ge (he.symm.le.trans hn)

private theorem interp_mem {u : ℕ → ℝ} (h : ∀ i ≤ 448, u i ∈ Set.Ioc 0 cauchyLimit)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : gridInterp 448 u t ∈ Set.Ioc 0 cauchyLimit := by
  unfold gridInterp
  split
  · exact h _ le_rfl
  next hlt =>
    have hn := mul_nonneg ht.1 (by positivity : (0 : ℝ) ≤ (448 : ℕ))
    have hi : ⌊t * (448 : ℕ)⌋₊ < 448 := (Nat.floor_lt hn).mpr (by push_cast; linarith)
    exact (convex_Ioc (0 : ℝ) cauchyLimit) (h _ hi.le) (h _ hi)
      (sub_nonneg.mpr (Nat.lt_floor_add_one _).le) (sub_nonneg.mpr (Nat.floor_le hn))
      (by ring)

def energyBase : B :=
  ⟨fun i => selfEnergy (Real.arccos i), by unfold selfEnergy; fun_prop⟩

/-- Scalar bounds along both charts for the same samples used in the bordered form. -/
def ScalarChecks (g : ℤ → ℕ → ℝ) : Prop :=
  ∀ s : ℤ, s = 1 ∨ s = -1 → ∀ i : ℕ, i ≤ 448 →
    let x := 1 / g s i + (selfEnergy (stereoTheta s (i / (448 : ℝ))) - energyGuard)
    0 < g s i ∧ g s i < cauchyPartial (21 * row6Beta / 10) ∧
    row5ScaleY row6B < x ∧ cauchyMajorant x < g s i

theorem ScalarChecks.interpolate {g : ℤ → ℕ → ℝ} (h : ScalarChecks g)
    {s : ℤ} (hs : s = 1 ∨ s = -1) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    gridInterp 448 (g s) t ∈ Set.Ioc 0 cauchyLimit ∧
    semicircleAvgRTransform row6Beta (gridInterp 448 (g s) t) ≤ selfEnergy (stereoTheta s t) := by
  have hh (i : ℕ) (hi : i ≤ 448) := scalar_node (h s hs i hi).1 (h s hs i hi).2.1
    (h s hs i hi).2.2.1 (h s hs i hi).2.2.2
  refine ⟨interp_mem (fun i hi => (hh i hi).1) ht, ?_⟩
  have he := self_energy_gt_convex_interp_of_grid (m := 20) (gVals := g) (δ := 0)
    (by decide : 0 < 448) (fun j => (d j : ℝ))
    (convexOn_semicircleAvgRTransform beta_pos limit_arg) hs
    (fun i hi => Set.Ioc_subset_Icc_self (hh i hi).1)
    (fun i hi => by rw [add_zero]; exact (hh i hi).2.le) ht
  rw [add_zero] at he
  exact he

/-- An upper bound for the deterministic inverse mean in each spine chart. -/
def ChartUpper (g : B) (samples : ℤ → ℕ → ℝ) : Prop :=
  ∀ (i : Base) (s : ℤ), s = 1 ∨ s = -1 → ∀ t ∈ Set.Icc (0 : ℝ) 1,
    Real.arccos i = stereoTheta s t → g i ≤ gridInterp 448 (samples s) t

theorem chart_cover (i : Base) :
    ∃ (s : ℤ) (t : ℝ), (s = 1 ∨ s = -1) ∧ t ∈ Set.Icc (0 : ℝ) 1 ∧
      Real.arccos i = stereoTheta s t := by
  obtain ⟨s, t, hs, ht, hc, hsin⟩ := stereo_covers_circle (Real.arccos i)
  obtain ⟨_, hs'⟩ := stereo_coordinates hs t
  have ht0 : 0 ≤ t := by
    have hsin' := Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg (x := i))
      (Real.arccos_le_pi (x := i))
    rw [← hsin, hs', le_div_iff₀ (by positivity)] at hsin'
    linarith
  have ha : Real.arccos i = stereoTheta s t := by
    have ha₀ := Real.arctan_nonneg.mpr ht0
    have ha₁ := Real.arctan_le_arctan_iff.mpr ht.2
    rw [Real.arctan_one] at ha₁
    rw [← Real.cos_arccos i.property.1 i.property.2, ← hc]
    apply Real.arccos_cos <;> unfold stereoTheta <;> split <;> linarith
  exact ⟨s, t, hs, ⟨ht0, ht.2⟩, ha⟩

theorem ScalarChecks.at_base {samples : ℤ → ℕ → ℝ} (h : ScalarChecks samples)
    {g : B} (hg : ∀ i, 0 < g i) (hu : ChartUpper g samples) (i : Base) :
    g i ∈ Set.Ioc 0 cauchyLimit ∧ semicircleAvgRTransform row6Beta (g i) ≤ energyBase i := by
  obtain ⟨s, t, hs, ht, ha⟩ := chart_cover i
  obtain ⟨hi, hr⟩ := h.interpolate hs ht
  have hle := hu i s hs t ht ha
  have hi' : g i ∈ Set.Ioc 0 cauchyLimit := ⟨hg i, hle.trans hi.2⟩
  refine ⟨hi', ?_⟩
  change _ ≤ selfEnergy (Real.arccos i)
  rw [ha]
  exact ((strictMonoOn_semicircleAvgRTransform beta_pos limit_arg).monotoneOn
    (Set.Ioc_subset_Icc_self hi') (Set.Ioc_subset_Icc_self hi) hle).trans hr

private theorem mel_value (q l : B) (p : MellinDom) :
    melPrecision q l p = l p.1 + q p.1 - row6Beta * ((p.2.1.val + p.2.2.val) / 2) := by
  change l p.1 + q p.1 - row5ScaleY row6B * (1 / 4 * (p.2.1.val + p.2.2.val)) = _
  rw [scale_eq]
  ring

private theorem mel_mean (q l : B) (f : MelAlg) (hf : melPrecision q l * f = 1)
    (i : Base) : melExpect f i = Quartet.semicircleCauchy row6Beta (l i + q i) := by
  change melExpectFun f i = _
  unfold melExpectFun Quartet.semicircleCauchy
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [Set.uIcc_of_le (by norm_num : (-2 : ℝ) ≤ 2)] at hu
  congr 1
  refine intervalIntegral.integral_congr fun v hv => ?_
  rw [Set.uIcc_of_le (by norm_num : (-2 : ℝ) ≤ 2)] at hv
  have he : melPrecision q l (i, (clamp2 u, clamp2 v)) * f (i, (clamp2 u, clamp2 v)) = 1 :=
    DFunLike.congr_fun hf _
  rw [mel_value] at he
  simp only [clamp2_val_of_mem hu, clamp2_val_of_mem hv] at he
  rw [← inv_eq_of_mul_eq_one_right he]

/-- The finite scalar tests suffice on the Mellin side once the chart upper bound holds. -/
theorem ScalarChecks.mellin_inverse {samples : ℤ → ℕ → ℝ} (h : ScalarChecks samples)
    {g : B} (hg : ∀ i, 0 < g i) (hu : ChartUpper g samples) :
    ∃ (l : B) (f : MelAlg), g * l = 1 ∧ (∀ p, 0 ≤ melPrecision energyBase l p) ∧
      melPrecision energyBase l * f = 1 ∧ ∀ i, melExpect f i ≤ g i := by
  let l : B := ⟨fun i => 1 / g i, continuous_const.div g.continuous fun i => (hg i).ne'⟩
  have ht (i : Base) : 2 * row6Beta < l i + energyBase i ∧
      Quartet.semicircleCauchy row6Beta (l i + energyBase i) ≤ g i := by
    obtain ⟨hi, he⟩ := h.at_base hg hu i
    obtain ⟨hx, hx'⟩ := semicircleCauchy_rTransform beta_pos limit_arg hi
    have hle : 1 / g i + semicircleAvgRTransform row6Beta (g i) ≤ l i + energyBase i :=
      add_le_add_right he _
    have hh := hx.trans_le hle
    exact ⟨hh, ((Quartet.semicircleCauchy_strictAnti beta_pos).antitoneOn
      (Set.mem_Ioi.mpr hx) (Set.mem_Ioi.mpr hh) hle).trans_eq hx'⟩
  have hp (p : MellinDom) : 0 < melPrecision energyBase l p := by
    rw [mel_value]
    have h₁ := p.2.1.property.2
    have h₂ := p.2.2.property.2
    have hle : (p.2.1.val + p.2.2.val) / 2 ≤ 2 := by linarith
    exact sub_pos.mpr ((mul_le_mul_of_nonneg_left hle beta_pos.le).trans_lt
      ((mul_comm _ _).trans_lt (ht p.1).1))
  let f : MelAlg := ⟨fun p => (melPrecision energyBase l p)⁻¹,
    (melPrecision energyBase l).continuous.inv₀ fun p => (hp p).ne'⟩
  have hf : melPrecision energyBase l * f = 1 := by
    ext p
    exact mul_inv_cancel₀ (hp p).ne'
  refine ⟨l, f, ?_, fun p => (hp p).le, hf, fun i => (mel_mean _ _ _ hf i).trans_le (ht i).2⟩
  ext i
  change g i * (1 / g i) = 1
  rw [one_div, mul_inv_cancel₀ (hg i).ne']

/-! ## Returning from the tree to the deterministic factor -/

open Paley.Tree.Realization (TreeH embed embed_dense embed_norm)

def treePrecision : TreeH →L[ℝ] TreeH :=
  quartetPairAvg (row6Edge • (1 : B) - detSymbol - energyBase)

theorem detPrecision_lift : (detPrecision energyBase).val = quartetLift treePrecision :=
  quartetP_mul_quartetMulBase_mul_quartetP _

private theorem lift_form (T : TreeH →L[ℝ] TreeH) (x : QuartetH) :
    ⟪x, quartetLift T x⟫ = 6 * ⟪quartetMean x, T (quartetMean x)⟫ := by
  rw [lp.inner_eq_tsum, tsum_fintype]
  simp only [quartetLift_apply, ← sum_inner]
  rw [quartetMean_apply, real_inner_smul_left]
  ring

local notation "D" => detPrecision energyBase
local notation "P" => quartetSymModel.projection

private theorem pd : P * D = D := by
  have hp : P * P = P := Subtype.ext quartetSymModel.proj
  rw [detPrecision, ← mul_assoc, ← mul_assoc, hp]

private theorem dp : D * P = D := by
  have hp : P * P = P := Subtype.ext quartetSymModel.proj
  rw [detPrecision, mul_assoc, hp]

private theorem d_symm : (D).val.adjoint = (D).val := by
  have hs : symAdj P = P := Subtype.ext ((symOp_iff_adjoint_eq quartetP).mp quartetP_symm)
  have hd : symAdj D = D := by
    simp only [detPrecision, symAdj_mul, symAdj_baseEmbed, hs, mul_assoc]
  exact congrArg Subtype.val hd

private theorem contract_form (T : A) (hs : T.val.adjoint = T) (t c : ℝ)
    (ht : 0 < t) (hc : 0 ≤ 1 - t * c) (hu : t * ‖T.val‖ ≤ 1)
    (hl : ∀ x, c * ‖x‖ ^ 2 ≤ ⟪x, T.val x⟫) :
    ‖(1 : A) - t • T‖ ≤ 1 - t * c := by
  change ‖(1 : QuartetH →L[ℝ] QuartetH) - t • T.val‖ ≤ _
  refine norm_from_form _ ?_ _ hc fun x => ?_
  · rw [map_sub, map_smul, hs, ContinuousLinearMap.adjoint_one]
  rw [sub_apply, one_apply_eq_self, smul_apply, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, abs_of_nonneg]
  · linarith [mul_le_mul_of_nonneg_left (hl x) ht.le]
  have he := (real_inner_le_norm x (T.val x)).trans
    (mul_le_mul_of_nonneg_left (T.val.le_opNorm x) (norm_nonneg x))
  linarith [mul_le_mul_of_nonneg_left he ht.le, mul_le_mul_of_nonneg_right hu (sq_nonneg ‖x‖)]

private theorem inverse_of_gap {c : ℝ} (hc : 0 < c)
    (hl : ∀ x, c * ‖x‖ ^ 2 ≤ ⟪x, treePrecision x⟫) :
    (∃ t : ℝ, 0 < t ∧ ‖(1 : A) - t • D‖ ≤ 1) ∧
    ∃ r : A, D * r = P ∧ P * r = r := by
  have h₁ (x : QuartetH) : c * ⟪x, quartetP x⟫ ≤ ⟪x, (D).val x⟫ := by
    rw [detPrecision_lift, quartetP, lift_form, lift_form, one_apply_eq_self,
      real_inner_self_eq_norm_sq]
    linarith [hl (quartetMean x)]
  have h₂ (x : QuartetH) : 0 ≤ ⟪x, quartetP x⟫ := by
    rw [quartetP, lift_form, one_apply_eq_self, real_inner_self_eq_norm_sq]
    positivity
  have h₃ (x : QuartetH) : ⟪x, quartetP x⟫ ≤ ‖x‖ ^ 2 := by
    have h := real_inner_self_nonneg (x := x - quartetP x)
    rw [inner_sub_left, inner_sub_right, inner_sub_right, quartetP_symm, quartetP_symm,
      ← mul_apply_eq_comp, quartetP_proj, real_inner_self_eq_norm_sq] at h
    linarith
  let F := (1 : A) - P + D
  let m := min c 1
  have hm : 0 < m := lt_min hc one_pos
  have hF (x : QuartetH) : m * ‖x‖ ^ 2 ≤ ⟪x, F.val x⟫ := by
    change _ ≤ ⟪x, x - quartetP x + (D).val x⟫
    rw [inner_add_right, inner_sub_right, real_inner_self_eq_norm_sq]
    linarith [h₁ x, mul_le_mul_of_nonneg_right (show m ≤ c from min_le_left _ _) (h₂ x),
      mul_le_mul_of_nonneg_right (show m ≤ 1 from min_le_right _ _) (sub_nonneg.mpr (h₃ x))]
  have hs : F.val.adjoint = F.val := by
    change ((1 : QuartetH →L[ℝ] QuartetH) - quartetP + (D).val).adjoint = _
    rw [map_add, map_sub, d_symm, (symOp_iff_adjoint_eq _).mp quartetP_symm,
      ContinuousLinearMap.adjoint_one]
    rfl
  let t := (1 + m + ‖F.val‖ + ‖(D).val‖)⁻¹
  have ht : 0 < t := by unfold t; positivity
  have hb (z : ℝ) (hz : z ≤ 1 + m + ‖F.val‖ + ‖(D).val‖) : t * z ≤ 1 := by
    unfold t
    rw [inv_mul_le_iff₀ (by positivity), mul_one]
    exact hz
  have hu := hb m (by linarith [norm_nonneg F.val, norm_nonneg (D).val])
  have hcon := contract_form F hs t m ht (sub_nonneg.mpr hu)
    (hb _ (by linarith [norm_nonneg (D).val])) hF
  have : CompleteSpace A := quartetSymModel.closed.completeSpace_coe
  have hunit := isUnit_one_sub_of_norm_lt_one
    (hcon.trans_lt (sub_lt_self _ (mul_pos ht hm)))
  rw [sub_sub_cancel] at hunit
  have hf : IsUnit F := by
    simpa only [← Algebra.smul_def, smul_smul, inv_mul_cancel₀ ht.ne', one_smul] using
      ((isUnit_iff_ne_zero.mpr (inv_ne_zero ht.ne')).map (algebraMap ℝ A)).mul hunit
  have hpp : P * P = P := Subtype.ext quartetSymModel.proj
  have he : P * F = D := by unfold F; rw [mul_add, mul_sub, mul_one, hpp, sub_self, zero_add, pd]
  refine ⟨⟨t, ht, ?_⟩, P * Ring.inverse F, ?_, ?_⟩
  · simpa only [mul_zero, sub_zero] using contract_form D d_symm t 0 ht (by simp)
      (hb _ (by linarith [norm_nonneg F.val])) (fun x => by
        rw [zero_mul]
        exact (mul_nonneg hc.le (h₂ x)).trans (h₁ x))
  · rw [← mul_assoc, dp, ← he, mul_assoc, Ring.mul_inverse_cancel _ hf, mul_one]
  · rw [← mul_assoc, hpp]

/-! ## The tree kernel

The shell calculation adapts the argument of `ConcreteBranchWiring` to twenty layers.
-/

private def shell (x : FreeFourInv) (k : ℕ) (v : FreeFourInv →₀ ℝ) :=
  ∑ y ∈ v.support with twoColors (treeStrip x.val y).val ∧
    (treeStrip x.val y).val.length = k, v y

private lemma shell_sum {α : Type} (s : Finset α) (p : α → List (Fin 4)) (k : ℕ)
    (hp : ∀ a ∈ s, isReduced (p a) = true ∧ twoColors (p a) ∧ (p a).length = k)
    (hi : Set.InjOn p s)
    (hs : ∀ w : FreeFourInv, twoColors w.val → w.val.length = k → ∃ a ∈ s, p a = w.val)
    (x : FreeFourInv) (v : FreeFourInv →₀ ℝ) :
    shell x k v = ∑ a ∈ s, v (rightMulList x (p a)) := by
  symm
  have he (a) (ha : a ∈ s) :
      (treeStrip x.val (rightMulList x (p a))).val = p a :=
    congrArg Subtype.val (strip_path x (hp a ha).1)
  rw [← Finset.sum_filter_of_ne (p := fun a => rightMulList x (p a) ∈ v.support)
    (fun a _ h => Finsupp.mem_support_iff.mpr h)]
  apply Finset.sum_bij (fun a _ => rightMulList x (p a))
  · intro a ha
    obtain ⟨ha, hm⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨hm, by rw [he a ha]; exact (hp a ha).2⟩
  · intro a ha b hb eq
    have h1 := (Finset.mem_filter.mp ha).1
    have h2 := (Finset.mem_filter.mp hb).1
    apply hi h1 h2
    rw [← he a h1, ← he b h2, eq]
  · intro y hy
    obtain ⟨hy, hc, hk⟩ := Finset.mem_filter.mp hy
    obtain ⟨a, ha, heq⟩ := hs _ hc hk
    have ey : rightMulList x (p a) = y :=
      strip_inj x.val (Subtype.ext ((he a ha).trans heq))
    exact ⟨a, Finset.mem_filter.mpr ⟨ha, ey.symm ▸ hy⟩, ey⟩
  · exact fun _ _ => rfl

private lemma shell_zero (x : FreeFourInv) (v : FreeFourInv →₀ ℝ) :
    shell x 0 v = v x := by
  have h := shell_sum {()} (fun _ => []) 0
    (fun _ _ => ⟨rfl, ⟨0, 1, by decide, by simp⟩, rfl⟩)
    (fun _ _ _ _ _ => Subsingleton.elim _ _)
    (fun w _ hw => ⟨(), by simp, (List.length_eq_zero_iff.mp hw).symm⟩) x v
  simpa [rightMulList] using h

private lemma shell_one (x : FreeFourInv) (v : FreeFourInv →₀ ℝ) :
    shell x 1 v = ∑ a : Fin 4, genOp a v x := by
  apply shell_sum Finset.univ (fun a => [a])
  · intro a _
    refine ⟨rfl, ?_, rfl⟩
    by_cases h : a = 0
    · exact ⟨a, 1, by rw [h]; decide, by simp⟩
    · exact ⟨a, 0, h, by simp⟩
  · exact fun _ _ _ _ e => (List.cons.inj e).1
  · intro w _ hw
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hw
    exact ⟨a, Finset.mem_univ _, ha.symm⟩

private lemma shell_two {k : ℕ} (hk : 2 ≤ k) (x : FreeFourInv) (v : FreeFourInv →₀ ℝ) :
    shell x k v = ∑ p ∈ Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 ≠ p.2),
      altOp p.1 p.2 k v x := by
  apply shell_sum _ (fun p : Fin 4 × Fin 4 => altWordList p.1 p.2 k)
  · intro p hp
    have hn := (Finset.mem_filter.mp hp).2
    exact ⟨isReduced_altWordList hn k, ⟨_, _, hn, alt_colors _ _ _⟩, altWordList_length ..⟩
  · intro p hp q hq he
    obtain ⟨h1, h2⟩ := altWord_injective_of_ge_two hk
      (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2 (Subtype.ext he)
    exact Prod.ext h1 h2
  · intro w hc hw
    obtain ⟨a, b, hab, eq⟩ := twoColors_alt w hc
    exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩, by rw [← hw]; exact eq.symm⟩

private lemma quad_shell (v : FreeFourInv →₀ ℝ) :
    treeForm v =
      ∑ k ∈ Finset.range 21, (coeff k : ℝ) * ∑ x ∈ v.support, v x * shell x k v := by
  simp only [treeForm, shell, Finset.sum_filter, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.range 21)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm (s := Finset.range 21)]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hc : twoColors (treeStrip x.val y).val
  · simp only [weight, hc, true_and, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]
    split <;> ring
  · simp [weight, hc]

/-- Inner product against the Chebyshev polynomial with the multiplicity of each sphere
restored. The constant has multiplicity one, edges four, and longer words twelve. -/
private theorem tree_shells (v : FreeFourInv →₀ ℝ) :
    treeForm v = ∑ x ∈ v.support, v x *
      ∑ k ∈ Finset.range 21, (if k = 0 then 1 else if k = 1 then 4 else 12 : ℝ) *
        (coeff k : ℝ) * treeChebAvg k v x := by
  rw [quad_shell]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun k _ => ?_
  match k with
  | 0 => simp [shell_zero, treeChebAvg_zero, mul_left_comm]
  | 1 => rw [treeChebAvg_one, shell_one]; norm_num; ring
  | n + 2 =>
    rw [treeChebAvg_ge_two (by omega), shell_two (by omega)]
    simp only [Nat.succ_ne_zero, Nat.succ.injEq, ↓reduceIte]
    ring

/-- Identification of the degree-twenty path entries with the six pair averages. -/
def TreeFormIdentity : Prop :=
  ∀ v : TestVec, ⟪embed v, treePrecision (embed v)⟫ = treeForm v

private theorem avg_cheb (n : ℕ) (v : TestVec) (x : FreeFourInv) :
    quartetPairAvg (chebT n) (embed v) x = treeChebAvg n v x := by
  have hi : Function.Injective pairOf := by
    change ∀ ⦃i j : Fin 6⦄, pairOf i = pairOf j → i = j
    decide
  have hv : ⇑(embed v) = ⇑v := funext (Paley.Tree.Realization.embed_apply v)
  simp only [quartetPairAvg, smul_apply, sum_apply, lp.coeFn_smul, lp.coeFn_sum, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul, pairAt, pairFuncCalc_chebT, treeChebAvg, hv]
  rw [show unorderedPairs = Finset.univ.image pairOf by decide, Finset.sum_image hi.injOn]

private theorem prec_expansion :
    row6Edge • (1 : B) - detSymbol - energyBase =
      ∑ k ∈ Finset.range 21, ((if k = 0 then 1 else if k = 1 then 4 else 12 : ℝ) *
        (coeff k : ℝ)) • chebT k := by
  have he : energyBase = ∑ k ∈ Finset.range 21, (d k : ℝ) • chebT k := by
    ext x
    change selfEnergy (Real.arccos x) = ContinuousMap.evalAlgHom ℝ ℝ x
      (∑ k ∈ Finset.range 21, (d k : ℝ) • chebT k)
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, ContinuousMap.evalAlgHom_apply, chebT_apply, smul_eq_mul]
  have h (k : ℕ) : (if k = 0 then 1 else if k = 1 then 4 else 12 : ℝ) *
      (coeff k : ℝ) = (if k = 0 then row6Edge else 0) -
        ((if k = 2 then row5ScaleA row6B else 0) + (if k = 1 then row6Lam else 0)) -
          (d k : ℝ) := by
    obtain ⟨hb, hl, hz⟩ := cert68030_matches
    match k with
    | 0 => simp [coeff, hz]
    | 1 | 2 | n + 3 =>
      simp only [coeff, Nat.succ_ne_zero, Nat.succ.injEq, ↓reduceIte]
      push_cast
      simp [hb, hl, row5ScaleA]
      ring
  simp_rw [h, sub_smul, add_smul, ite_smul, zero_smul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  simp [he, detSymbol, chebT_two, show chebT 1 = baseCoord from rfl,
    show chebT 0 = 1 from rfl]

theorem treeFormIdentity : TreeFormIdentity := by
  intro v
  rw [Paley.Tree.Realization.embed_inner, tree_shells]
  refine Finset.sum_congr rfl fun x _ => congrArg (v x * ·) ?_
  simp_rw [← avg_cheb]
  rw [treePrecision, prec_expansion]
  simp only [quartetPairAvg, map_sum, map_smul, smul_apply, sum_apply, lp.coeFn_smul,
    lp.coeFn_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  ring

theorem Row6BranchAndFiberCert.packed_le (cert : Row6BranchAndFiberCert)
    (hcell : CellIdentity cellLabel) (v : TestVec) :
    (toeplitzQuad cellBand (spineCells 20 cellLabel v)).re ≤ treeForm v := by
  classical
  have h : (spinePieces v).sum (retainedBlock 20 (delta : ℝ) retainedForm) ≤
      (spinePieces v).sum (branchBlock fun _ => treeForm) := by
    refine Finset.sum_le_sum fun p _ => ?_
    simp only [retainedBlock, branchBlock]
    cases hp : p.2 with
    | none => exact le_rfl
    | some i =>
      have hd : 0 ≤ (delta : ℝ) := by norm_num [delta]
      have hl : keptSq 20 p (spinePieces v p) ≤
          ∑ w ∈ (spinePieces v p).support, (spinePieces v p w) ^ 2 := by
        unfold keptSq Finsupp.sum
        refine Finset.sum_le_sum fun w _ => ?_
        dsimp only
        split <;> first | exact le_rfl | exact sq_nonneg _
      dsimp only
      rw [add_comm]
      exact (add_le_add_left (mul_le_mul_of_nonneg_left hl hd) _).trans
        (cert.branch_lower i _ (spinePieces_support v hp))
  rw [← hcell v]
  linarith

/-- Source obtained by applying a continuous function of the line adjacency to the root. -/
def lineSource (u : B) : TreeH :=
  pairFuncCalc 0 1 (by decide) u Paley.Tree.Realization.Ω

/-- The source comparison in variational form, before taking the inverse. -/
def SourceTest (g : B) : Prop :=
  ∀ (u : B) (v : TestVec), 2 * ⟪lineSource u, embed v⟫ ≤
    treeForm v + 6 * quartetTau (u * g * u)

private theorem mean_in_zero (x : TreeH) :
    quartetMean (quartetIn 0 x) = (1 / 6 : ℝ) • x := by
  rw [quartetMean_apply]
  simp [quartetIn]

private theorem inverse_test (r : A) (hr : D * r = P) (hp : P * r = r)
    (u : B) : ∃ y : TreeH, treePrecision y = lineSource u ∧
      ⟪lineSource u, y⟫ = 6 * quartetTau (u * quartetSymModel.E r * u) := by
  let z := lineSource u
  let x := r.val (quartetIn 0 z)
  have he : (D).val x = quartetP (quartetIn 0 z) :=
    DFunLike.congr_fun (congrArg Subtype.val hr) _
  have hx : quartetP x = x := DFunLike.congr_fun (congrArg Subtype.val hp) _
  have hm : quartetMean x = x 0 := by
    have hv := congrArg (fun v : QuartetH => v 0) hx
    rw [quartetP, quartetLift_apply, one_apply_eq_self] at hv
    exact hv
  have hT : treePrecision (quartetMean x) = (1 / 6 : ℝ) • z := by
    rw [detPrecision_lift] at he
    have hv := congrArg (fun v : QuartetH => v 0) he
    simpa only [quartetP, quartetLift_apply, one_apply_eq_self, mean_in_zero] using hv
  refine ⟨(6 : ℝ) • quartetMean x, ?_, ?_⟩
  · rw [map_smul, hT, smul_smul]
    norm_num [z]
  · have he' := spineExpect_form (block00 (quartetSymIncl r)) u u
    rw [hm, real_inner_smul_right]
    exact congrArg ((6 : ℝ) * ·) he'

theorem inverse_mean_le
    {g : B} (hs : SourceTest g) (r : A) (hr : D * r = P) (hp : P * r = r) :
    ∀ i, quartetSymModel.E r i ≤ g i := by
  suffices h : ∀ i, 0 ≤ (g - quartetSymModel.E r) i from fun i => sub_nonneg.mp (h i)
  apply quartetTau_detect
  intro u
  have h (x : TreeH) : 2 * ⟪lineSource u, x⟫ ≤
      ⟪x, treePrecision x⟫ + 6 * quartetTau (u * g * u) := by
    refine embed_dense.induction_on x (isClosed_le (by fun_prop) (by fun_prop)) fun v => ?_
    rw [treeFormIdentity v]
    exact hs u v
  obtain ⟨y, hy, he⟩ := inverse_test r hr hp u
  have h' := h y
  rw [hy, real_inner_comm (lineSource u) y] at h'
  rw [mul_sub, sub_mul, map_sub]
  linarith

/-! ## The spine coordinates

We adapt the packing argument of `FreeProductRealization` to the two sites and four
degree-twenty separators. Each lattice step contributes frequency two.
-/

namespace Spine

open Paley.Tree.Realization.Packing (period)

private theorem retained_inj (i : Fin 4) : Function.Injective (retained i) := by
  intro s t he
  have h := congrArg Subtype.val he
  let r := fun u : Fin 58 => (⟨(u.val - 1) % 3, by omega⟩ : Fin 3)
  change altWordList (branchColor i (r s)) i ((s.val + 2) / 3) =
    altWordList (branchColor i (r t)) i ((t.val + 2) / 3) at h
  have hd := congrArg List.length h
  rw [altWordList_length, altWordList_length] at hd
  rw [← hd] at h
  cases heq : (s.val + 2) / 3 with
  | zero => omega
  | succ n =>
    rw [heq, altWordList, altWordList] at h
    have hc : r s = r t :=
      Fin.succ_injective _ ((Equiv.swap 0 i).injective (List.cons.inj h).1)
    have hh := congrArg Fin.val hc
    simp only [r] at hh
    omega

private def raySlot (c : Fin 4) := Function.invFun (retained c)

private lemma raySlot_eq (c : Fin 4) (s : Fin 58) : raySlot c (retained c s) = s :=
  Function.leftInverse_invFun (retained_inj c) s

private def slotAt (a : Fin 2) (c : Option (Fin 4)) (u : FreeFourInv) : Fin 234 :=
  match c with
  | none => ⟨a.val, by omega⟩
  | some i => branchSlot a i (raySlot i u)

private def label (w : FreeFourInv) : ℤ × Fin 234 :=
  let (p, u) := spineAddress w
  let (m, a) := address p.1
  (m, slotAt a p.2 u)

private def act : List (Fin 4) → FreeFourInv → FreeFourInv
  | [], u => u
  | c :: l, u => leftMul c (act l u)

private lemma act_val (l : List (Fin 4)) (u : FreeFourInv)
    (h : isReduced (l ++ u.val) = true) : (act l u).val = l ++ u.val := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [List.cons_append] at h
    have ht := ih (isReduced_tail h)
    have hb : inBranch c (act l u) := by
      rw [inBranch, ht]
      generalize l ++ u.val = t at h ⊢
      cases t with
      | nil => simp
      | cons d t =>
        simp only [isReduced, Bool.and_eq_true, decide_eq_true_eq] at h
        simpa using h.1.symm
    rw [act, leftMul_inBranch_head hb, ht, List.cons_append]

private lemma act_append (l k : List (Fin 4)) (u : FreeFourInv) :
    act (l ++ k) u = act l (act k u) := by
  induction l <;> simp [act, *]

private lemma address_act (l : List (Fin 4)) (u : FreeFourInv)
    (hl : ∀ c ∈ l, onLine c = true) (hr : isReduced l = true) :
    act l u = (period ^ (-(address l).1)) (act (List.replicate (address l).2.val 0) u) := by
  match l with
  | [] => simp [address, act]
  | [a] =>
    have ha := hl a (by simp)
    simp only [onLine, decide_eq_true_eq] at ha
    rcases ha with rfl | rfl
    · simp [address, act]
    · change leftMul 1 u = (period ^ (-(1 : ℤ))) (leftMul 0 u)
      rw [_root_.zpow_neg, _root_.zpow_one]
      change _ = leftMul 1 (leftMul 0 (leftMul 0 u))
      rw [leftMul_invol]
  | a :: b :: l =>
    have ha := hl a (by simp)
    have hb := hl b (by simp)
    have ht := address_act l u (fun c hc => hl c (by simp [hc]))
      (isReduced_tail (isReduced_tail hr))
    simp only [onLine, decide_eq_true_eq] at ha hb
    simp only [isReduced, Bool.and_eq_true, decide_eq_true_eq] at hr
    rw [act, act, ht, address]
    dsimp only
    rw [neg_add_rev, _root_.zpow_add, Equiv.Perm.mul_apply]
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hr.1 rfl).elim
    · simp only [↓reduceIte, neg_neg, _root_.zpow_one]
      rfl
    · simp only [show (1 : Fin 4) ≠ 0 by decide, ↓reduceIte, _root_.zpow_neg, _root_.zpow_one]
      rfl
    · exact (hr.1 rfl).elim

private lemma line_data (x : FreeFourInv) :
    (∀ c ∈ (spineAddress x).1.1, onLine c = true) ∧
      isReduced (spineAddress x).1.1 = true := by
  refine ⟨fun c hc => List.mem_takeWhile_imp hc, ?_⟩
  change isReduced (x.val.takeWhile onLine) = true
  obtain ⟨l,h⟩ := x
  change isReduced (l.takeWhile onLine) = true
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [List.takeWhile_cons]
    split
    · have ht := ih (isReduced_tail h)
      cases l with
      | nil => rfl
      | cons d l =>
        simp only [isReduced, Bool.and_eq_true, decide_eq_true_eq] at h
        rw [List.takeWhile_cons] at ht ⊢
        split at ht <;> rename_i hd
        · rw [ite_eq_left hd]
          exact isReduced_cons_of_ne ht (by simp [h.1])
        · rw [ite_eq_right hd]
          rfl
    · rfl

private lemma reconstruct (x : FreeFourInv) :
    x.val = (spineAddress x).1.1 ++ (spineAddress x).1.2.toList ++ (spineAddress x).2.val := by
  simp only [spineAddress, List.append_assoc]
  have h (l : List (Fin 4)) : l.head?.toList ++ l.tail = l := by cases l <;> rfl
  rw [h, List.takeWhile_append_dropWhile]

private def localList (i : Fin 234) := cellWord i.val

private theorem local_reduced (i : Fin 234) : isReduced (localList i) = true :=
  (show ∀ j, isReduced (localList j) = true by decide +kernel) i

private def localVertex (i : Fin 234) : FreeFourInv := ⟨_, local_reduced i⟩

private lemma local_branch (a : Fin 2) (c : Fin 4) (s : Fin 58) (hc : c = 2 ∨ c = 3) :
    (localVertex (branchSlot a c s)).val =
      List.replicate a.val 0 ++ c :: (retained c s).val := by
  have e : 2 + (2 * a.val + c.val % 2) * 58 + s.val - 2 =
      (2 * a.val + c.val % 2) * 58 + s.val := by omega
  have hc' : 2 + c.val % 2 = c.val := by omega
  change localList _ = _
  simp only [localList, cellWord, branchSlot, e, show ¬ 2 + (2 * a.val + c.val % 2) * 58 + s.val < 2
    by omega, ↓reduceIte]
  congr 1
  · congr 1
    omega
  · have he : (⟨2 + ((2 * a.val + c.val % 2) * 58 + s.val) / 58 % 2, by omega⟩ : Fin 4)
        = c := Fin.ext (by dsimp; omega)
    rw [he]
    congr 3
    exact Fin.ext (by dsimp; omega)

private lemma local_tail (x : FreeFourInv) (a : Fin 2) (hx : inSpineCells 20 x) :
    (localVertex (slotAt a (spineAddress x).1.2 (spineAddress x).2)).val =
      List.replicate a.val 0 ++ (spineAddress x).1.2.toList ++ (spineAddress x).2.val := by
  cases h : (spineAddress x).1.2 with
  | none =>
    rw [spine_empty x h]
    fin_cases a <;> rfl
  | some c =>
    obtain ⟨s, hs⟩ := show (spineAddress x).2 ∈ Set.range (retained c) by
      rw [retained_range]
      exact hx c h
    rw [← hs, slotAt, raySlot_eq, local_branch a c s (spineAddress_offLine x h)]
    simp

private lemma act_root (x : FreeFourInv) : act x.val rootWord = x := by
  apply Subtype.ext
  simpa [rootWord] using act_val x.val rootWord (by simpa [rootWord] using x.property)

private lemma reconstruct_act (x : FreeFourInv) :
    x = act (spineAddress x).1.1
      (act (spineAddress x).1.2.toList (spineAddress x).2) := by
  have h := act_root x
  rw [reconstruct x, act_append, act_append, act_root (spineAddress x).2] at h
  exact h.symm

private lemma decode (x : FreeFourInv) (hx : inSpineCells 20 x) :
    x = (period ^ (-(label x).1)) (localVertex (label x).2) := by
  conv_lhs => rw [reconstruct_act x, address_act _ _ (line_data x).1 (line_data x).2]
  apply congrArg ((period ^ (-(label x).1)) : Equiv.Perm FreeFourInv)
  let a := (address (spineAddress x).1.1).2
  rw [← act_root (localVertex (label x).2)]
  change _ = act (localVertex (slotAt a (spineAddress x).1.2 (spineAddress x).2)).val _
  rw [local_tail x a hx, act_append, act_append, act_root (spineAddress x).2]

private abbrev W := weight

private lemma W_symm (x y : FreeFourInv) : W x y = W y x := by
  have hr (l) : twoColors l.reverse ↔ twoColors l := by simp [twoColors]
  simp only [W, weight, strip_reverse x y, hr, List.length_reverse]

private lemma strip_left (c : Fin 4) (x y : FreeFourInv) :
    treeStrip (leftMul c x).val (leftMul c y) = treeStrip x.val y := by
  by_cases h : inBranch c x
  · rw [leftMul_inBranch_head h, treeStrip, leftMul_invol]
  · have hx : x.val.head? = some c := not_not.mp h
    obtain ⟨l, hl⟩ := x
    cases l with
    | nil => contradiction
    | cons d l =>
      obtain rfl : d = c := Option.some.inj hx
      simp [leftMul, treeStrip]

private lemma W_left (c : Fin 4) (x y : FreeFourInv) :
    W (leftMul c x) (leftMul c y) = W x y := by
  simp only [W, weight, strip_left]

private lemma W_act (l : List (Fin 4)) (x y : FreeFourInv) :
    W (act l x) (act l y) = W x y := by
  induction l with
  | nil => rfl
  | cons c l ih => rw [act, act, W_left, ih]

private lemma W_period (m : ℤ) (x y : FreeFourInv) :
    W ((period ^ m) x) ((period ^ m) y) = W x y := by
  induction m using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [add_comm, _root_.zpow_add, _root_.zpow_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    exact (W_left 0 _ _).trans ((W_left 1 _ _).trans ih)
  | pred n ih =>
    rw [sub_eq_add_neg, add_comm, _root_.zpow_add, _root_.zpow_neg, _root_.zpow_one,
      Equiv.Perm.mul_apply,
      Equiv.Perm.mul_apply]
    exact (W_left 1 _ _).trans ((W_left 0 _ _).trans ih)

private def path (k : ℕ) := altWordList 0 1 (2 * k)

private lemma path_succ (k : ℕ) : path (k + 1) = 0 :: 1 :: path k := by
  rw [path, Nat.mul_succ]
  rfl

private lemma path_length (k : ℕ) : (path k).length = 2 * k := altWordList_length ..

private lemma local_head (i : Fin 234) :
    inBranch 1 (localVertex i) ∧
    ((localVertex i).val.head? = some 0 ↔ i.val = 1 ∨ 118 ≤ i.val) ∧
    ((localVertex i).val.tail.head? ≠ some 1 ∨ (localVertex i).val.head? ≠ some 0) ∧
    (2 ≤ i.val → 2 ∈ (localVertex i).val ∨ 3 ∈ (localVertex i).val) :=
  (show ∀ j : Fin 234, inBranch 1 (localVertex j) ∧
    ((localVertex j).val.head? = some 0 ↔ j.val = 1 ∨ 118 ≤ j.val) ∧
    ((localVertex j).val.tail.head? ≠ some 1 ∨ (localVertex j).val.head? ≠ some 0) ∧
    (2 ≤ j.val → 2 ∈ (localVertex j).val ∨ 3 ∈ (localVertex j).val)
    by decide +kernel) i

private lemma period_val (i : Fin 234) (k : ℕ) :
    ((period ^ k) (localVertex i)).val = path k ++ (localVertex i).val := by
  induction k with
  | zero => rw [pow_zero]; rfl
  | succ k ih =>
    have h : inBranch 1 ((period ^ k) (localVertex i)) := by
      rw [inBranch, ih]
      cases k with
      | zero => exact (local_head i).1
      | succ k => simp [path_succ]
    rw [pow_succ', Equiv.Perm.mul_apply, path_succ]
    change (leftMul 0 (leftMul 1 _)).val = _
    rw [leftMul_inBranch_head (leftMul_mem_inBranch_of_ne (by decide : (1 : Fin 4) ≠ 0) h),
      leftMul_inBranch_head h, ih]
    rfl

private lemma W_data {x y : FreeFourInv} (h : W x y ≠ 0)
    (hd : ∀ c, x.val.head? = some c → inBranch c y) :
    twoColors (x.val.reverse ++ y.val) ∧ x.val.length + y.val.length ≤ 20 := by
  simp only [W, weight, strip_disjoint x y hd, List.length_append,
    List.length_reverse] at h
  split at h
  · assumption
  · simp at h

private lemma lag_bounds (i j : Fin 234) (k : ℕ)
    (h : W (localVertex i) ((period ^ (k + 1)) (localVertex j)) ≠ 0) :
    k < 11 := by
  let u := localVertex i
  let v := (period ^ (k + 1)) (localVertex j)
  have hv : v.val = 0 :: 1 :: (path k ++ (localVertex j).val) := by
    unfold v
    rw [period_val, path_succ]
    rfl
  change W u v ≠ 0 at h
  by_cases h0 : u.val.head? = some 0
  · have hu : (leftMul 0 u).val = u.val.tail := by
      generalize u = x at h0 ⊢
      obtain ⟨l, hl⟩ := x
      cases l with
      | nil => contradiction
      | cons a l =>
        obtain rfl : a = 0 := Option.some.inj h0
        simp [leftMul]
    have hv' : (leftMul 0 v).val = 1 :: (path k ++ (localVertex j).val) := by
      generalize hL : (1 : Fin 4) :: (path k ++ (localVertex j).val) = l at hv ⊢
      generalize v = y at hv ⊢
      obtain ⟨_, hy⟩ := y
      cases hv
      simp [leftMul]
    rw [← W_left 0] at h
    have hd : ∀ c, (leftMul 0 u).val.head? = some c → inBranch c (leftMul 0 v) := by
      have hh : u.val.tail.head? ≠ some 1 := (local_head i).2.2.1.resolve_right (not_not.mpr h0)
      simp only [hu, inBranch, hv', List.head?_cons, ne_eq, Option.some.injEq]
      rintro c hc rfl
      exact hh hc
    obtain ⟨hc, hl⟩ := W_data h hd
    rw [hu, hv'] at hc hl
    simp only [List.length_cons, List.length_append, path_length] at hl
    omega
  · have hd : ∀ c, u.val.head? = some c → inBranch c v := by
      simp only [inBranch, hv, List.head?_cons, ne_eq, Option.some.injEq]
      rintro c hc rfl
      exact h0 hc
    obtain ⟨hc, hl⟩ := W_data h hd
    rw [hv] at hc hl
    simp only [List.length_cons, List.length_append, path_length] at hl
    omega

private lemma offLine_head (l : List (Fin 4)) (v : FreeFourInv) (c : Fin 4)
    (hl : ∀ a ∈ l, onLine a = true) (hr : isReduced l = true)
    (hv : v.val.head? = some c) (hc : onLine c = false) :
    (spineAddress (act l v)).1 = (l, some c) := by
  have he : (act l v).val = l ++ v.val := by
    apply act_val
    induction l with
    | nil => exact v.property
    | cons d l ih =>
      rw [List.cons_append]
      apply isReduced_cons_of_ne (ih (fun a ha => hl a (by simp [ha])) (isReduced_tail hr))
      intro a t he
      cases l with
      | nil =>
        simp only [List.nil_append] at he
        rw [he, List.head?_cons, Option.some.injEq] at hv
        subst a
        intro he
        exact Bool.false_ne_true (hc.symm.trans (he ▸ hl d (by simp)))
      | cons b l =>
        simp only [List.cons_append, List.cons.injEq] at he
        simp only [isReduced, Bool.and_eq_true, decide_eq_true_eq] at hr
        exact he.1 ▸ hr.1
  simp only [spineAddress, he, Prod.mk.injEq]
  clear he hr
  induction l with
  | nil =>
    generalize v.val = k at hv ⊢
    cases k with
    | nil => contradiction
    | cons a k =>
      obtain rfl : a = c := Option.some.inj hv
      simp [hc]
  | cons d l ih =>
    have ht := ih (fun a ha => hl a (by simp [ha]))
    simp [hl d (by simp), ht]

private lemma act_strip (l : List (Fin 4)) (y : FreeFourInv) :
    act l (treeStrip l y) = y := by
  induction l generalizing y with
  | nil => rfl
  | cons d l ih => rw [treeStrip, act, ih, leftMul_invol]

private lemma crossing {u v : FreeFourInv} {c : Fin 4} (hu : inBranch c u)
    (hv : inBranch c v) (h : W (leftMul c u) v ≠ 0) : isRetained c 20 u := by
  have hd : ∀ a, (leftMul c u).val.head? = some a → inBranch a v := by
    simpa [leftMul_inBranch_head hu] using hv
  obtain ⟨⟨a,b,hn,hb⟩, hl⟩ := W_data h hd
  rw [leftMul_inBranch_head hu, List.length_cons] at hl
  rw [leftMul_inBranch_head hu] at hb
  have hc := hb c (by simp)
  have hf (d : Fin 4) (hm : d ∈ u.val) := hb d (by simp [hm])
  by_cases he : u.val = []
  · exact .inl (Subtype.ext he)
  have hp := List.length_pos_iff.mpr he
  rcases hc with rfl | rfl
  · exact .inr ⟨b, _, hn.symm, hp, by omega, reduced_alt u.property hu (fun d hd => (hf d hd).symm)⟩
  · exact .inr ⟨a, _, hn, hp, by omega, reduced_alt u.property hu hf⟩

private lemma kept_of_cross (x y : FreeFourInv) (h : W x y ≠ 0)
    (hy : (spineAddress y).1 ≠ (spineAddress x).1) : inSpineCells 20 x := by
  intro c hc
  have ho : onLine c = false := by
    rcases spineAddress_offLine x hc with rfl | rfl <;> decide
  let l := (spineAddress x).1.1
  let v := treeStrip l y
  have hv : act l v = y := act_strip _ _
  have hb : inBranch c v := by
    intro he
    have hk := offLine_head l v c (line_data x).1 (line_data x).2 he ho
    rw [hv] at hk
    exact hy (hk.trans (Prod.ext rfl hc.symm))
  refine crossing (spineAddress_inBranch x hc) hb ?_
  have he := reconstruct_act x
  rw [hc] at he
  rw [← W_act l, hv]
  rw [show act l (leftMul c (spineAddress x).2) = x from he.symm]
  exact h

private def K (l : ℤ) (i j : Fin 234) : ℝ := (cellBand (2 * l) i j).re

private lemma K_pos (l : ℤ) (hl : 0 < l) (i j : Fin 234) :
    K l i j = W (localVertex i) ((period ^ l) (localVertex j)) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, l = ↑(k + 1 : ℕ) := ⟨l.toNat - 1, by omega⟩
  rw [_root_.zpow_natCast]
  by_cases hk : k < 11
  · have ht : (2 * ((k + 1 : ℕ) : ℤ)).natAbs = 2 * (k + 1) := by omega
    have hr : rightMulList rootWord (path (k + 1) ++ (localVertex j).val) =
        (period ^ (k + 1)) (localVertex j) := by
      rw [← period_val]
      exact rightMulList_root_eq _
    have he : K ↑(k + 1 : ℕ) i j =
        pathEntry (localVertex i).val (localVertex j).val (path (k + 1)) := by
      simp only [K, cellBand, submatrix_apply, fiberBand, ht,
        show ¬ 22 < 2 * (k + 1) by omega, show ¬ 2 * ((k + 1 : ℕ) : ℤ) < 0 by omega,
        ↓reduceIte, fiberCoeff, of_apply, Fin.val_castSucc, path]
      simp only [show 2 * (k + 1) ≠ 0 by omega, false_and, ↓reduceIte]
      split_ifs <;> first | omega | exact Complex.ofReal_re _
    rw [he, pathEntry, hr]
    rfl
  · have hz := cellBand_support (2 * ((k + 1 : ℕ) : ℤ))
      (by simp only [band, Finset.mem_Icc]; omega)
    rw [K, hz, Matrix.zero_apply, Complex.zero_re]
    exact (not_ne_iff.mp fun h => hk (lag_bounds i j k h)).symm

private lemma K_neg (l : ℤ) (hl : l < 0) (i j : Fin 234) : K l i j = K (-l) j i := by
  simp only [K, cellBand, submatrix_apply, fiberBand, mul_neg, Int.natAbs_neg,
    show 2 * l < 0 by omega, show ¬ -(2 * l) < 0 by omega, ↓reduceIte]
  split <;> simp

private def attached (i j : Fin 234) : Prop :=
  2 ≤ i.val ∧ 2 ≤ j.val ∧ (i.val - 2) / 58 = (j.val - 2) / 58

private theorem K_zero (i j : Fin 234) :
    K 0 i j = if _ : 2 ≤ i.val ∧ 2 ≤ j.val ∧ (i.val - 2) / 58 = (j.val - 2) / 58 then
      stiff ((i.val - 2) % 58) ((j.val - 2) % 58) + if i.val = j.val then (delta : ℝ) else 0
    else W (localVertex i) (localVertex j) := by
  have he : pathEntry (cellWord i.val) (cellWord j.val) (altWordList 0 1 0) =
      W (localVertex i) (localVertex j) := by
    have h : rightMulList rootWord (cellWord j.val) = localVertex j :=
      rightMulList_root_eq (local_reduced j)
    simp only [pathEntry, altWordList, List.nil_append, h]
    rfl
  simp only [K, mul_zero, cellBand, submatrix_apply, fiberBand, Int.natAbs_zero,
    show ¬ 22 < 0 by decide, lt_self_iff_false, ↓reduceIte, fiberCoeff, of_apply,
    Fin.val_castSucc, show i.val ≠ 234 by omega, show j.val ≠ 234 by omega,
    Nat.zero_mod, true_and, he]
  split <;> simp

private lemma K_separate (i j : Fin 234) (h : ¬ attached i j) :
    K 0 i j = W (localVertex i) (localVertex j) := by
  unfold attached at h
  rw [K_zero, dite_eq_right h]

private def retainedW (s t : Fin 58) : ℝ :=
  stiffMat s t + if s = t then (delta : ℝ) else 0

private lemma K_same (a : Fin 2) (c : Fin 4) (s t : Fin 58) :
    K 0 (branchSlot a c s) (branchSlot a c t) = retainedW s t := by
  rw [K_zero, dite_eq_left (by simp only [branchSlot]; omega)]
  simp only [branchSlot, retainedW, stiffMat, of_apply]
  have hs (u : Fin 58) : (2 + (2 * a.val + c.val % 2) * 58 + u.val - 2) % 58 = u.val :=
    by omega
  simp only [hs, add_right_inj, Fin.val_inj]
  rfl

private lemma K_remote (x y : FreeFourInv) (hx : inSpineCells 20 x) (hy : inSpineCells 20 y)
    (h : (label y).1 < (label x).1) :
    K ((label x).1 - (label y).1) (label x).2 (label y).2 = W x y := by
  rw [K_pos _ (sub_pos.mpr h) (label x).2 (label y).2]
  conv_rhs => rw [decode x hx, decode y hy]
  rw [← W_period (label x).1 ((period ^ (-(label x).1)) _),
    ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← _root_.zpow_add, ← _root_.zpow_add,
    add_neg_cancel,
    _root_.zpow_zero, Equiv.Perm.one_apply, sub_eq_add_neg]

private lemma match_slots (x y : FreeFourInv) (he : (label x).1 = (label y).1)
    (ha : attached (label x).2 (label y).2) :
    (spineAddress x).1 = (spineAddress y).1 ∧ (spineAddress x).1.2 ≠ none := by
  let a := address (spineAddress x).1.1
  let b := address (spineAddress y).1.1
  change a.1 = b.1 at he
  change attached (slotAt a.2 (spineAddress x).1.2 (spineAddress x).2)
    (slotAt b.2 (spineAddress y).1.2 (spineAddress y).2) at ha
  cases hx : (spineAddress x).1.2 with
  | none =>
    rw [hx] at ha
    simp only [slotAt, attached] at ha
    omega
  | some c =>
    cases hy : (spineAddress y).1.2 with
    | none =>
      rw [hy] at ha
      simp only [slotAt, attached] at ha
      omega
    | some d =>
      have hc := spineAddress_offLine x hx
      have hd := spineAddress_offLine y hy
      rw [hx, hy] at ha
      simp only [attached, slotAt, branchSlot] at ha
      have he' : a.2 = b.2 := by omega
      refine ⟨Prod.ext ((address_eq_iff x y).mp (Prod.ext he he')) ?_, by simp⟩
      rw [hx, hy]
      congr 1
      omega

private lemma K_cross (x y : FreeFourInv) (hx : inSpineCells 20 x) (hy : inSpineCells 20 y)
    (h : ¬ ((spineAddress x).1 = (spineAddress y).1 ∧ (spineAddress x).1.2 ≠ none)) :
    K ((label x).1 - (label y).1) (label x).2 (label y).2 = W x y := by
  rcases lt_trichotomy (label x).1 (label y).1 with he | he | he
  · rw [K_neg _ (sub_neg.mpr he), neg_sub, K_remote y x hy hx he, W_symm]
  · rw [he, sub_self, K_separate _ _ (fun ha => h (match_slots x y he ha))]
    conv_rhs => rw [decode x hx, decode y hy, he, W_period]
  · exact K_remote x y hx hy he

open scoped Classical in
private def newW (c : Fin 4) (u v : FreeFourInv) : ℝ :=
  if isRetained c 20 u ∧ isRetained c 20 v then retainedW (raySlot c u) (raySlot c v) else 0

private def oldBlock (p : SpineKey) (u v : FreeFourInv) : ℝ :=
  match p.2 with
  | none => 0
  | some _ => W u v

private def newBlock (p : SpineKey) (u v : FreeFourInv) : ℝ :=
  match p.2 with
  | none => 0
  | some c => newW c u v

private def sameBlock (fn : SpineKey → FreeFourInv → FreeFourInv → ℝ)
    (x y : FreeFourInv) : ℝ :=
  if (spineAddress x).1 = (spineAddress y).1 then
    fn (spineAddress x).1 (spineAddress x).2 (spineAddress y).2 else 0

open scoped Classical in
private def packedW (x y : FreeFourInv) : ℝ :=
  if inSpineCells 20 x ∧ inSpineCells 20 y then
    K ((label x).1 - (label y).1) (label x).2 (label y).2 else 0

private lemma W_same (x y : FreeFourInv) (h : (spineAddress x).1 = (spineAddress y).1) :
    W x y = W (spineAddress x).2 (spineAddress y).2 := by
  conv_lhs => rw [reconstruct_act x, reconstruct_act y, h, W_act, W_act]

private lemma packed_pair (x y : FreeFourInv) :
    packedW x y = W x y - sameBlock oldBlock x y + sameBlock newBlock x y := by
  classical
  by_cases h : (spineAddress x).1 = (spineAddress y).1 ∧ (spineAddress x).1.2 ≠ none
  · obtain ⟨he, hn⟩ := h
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hn
    have hd : (spineAddress y).1.2 = some c := he ▸ hc
    rw [W_same x y he, sameBlock, sameBlock, ite_eq_left he, ite_eq_left he, oldBlock,
      newBlock, hc]
    simp only [sub_self, zero_add, newW, packedW]
    have hkept (z : FreeFourInv) (hz : (spineAddress z).1.2 = some c) :
        inSpineCells 20 z ↔ isRetained c 20 (spineAddress z).2 := by
      simp [inSpineCells, spineKept, hz]
    simp only [hkept x hc, hkept y hd]
    split
    · simp only [label, he, hd, sub_self, slotAt, K_same]
    · rfl
  · have hz (fn : SpineKey → FreeFourInv → FreeFourInv → ℝ)
        (hb : ∀ p : SpineKey, p.2 = none → ∀ u v, fn p u v = 0) :
        sameBlock fn x y = 0 := by
      rw [sameBlock]
      split
      · rename_i he
        exact hb _ (by by_contra hn; exact h ⟨he, hn⟩) _ _
      · rfl
    rw [hz oldBlock (by intros p hp u v; simp [oldBlock, hp]),
      hz newBlock (by intros p hp u v; simp [newBlock, hp]), sub_zero, add_zero, packedW]
    split
    · rename_i hxy
      exact K_cross x y hxy.1 hxy.2 h
    · rename_i hxy
      symm
      by_contra hw
      have hne : (spineAddress x).1 ≠ (spineAddress y).1 := by
        intro he
        have hn : (spineAddress x).1.2 = none := by by_contra hn; exact h ⟨he, hn⟩
        exact hxy (by simp [inSpineCells, spineKept, ← he, hn])
      exact hxy ⟨kept_of_cross x y hw hne.symm,
        kept_of_cross y x (by rw [W_symm]; exact hw) hne⟩

/-! ### Sum the entrywise comparison over finitely supported vectors -/

private def quad (kernel : FreeFourInv → FreeFourInv → ℝ) (v : TestVec) :=
  ∑ x ∈ v.support, ∑ y ∈ v.support, v x * v y * kernel x y

private lemma quad_W (v : TestVec) : quad W v = treeForm v := by
  simp only [quad, treeForm, W]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma piece_sum (v : TestVec) (g : SpineKey → FreeFourInv → ℝ → ℝ) :
    (spinePieces v).sum (fun p u => u.sum (g p)) =
      ∑ w ∈ v.support, g (spineAddress w).1 (spineAddress w).2 (v w) := by
  rw [spinePieces, Finsupp.sum_curry_index, Finsupp.sum_mapDomain_index_inj spineAddress_injective]
  rfl

private lemma quad_piece (fn : SpineKey → FreeFourInv → FreeFourInv → ℝ) (v : TestVec) :
    quad (sameBlock fn) v = (spinePieces v).sum (fun p u => quad (fn p) u) := by
  let f := fun (p : SpineKey) (u : FreeFourInv) (a : ℝ) =>
    ∑ y ∈ v.support, a * v y *
      (if p = (spineAddress y).1 then fn p u (spineAddress y).2 else 0)
  change (∑ x ∈ v.support, f (spineAddress x).1 (spineAddress x).2 (v x)) = _
  rw [← piece_sum v f]
  unfold Finsupp.sum
  refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun u _ => ?_
  let a := spinePieces v p u
  let g := fun (q : SpineKey) (w : FreeFourInv) (b : ℝ) =>
    a * b * (if p = q then fn p u w else 0)
  change (∑ y ∈ v.support, g (spineAddress y).1 (spineAddress y).2 (v y)) = _
  rw [← piece_sum v g]
  unfold Finsupp.sum
  rw [Finset.sum_eq_single_of_mem p hp]
  · simp [g, a]
  · intro q _ hq
    simp [g, Ne.symm hq]

private def original := branchBlock fun _ => treeForm
private def replacement := retainedBlock 20 (delta : ℝ) retainedForm

private theorem retained_mem (c : Fin 4) (s : Fin 58) : isRetained c 20 (retained c s) := by
  have h : retained c s ∈ Set.range (retained c) := Set.mem_range_self s
  rw [retained_range] at h
  exact h

private lemma quad_old (v : TestVec) :
    quad (sameBlock oldBlock) v = (spinePieces v).sum original := by
  rw [quad_piece]
  unfold Finsupp.sum
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold original branchBlock
  cases h : p.2 with
  | none => simp [quad, oldBlock, h]
  | some c =>
    have he : oldBlock p = W := by funext x y; simp [oldBlock, h]
    dsimp only
    rw [he, quad_W]

private lemma sum_slots (c : Fin 4) (v : TestVec) (F : FreeFourInv → ℝ)
    (hv : ∀ u, v u = 0 → F u = 0) (hk : ∀ u, ¬ isRetained c 20 u → F u = 0) :
    ∑ u ∈ v.support, F u = ∑ s, F (retained c s) := by
  let slots := Finset.univ.image (retained c)
  have he : ∑ u ∈ slots, F u = ∑ s, F (retained c s) :=
    Finset.sum_image (retained_inj c).injOn
  rw [← he]
  trans ∑ u ∈ v.support ∩ slots, F u
  · symm
    refine Finset.sum_subset Finset.inter_subset_left fun u hu hn => hk u ?_
    intro h
    have hr : u ∈ Set.range (retained c) := by rw [retained_range]; exact h
    exact hn (Finset.mem_inter.mpr ⟨hu, by simpa [slots] using hr⟩)
  · refine Finset.sum_subset Finset.inter_subset_right fun u hu hn => hv u ?_
    exact Finsupp.notMem_support_iff.mp fun hm => hn (Finset.mem_inter.mpr ⟨hm, hu⟩)

private lemma newW_slots (c : Fin 4) (v : TestVec) :
    quad (newW c) v =
      ∑ s, ∑ t, v (retained c s) * v (retained c t) * retainedW s t := by
  unfold quad
  rw [sum_slots c v _ (by intro u hu; simp [hu]) (by intro u hu; simp [newW, hu])]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [sum_slots c v _ (by intro u hu; simp [hu]) (by intro u hu; simp [newW, hu])]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [newW, (retained_mem c s), (retained_mem c t),
    and_self, ↓reduceIte, raySlot_eq]

private lemma kept_sq (p : SpineKey) (v : TestVec) {c : Fin 4} (hc : p.2 = some c) :
    keptSq 20 p v = ∑ s, v (retained c s) ^ 2 := by
  classical
  have he (x : FreeFourInv) : spineKept 20 p x ↔ isRetained c 20 x := by
    simp [spineKept, hc]
  simp only [keptSq, Finsupp.sum, he]
  rw [sum_slots c v _ (by intro u hu; simp [hu]) (by intro u hu; simp [hu])]
  exact Finset.sum_congr rfl fun s _ => ite_eq_left (retained_mem c s)

private lemma quad_new (v : TestVec) :
    quad (sameBlock newBlock) v = (spinePieces v).sum replacement := by
  rw [quad_piece]
  unfold Finsupp.sum
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold replacement retainedBlock
  cases h : p.2 with
  | none => simp [quad, newBlock, h]
  | some c =>
    have he : newBlock p = newW c := by funext x y; simp [newBlock, h]
    dsimp only
    rw [he, newW_slots, kept_sq p _ h]
    simp only [retainedW, stiffMat, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, retainedForm,
      Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    · exact Finset.sum_congr rfl fun _ _ => by ring

private lemma packed_quad (v : TestVec) :
    quad packedW v =
      treeForm v - (spinePieces v).sum original + (spinePieces v).sum replacement := by
  rw [← quad_W, ← quad_old, ← quad_new]
  simp only [quad, packed_pair, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]

open scoped Classical in
private lemma sample_spine (v : TestVec) (f : ℤ → Fin 234 → ℝ) :
    (spineCells 20 cellLabel v).sum (fun m z => ∑ i, (z i).re * f m i) =
      (∑ w ∈ v.support with inSpineCells 20 w, v w * f (cellLabel w).1 (cellLabel w).2) := by
  classical
  let u := v.filter (inSpineCells 20)
  have hu : (u.support : Set FreeFourInv) ⊆ {w | inSpineCells 20 w} :=
    fun _ hw => (Finset.mem_filter.mp hw).2
  let a := u.mapDomain cellLabel
  rw [spineCells, Finsupp.sum_mapRange_index (by simp)]
  have he (m : ℤ) (z : Fin 234 →₀ ℝ) :
      (∑ i, (z i : ℂ).re * f m i) = z.sum (fun i b => b * f m i) := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp
  change a.curry.sum (fun m z => ∑ i, (z i : ℂ).re * f m i) = _
  simp_rw [he]
  rw [Finsupp.sum_curry_index a (fun m i b => b * f m i)]
  unfold Finsupp.sum a
  rw [Finsupp.mapDomain_support_of_injOn u (cellLabel_inj.mono hu),
    Finset.sum_image (cellLabel_inj.mono hu)]
  change _ = ∑ w ∈ u.support, v w * f (cellLabel w).1 (cellLabel w).2
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [Finsupp.mapDomain_apply' _ u hu cellLabel_inj (hu hw)]
  exact congrArg (· * f _ _) (Finsupp.filter_apply_pos _ _ (hu hw))

private lemma cell_real (v : TestVec) (m : ℤ) (i : Fin 234) :
    (spineCells 20 cellLabel v m i).im = 0 := rfl

private lemma packed_value (v : TestVec) :
    (toeplitzQuad cellBand (spineCells 20 cellLabel v)).re = quad packedW v := by
  classical
  let u := spineCells 20 cellLabel v
  let f := fun (m : ℤ) (i : Fin 234) =>
    u.sum fun n z => ∑ j, (z j).re * (cellBand (m - n) i j).re
  have he : (toeplitzQuad cellBand u).re = u.sum fun m z => ∑ i, (z i).re * f m i := by
    simp only [toeplitzQuad, Finsupp.sum, dotProduct, mulVec, Pi.star_apply, Finset.mul_sum,
      Complex.re_sum, f]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun n _ =>
      Finset.sum_congr rfl fun j _ => ?_
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, u,
      cell_real, zero_mul, mul_zero, neg_zero, sub_zero]
    ring
  rw [he, sample_spine]
  simp only [quad, packedW, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : inSpineCells 20 x
  · rw [ite_eq_left hx]
    unfold f u
    rw [sample_spine, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : inSpineCells 20 y
    · rw [ite_eq_left hy, ite_eq_left ⟨hx, hy⟩, ← mul_assoc, K, mul_sub]
      rfl
    · simp [hy]
  · simp [hx]

theorem cellIdentity : CellIdentity cellLabel := by
  intro v
  rw [packed_value, packed_quad]
  rfl

end Spine

namespace Source

private def interp (g : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 449, max (1 - |t * 448 - j|) 0 * g j

private lemma interp_one (g : ℕ → ℝ) : interp g 1 = g 448 := by
  unfold interp
  rw [Finset.sum_eq_single_of_mem 448 (by decide)]
  · norm_num
  intro j hj hn
  have h : (j : ℝ) ≤ 447 := by
    have : j ≤ 447 := by simp only [Finset.mem_range] at hj; omega
    exact_mod_cast this
  rw [max_eq_right (by linarith [le_abs_self (1 * 448 - (j : ℝ))]), zero_mul]

private lemma interp_eq (g : ℕ → ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    interp g t = gridInterp 448 g t := by
  rcases ht.2.eq_or_lt with rfl | hlt
  · simp [interp_one, gridInterp]
  let i := ⌊t * 448⌋₊
  have hn : 0 ≤ t * 448 := by linarith [ht.1]
  have hi : i < 448 := (Nat.floor_lt hn).mpr (by norm_num; linarith)
  have hl : (i : ℝ) ≤ t * 448 := Nat.floor_le hn
  have hu : t * 448 < (i : ℝ) + 1 := Nat.lt_floor_add_one _
  unfold interp
  have hsub : ({i, i + 1} : Finset ℕ) ⊆ Finset.range 449 := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rw [Finset.mem_range]
    omega
  rw [← Finset.sum_subset hsub, Finset.sum_pair (by omega)]
  · simp only [gridInterp, not_le.mpr hlt, ↓reduceIte, Nat.cast_ofNat, Nat.cast_add,
      Nat.cast_one, abs_of_nonneg (sub_nonneg.mpr hl), abs_of_nonpos (sub_nonpos.mpr hu.le),
      max_eq_left (show 0 ≤ 1 - (t * 448 - i : ℝ) by linarith),
      max_eq_left (show 0 ≤ 1 - -(t * 448 - (i + 1) : ℝ) by linarith)]
    unfold i
    ring
  intro j _ hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  have hh : 1 ≤ |t * 448 - (j : ℝ)| := by
    rcases (show j + 1 ≤ i ∨ i + 2 ≤ j by omega) with h | h
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      linarith [le_abs_self (t * 448 - (j : ℝ))]
    · have : (i : ℝ) + 2 ≤ j := by exact_mod_cast h
      linarith [neg_le_abs (t * 448 - (j : ℝ))]
  rw [max_eq_right (by linarith), zero_mul]

private def parameter (i : Base) : ℝ := Real.sqrt ((1 - |i.val|) / (1 + |i.val|))

private def major (g : ℤ → ℕ → ℝ) (hj : g 1 448 = g (-1) 448) : B where
  toFun i := if 0 ≤ i.val then interp (g 1) (parameter i) else interp (g (-1)) (parameter i)
  continuous_toFun := by
    have hc : Continuous parameter := by
      unfold parameter
      fun_prop (disch := intro x; positivity)
    apply Continuous.if_le (by unfold interp; fun_prop) (by unfold interp; fun_prop)
      continuous_const continuous_subtypeVal
    intro i hi
    simp [parameter, ← hi, interp_one, hj]

private lemma major_eq {g : ℤ → ℕ → ℝ} (hj : g 1 448 = g (-1) 448) (i : Base)
    {s : ℤ} (hs : s = 1 ∨ s = -1) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (ha : Real.arccos i = stereoTheta s t) : major g hj i = gridInterp 448 (g s) t := by
  have hc := (stereo_coordinates hs t).1
  rw [← ha, Real.cos_arccos i.property.1 i.property.2] at hc
  have hn : 0 ≤ (1 - t ^ 2) / (1 + t ^ 2) :=
    div_nonneg (by nlinarith [ht.1, ht.2]) (by positivity)
  have he : |i.val| = (1 - t ^ 2) / (1 + t ^ 2) := by
    rw [hc, abs_mul, abs_of_nonneg hn]
    rcases hs with rfl | rfl <;> norm_num
  have hp : parameter i = t := by
    rw [parameter, he, show (1 - (1 - t ^ 2) / (1 + t ^ 2)) /
        (1 + (1 - t ^ 2) / (1 + t ^ 2)) = t ^ 2 by
      rw [div_eq_iff (by positivity)]
      field_simp
      ring, Real.sqrt_sq ht.1]
  rw [← interp_eq (g s) ht]
  simp only [major, ContinuousMap.coe_mk, hp]
  rcases hs with rfl | rfl
  · rw [ite_eq_left (by norm_num at hc; linarith)]
  · norm_num at hc
    split
    · have ht1 : t = 1 := by
        have hz : (1 - t ^ 2) / (1 + t ^ 2) = 0 := by linarith
        rw [div_eq_zero_iff] at hz
        rcases hz with hz | hz <;> nlinarith [ht.1]
      rw [ht1, interp_one, interp_one, hj]
    · rfl

local notation "V" => Fin 235 → ℂ

private def mode (k : ℤ) (j : Fin 235) (a : ℝ) (θ : ℝ) : V :=
  Pi.single j (phase k θ * a)

private def form (θ : ℝ) (v w : V) : ℂ :=
  star v ⬝ᵥ (Paley.Tree.symbol 22 fiberBand θ *ᵥ w)

private def entry (m n : ℤ) (i j : Fin 235) : B :=
  ∑ k ∈ band 22, (fiberBand k i j).re • chebT (k + n - m).natAbs

private theorem phase_mix (m n k : ℤ) (θ : ℝ) :
    conj (phase m θ) * phase k θ * phase n θ = phase (k + n - m) θ := by
  simp only [phase_eq_exp, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, map_intCast, ← Complex.exp_add]
  push_cast
  congr 1
  ring

private theorem phase_re (m : ℤ) (x : Base) :
    (phase m (Real.arccos x)).re = chebT m.natAbs x := by
  rw [phase, Complex.exp_ofReal_mul_I_re, chebT_apply]
  cases m with
  | ofNat n => simp
  | negSucc n =>
    simp only [Int.cast_negSucc, Int.natAbs_negSucc, Nat.cast_succ,
      neg_mul, Real.cos_neg]

private theorem band_real (k : ℤ) (i j : Fin 235) : (fiberBand k i j).im = 0 := by
  have h : conj (fiberBand k i j) = fiberBand k i j := by
    simp only [fiberBand]
    split_ifs <;> simp [fiberCoeff_real]
  have he := congrArg Complex.im h
  rw [Complex.conj_im] at he
  linarith

private theorem form_modes (x : Base) (m n : ℤ) (i j : Fin 235) (a b : ℝ) :
    let θ := Real.arccos x
    (form θ (mode m i a θ) (mode n j b θ)).re = a * b * entry m n i j x := by
  let θ := Real.arccos x
  have hstar (z : ℂ) : star (Pi.single i z : V) = Pi.single i (conj z) := by
    ext t
    by_cases ht : t = i <;> simp [ht]
  dsimp only [form, mode]
  rw [hstar, single_dotProduct, mulVec, dotProduct_single]
  have he : entry m n i j x =
      ∑ k ∈ band 22, (fiberBand k i j).re * chebT (k + n - m).natAbs x := by
    simp only [entry, sum_apply, smul_apply, smul_eq_mul]
  simp only [Paley.Tree.symbol, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_mul, Finset.mul_sum, Complex.re_sum, he, map_mul, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show conj (phase m θ) * (a : ℂ) * ((phase k θ * fiberBand k i j) * (phase n θ * b)) =
    ↑(a * b) * (phase (k + n - m) θ * fiberBand k i j) by
      rw [← phase_mix]; push_cast; ring]
  simp [Complex.mul_re, band_real, θ, phase_re, mul_comm]

private theorem entry_mean (m n : ℤ) (i j : Fin 235) :
    quartetTau (entry m n i j) = (fiberBand (m - n) i j).re := by
  have h (k : ℤ) : quartetTau (chebT (k + n - m).natAbs) =
      if k = m - n then 1 else 0 := by
    split
    next he =>
      rw [show (k + n - m).natAbs = 0 by omega]
      exact quartetTau_one
    next he =>
      obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (k + n - m).natAbs ≠ 0)
      rw [hr, quartetTau_chebT_succ]
  simp only [entry, map_sum, map_smul, h, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq']
  split
  · rfl
  next hn =>
    simp only [band, Finset.mem_Icc] at hn
    simp [fiberBand, show 22 < (m - n).natAbs by omega]


private def slot (x : FreeFourInv) : Fin 235 := (cellLabel x).2.castSucc

private def freq (p : ℤ) (x : FreeFourInv) : ℤ := (cellLabel x).1 + p

open scoped Classical in
private def wave (p : ℤ) (v : TestVec) (θ : ℝ) : V :=
  ∑ x ∈ v.support, if inSpineCells 20 x then mode (freq p x) (slot x) (v x) θ else 0

open scoped Classical in
private def corr (p q : ℤ) (v w : TestVec) : B :=
  ∑ x ∈ v.support, ∑ y ∈ w.support,
    if inSpineCells 20 x ∧ inSpineCells 20 y then
      (v x * w y) • entry (freq p x) (freq q y) (slot x) (slot y)
    else 0

private lemma eval_sum {α : Type} (s : Finset α) (f : α → B) (i : Base) :
    (∑ a ∈ s, f a) i = ∑ a ∈ s, f a i := map_sum (ContinuousMap.evalAlgHom ℝ ℝ i) f s

private lemma wave_corr (i : Base) (p q : ℤ) (v w : TestVec) :
    let θ := Real.arccos i
    (form θ (wave p v θ) (wave q w θ)).re = corr p q v w i := by
  simp only [wave, form, corr, star_sum, mulVec_sum, dotProduct_sum,
    Complex.re_sum, eval_sum]
  simp only [sum_dotProduct, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hx : inSpineCells 20 x <;> by_cases hy : inSpineCells 20 y
  · rw [ite_eq_left hx, ite_eq_left hy, ite_eq_left ⟨hx, hy⟩]
    exact form_modes i _ _ _ _ _ _
  all_goals simp [hx, hy]

private theorem corr_off (v w : TestVec) : quartetTau (corr 0 1 v w) = 0 := by
  simp only [corr, map_sum, apply_ite quartetTau, map_smul, entry_mean, map_zero, smul_eq_mul]
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
  have ho : (freq 0 x - freq 1 y).natAbs % 2 ≠ 0 := by
    simp only [freq, cellLabel]
    omega
  have hn : (freq 0 x - freq 1 y).natAbs ≠ 0 := by omega
  have he (a b : FreeFourInv) : fiberCoeff (freq 0 x - freq 1 y).natAbs (slot a) (slot b) = 0 := by
    have hs (z : FreeFourInv) : (slot z).val ≠ 234 := by simp only [slot, Fin.val_castSucc]; omega
    simp [fiberCoeff, hs, hn, ho]
  split
  · simp only [fiberBand]
    split_ifs <;> simp [he]
  · rfl

private theorem border_entry (k : ℤ) (i : Fin 235) :
    fiberBand k i 234 =
      if (i.val = 0 ∧ k = 0) ∨ (i.val = 1 ∧ k = 1) then (scaleSource : ℂ) else 0 := by
  simp only [fiberBand]
  split
  next h =>
    rw [ite_eq_right (by omega)]
    rfl
  split
  next h =>
    have hk : k.natAbs ≠ 0 := by omega
    rw [ite_eq_right (by omega), conjTranspose_apply]
    simp [fiberCoeff, hk]
  simp only [fiberCoeff, of_apply, show (234 : Fin 235).val = 234 from rfl, ↓reduceIte]
  split_ifs <;> first | rfl | omega

open scoped Classical in
private def port (p : ℤ) (v : TestVec) : B :=
  ∑ x ∈ v.support, if inSpineCells 20 x then
    v x • entry (freq p x) 0 (slot x) 234 else 0

private theorem wave_port (i : Base) (p : ℤ) (v : TestVec) (a : ℝ) :
    let θ := Real.arccos i
    (form θ (wave p v θ) (mode 0 234 a θ)).re = port p v i * a := by
  simp only [wave, form, port, star_sum, sum_dotProduct, Complex.re_sum, eval_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  split
  · rw [show (star (mode (freq p x) (slot x) (v x) (Real.arccos i)) ⬝ᵥ
        (Paley.Tree.symbol 22 fiberBand (Real.arccos i) *ᵥ mode 0 234 a (Real.arccos i))).re =
        _ from form_modes i _ _ _ _ _ _]
    rw [smul_apply, smul_eq_mul]
    ring
  · simp


private lemma form_add (hc : (fiberCoeff 0).IsHermitian) (θ : ℝ) (v w : V) :
    (form θ (v + w) (v + w)).re =
      (form θ v v).re + 2 * (form θ v w).re + (form θ w w).re := by
  have h := congrArg Complex.re
    ((symbol_isHermitian (fiberBand_symm hc) 22 θ).star_dotProduct_mulVec_comm v w)
  rw [Complex.star_def, Complex.conj_re] at h
  simp only [form, star_add, add_dotProduct, mulVec_add, dotProduct_add, Complex.add_re]
  linarith

private lemma wave_last (p : ℤ) (v : TestVec) (θ : ℝ) : wave p v θ 234 = 0 := by
  rw [wave, Finset.sum_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  have h : (234 : Fin 235) ≠ slot x := by
    intro he
    have := congrArg Fin.val he
    simp only [slot, Fin.val_castSucc, show (234 : Fin 235).val = 234 from rfl] at this
    omega
  split <;> simp [mode, h]

local notation "σ" => (scaleSource : ℝ)

private def combined (u g : B) (v w : TestVec) : B :=
  corr 0 0 v v + corr 1 1 w w + (2 : ℝ) • corr 0 1 v w -
    (2 / σ) • ((port 0 v + port 1 w) * u) + (12 : ℝ) • (u * g * u)

private lemma combined_pos (hc : (fiberCoeff 0).IsHermitian) (u g : B) (v w : TestVec)
    (i : Base) (h : ∀ z : V, 0 ≤ (form (Real.arccos i) z z).re +
      sourceWeight * g i * ‖z 234‖ ^ 2) : 0 ≤ combined u g v w i := by
  let θ := Real.arccos i
  let a := -u i / σ
  let z := mode 0 234 a θ
  have hz : (form θ z z).re = 0 := by
    rw [show (form θ z z).re = _ from form_modes i 0 0 234 234 a a]
    norm_num [entry, border_entry]
  have he : z 234 = (a : ℂ) := by simp [z, mode, phase]
  have hm : (form θ (wave 0 v θ + wave 1 w θ) z).re =
      port 0 v i * a + port 1 w i * a := by
    simp only [form, star_add, add_dotProduct, Complex.add_re]
    exact congrArg₂ (· + ·) (wave_port i 0 v a) (wave_port i 1 w a)
  have hh := h (wave 0 v θ + wave 1 w θ + z)
  rw [form_add hc, form_add hc, hz, hm, Pi.add_apply, Pi.add_apply, wave_last, wave_last,
    zero_add, zero_add, he, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    show (form θ (wave 0 v θ) (wave 0 v θ)).re = _ from wave_corr i 0 0 v v,
    show (form θ (wave 0 v θ) (wave 1 w θ)).re = _ from wave_corr i 0 1 v w,
    show (form θ (wave 1 w θ) (wave 1 w θ)).re = _ from wave_corr i 1 1 w w] at hh
  simp only [combined, add_apply, sub_apply, smul_apply,
    smul_eq_mul, mul_apply]
  norm_num [sourceWeight, a, scaleSource] at hh ⊢
  linarith



private lemma last_col (m : ℤ) (i : Fin 235) :
    entry m 0 i 234 =
      if i.val = 0 then σ • chebT m.natAbs else
      if i.val = 1 then σ • chebT (m - 1).natAbs else 0 := by
  unfold entry
  by_cases hi : i.val = 0
  · rw [Finset.sum_eq_single_of_mem 0 (by decide)]
    · simp [border_entry, hi, scaleSource]
    intro k _ hk
    simp [border_entry, hi, hk]
  by_cases hj : i.val = 1
  · rw [Finset.sum_eq_single_of_mem 1 (by decide)]
    · simp [border_entry, hj, scaleSource, show (1 - m).natAbs = (m - 1).natAbs by omega]
    intro k _ hk
    simp [border_entry, hj, hk]
  simp [border_entry, hi, hj]

open Paley.Tree.Realization (treeBasis treeBasis_inner embed_inner stringOp stringOp_apply)

private lemma pairing (x : FreeFourInv) (u : B) :
    quartetTau (wordSymbol x * u) = lineSource u x := by
  have h := string_spineForm x.val 1 u
  rw [map_one, one_apply_eq_self, rightMulList_root_eq x.property, one_mul] at h
  refine h.symm.trans ?_
  change ⟪treeBasis rootWord, stringOp x.val (lineSource u)⟫ = _
  rw [treeBasis_inner, stringOp_apply, rightMulList_root_eq x.property]
  rfl

private def axis (x : FreeFourInv) := ∀ c ∈ x.val, c = 0 ∨ c = 1

private lemma axis_left (x : FreeFourInv) : axis (leftMul 0 x) ↔ axis x := by
  obtain ⟨_ | ⟨a,l⟩, h⟩ := x
  · simp [leftMul, axis]
  by_cases ha : a = 0 <;> simp [leftMul, axis, ha]

private lemma axis_symbol (x : FreeFourInv) (hx : axis x) :
    wordSymbol x = chebT x.val.length := by
  apply ite_eq_left
  by_cases h : x.val.head? = some 1
  · exact .inr (Subtype.ext (reduced_alt x.property
      (by rw [h]; decide : x.val.head? ≠ some 0) (fun c hc => (hx c hc).symm)))
  exact .inl (Subtype.ext (reduced_alt x.property h hx))

private lemma off_symbol (x : FreeFourInv) (hx : ¬axis x) : wordSymbol x = 0 := by
  apply ite_eq_right
  rintro (h | h) <;> apply hx <;> intro c hc <;> rw [h] at hc
  · exact alt_colors 0 1 _ c hc
  · exact (alt_colors 1 0 _ c hc).symm

private lemma pos_alt (a b : Fin 4) (n : ℕ) :
    let q := address (altWordList a b n)
    2 * q.1 - q.2.val = if a = 0 then -(n : ℤ) else n := by
  match n with
  | 0 => simp [altWordList, address]
  | 1 => by_cases h : a = 0 <;> norm_num [altWordList, address, h]
  | n + 2 =>
    have h := pos_alt a b n
    simp only [altWordList, address]
    dsimp only at h
    split_ifs at h ⊢ <;> omega



private def shift (p : ℤ) (x : FreeFourInv) := if p = 0 then x else leftMul 0 x

private lemma pos_axis (x : FreeFourInv) (hx : axis x) (p : ℤ) (hp : p = 0 ∨ p = 1) :
    (2 * (address x.val).1 + p - (address x.val).2.val).natAbs =
      (shift p x).val.length := by
  have h : 2 * (address x.val).1 - (address x.val).2.val =
      if x.val.head? = some 0 then -(x.val.length : ℤ) else x.val.length := by
    split
    next h =>
      have he := reduced_alt x.property (by rw [h]; decide : x.val.head? ≠ some 1) hx
      conv_lhs => rw [he]
      exact pos_alt 0 1 _
    next h =>
      have he := reduced_alt x.property h (fun c hc => (hx c hc).symm)
      conv_lhs => rw [he]
      exact pos_alt 1 0 _
  obtain ⟨_ | ⟨a,l⟩, hr⟩ := x
  · rcases hp with rfl | rfl <;> norm_num [address, leftMul, shift]
  by_cases ha : a = 0
  all_goals
    rcases hp with rfl | rfl <;> simp [ha, shift, leftMul] at h ⊢ <;> omega

open scoped Classical in
private lemma port_term (p : ℤ) (hp : p = 0 ∨ p = 1) (x : FreeFourInv) :
    (if inSpineCells 20 x then entry (freq p x) 0 (slot x) 234 else 0) =
      σ • wordSymbol (shift p x) := by
  rw [last_col]
  have hs : axis (shift p x) ↔ axis x := by unfold shift; split <;> simp [axis_left]
  have he := Spine.reconstruct x
  cases h : (spineAddress x).1.2 with
  | some c =>
    have hc : c ∈ x.val := by rw [he, h]; simp
    have hn : ¬axis x := by
      intro ha
      have := ha c hc
      rcases spineAddress_offLine x h with rfl | rfl <;> simp at this
    rw [off_symbol _ (mt hs.mp hn)]
    have ht : 2 ≤ (slot x).val := by
      simp only [slot, cellLabel, h, cellSlot, branchSlot, Fin.val_castSucc]
      omega
    simp [show (slot x).val ≠ 0 by omega, show (slot x).val ≠ 1 by omega]
  | none =>
    rw [h, spine_empty x h] at he
    have hy : x.val = (spineAddress x).1.1 := by simpa [rootWord] using he
    have hx : axis x := by
      unfold axis
      rw [hy]
      simpa only [onLine, decide_eq_true_eq] using (Spine.line_data x).1
    have ht : inSpineCells 20 x := by simp [inSpineCells, spineKept, h]
    rw [ite_eq_left ht, axis_symbol _ (hs.mpr hx), ← pos_axis x hx p hp]
    simp only [slot, freq, cellLabel, h, cellSlot, Fin.val_castSucc, hy]
    generalize address (spineAddress x).1.1 = q
    rcases q with ⟨m, a⟩
    fin_cases a <;> simp

private lemma port_mean (p : ℤ) (hp : p = 0 ∨ p = 1) (v : TestVec) (u : B) :
    quartetTau (port p v * u) =
      σ * ∑ x ∈ v.support, v x * lineSource u (shift p x) := by
  classical
  rw [port, Finset.sum_mul, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have he : (if inSpineCells 20 x then v x • entry (freq p x) 0 (slot x) 234 else 0) =
      v x • (σ • wordSymbol (shift p x)) := by
    rw [← port_term p hp]
    split <;> simp
  rw [he, smul_mul_assoc, smul_mul_assoc, map_smul, map_smul, pairing]
  simp only [smul_eq_mul]
  ring

private lemma corr_le (cert : Row6BranchAndFiberCert) (p : ℤ) (v : TestVec) :
    quartetTau (corr p p v v) ≤ treeForm v := by
  classical
  refine le_trans (le_of_eq ?_) (cert.packed_le Spine.cellIdentity v)
  rw [Spine.packed_value]
  simp only [corr, map_sum, apply_ite quartetTau, map_smul, entry_mean, map_zero, smul_eq_mul,
    freq, add_sub_add_right_eq_sub, Spine.quad, Spine.packedW]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  split
  · rw [Spine.K, mul_sub]
    rfl
  · rw [mul_zero]

private lemma left_inj : Function.Injective (leftMul 0) :=
  Function.LeftInverse.injective (leftMul_invol 0)

private lemma translated (v : TestVec) :
    treeForm (v.mapDomain (leftMul 0)) = treeForm v := by
  rw [← Spine.quad_W, ← Spine.quad_W]
  simp only [Spine.quad, Finsupp.mapDomain_support_of_injective left_inj,
    Finset.sum_image left_inj.injOn, Finsupp.mapDomain_apply_of_injective left_inj, Spine.W_left]

private lemma source_test (cert : Row6BranchAndFiberCert) (g : B)
    (hb : ∀ (i : Base) (z : V), 0 ≤ (form (Real.arccos i) z z).re +
      sourceWeight * g i * ‖z 234‖ ^ 2) : SourceTest g := by
  intro u v
  let w := v.mapDomain (leftMul 0)
  have hm := quartetTau_pos (combined u g v w) fun i =>
    combined_pos cert.constantHermitian u g v w i (hb i)
  have h₀ : quartetTau (port 0 v * u) = σ * ⟪lineSource u, embed v⟫ := by
    rw [port_mean 0 (.inl rfl), real_inner_comm, embed_inner]
    rfl
  have h₁ : quartetTau (port 1 w * u) = σ * ⟪lineSource u, embed v⟫ := by
    rw [port_mean 1 (.inr rfl), real_inner_comm, embed_inner]
    simp only [w, Finsupp.mapDomain_support_of_injective left_inj,
      Finset.sum_image left_inj.injOn, Finsupp.mapDomain_apply_of_injective left_inj,
      shift, one_ne_zero, ↓reduceIte, leftMul_invol]
  rw [combined, add_mul, map_add, map_sub, map_add, map_add, map_smul, corr_off, map_smul,
    map_add, h₀, h₁, map_smul] at hm
  have hw := corr_le cert 1 w
  rw [show treeForm w = treeForm v from translated v] at hw
  norm_num [smul_eq_mul, scaleSource] at hm
  linarith [corr_le cert 0 v]

end Source

open Source

/-- The branch and fiber tests bound the operator on the sign corner. -/
theorem row6_upper_of_branchAndFiberCert (cert : Row6BranchAndFiberCert) :
    ∀ x : H, row6P x = x → ⟪x, row6T x⟫ ≤ row6Edge * ‖x‖ ^ 2 := by
  obtain ⟨ε, samples, hε, hj, hchecks, hborder⟩ := cert.fiber_lower
  let g := major samples hj
  have hg (i : Base) : 0 < g i := by
    obtain ⟨s, t, hs, ht, ha⟩ := chart_cover i
    rw [show g i = _ from major_eq hj i hs ht ha]
    exact (ScalarChecks.interpolate hchecks hs ht).1.1
  have hu : ChartUpper g samples := fun i _ hs _ ht ha => (major_eq hj i hs ht ha).le
  have hs : SourceTest g := by
    apply source_test cert
    intro i z
    obtain ⟨s, t, hs, ht, ha⟩ := chart_cover i
    rw [show g i = _ from major_eq hj i hs ht ha, ha]
    exact le_trans (mul_nonneg hε.le (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      (hborder s hs t ht z)
  obtain ⟨l, f, hgl, hm, hf, hfg⟩ := ScalarChecks.mellin_inverse hchecks hg hu
  obtain ⟨c, hc, hl⟩ := cert.tree_lower cellLabel_inj Spine.cellIdentity
  have h (x : TreeH) : c * ‖x‖ ^ 2 ≤ ⟪x, treePrecision x⟫ := by
    refine embed_dense.induction_on x (isClosed_le (by fun_prop) (by fun_prop)) fun v => ?_
    rw [← real_inner_self_eq_norm_sq, embed_norm, treeFormIdentity v]
    exact hl v
  obtain ⟨hn, r, hr, hp⟩ := inverse_of_gap hc h
  exact row6_upper_of_factor_inverses energyBase g l r f hgl hn hr hp
    (inverse_mean_le hs r hr hp) hm hf hfg

/-- The finite branch and bordered fiber tests imply all the Row 6 moment bounds. -/
theorem row6ModelEdgeStmt_of_branchAndFiberCert (cert : Row6BranchAndFiberCert) :
    Row6ModelEdgeStmt :=
  row6ModelEdgeStmt_of_op_upper_bound (row6_upper_of_branchAndFiberCert cert)

/-- The Mellin cancellation statement already supplies the required marginal. -/
theorem cliqueBound_c68030_of_mellinOnly_and_branchAndFiberCert
    (hmel : MellinOnlyOpenWordCancellationStmt) (cert : Row6BranchAndFiberCert) :
    paleyCliqueConst < ((68030 / 100000 : ℝ) : EReal) :=
  paleyCliqueConst_lt_68030_of_mellinOnly_openWord_and_modelEdge hmel
    (row6ModelEdgeStmt_of_branchAndFiberCert cert)

theorem cliqueBound_c68030_of_marginal_and_mellinOnly_and_branchAndFiberCert
    (_hmarg : Paley.Mellin.MellinMarginalStmt) (hmel : MellinOnlyOpenWordCancellationStmt)
    (cert : Row6BranchAndFiberCert) :
    paleyCliqueConst < ((68030 / 100000 : ℝ) : EReal) :=
  cliqueBound_c68030_of_mellinOnly_and_branchAndFiberCert hmel cert

end Paley.FreeProb.Row6ModelEdgeBranchAndFiberBridge
