/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Tree.OuterFiberGramCert
import Mathlib.Data.List.TakeWhile

/-!
# The two weighted face tests on the comparison spaces

The change of sources is triangular. Its second column eliminates the constant
part of the second tree letter. The inverse picks up the precision scale once.
Row 11 uses the semicircle and the existing tree certificate. Row 9 uses the
unscaled cubic law and the degree-eight tree in `certificate_fibers_degree8.json`.
Both conclusions concern the deterministic comparison operators.
The contradiction theorems assume a positive functional with the stated face
identities. They do not transfer the identities from an arithmetic model.
-/

public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.Tree

open Matrix hiding zpow_neg zpow_add
open MeasureTheory Quartet
open scoped RealInnerProductSpace Matrix.Norms.Elementwise

section Coordinates

open WeightedInverse

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def changeSources (γ η : ℝ) : Degree8.PairMatrix :=
  !![1, -(γ / 2) / η; 0, 1 / η]

private lemma moment_eq (a b c γ η : ℝ) :
    moment a b c γ η =
      (1 + η ^ 2 * a) • (changeSources γ η)ᴴ * !![a, b; b, c] * changeSources γ η := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [moment, changeSources, Matrix.mul_apply, Fin.sum_univ_two, div_eq_mul_inv] <;> ring

private lemma source_change {X D : E →L[ℝ] E} {γ η : ℝ} (he : η ≠ 0)
    (hd : ∀ x, D x = (γ / 2) • x + η • X x) (v : Column 2 E) :
    sourceRow D (matrixLift (changeSources γ η) v) = sourceRow X v := by
  simp [sourceRow, matrixLift, changeSources, Fin.sum_univ_two, hd, smul_smul,
    div_eq_mul_inv, he, mul_assoc, neg_smul]

/-- Transport a compressed two-source bound from $(I,D)$ to $(I,X)$.
No commutation hypothesis on the projection and the letters is needed. -/
theorem hinner_of_bilinear_hinner {X D P : E →L[ℝ] E} {R : E → E}
    {a b c γ η r : ℝ} (hr : r = 1 + η ^ 2 * a) (hp : 0 < r) (he : η ≠ 0)
    (hd : ∀ x, D x = (γ / 2) • x + η • X x)
    (h : ∀ v : Column 2 E, let w := diagAct P v
      ⟪sourceRow D w, R (sourceRow D w)⟫ ≤ ⟪w, matrixLift !![a, b; b, c] w⟫)
    (v : Column 2 E) :
    let w := diagAct P v
    ⟪sourceRow X w, r • R (sourceRow X w)⟫ ≤ ⟪w, matrixLift (moment a b c γ η) w⟫ := by
  intro w
  have ht := h (matrixLift (changeSources γ η) v)
  dsimp only at ht
  rw [matrixLift_comm, source_change he hd, matrixLift_adjoint, ← matrixLift_mul,
    ← matrixLift_mul] at ht
  rw [real_inner_smul_right, moment_eq, ← hr, smul_mul_assoc, smul_mul_assoc]
  refine (mul_le_mul_of_nonneg_left ht hp.le).trans_eq ?_
  simp only [w, matrixLift, PiLp.inner_apply, Matrix.smul_apply, smul_eq_mul, inner_sum,
    real_inner_smul_right, Finset.mul_sum, mul_assoc]

/-- Remove the shift and the linear term from a normalized tree precision. -/
@[expose] def comparisonB (p : Test) (X A : E →L[ℝ] E) (r : ℝ) :=
  p.z • (1 : E →L[ℝ] E) - p.lam • X - r⁻¹ • A

theorem comparison_precision (p : Test) (X A : E →L[ℝ] E) (r : ℝ) :
    facePrecision p X (comparisonB p X A r) = r⁻¹ • A := by
  unfold facePrecision comparisonB
  abel

private theorem comparison_facts (p : Test) {X A : E →L[ℝ] E} {R : E → E} {r : ℝ}
    (hx : SymOp X) (hs : SymOp A) (hp : PosOp A) (hr : 0 < r)
    (hi : ∀ x, A (R x) = x) :
    SymOp (comparisonB p X A r) ∧ PosOp (facePrecision p X (comparisonB p X A r)) ∧
      ∀ x, facePrecision p X (comparisonB p X A r) (r • R x) = x := by
  rw [comparison_precision]
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    simp only [comparisonB, sub_apply, smul_apply, one_apply_eq_self, inner_sub_left,
      inner_sub_right, real_inner_smul_left, real_inner_smul_right, hx _ _, hs _ _]
  · intro x
    rw [smul_apply, real_inner_smul_right]
    exact mul_nonneg (inv_pos.mpr hr).le (hp x)
  · intro x
    rw [smul_apply, map_smul, hi, inv_smul_smul₀ hr.ne']

end Coordinates

section ConcreteModels

set_option maxRecDepth 4096

namespace Realization

open WeightedInverse

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

/-- Normalized adjacency on each tree block. -/
@[expose] def Xlift : H μ →L[ℝ] H μ := amplify _ X

theorem Xlift_symm : SymOp (Xlift μ) := by
  apply amplify_symm
  intro x y
  simp only [X, smul_apply, sum_apply, real_inner_smul_left, real_inner_smul_right,
    sum_inner, inner_sum, S_symm _ _ _]

/-- Centered square used in the face identities. -/
@[expose] def B₀lift : H μ →L[ℝ] H μ := Xlift μ * Xlift μ - (1 / 4 : ℝ) • 1

theorem Xlift_sq : Xlift μ * Xlift μ = (1 / 4 : ℝ) • 1 + B₀lift μ := by
  rw [B₀lift, add_sub_cancel]

section Semicircle

open Degree8

/-- Deterministic tree letter for the semicircular face test. -/
@[expose] def semiweightB : H semicircle →L[ℝ] H semicircle :=
  comparisonB semiweight (Xlift semicircle) (amplify _ precisionOp) r

/-- Right inverse in the primed coordinates. -/
@[expose] def semiweightInv : H semicircle →L[ℝ] H semicircle :=
  (r : ℝ) • inverse semicircle

/-- Row 11 inverse moment in the sources $(I,X)$. -/
theorem semiweight_hinner_unconditional (v : Column 2 (H semicircle)) :
    let w := diagAct (P₁ semicircle) v
    ⟪sourceRow (Xlift semicircle) w, semiweightInv (sourceRow (Xlift semicircle) w)⟫ ≤
      ⟪w, matrixLift semiweight.M w⟫ := by
  apply hinner_of_bilinear_hinner (D := D₁ semicircle) (R := inverse semicircle)
    (r := (r : ℝ)) (by simp [r]) degree8_r_pos (by norm_num [eta]) _
    (product_hinner_unconditional semicircle)
  exact fun x => lp.ext <| funext fun t => D_linear (x t)

/-- Row 11 on the semicircle comparison space. -/
theorem semiweight_sandwich_posOp_unconditional :
    PosOp (-semiweightFaceTest.sandwich (Z semicircle) (Xlift semicircle) semiweightB
      semiweight.z semiweight.lam (semiweightData.g / (semiweightData.D : ℝ))) := by
  have hi := product_right_inverse semicircle
  simp only [product_precision] at hi
  obtain ⟨hb, hp, ha⟩ := comparison_facts (R := inverse semicircle)
    semiweight (Xlift_symm semicircle) (amplify_symm precision_symm _)
    (amplify_pos precision_pos _) degree8_r_pos hi
  exact semiweight_sandwich_posOp (Ainv := semiweightInv) semiweight_compression
    (first_proj _) (second_proj _) (projection_cover _) (Xlift_symm _) hb hp ha
    semiweight_hinner_unconditional

end Semicircle

variable {μ} {ν : Measure (Fin 5 → ℝ)} [IsProbabilityMeasure ν]

/-- Row 11 needs only the clique and face data and positivity of the state. -/
theorem semiweight_two_projections_contradiction
    {ρ : (H semicircle →L[ℝ] H semicircle) →ₗ[ℝ] ℝ}
    (hρpos : ∀ T : H semicircle →L[ℝ] H semicircle, PosOp T → 0 ≤ ρ T)
    (law : CliqueFaceLaw μ (63299 / 100000)) (faces : ExchangeableFaces μ ν)
    (hρ : FaceIdentities μ ν (63299 / 100000) ρ (Z semicircle) (Xlift semicircle)
      (B₀lift semicircle) semiweightB) : False :=
  semiweight_projection_contradiction law faces hρ (Xlift_sq semicircle)
    (hρpos _ semiweight_sandwich_posOp_unconditional)

end Realization

end ConcreteModels

namespace WeightedTree

open Degree8 (PairMatrix branchEntry cross child slot depth second parentSlot readTable delta)
open Degree8.OuterFiber (scaleQ roundQ)
open Paley.Higher.Row13Tree (chunks checkRow posDef_of_sparseCongruence)
open Cholesky (Table every total scaled)

/-! ## A common rounded congruence test for the three rational matrices

Each column of the lower triangular inverse Cholesky witness uses biased
19-bit entries. The branch factors have scale 160 and the Gram factor 256.
The checker uses a uniform allowance of 123 for the diagonal floor error.
-/

namespace Certificate

open Finset

private lemma all_lt {f : ℕ → Bool} {n : ℕ} (h : every n f = true) :
    ∀ i < n, f i = true := by
  induction n with
  | zero => simp
  | succ n ih =>
    change (every n f && f n) = true at h
    rw [Nat.forall_lt_succ_right]
    exact (Bool.and_eq_true _ _ |>.mp h).imp_left ih

private lemma total_eq (n : ℕ) (f : ℕ → ℤ) : total n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    change total n f + f n = _
    rw [ih, sum_range_succ]

private lemma roundQ_bounds (x : ℚ) :
    0 ≤ (x : ℝ) * scaleQ - roundQ x ∧ (x : ℝ) * scaleQ - roundQ x < 1 := by
  have hd : 0 < (x.den : ℤ) := by exact_mod_cast x.den_pos
  have hd' : 0 < (x.den : ℝ) := by exact_mod_cast x.den_pos
  have h₁ := Int.ediv_mul_le (x.num * scaleQ) hd.ne'
  have h₂ := Int.lt_ediv_add_one_mul_self (x.num * scaleQ) hd
  have he : (x : ℝ) * scaleQ = (↑x.num * (scaleQ : ℝ)) / x.den := by
    rw [← div_mul_eq_mul_div]
    congr 1
    simpa only [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using
      congrArg (Rat.cast : ℚ → ℝ) (Rat.num_div_den x).symm
  rw [he, sub_nonneg, le_div_iff₀ hd', sub_lt_iff_lt_add', div_lt_iff₀ hd']
  exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩

private abbrev Input := ℕ → ℕ → ℚ

private def floorTable (A : Input) : Table := fun i j =>
  roundQ (A i j) - if i = j then 123 else 0

private def act (n : ℕ) (A : Input) (v : ℕ → ℤ) (i : ℕ) :=
  total n fun j => (if j ≤ i then floorTable A i j else floorTable A j i) * v j

private def check (n : ℕ) (A : Input) (W : ℕ → ℕ) (q : ℤ) :=
  (every n fun i => every (i + 1) fun j => decide (|floorTable A i j| ≤ 2 ^ 116)) &&
    every n (checkRow n (act n A) W q)

private lemma sound {n : ℕ} (hn : n ≤ 122) {A : Input} {W : ℕ → ℕ} {q : ℤ}
    (hq : (n + 2 : ℤ) * 2 ^ 121 < q) (hq' : q ≤ 2 ^ 130)
    (hs : ∀ i < n, ∀ j < n, A i j = A j i) (hc : check n A W q = true) :
    (of fun i j : Fin n => (A i j : ℝ)).PosDef := by
  have hf (i : ℕ) (hi : i < n) (j : ℕ) (hj : j < n) :
      floorTable A i j = floorTable A j i := by
    simp only [floorTable, hs i hi j hj, eq_comm (a := i)]
  have h := all_lt (Bool.and_eq_true _ _ |>.mp hc).1
  have hb (i : ℕ) (hi : i < n) (j : ℕ) (hj : j < n) : |floorTable A i j| ≤ 2 ^ 116 := by
    by_cases he : j ≤ i
    · exact of_decide_eq_true (all_lt (h i hi) j (Nat.lt_succ_of_le he))
    rw [hf i hi j hj]
    exact of_decide_eq_true (all_lt (h j hj) i (by omega))
  let B := scaled n (floorTable A) 1
  have hB : B.PosDef := by
    refine posDef_of_sparseCongruence (by decide +kernel) (by omega) hq hq' ?_ hf hb
      (Bool.and_eq_true _ _ |>.mp hc).2
    intro v i hi
    rw [act, total_eq]
    refine sum_congr rfl fun j hj => ?_
    simp only [hf j (mem_range.mp hj) i hi, ite_self]
  let gram := of fun i j : Fin n => (A i j : ℝ)
  let E := (scaleQ : ℝ) • gram - B
  have hM : gram.IsSymm := IsSymm.ext fun i j => by
    simp only [gram, of_apply, hs _ j.isLt _ i.isLt]
  have hE : E.IsSymm := (hM.smul _).sub (isHermitian_iff_isSymm.mp hB.isHermitian)
  have hb (i j : Fin n) :
      (if j = i then (123 : ℝ) else 0) ≤ E i j ∧
      E i j < 1 + (if j = i then (123 : ℝ) else 0) := by
    simp only [E, B, gram, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, scaled,
      of_apply, Int.cast_one, div_one, floorTable, Int.cast_sub, apply_ite Int.cast,
      Int.cast_ofNat, Int.cast_zero, Fin.val_inj, eq_comm (a := j)]
    obtain ⟨hl, hu⟩ := roundQ_bounds (A i j)
    constructor <;> linarith only [hl, hu]
  have he : E.PosDef := by
    apply Paley.Higher.posDef_of_strictDiagDom hE
    intro i
    have hi := (hb i i).1
    rw [ite_eq_left rfl] at hi
    have hx (j : Fin n) : |E i j| ≤ 1 + if j = i then (123 : ℝ) else 0 := by
      rw [abs_of_nonneg (le_trans (by split <;> norm_num) (hb i j).1)]
      exact (hb i j).2.le
    refine (sum_le_sum fun j _ => hx j).trans_lt ?_
    simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      sum_ite_eq', mem_univ, ↓reduceIte]
    have hn' : (n : ℝ) ≤ 122 := by exact_mod_cast hn
    linarith only [hi, hn']
  have hpos : 0 < (scaleQ : ℝ) := by norm_num [scaleQ]
  have hh := (he.add hB).smul (inv_pos.mpr hpos)
  simpa only [E, sub_add_cancel, inv_smul_smul₀ hpos.ne'] using hh

end Certificate

/-! ## Row 9 coefficients and branch stiffness -/

@[expose] def gam : ℚ := 712725187 / 100000000000
@[expose] def eta : ℚ := 61284508619 / 1000000000000
@[expose] def m0 : ℚ := 4309034766297 / 1000000000000
@[expose] def m1 : ℚ := 6179625943 / 200000000000
@[expose] def m2 : ℚ := 763914401 / 125000000000
@[expose] def b' : ℚ := 589606585345000000000000000000000000 / 1016183833979606137537058711169612817
@[expose] def lam' : ℚ := 9846595817617280897837267811636410 / 1016183833979606137537058711169612817
@[expose] def z' : ℚ :=
  1441068521839070158621453855311407883 / 4064735335918424550148234844678451268

@[expose] def d : ℕ → ℚ
  | 0 => 72873247790000000000000000000000000 / 1016183833979606137537058711169612817
  | 1 => 9467048410000000000000000000000000 / 1016183833979606137537058711169612817
  | 2 => 24115216114000000000000000000000000 / 1016183833979606137537058711169612817
  | 3 => 3248353304000000000000000000000000 / 1016183833979606137537058711169612817
  | 4 => 4510539598000000000000000000000000 / 1016183833979606137537058711169612817
  | 5 => 988125631000000000000000000000000 / 1016183833979606137537058711169612817
  | 6 => 935527466000000000000000000000000 / 1016183833979606137537058711169612817
  | 7 => 279760106000000000000000000000000 / 1016183833979606137537058711169612817
  | 8 => 343055249000000000000000000000000 / 1016183833979606137537058711169612817
  | _ => 0

/-- Factor relating the inner parameters to the outer precision. -/
@[expose] def r : ℚ := 1 + eta ^ 2 * m0

/-- Unscaled inner kernel. The outer test scales each coefficient by `r`. -/
@[expose] def kernel : ℕ → ℚ
  | 0 => z' - d 0
  | 1 => -(lam' + d 1) / 4
  | 2 => -(3 * (1 - b') / 4 + d 2) / 12
  | k => -d k / 12

/-- The JSON stiffness numerators in separator order, extended by zero. -/
@[expose] def stiffness : Table := readTable [
    [260358001702, -7357322963, -7357322963, -7357322963, -35717607203, -35717607203,
     -35717607203, -278141778, -278141778, -278141778, -369959889, -369959889, -369959889,
     -81069633, -81069633, -81069633, -81002166, -81002166, -81002166, -24333839, -24333839,
     -24333839],
    [-7357322963, 248669112123, -28362182685, -28362182685, -9801577151, -43976919, -43976919,
     -35723596217, -80844, -80844, -278192356, -146, -146, -369992091, 0, 0, -84774423, 0, 0,
     -82206018, 0, 0],
    [-7357322963, -28362182685, 248669112123, -28362182685, -43976919, -9801577151, -43976919,
     -80844, -35723596217, -80844, -146, -278192356, -146, 0, -369992091, 0, 0, -84774423, 0, 0,
     -82206018, 0],
    [-7357322963, -28362182685, -28362182685, 248669112123, -43976919, -43976919, -9801577151,
     -80844, -80844, -35723596217, -146, -146, -278192356, 0, 0, -369992091, 0, 0, -84774423, 0,
     0, -82206018],
    [-35717607203, -9801577151, -43976919, -43976919, 241159234818, -7105623, -7105623,
     -9813368208, -11492, -11492, -35723769438, -21, -21, -278301173, 0, 0, -382507831, 0, 0,
     -88841346, 0, 0],
    [-35717607203, -43976919, -9801577151, -43976919, -7105623, 241159234818, -7105623, -11492,
     -9813368208, -11492, -21, -35723769438, -21, 0, -278301173, 0, 0, -382507831, 0, 0,
     -88841346, 0],
    [-35717607203, -43976919, -43976919, -9801577151, -7105623, -7105623, 241159234818, -11492,
     -11492, -9813368208, -21, -21, -35723769438, 0, 0, -278301173, 0, 0, -382507831, 0, 0,
     -88841346],
    [-278141778, -35723596217, -80844, -80844, -9813368208, -11492, -11492, 241158705314, -19,
     -19, -9813533384, 0, 0, -35723903218, 0, 0, -291827182, 0, 0, -386903020, 0, 0],
    [-278141778, -80844, -35723596217, -80844, -11492, -9813368208, -11492, -19, 241158705314,
     -19, 0, -9813533384, 0, 0, -35723903218, 0, 0, -291827182, 0, 0, -386903020, 0],
    [-278141778, -80844, -80844, -35723596217, -11492, -11492, -9813368208, -19, -19,
     241158705314, 0, 0, -9813533384, 0, 0, -35723903218, 0, 0, -291827182, 0, 0, -386903020],
    [-369959889, -278192356, -146, -146, -35723769438, -21, -21, -9813533384, 0, 0, 241157607428,
     0, 0, -9814060801, 0, 0, -35782821923, 0, 0, -310968220, 0, 0],
    [-369959889, -146, -278192356, -146, -21, -35723769438, -21, 0, -9813533384, 0, 0,
     241157607428, 0, 0, -9814060801, 0, 0, -35782821923, 0, 0, -310968220, 0],
    [-369959889, -146, -146, -278192356, -21, -21, -35723769438, 0, 0, -9813533384, 0, 0,
     241157607428, 0, 0, -9814060801, 0, 0, -35782821923, 0, 0, -310968220],
    [-81069633, -369992091, 0, 0, -278301173, 0, 0, -35723903218, 0, 0, -9814060801, 0, 0,
     241156736651, 0, 0, -9861416327, 0, 0, -35798219433, 0, 0],
    [-81069633, 0, -369992091, 0, 0, -278301173, 0, 0, -35723903218, 0, 0, -9814060801, 0, 0,
     241156736651, 0, 0, -9861416327, 0, 0, -35798219433, 0],
    [-81069633, 0, 0, -369992091, 0, 0, -278301173, 0, 0, -35723903218, 0, 0, -9814060801, 0, 0,
     241156736651, 0, 0, -9861416327, 0, 0, -35798219433],
    [-81002166, -84774423, 0, 0, -382507831, 0, 0, -291827182, 0, 0, -35782821923, 0, 0,
     -9861416327, 0, 0, 235706123092, 0, 0, -11632442058, 0, 0],
    [-81002166, 0, -84774423, 0, 0, -382507831, 0, 0, -291827182, 0, 0, -35782821923, 0, 0,
     -9861416327, 0, 0, 235706123092, 0, 0, -11632442058, 0],
    [-81002166, 0, 0, -84774423, 0, 0, -382507831, 0, 0, -291827182, 0, 0, -35782821923, 0, 0,
     -9861416327, 0, 0, 235706123092, 0, 0, -11632442058],
    [-24333839, -82206018, 0, 0, -88841346, 0, 0, -386903020, 0, 0, -310968220, 0, 0,
     -35798219433, 0, 0, -11632442058, 0, 0, 235130250901, 0, 0],
    [-24333839, 0, -82206018, 0, 0, -88841346, 0, 0, -386903020, 0, 0, -310968220, 0, 0,
     -35798219433, 0, 0, -11632442058, 0, 0, 235130250901, 0],
    [-24333839, 0, 0, -82206018, 0, 0, -88841346, 0, 0, -386903020, 0, 0, -310968220, 0, 0,
     -35798219433, 0, 0, -11632442058, 0, 0, 235130250901]]

/-- Exact input stiffness, with padding to allow restriction to the parent. -/
@[expose] def S (i j : ℕ) : ℝ := (stiffness i j : ℝ) / 1000000000000

/-- The input to the recurrence before scaling by `r`. -/
@[expose] def branchTest : Matrix (Fin 67) (Fin 67) ℝ :=
  of fun i j => branchEntry S (fun k => (kernel k : ℝ)) (delta : ℝ) i.val j.val

private def stiffQ (i j : ℕ) := (stiffness i j : ℚ) / 1000000000000

private def branchQ := branchEntry stiffQ kernel delta

private def smallBits : ℕ := chunks [
  0x280003000060000c000880011000220002c00058000b000c20017c002e800190002a0004c013a,
  0xc00018000b0001e0003c003280009000120007c002a8004b00506000040000800010000a00014,
  0x1e001940007800090003e00024002a802870000200004000280001000020000c000180003000220,
  0xf0003e0002400048028d00002000140000800010000600004000180011000060000c00058000300,
  0x78000f0052a000140000800010000600004000080011000060000c00058000300006001940007800,
  0xc014a800010000200014000080001000260000400008000b000060000c0033800030000600084000,
  0xa540000800050000200004000980001000020002c000080003000ce0000c000180021000060003,
  0x600a54000280001000020004c0000800010001600004000080067000060000c00108000300006,
  0x21000020000c014a80001000020004c0000800010001a0000400008006700002000040010800030,
  0x338000100002000840000800010052a000040009800010000200034000080001000ce00004000080,
  0x400068000100002001a40000800010004200004000080295000260000400008000d000020000400,
  0x2000840000800010052a0000400068000100002001a4000080001000420000400008029500002000,
  0x200a54000080001000d2000040000800230000200004014a8000d00002000040034800010000,
  0x290000200004014e8006900002000040011800010000200a540000800690000200004001180001,
  0x14e800010053a0000400008029d000520000400008029d00002000a40000800010053a0000400008,
  0x40]

private def branchBits : ℕ := chunks [
  0xffa47ffbeffff5ff8bbffd180002fff85fffdc00017ff98fffe20000bffec7fffaff481ffa94042c,
  0xfa34000680006ffdea0020400017fd9b000fdfd9fc023c7ffb8ffc5dffa2c00007fc94ffcc600003,
  0xa35efb51a8298595901d52012abfe6880000ffae5feb5c00007fd80ffeadffff3ffaa7fe2900001f,
  0xb70025ec6a44d9c380012c687ddf6abf9cabae212223e07d7b5d2f7bfff0f79e029fc00f484ce6d9,
  0xe80024f50ddf823c045c971d1096360040be8317f7ef000da1266405f27ffacff7d5ffdbbfec080b,
  0x400878b7f4fa221ffcac52a87604f00176636fbc52a8b9b7132f9aed9c692d8a8c4fff2a9458c8c0,
  0xffb3b23dcaa9f50d985a1dac88a94727b0866e0002c23768677f000021d1ebfe6d7ff9108d19fbfc,
  0x198a0484bfffc7ed65059ea0000bf8958d96500481ee8146007800b4e97f27806c00fb768ff31c65,
  0x37cf1afdf27cbff64d49553cbf9f95932e9f7aaf6feb8689b542ea87ff70f90e1fdc1bfe7485b2f0,
  0x1e8113b0281a000cbfd927f454ffff208e44077f8001afc275f651c1b608633905c869daccfd0180,
  0x33f82382684ffab604a2bf5c68293afa21a1c30409e48150b0000a049dc10cf8000100c520161400,
  0x9ffd83fff880ba5006a9fffdbf2127f38900002039d3ffcf80090fbc8201e83ff9280feb00099ff1,
  0xff06617104250380073013a201293ffec8af4907df9ff343ec157f7f0ffd4e11b3c061e7ffdeff77,
  0x100bca002c4000280549004520004c03917fc82fffee02ea3fda68000d01955fd7ac06f98144e,
  0x2087cf6b016e603fe3fc6c815d101389f1b64086576ba2fea3207013ed82805e7000020169c04a08,
  0xa9c237180bc4fffbdfef0bffa07fff10183a0009c3268839eb00005f134bfbe97fe890ea620b4540,
  0x1a0329bfaf380df302899fe0bc2e2284a05000e60274402507ffd915ea20fbabfe687d82efefc9ff,
  0x700aa600004029a80855000020161c00448000300a720071c00098070eff8edfffdc05d37fb39000,
  0x7f880ffd0e1d42c16a68040ef9fca030b407f77f8e502cb602703e394811cced781fd5b40e417dc2,
  0xe5e57ed40e887601eb400c774d8cfc3e1feba33a8780265000c7b559c0013866090754e0000be323,
  0xe674011480008ff14201473fffc7f30300b99fdc7bfb3a809befbdb9f95ac034f7efe8ff0d1fff83,
  0xe15fa1abfd4180f66fe33a07f1bfe5e80000ff969febb400007fb94fffc60000bfe627ffc2fffe9f,
  0x8f00002006fbff6f80000ffff5fe0f3fff3803d0ff1960000c02ea7eecd0002601833f8158002501,
  0xd824b703af1fffdc2d6582ae900009fee6bff3a8012906c6602d2c000a7fc5affef200034055c803,
  0x409487ff7afffe602bebff278002b038f5fe283fff0819bcfcf2e000741e987ed95039ea0619be71,
  0xf8724245880142fd1560f3e400337b9870ce5e01f33e2e482a60ee45202cd4000180b9b023220000,
  0x6c9e02b04000a7fc62ffe9e0003405a5800030068a028e400007fa610405e0010bfe3d81f7f000b5,
  0x9c0fceea000741e957ed95039ee0619be71b824bb03ae9fffdc2d6a82ad300009fee83ff33801290,
  0x2182b10ee79e029fc000180b0f020560000409007ff8cfffde02c03fed28002b038b5fe2bbffef81,
  0xf400007fc930426a00123fe0a81fc3000b5f8a0c24e08013efd13e0f6ec00337b9e90d14a01ecbe3,
  0xdfbc1bedd1804a50046603773e8fe7ef7a6ecd208e54039d51c12f745dfd0b6638a80003009de02c,
  0xfff9dffffbffc17ff4cffffe001a4002b80000ffe05ffd2400008019100255ff98bfe6a7fe02fd5a,
  0x9f000420015bff9b80016ffd9a0065bff5e8011cff90dff89bffb080000ffef1ffbfc00007fff2,
  0xfcc7fd12ffefdfff3c05248039700002003b4003e80000ffefa00133fffe8010effffe00023ff9d8,
  0xff401a27fde50000a015f3feb3803c900905fefb4081280d030002201b04019c7fffb034aa02703f,
  0xe9fec04034b7f1c9003720000400d5802b90000200864000d80001002ea001740003802c2ffe19ff,
  0x90143600003fafa80056fff8e04cc40487800b0fecaa016a4015a7fd9300d620068bf95480820fcf,
  0x80482ff7d6040cc06778001100d8e00cabfffd81a8501275ffe63fe8e7ff52fff9e02b940003810d,
  0x11980001003c60003c00008016f000460001c015c7ff0affffa00d13feed8000500af5ff59c01e5,
  0x24b400587f69900c2200acbfecb806ff00341fcb4c04587e7fcff66201b73f9358016b00002005bc,
  0xde000d3e9958034b0025d1937c07ff80341c7e060001c08c280a8300001fdb24005c7ffc70262e0,
  0x230001200004001b7ffeb000020012bffec80001000d5fff0c002e8006efff720073c00b97cfc700,
  0x380096ffffdffe0c00658003cffeda00273ff7780023000020008c001b80001000520000c0000800,
  0x400158086f0072600003fff5800070000200014002280002fffae0010c00007ffd30012dffffbffe,
  0xfffec022f7fbf10000a0290bfe6e804eb00871fdebc036d8058b0000203c8c03bb80001001520015,
  0xff1dfd8c403907e7d30041e00004010b803490000200cfbfff47ffff003b9fff840004804d0ffd7d,
  0x1c3004ba00003ff33805250000e0035c02d38001cff4e202fc400337fc130144a000bbf9d2810eef,
  0x280a40ff9ba013ac021c7f7ad00dce015fc000080f6100de600004005c8002b00056024a4000080,
  0xcc00e480001003c200b04000080308fffddffffc00ef7ffa10001201313ff617fffb008bdfef9400,
  0xa016240004800b100b8200073fd5c80c57000c9ff03c05378002efe796045fbffc27f66100ec9fa1,
  0x1a00064000a800af00117dc443ffed7ffeeb2441ff63bff8f81e810000200994016080000ffe7,
  0x500012000040000800030000200014000380000ffff9ffffc0000800070001200003fff87fff9,
  0xffc7ffff0000200023fffb7fffeffffe0001400008000efffde0002bfffd8001b000320001400008,
  0x41bff6280315005ae0000c01068011300002010ac01b780000ffff1ffff4000080004ffffa00003f,
  0x7a00004004b80007000020017c000a8000300191fff140000800d4ffec60000400cc7ff5f001e600,
  0xd00045ff7cc00d680082ffeb2006fc00277fce1004c5feecbff4280186ff7ea001dc000080073001,
  0x7fec5006e200994000180221001ce0000402b2800030063a007c400007fe21000b5fffdc01bd801e,
  0x800850000200004002e7ffff0000600313ffe180001001a9ffd7c000080198ffeba003cc0083,
  0x83ff06801d300101ffd6400ed8004cff9e200a63fddb7fe9700341ff0bc002d80001000ba0022c,
  0xffa0000bfff87fff34b699ffffc0000f7aad0000600d6c010b80000ffcde001fbfffb80371003f20,
  0xff00001ffffc000080000ffffe0000400007ffff0000200003ffff8000300001ffff400017fffcff,
  0xf8000100005fffec000080002ffff60000400027fffaffffe0001bfffd8000affffe00003ffff7ff,
  0xc0075800ccffcf20058c00a0800010057e00d5c000080001000020000400007ffff000020000bfff,
  0x1b4005a8000100149fffec0000800590000e0000c00737ffc2ffffe00343ffa180001003c9ffda,
  0xe60047400047fee10044600073ffa3801d70001dff67401827ff92ffc5a0053bfdb68006f00002,
  0x1003c9ffdac0075800ccffcf20061c008a80001008a60000400488009100001ffe540072800010,
  0xd380057000020016c00428000100121ffff400008005afffde0000c00717ffc4ffffe00343ff9f80,
  0x84008380003000c60049400047fefb0048e00073ffa2801f10001dff6a4019c7ff8effc7a00593fd,
  0xe0000400047ffff0000200013fffd8000b0001dffffc00268003d27f96000040065800b300001fff,
  0xfffc5fffdc00097fff10000a0000400028000700002000140000800010000a0000c000080004ffff,
  0x150001a00003fffa800010000200064000780000fffea0002400027fffd0001a0000bfff88000a,
  0xc8000300002000d3fff8800010006dfff5c00008006efffb2000f4001f7ffab0014a00b8c00008,
  0xf54003a80010ffe7e002a3ff8d7ff9d000c1ffbcc000e800010003a000b400008002700002000040,
  0x7a000fbffd5802f500002002ac003680000fff320007bffff800bb000ea00023ffc38007700039ff,
  0x900046000040011800010000200063ffff8000100069fffc4000080036fffaa0000400377ffd9000,
  0x8007700011ffe34003f8001cfffaa001ec00087ff4100169ffc6bffd080064ffdfe0005c00008001,
  0x417f5e109551ffebc05757fc92ff9b1fff340659800010016e001d400007ffa90004dffffc005c,
  0xb30b7939684b48e4f65e16bffd6920176327e000a49dd07a77701499f8134c1708012b09569f4384,
  0x7c5f608c000186576e7e560090415cb7384b0016a03c4affbd801f6ffd959588bff67782d89bbf21,
  0xcb15fadfebac1f767d634ffd45fddd4236a7ffc1018b5fef53fff87ff0d017420079c01717fff903,
  0xe7e30501ff2003ebf488809c4fa535f65c3b5d17fe9efc3edf6c1430e180081094aa010f3ffec801,
  0x42f127c97cff9c9fcd042db2818eb0004e19c341aea80002f92a9f9fa3ff4487b210313201043eba,
  0xfde1bc315813c94d66200f94eb037234affd8dea276a6e27d6913ca7592433fac57a6a144e25ffa1,
  0xde7600004060d807eb00121f9e3bf3c17ff2501db201703fe267fed6facd1ff56c045081a3b05275,
  0xfd90034a2bf7bfd7583ec2fac75ffa8bfb98846f6fff8202ec3fe037fff0ffcfa030e3fffb7e682f,
  0x77d814fc50e03fbc009b7e89501381f4d2bec5276bc0ffe2df8673ee13861af00102128ec020d7f,
  0x6c05c17fc5b00019ffdc4055080001007c20009c342a8367700005f2bbbf40b7fe870f6420615402,
  0xdfa623c28b807ccfacbdf14fbb91483e5effff60bf0c3c8c80005060bdfedec00a67fe8907156000,
  0xdaace0000c05307fd41000020306bf0d48004301bbdf8e0c002d7ff8af62920050bffcf7beb9000c,
  0x1fc6fb2c201a6bf14c7ecfefffc1fe1abe5d3744dcfcfb601fcba6c68022afc3d59d483fb9080233,
  0xdf480698fffcdffd7c041180002ffdc604884000980019021ea00094021481baaff506027fc09478,
  0x3c4000283012ff7060053bff2d838cd0003602aa3fe3b8000effdfe02dd400007fffd0042a00003f,
  0x260016c004f7b0950027dfff63df0080066fd4f5e0fa403d97d70af8981dcf3c1f217fffb05f3e1e,
  0x8ffe9e0271bfe757ffcefff020291bfffb803a50000603083ff0f8000101d01f87c4002480dacfc6,
  0x802b50002dfe38c00d17f71cfe651f9fd3feaf7f82afe392049fc000a80e2700f69fffec019381a6,
  0x12a951c19012b5ee87e6392800070232a0231400007f7a0ff4e5fff1c0a878029d00161fe4c3fb8d,
  0x374000b7ff8cffc21ffaf3fff8803a6ffc4dfadcbedcf7f06f0110a0377401b07d1d66eed9f3804,
  0xf9dffcdc057480001001d20021400007ffb8ffef5ffff400728009300011ffe13ff9280021000160,
  0xa0feefdfcad3f3fe7fda0fefedfc9ac09408001501c0a01e9bfffd8030503531ffd4c04997fcf4ff,
  0x1803a30000e04924048e80000ff111fea33ffe381509004ee002c3fccb7f6d500566000d3fc4e801,
  0xbfdcb7eb82fff1dfe3ebfb0e7e7d30165e00004044e81429000020218400528002d000be0233c000,
  0x8fc0c0000802f10006e0000400ab7facb0000e00ef3fdd68001cffebdfcb6400337ffe4fea42000b,
  0xfffdfff7bff8a8003cfff4dffcf3ff77801faf9f8e0062c00357d32b0005600d32329e7e69502197,
  0x290130a00003fffd7ffeb00002000a3ffe48000300001ffecc00008000effec5ffffbffff7ff60f,
  0xfd7f4db0005dfefd3f5887ff84ff279fd7b3f43980b2f000020220c0a258000100f8a002d4001680,
  0x8402167ffe7006e20000401ce8008b0000200903fd728000900751fee0c000e7ffc8fe52a00193ff,
  0x9ff6bc00417fffeffc4a0013bff0f7fc8eff765ffc5bff0b7fbf50078600014019d8028900002004,
  0xffe3dfffa2c9107fff8ffb1a07a0c00018034f0032a00003ff4b7feb8fffee00fdc001e80022ffd7,
  0xfff8ffffa0000400028000cffffe00003fffe800010000a0005c000580002fffce000640053f7110,
  0xf977fe02ff85e010640002802c3005260000400768056700001fffe3fffe80001000060001c00007,
  0x6d400007feeaffd85fffdc01fa8002d00041ffb8bfeca8008100015ff82c00267fe42ff8c9feedbf,
  0xf1ff81c00077ff0aff88dffe4bff577fe2eff6da008cc0000801d1007520000401b9800030072200,
  0xcfff060003fbd568000100192000b400008001cffe0e00004007c7ff4d00011fff13fecd8001cfff,
  0x80001000060000400008000700002000040003800010000600023ffff800050000e0002bfff7a5b4,
  0xff967fc1cfff1dffb1bff0f7fba70049e0000400d0804ff0000200004000080000ffffe0000c0000,
  0xbcc000080105000960000400377ff1100006003c3ff9f80008fffd5ff60c000e7fffeffbde0003b,
  0x1ba0000c00047ffbcffece0007400007ff8500021ffe4bff8c7ff1afff81ffe1bff79800d3000020,
  0xf300005fffdbfff87ffe2ffff9fffabfff88004f27f9600004005b8005500001ffee3ffd87ffff00,
  0x17feff0061e00004000b8000b00001fffdbfffc80001000360000c00007fff8fffea0001400007ff,
  0x3ffe57ffb2ffffe0036c000080008fff89ffd84000e80002ffefe00043ffcd7ff0effe35fff13ffc,
  0x944d68a854570012df483bfbd37fe350a446045c401a07ff26fffba048b40000800c5000ba0000,
  0x8d4e03663ff987ff590018e035e4057f803b50013aeca4d036c80043a86865f7b40a0672b8cf84d6,
  0xfb8ffe0e035e405cd800c71a1321c9abffec7d0c8fe5c9fae3c700484140ffc41f575bfc2e7fa830,
  0x14800c71a1521c933ffec7d0eefe4c5fae3c7019840b0ffc41f585bfb8e7fa8308dd603093ff987f,
  0xc82647feb2d655de860bb5ddb34a91dbd1f47fbbeef7e66ceb6528704431167aadd22f920edae89,
  0xe000246506839b9003fdfb033fd508004b07cda035c3fff97fc5d00045fff4c0591804f5008f276f,
  0x123291c1c73801fefd889fe784002583edd01661fffcbfe527fe98fffa6030bc001189b8f0aab,
  0xe2cafffc1f768bfb2174980fb195fd28ba7a37f866ffd05a012be6167f695db1820008c4dd285535,
  0x1082a0d02e49fffec01e480142ff9fe0898405337ffcaff935ffefbffb180a3b007b201a2be55b7,
  0x4bc01b0ccf31000420a8840b7f7fffb007c2003abfe7f8229d01335fff2bfe617fef2ffec602bb40,
  0x8e000a3ff747ffeb0001a0262c01f37db98fe239fdf5c06ee80d0f00768dfb93c9577e050a3e3604,
  0x50001206fdc07a08000304246023d400147ff08ffefe00034052880009037ce03d7c0001820e9013,
  0x805430000200a6400717ff8900b3600e33e7e380265002a1f4cac00688003a8d00df054bf6eae3f9,
  0xb8887fe2cffe016488400138000b03d3a0001c04a2804bd0000200ab4004e7ff8900d460001c047d,
  0x84c019fa5b4cffe65ffe47bd568000300b3a00bc40000806dd00006015fc01938000100bae00e6f,
  0x24ff2c0001803d9000060]

set_option maxHeartbeats 5000000 in
-- Evaluate all congruence rows together to share the matrix entries.
set_option maxRecDepth 4096 in
private theorem stiffQ_check :
    Certificate.check 22 stiffQ (fun j =>
      smallBits >>> (19 * (j * (45 - j) / 2))) (25600 * scaleQ) = true := by
  decide +kernel

theorem degree8_branchStiffness_posDef : (of fun i j : Fin 22 => S i j).PosDef := by
  have hs : ∀ i j : Fin 22, stiffQ i j = stiffQ j i := by decide +kernel
  have hp := Certificate.sound (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun i hi j hj => hs ⟨i, hi⟩ ⟨j, hj⟩) stiffQ_check
  simpa [S, stiffQ] using hp

set_option maxHeartbeats 5000000 in
-- Evaluate all congruence rows together to share the matrix entries.
set_option maxRecDepth 4096 in
private theorem branchQ_check :
    Certificate.check 67 branchQ (fun j =>
      branchBits >>> (19 * (j * (135 - j) / 2))) (25600 * scaleQ) = true := by
  decide +kernel

theorem degree8_branchTest_posDef : branchTest.PosDef := by
  have hs : ∀ i j : Fin 67, branchQ i j = branchQ j i := by decide +kernel
  have hp := Certificate.sound (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun i hi j hj => hs ⟨i, hi⟩ ⟨j, hj⟩) branchQ_check
  suffices h : branchTest = of fun i j : Fin 67 => (branchQ i j : ℝ) by rwa [h]
  ext i j
  simp only [branchTest, branchQ, of_apply, branchEntry, cross]
  split_ifs <;> simp [stiffQ, S]

/-- The unscaled form in the branch test. -/
@[expose] def degree8TreeQuad (v : FreeFourInv →₀ ℝ) : ℝ :=
  altKernelQuad (fun k => (kernel k : ℝ)) v

private lemma kernel_tail (k : ℕ) (h : 8 < k) : (kernel k : ℝ) = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 9 := ⟨k - 9, by omega⟩
  simp [kernel, d]

private lemma entry_eq (x y : FreeFourInv) :
    altKernelEntry (fun k => (kernel k : ℝ)) x y =
      if twoColors (treeStrip x.val y).val then
        (kernel (treeStrip x.val y).val.length : ℝ) else 0 := by
  unfold altKernelEntry
  dsimp only
  by_cases h : (treeStrip x.val y).val.length ≤ 8
  · simp [h]
  · simp [h, kernel_tail _ (Nat.lt_of_not_ge h)]

theorem degree8TreeQuad_zero : degree8TreeQuad 0 = 0 := by
  simp [degree8TreeQuad, altKernelQuad]

/-- Stiffness evaluated on the retained coordinates. -/
@[expose] def degree8RetainedQuad (i : Fin 4) (v : FreeFourInv →₀ ℝ) : ℝ :=
  let u := fun s => v (retainedVertex i s)
  u ⬝ᵥ (of fun a b : Fin 22 => S a.val b.val) *ᵥ u

theorem degree8RetainedQuad_zero (i : Fin 4) : degree8RetainedQuad i 0 = 0 := by
  simp [degree8RetainedQuad, dotProduct]

theorem degree8RetainedQuad_nonneg (i : Fin 4) (v : FreeFourInv →₀ ℝ) :
    0 ≤ degree8RetainedQuad i v := by
  have h := degree8_branchStiffness_posDef.posSemidef.dotProduct_mulVec_nonneg
    (fun s => v (retainedVertex i s))
  rw [star_trivial] at h
  exact h

/-! ## From the three-child test to the whole tree -/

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

private lemma color_inj (i : Fin 4) : Function.Injective (branchColor i) :=
  fun _ _ h => Fin.succ_injective _ ((Equiv.swap 0 i).injective h)

private lemma color_exists {i j : Fin 4} (h : j ≠ i) : ∃ c, branchColor i c = j := by
  have aux : ∀ i j : Fin 4, j ≠ i → ∃ c, branchColor i c = j := by decide +kernel
  exact aux i j h

private lemma sep_bound (s : Fin 22) : sepDepth s < 8 := by unfold sepDepth; omega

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

private abbrev weight := altKernelEntry fun k => (kernel k : ℝ)

private def off (x y : FreeFourInv) : ℝ :=
  if x.val.head? = none ∨ x.val.head? ≠ y.val.head? then weight x y else 0

private lemma off_symm (x y : FreeFourInv) : off x y = off y x := by
  unfold off weight
  rw [altKernelEntry_symm]
  by_cases h : x.val.head? = y.val.head? <;> simp [h, Ne.symm]

private lemma weight_child {j : Fin 4} {x : FreeFourInv} (hx : inBranch j x)
    (y : FreeFourInv) : weight (leftMul j x) (leftMul j y) = weight x y := by
  simp only [weight, altKernelEntry, leftMul_inBranch_head hx, treeStrip, leftMul_invol]

private lemma quad_off {i : Fin 4} {v : FreeFourInv →₀ ℝ}
    (hv : ∀ w ∈ v.support, inBranch i w) :
    degree8TreeQuad v -
      ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), degree8TreeQuad (degree8Child i v j) =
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
  unfold degree8TreeQuad altKernelQuad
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

private lemma block_data (c : Fin 3) (s : Fin 22) :
    (branchIndex c s).val ≠ 0 ∧ child (branchIndex c s).val = c.val + 1 ∧
    slot (branchIndex c s).val = s.val ∧ depth (branchIndex c s).val = sepDepth s := by
  simp only [branchIndex, depth, child, slot, sepDepth, Nat.add_sub_cancel,
    Nat.succ_ne_zero, ↓reduceIte]
  omega

private lemma block_cases (a : Fin 67) :
    a = 0 ∨ ∃ c s, a = branchIndex c s := by
  by_cases h : a.val = 0
  · exact Or.inl (Fin.ext h)
  right
  refine ⟨⟨(a.val - 1) / 22, by omega⟩, ⟨(a.val - 1) % 22, by omega⟩, Fin.ext ?_⟩
  simp only [branchIndex]
  omega

private lemma block_sum (f : Fin 67 → ℝ) :
    ∑ a, f a = f 0 + ∑ c : Fin 3, ∑ s : Fin 22, f (branchIndex c s) := by
  rw [← Fintype.sum_prod_type' (fun c s => f (branchIndex c s)),
    ← Finset.add_sum_erase _ f (Finset.mem_univ 0)]
  refine congrArg (f 0 + ·) ?_
  symm
  apply Finset.sum_bij (fun p _ => branchIndex p.1 p.2)
  · exact fun p _ => Finset.mem_erase.mpr
      ⟨fun he => (block_data p.1 p.2).1 (congrArg Fin.val he), Finset.mem_univ _⟩
  · rintro ⟨c, s⟩ _ ⟨d, t⟩ _ he
    simp only [branchIndex, Fin.mk.injEq] at he
    exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  · intro a ha
    obtain ⟨c, s, rfl⟩ := (block_cases a).resolve_left (Finset.mem_erase.mp ha).1
    exact ⟨(c, s), Finset.mem_univ _, rfl⟩
  · exact fun _ _ => rfl

private lemma color_sum (i : Fin 4) (f : Fin 4 → ℝ) :
    ∑ c : Fin 3, f (branchColor i c) =
      ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), f j := by
  apply Finset.sum_bij (fun c _ => branchColor i c)
  · exact fun c _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, branchColor_ne i c⟩
  · exact fun _ _ _ _ he => color_inj i he
  · intro j hj
    obtain ⟨c, hc⟩ := color_exists (Finset.mem_filter.mp hj).2
    exact ⟨c, Finset.mem_univ _, hc⟩
  · exact fun _ _ => rfl

private lemma slot_depth (i : Fin 4) (c : Fin 3) (s : Fin 22) :
    sepDepth (childSlot i c s) = sepDepth s := by
  have aux : ∀ i c s, sepDepth (childSlot i c s) = sepDepth s := by decide +kernel
  exact aux i c s

private lemma slot_color (i : Fin 4) (c : Fin 3) (s : Fin 22) (h : sepDepth s ≠ 0) :
    branchColor (branchColor i c) (sepRay (childSlot i c s)) =
      Equiv.swap 0 i (branchColor c.succ (sepRay s)) := by
  have aux : ∀ (i : Fin 4) (c : Fin 3) (s : Fin 22), sepDepth s ≠ 0 →
      branchColor (branchColor i c) (sepRay (childSlot i c s)) =
        Equiv.swap 0 i (branchColor c.succ (sepRay s)) := by decide +kernel
  exact aux i c s h

private lemma slot_ray (i : Fin 4) (c : Fin 3) (s t : Fin 22)
    (hs : sepDepth s ≠ 0) (ht : sepDepth t ≠ 0) :
    sepRay (childSlot i c s) = sepRay (childSlot i c t) ↔ sepRay s = sepRay t := by
  rw [← (color_inj (branchColor i c)).eq_iff, slot_color i c s hs, slot_color i c t ht,
    Equiv.apply_eq_iff_eq, (color_inj c.succ).eq_iff]

private def canonical (s : Fin 22) (same : Bool) : ℕ :=
  if sepDepth s = 0 then 0 else 3 * (sepDepth s - 1) + if same then 1 else 2

-- The table depends only on the two depths and whether the two rays coincide.
private lemma stiffness_canonical : ∀ s t : Fin 22,
    stiffness s.val t.val = stiffness (canonical s true)
      (canonical t (decide (sepDepth s = 0 ∨ sepRay s = sepRay t))) := by
  decide +kernel

private lemma slot_stiffness (i : Fin 4) (c : Fin 3) (s t : Fin 22) :
    S (childSlot i c s).val (childSlot i c t).val = S s.val t.val := by
  unfold S
  rw [stiffness_canonical, stiffness_canonical s t]
  by_cases hs : sepDepth s = 0
  · simp [canonical, slot_depth, hs]
  by_cases ht : sepDepth t = 0
  · simp [canonical, slot_depth, ht]
  simp [canonical, slot_depth, slot_ray i c s t hs ht]

private lemma vertex_block (i : Fin 4) (c : Fin 3) (s : Fin 22) :
    branchVertex i (branchIndex c s) =
      leftMul (branchColor i c) (retainedVertex (branchColor i c) (childSlot i c s)) := by
  obtain ⟨hn, hc, hs, _⟩ := block_data c s
  unfold branchVertex
  rw [ite_eq_right hn]
  simp only [child, hn, ↓reduceIte, Nat.add_right_cancel_iff] at hc
  have h1 : (⟨((branchIndex c s).val - 1) / 22, by omega⟩ : Fin 3) = c := Fin.ext hc
  have h2 : (⟨slot (branchIndex c s).val, Nat.mod_lt _ (by decide +kernel)⟩ : Fin 22) = s :=
    Fin.ext hs
  simp only [h1, h2]

private lemma vertex_head (i : Fin 4) (c : Fin 3) (s : Fin 22) :
    (branchVertex i (branchIndex c s)).val.head? = some (branchColor i c) := by
  rw [vertex_block, leftMul_inBranch_head (retainedVertex_mem ..).1]
  rfl

private lemma off_mem {i : Fin 4} {x y : FreeFourInv} (hx : inBranch i x)
    (hne : off x y ≠ 0) : x ∈ Set.range (branchVertex i) := by
  cases hh : x.val.head? with
  | none => exact ⟨0, Subtype.ext (List.head?_eq_none_iff.mp hh).symm⟩
  | some j =>
    have hj : j ≠ i := by simpa [inBranch, hh] using hx
    have hy : inBranch j y := by
      intro he
      simp [off, hh, he] at hne
    have hw : weight x y ≠ 0 := by
      intro he
      simp [off, he] at hne
    have hc : twoColors (treeStrip x.val y).val ∧ (treeStrip x.val y).val.length ≤ 8 := by
      by_contra hn
      simp [weight, altKernelEntry, hn] at hw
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
    have hr : isRetained j 8 w := altWord_cross_in_retained hab hc.2 hb (by
      rw [heq]
      simp [inBranch, leftMul_inBranch_head hy])
    obtain ⟨c, rfl⟩ := color_exists hj
    obtain ⟨t, ht⟩ : w ∈ Set.range (retainedVertex (branchColor i c)) := by
      rw [range_retainedVertex]; exact hr
    obtain ⟨s, rfl⟩ := (childSlot_bijective i c).2 t
    exact ⟨branchIndex c s, by rw [vertex_block, ht, leftMul_invol]⟩

private def parentIndex (s : Fin 22) : Fin 67 :=
  if s.val = 0 then 0 else
    branchIndex (sepRay s) (if sepDepth s = 1 then 0 else
      ⟨3 * (sepDepth s - 2) + (sepRay s).val + 1, by have := sep_bound s; omega⟩)

private lemma parent_left : ∀ s, parentSlot (parentIndex s).val = s.val := by decide +kernel

private lemma parent_right : ∀ a : Fin 67,
    parentSlot a.val = 22 ∨ ∃ s, parentIndex s = a := by decide +kernel

private lemma vertex_parent : ∀ (i : Fin 4) (s : Fin 22),
    branchVertex i (parentIndex s) = retainedVertex i s := by decide +kernel

private lemma pad_left (a : ℕ) : S 22 a = 0 := by
  have h : stiffness 22 a = 0 := by
    change (([] : List ℤ)[a]?).getD 0 = 0
    simp
  simp [S, h]

private lemma pad_right (a : Fin 67) : S (parentSlot a.val) 22 = 0 := by
  have h : ∀ b : Fin 67, stiffness (parentSlot b.val) 22 = 0 := by decide +kernel
  simp [S, h]

private lemma two_rays {a b u v : Fin 4} (hab : a ≠ b) (hu : u ≠ a) (hv : v ≠ b)
    (m n : ℕ) :
    twoColors ((a :: altWordList u a m).reverse ++ b :: altWordList v b n) ↔
      (m = 0 ∨ u = b) ∧ (n = 0 ∨ v = a) := by
  simp only [twoColors, List.mem_append, List.mem_reverse, List.mem_cons]
  constructor
  · rintro ⟨p, q, _, hc⟩
    have ha := hc a (.inl (.inl rfl))
    have hb := hc b (.inr (.inl rfl))
    constructor
    · cases m with
      | zero => exact .inl rfl
      | succ m =>
        have h := hc u (.inl (.inr (List.mem_cons_self ..)))
        right
        grind
    · cases n with
      | zero => exact .inl rfl
      | succ n =>
        have h := hc v (.inr (.inr (List.mem_cons_self ..)))
        right
        grind
  · rintro ⟨hm, hn⟩
    refine ⟨a, b, hab, ?_⟩
    intro z hz
    rcases hz with (rfl | h) | (rfl | h)
    · exact Or.inl rfl
    · rcases hm with rfl | rfl
      · contradiction
      · exact (alt_colors _ _ _ z h).symm
    · exact Or.inr rfl
    · rcases hn with rfl | rfl
      · contradiction
      · exact alt_colors _ _ _ z h

private def nextColor (i : Fin 4) (c : Fin 3) (s : Fin 22) :=
  Equiv.swap 0 i (branchColor c.succ (sepRay s))

private lemma next_ne (i : Fin 4) (c : Fin 3) (s : Fin 22) :
    nextColor i c s ≠ branchColor i c :=
  (Equiv.swap 0 i).injective.ne (branchColor_ne _ _)

private lemma next_eq (i : Fin 4) (c e : Fin 3) (s : Fin 22) :
    nextColor i c s = branchColor i e ↔
      second (branchIndex c s).val = child (branchIndex e s).val := by
  have h : ∀ c s, second (branchIndex c s).val =
      (branchColor c.succ (sepRay s)).val := by decide +kernel
  rw [h, (block_data e s).2.1]
  exact (Equiv.apply_eq_iff_eq (Equiv.swap 0 i)).trans Fin.ext_iff

private lemma vertex_word (i : Fin 4) (c : Fin 3) (s : Fin 22) :
    (branchVertex i (branchIndex c s)).val =
      branchColor i c :: altWordList (nextColor i c s) (branchColor i c) (sepDepth s) := by
  rw [vertex_block, leftMul_inBranch_head (retainedVertex_mem ..).1]
  simp only [retainedVertex, altWord, slot_depth]
  by_cases h : sepDepth s = 0
  · simp [h, altWordList]
  rw [slot_color i c s h]; rfl

private lemma off_root (i : Fin 4) (c : Fin 3) (s : Fin 22) :
    off rootWord (branchVertex i (branchIndex c s)) = (kernel (1 + sepDepth s) : ℝ) := by
  have hc : twoColors (branchVertex i (branchIndex c s)).val := by
    rw [vertex_word]
    exact ⟨_, _, (next_ne i c s).symm, alt_colors _ _ (sepDepth s + 1)⟩
  rw [off, ite_eq_left (Or.inl (show rootWord.val.head? = none from rfl)), weight, entry_eq]
  change (if twoColors (branchVertex i (branchIndex c s)).val then
    (kernel (branchVertex i (branchIndex c s)).val.length : ℝ) else 0) = _
  rw [ite_eq_left hc]
  rw [vertex_word, List.length_cons, altWordList_length, add_comm]

private lemma off_blocks (i : Fin 4) (c e : Fin 3) (s t : Fin 22) (hne : c ≠ e) :
    off (branchVertex i (branchIndex c s)) (branchVertex i (branchIndex e t)) =
    cross (fun k => (kernel k : ℝ)) (delta : ℝ)
      (branchIndex c s).val (branchIndex e t).val := by
  have hab := (color_inj i).ne hne
  have hd : ∀ a, (branchVertex i (branchIndex c s)).val.head? = some a →
      inBranch a (branchVertex i (branchIndex e t)) := by
    simp [inBranch, vertex_head, hab.symm]
  simp only [off, vertex_head, ne_eq, Option.some.injEq, hab, not_false_eq_true, or_true,
    ↓reduceIte, weight, entry_eq, strip_disjoint _ _ hd]
  simp only [vertex_word, ↓reduceIte,
    two_rays hab (next_ne i c s) (next_ne i e t), next_eq, List.length_append,
    List.length_reverse, List.length_cons, altWordList_length, cross,
    (block_data c s).1, (block_data e t).1, (block_data c s).2.2.2, (block_data e t).2.2.2,
    (block_data e s).2.1, (block_data c t).2.1, (block_data e t).2.1, (block_data c s).2.1]
  rw [show sepDepth s + 1 + (sepDepth t + 1) = 2 + sepDepth s + sepDepth t by omega]

private def childEntry (a b : Fin 67) : ℝ :=
  if a.val ≠ 0 ∧ child a.val = child b.val then S (slot a.val) (slot b.val) else 0

private def rootLoss (a b : Fin 67) : ℝ :=
  if a = 0 then if b = 0 then (delta : ℝ) else 0 else 0

private lemma matrix_entry (i : Fin 4) (a b : Fin 67) :
    branchTest a b = off (branchVertex i a) (branchVertex i b) - rootLoss a b +
      childEntry a b - S (parentSlot a.val) (parentSlot b.val) := by
  have h0 : branchVertex i 0 = rootWord := rfl
  have hn (c : Fin 3) (s : Fin 22) : branchIndex c s ≠ 0 :=
    fun h => (block_data c s).1 (congrArg Fin.val h)
  simp only [branchTest, of_apply, branchEntry, childEntry, rootLoss]
  rcases block_cases a with rfl | ⟨c, s, rfl⟩ <;>
    rcases block_cases b with rfl | ⟨e, t, rfl⟩
  · have he : off rootWord rootWord = (kernel 0 : ℝ) := by
      rw [off, ite_eq_left (Or.inl (show rootWord.val.head? = none from rfl)), weight,
        entry_eq, strip_self]
      exact ite_eq_left (show twoColors rootWord.val from
         ⟨0, 1, by decide +kernel, by simp [rootWord]⟩)
    simp [h0, he, cross]
  · simp [h0, off_root, hn, cross, (block_data e t).1, (block_data e t).2.2.2]
  · rw [h0, off_symm]
    simp [off_root, hn, cross, (block_data c s).1, (block_data c s).2.2.2,
      (block_data c s).2.1, show child 0 = 0 from rfl]
  · by_cases h : c = e
    · subst e
      simp [off, vertex_head, hn, (block_data c s).1, (block_data c s).2.1,
        (block_data c t).2.1]
    · rw [off_blocks i c e s t h]
      simp [hn, (block_data c s).2.1, (block_data e t).2.1, Fin.val_ne_of_ne h]

private lemma reindex {α β : Type} [Fintype α] (e : α → β) (hi : Function.Injective e)
    (s : Finset β) (f : β → ℝ) (hf : ∀ x, f x ≠ 0 → x ∈ s ∧ x ∈ Set.range e) :
    ∑ a, f (e a) = ∑ x ∈ s, f x := by
  apply Finset.sum_bij_ne_zero (fun a _ _ => e a)
  · exact fun _ _ h => (hf _ h).1
  · exact fun _ _ _ _ _ _ h => hi h
  · intro x _ hx
    obtain ⟨a, rfl⟩ := (hf x hx).2
    exact ⟨a, Finset.mem_univ _, hx, rfl⟩
  · exact fun _ _ _ => rfl

private lemma sum_off {i : Fin 4} {v : FreeFourInv →₀ ℝ}
    (hv : ∀ w ∈ v.support, inBranch i w) :
    ∑ a, ∑ b, degree8Pack i v a *
      (off (branchVertex i a) (branchVertex i b) * degree8Pack i v b) =
      degree8TreeQuad v -
        ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), degree8TreeQuad (degree8Child i v j) := by
  rw [quad_off hv]
  let f := fun x y => v x * (off x y * v y)
  have rows (x : FreeFourInv) :
      ∑ b, f x (branchVertex i b) = ∑ y ∈ v.support, f x y := by
    apply reindex _ (branchVertex_injective i)
    intro y h
    have hy : y ∈ v.support := Finsupp.mem_support_iff.mpr fun he => h (by simp [f, he])
    exact ⟨hy, off_mem (y := x) (hv y hy) (fun he => h (by rw [off_symm] at he; simp [f, he]))⟩
  change (∑ a, ∑ b, f (branchVertex i a) (branchVertex i b)) = _
  simp_rw [rows]
  apply reindex (branchVertex i) (branchVertex_injective i) v.support
    (fun x => ∑ y ∈ v.support, f x y)
  intro x h
  have hx : x ∈ v.support := Finsupp.mem_support_iff.mpr fun he => h (by simp [f, he])
  refine ⟨hx, ?_⟩
  by_contra hn
  apply h
  refine Finset.sum_eq_zero fun y _ => ?_
  have he : off x y = 0 := by_contra fun he => hn (off_mem (hv x hx) he)
  simp [f, he]

private lemma sum_parent (i : Fin 4) (v : FreeFourInv →₀ ℝ) :
    ∑ a, ∑ b, degree8Pack i v a *
      (S (parentSlot a.val) (parentSlot b.val) * degree8Pack i v b) = degree8RetainedQuad i v := by
  have hi : Function.Injective parentIndex := by
    intro s t h
    apply Fin.ext
    rw [← parent_left, ← parent_left t, h]
  simp only [degree8RetainedQuad, mulVec, dotProduct, of_apply, Finset.mul_sum]
  symm
  apply Fintype.sum_of_injective parentIndex hi
  · intro a ha
    have hp := (parent_right a).resolve_right ha
    simp [hp, pad_left]
  intro s
  apply Fintype.sum_of_injective parentIndex hi
  · intro b hb
    have hp := (parent_right b).resolve_right hb
    simp [hp, pad_right]
  intro t
  simp only [degree8Pack, vertex_parent, parent_left]

private lemma sum_stiffness (i : Fin 4) (v : FreeFourInv →₀ ℝ) (c : Fin 3) :
    ∑ s : Fin 22, ∑ t : Fin 22, degree8Pack i v (branchIndex c s) *
      (S s.val t.val * degree8Pack i v (branchIndex c t)) =
      degree8RetainedQuad (branchColor i c) (degree8Child i v (branchColor i c)) := by
  simp only [degree8RetainedQuad, mulVec, dotProduct, of_apply, Finset.mul_sum]
  apply Fintype.sum_bijective _ (childSlot_bijective i c)
  intro s
  apply Fintype.sum_bijective _ (childSlot_bijective i c)
  intro t
  rw [slot_stiffness, degree8Pack_child, degree8Pack_child]

private lemma sum_children (i : Fin 4) (v : FreeFourInv →₀ ℝ) :
    ∑ a, ∑ b, degree8Pack i v a * (childEntry a b * degree8Pack i v b) =
      ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), degree8RetainedQuad j (degree8Child i v j) := by
  rw [block_sum, ← color_sum]
  have hz (b : Fin 67) : childEntry 0 b = 0 := by simp [childEntry]
  simp only [hz, zero_mul, mul_zero, Finset.sum_const_zero, zero_add]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← sum_stiffness i v c]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [block_sum]
  have h0 : childEntry (branchIndex c s) 0 = 0 := by
    simp [childEntry, (block_data c s).2.1, show child 0 = 0 from rfl]
  rw [h0, zero_mul, mul_zero, zero_add, Finset.sum_eq_single c]
  · simp [childEntry, (block_data c s).1, (block_data c s).2.1, (block_data c s).2.2.1,
      show ∀ t, child (branchIndex c t).val = c.val + 1 from fun t => (block_data c t).2.1,
      show ∀ t, slot (branchIndex c t).val = t.val from fun t => (block_data c t).2.2.1]
  · intro e _ he
    refine Finset.sum_eq_zero fun t _ => ?_
    simp [childEntry, (block_data c s).2.1, (block_data e t).2.1, Fin.val_ne_of_ne he.symm]
  · simp

private lemma sum_loss (i : Fin 4) (v : FreeFourInv →₀ ℝ) :
    ∑ a, ∑ b, degree8Pack i v a * (rootLoss a b * degree8Pack i v b) =
      (delta : ℝ) * v rootWord ^ 2 := by
  simp [rootLoss, ite_mul, mul_ite, degree8Pack_zero]
  ring

/-- Exact recurrence defect. The child blocks have been replaced by the stiffness,
the root pays the margin, and the parent stiffness is subtracted once. -/
theorem degree8_branch_step_identity (i : Fin 4) (v : FreeFourInv →₀ ℝ)
    (hv : ∀ w ∈ v.support, inBranch i w) :
    degree8TreeQuad v -
      (∑ j ∈ Finset.univ.filter (fun j => j ≠ i), degree8TreeQuad (degree8Child i v j)) -
      (delta : ℝ) * v rootWord ^ 2 +
      (∑ j ∈ Finset.univ.filter (fun j => j ≠ i), degree8RetainedQuad j (degree8Child i v j)) -
      degree8RetainedQuad i v =
        degree8Pack i v ⬝ᵥ branchTest *ᵥ degree8Pack i v := by
  simp only [mulVec, dotProduct, Finset.mul_sum, matrix_entry i, sub_mul, add_mul,
    mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [sum_off hv, sum_loss, sum_children, sum_parent]

private theorem scaled_branch (t : ℝ) (hp : (t • branchTest).PosDef) :
    ∀ (i : Fin 4) (v : FreeFourInv →₀ ℝ), (∀ w ∈ v.support, inBranch i w) →
      (t * (delta : ℝ)) * (∑ w ∈ v.support, v w ^ 2) + t * degree8RetainedQuad i v ≤
        t * degree8TreeQuad v := by
  apply branch_depth_induction (fun _ v => t * degree8TreeQuad v)
    (fun i v => t * degree8RetainedQuad i v) (t * (delta : ℝ))
  · intro i
    rw [degree8TreeQuad_zero, mul_zero]
  · intro i
    rw [degree8RetainedQuad_zero, mul_zero]
  intro i v hv
  refine ⟨degree8Child i v, fun _ _ _ hw => degree8Child_support hw,
    fun _ _ _ hw => degree8Child_length hw, degree8Child_norm_split i v hv, ?_⟩
  have h := hp.posSemidef.dotProduct_mulVec_nonneg (degree8Pack i v)
  rw [star_trivial, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    ← degree8_branch_step_identity i v hv] at h
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  linarith only [h]

/-- The branch lower bound for the unscaled degree-eight kernel. -/
theorem degree8_branch_coercivity (i : Fin 4) (v : FreeFourInv →₀ ℝ)
    (hv : ∀ w ∈ v.support, inBranch i w) :
    (delta : ℝ) * (∑ w ∈ v.support, v w ^ 2) + degree8RetainedQuad i v ≤
      degree8TreeQuad v := by
  simpa only [one_mul] using
    scaled_branch 1 (by rw [one_smul]; exact degree8_branchTest_posDef) i v hv

theorem degree8_r_pos : 0 < (r : ℝ) := by
  exact_mod_cast (show 0 < r by decide +kernel)

/-- The outer normalization multiplies all three terms by the same positive factor. -/
theorem degree8_normalized_branch_coercivity (i : Fin 4) (v : FreeFourInv →₀ ℝ)
    (hv : ∀ w ∈ v.support, inBranch i w) :
    ((r : ℝ) * (delta : ℝ)) * (∑ w ∈ v.support, v w ^ 2) +
      (r : ℝ) * degree8RetainedQuad i v ≤ (r : ℝ) * degree8TreeQuad v :=
  scaled_branch r (degree8_branchTest_posDef.smul degree8_r_pos) i v hv

private def translateWord : List (Fin 4) → FreeFourInv → FreeFourInv
  | [], x => x
  | a :: l, x => leftMul a (translateWord l x)

private lemma strip_translate (l : List (Fin 4)) (x : FreeFourInv) :
    treeStrip l (translateWord l x) = x := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [translateWord, treeStrip, leftMul_invol, ih]

private lemma weight_translate (l : List (Fin 4)) (x y : FreeFourInv) :
    weight (translateWord l x) (translateWord l y) = weight x y := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [translateWord, translateWord, ← ih]
    by_cases h : inBranch a (translateWord l x)
    · exact weight_child h _
    have hh := tail_branch (j := a) (x := translateWord l x) (not_not.mp h)
    simpa only [leftMul_invol] using (weight_child hh (leftMul a (translateWord l y))).symm

/-- For coercivity alone, translate the finite support into a branch. A word longer
than the support radius cannot lose its first letter to cancellation. -/
theorem degree8_tree_coercivity (v : FreeFourInv →₀ ℝ) :
    (delta : ℝ) * (∑ w ∈ v.support, v w ^ 2) ≤ degree8TreeQuad v := by
  let D := v.support.sup fun w => w.val.length
  let p := altWord (show (1 : Fin 4) ≠ 0 by decide +kernel) (D + 1)
  let e := translateWord p.val
  have hi : Function.Injective e := Function.LeftInverse.injective (strip_translate p.val)
  have hb : ∀ y ∈ (v.mapDomain e).support, inBranch 0 y := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hy)
    intro he
    have hd : ∀ a, p.val.head? = some a → inBranch a (e x) := by
      intro a ha
      have ha' : (1 : Fin 4) = a := Option.some.inj ha
      rw [← ha']
      unfold inBranch
      rw [he]
      decide +kernel
    have hl := congrArg List.length (strip_disjoint p (e x) hd)
    rw [show treeStrip p.val (e x) = x from strip_translate _ _, List.length_append,
      List.length_reverse, show p.val.length = D + 1 from altWordList_length ..] at hl
    have : x.val.length ≤ D := Finset.le_sup (f := fun u : FreeFourInv => u.val.length) hx
    omega
  have h := (le_add_of_nonneg_right (degree8RetainedQuad_nonneg 0 (v.mapDomain e))).trans
    (degree8_branch_coercivity 0 _ hb)
  have hw (x y : FreeFourInv) : weight (e x) (e y) = weight x y := weight_translate ..
  simpa only [degree8TreeQuad, altKernelQuad, Finsupp.mapDomain_support_of_injective hi,
    Finset.sum_image hi.injOn, Finsupp.mapDomain_apply_of_injective hi, hw] using h

theorem degree8_normalized_tree_coercivity (v : FreeFourInv →₀ ℝ) :
    ((r : ℝ) * (delta : ℝ)) * (∑ w ∈ v.support, v w ^ 2) ≤ (r : ℝ) * degree8TreeQuad v := by
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (degree8_tree_coercivity v) degree8_r_pos.le

/-! ## The weighted Toeplitz kernel

Use the same two-site cells, negative sign on the tree coordinates and
gauge on the first source as in the semicircular certificate.
-/

open Degree8.OuterFiber (word distance gauge left right ungauge Cells WithSource
  Full Test Label pack pack_source)
open Paley.Higher.Row13Tree (alternating)

namespace Fiber

open Finset

@[expose] def weight (k : ℕ) := r * kernel k
@[expose] def branch (i j : ℕ) := r * (stiffness i j / (1000000000000 : ℚ))
@[expose] def loss := r * delta

/-- Upper triangle of the zero-lag block. -/
@[expose] def upper (i j : ℕ) : ℚ :=
  if j = 91 then
    if i = 0 then gam / 2 else if i = 1 ∨ i = 2 ∨ i = 24 then eta / 4 else 0
  else if j = 90 then if i = 0 then gauge else 0
  else if 2 ≤ i ∧ (i - 2) / 22 = (j - 2) / 22 then
    branch ((i - 2) % 22) ((j - 2) % 22) + if i = j then loss else 0
  else weight (distance (word i) (word j))

@[expose] def base (i j : ℕ) := upper (min i j) (max i j)

/-- Frequency `2 * (k + 1)`. Beyond the first lag a path meeting an attachment has
three colors. At the first positive lag only attachments at the second site can
cancel a leading zero, and a remote second site introduces a third color. -/
@[expose] def shift (k i j : ℕ) : ℚ :=
  if i = 1 ∧ j = 91 ∧ k = 0 then eta / 4
  else if 90 ≤ i ∨ 90 ≤ j then 0
  else if (i < 2 ∧ j < 2) ∨ (k = 0 ∧ (i = 1 ∨ 46 ≤ i) ∧ j < 46) then
    weight (distance (word i) (alternating 0 1 (2 * (k + 1)) ++ word j))
  else 0

/-- Lags in units of a two-vertex cell. The source coordinates have no self-interaction. -/
@[expose] def lineKernel (l : ℤ) : Full :=
  if l = 0 then of fun i j => (base i j : ℂ)
  else if l.natAbs ≤ 4 then of fun i j : Fin 92 =>
    if 0 < l then (shift (l.natAbs - 1) i j : ℂ)
    else (shift (l.natAbs - 1) j i : ℂ)
  else 0

/-- Pair a real test vector with the root and its image under the second source. -/
@[expose] def pairing (x : Fin 2 → ℝ) (v : Test) : ℝ :=
  x 0 * v rootWord + x 1 * ((gam : ℝ) / 2 * v rootWord +
    (eta : ℝ) / 4 * ∑ c : Fin 4, v (leftMul c rootWord))

@[expose] def treeForm (v : Test) : ℝ := (r : ℝ) * degree8TreeQuad v

@[expose] def original := branchBlock (fun _ => treeForm)

@[expose] def replacement :=
  retainedBlock 8 ((r : ℝ) * (delta : ℝ)) (fun i v => (r : ℝ) * degree8RetainedQuad i v)

theorem branch_comparison (v : Test) :
    (spinePieces v).sum replacement ≤ (spinePieces v).sum original := by
  refine sum_le_sum fun p _ => ?_
  let u := spinePieces v p
  change replacement p u ≤ original p u
  unfold original replacement retainedBlock branchBlock
  cases he : p.2 with
  | none => exact le_rfl
  | some i =>
    have hl := degree8_normalized_branch_coercivity i u (spinePieces_support v he)
    have hk : keptSq 8 p u ≤ ∑ w ∈ u.support, u w ^ 2 := by
      unfold keptSq
      refine sum_le_sum fun w _ => ?_
      dsimp only
      split
      · exact le_rfl
      · exact sq_nonneg _
    dsimp only
    rw [add_comm]
    exact (add_le_add_left (mul_le_mul_of_nonneg_left hk
      (mul_nonneg degree8_r_pos.le degree8_delta_pos.le)) _).trans hl

/-- The geometric identity identifying the packed tree form. It only involves
finite support, with no inverse, Fourier integral or definiteness assumption. -/
@[expose] def PackingIdentity (label : Label) : Prop :=
  ∀ x v, (toeplitzQuad lineKernel (pack label x v)).re =
    treeForm v - (spinePieces v).sum original + (spinePieces v).sum replacement -
      2 * pairing x v

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- An upper variational representation of the inner compression. The two source
columns have the Gram matrix of the projected vectors. Arbitrary approximation is
enough, so no maximizing tree vector or inverse on a dense domain is required. -/
@[expose] def InnerRepresentation (P D : H →L[ℝ] H) (Ainv : H → H) : Prop :=
  ∀ v : Column 2 H, let w := diagAct P v
    ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (x : Fin n → Fin 2 → ℝ) (u : Fin n → Test),
      (∀ i j, ⟪w i, w j⟫ = ∑ a, x a i * x a j) ∧
      ⟪sourceRow D w, Ainv (sourceRow D w)⟫ ≤
        (∑ a, (2 * pairing (x a) (u a) - treeForm (u a))) + ε

@[expose] def outerMatrix : PairMatrix := !![m0, m1; m1, m2]

/-! ## Real time-domain Gram witness

A window has 92 current coordinates and 30 delayed coordinates. The potential
is the sum over the rest of each lag. Subtracting its one-step translate
leaves the prescribed coefficient after summation. The source and potential
entries have denominator 2³² and bias 2³¹. Only the zero lag contributes to
the source form since the sources are supported at zero.
-/

namespace Gram

open scoped ComplexConjugate
open Certificate (all_lt)

private def degrees : ℕ := chunks [
  0x900000000000000000000000000000000000001008040201009000040201008040264]

private def positions : ℕ := chunks [
  0x96e5a8060076dda6058056d5a4050036cda2a0a52889f270992609223c8c2248620c8220480]

private def slots : ℕ := chunks [
  0x6b000350001a4000d000067000336500000000190000c60006200030800180000bf7aedc,
  0xbb000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x37eed,
  0xc0000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x39f2e3,
  0x0,
  0x3bf6ebd,
  0x0,
  0xf3e0]

private def sources : ℕ := chunks [
  0x8018484d80a775318092c269805f70ea805f7a4383dbc73381904b78812fb68e812fb68e98d12ec7,
  0x8000d1e1800167da800171348006f46a80044c028005f3498005f4ba801fa2db8017faf8801846dd]

private def potential : ℕ := chunks [
  0x7d9daed87ffed0127ffe19697ffc68a47ff1d9e77ff016c37b55e0337d9db2927e4e72cec06a0ce7,
  0x804a7cda7a5df95f80dff118a58fbfe97ffed0147ffe19627ffc68937ff1da217ff0175b7b55dfa3,
  0x80073e9c802332a07ffbe5a88002494a80186df780b1e376801755fa80649b268027307f823fe256,
  0x7f940ed38001a91d80015c7a8004987380064df8801f55358015bb577f940d2db1e6c12a7e4e72ce,
  0x7a2544ec7d7dece383e7e0d38030b8d78001a92580015c5e8004981980064ec1801f55e08015bb0b,
  0x800767877fecef757ff60ba97fd0ef4380292fa2801c19ab8011a4a2801d5db6841399057fcc192a,
  0x86713ebb7fff3eee7ffe990c7ff950aa7ffb22e17b6fcb827ec6a5d9aa7a041c7f940d2d7d9db292,
  0x80849c0d807097e283deb25e7fe2ddf08001fbed80016b2b8005a1018004669280155278800b82f0,
  0x8007f5ef800a16658003385b800537348025eb74801980be800e10957ff372bf80a004028076d353,
  0x800b8b8b7ffd0ad77ff340a07ff6a3b37b5a5f037eb96df89f5e43af7ec6a5d98015bb577b55e033,
  0x80108b168037e189800497e6800410368000002a7ffffcde7fffe7ba7fffe8688000304f7fffb600,
  0x80017c6d800164b67ffe1c957ff7ae1d8004cb33802271b2800a498a802bc11980065a528029ab8f,
  0x8015524a7ff341e87ff656ea7b5aa1e17eb9363d9f6271517eb96df87b6fcb82801f55357ff016c3,
  0x800b4cb6800b3d10800639487fff73ef800023dc80000e7f80002da07ffffb6980042f4180003212,
  0x80009cec80007a077fffccb87ffccca78002822e800ca97c8002a9e38010e73380051e7b800a4836,
  0x8004655c7ff5a5957b587aef7eb934a99f5e38b27eb9363d7b5a5f037ffb22e180064df87ff1d9e7,
  0x800595fb800ea5ac800163758000d6868000005b7ffffce27fffff257ffffff47ffffbb37fffe89f,
  0x80006e2f800062c97fff6d877ffda35580016f808009b78b8002ee50800c77ca8001d708800b03de,
  0x80059fef7b57fc587eb7a2469f5e44b67eb934a97b5aa1e17ff6a3b37ff950aa800498737ffc68a4,
  0x8003673e800558cb8001601c800084a4800001be8000009e8000117d7fffff1c80002db57fffe7a9,
  0x8000314c800011237fffbcc07ffed79c8000bc9580040ab080012f84800533d1800122338004491e,
  0x80016ae77e7caa0e9ea8b5f67eb7a2467b587aef7ff656ea7ff340a07ffe990c80015c7a7ffe1969,
  0x800159968003093a8000699e8000f27c8000013b800001f38000009f7ffffcdf80000e7a7ffffcd9,
  0x800017a480000fb37fffd66a7fff78c68000530c80020a918000a3838002966880006dfe80026ae0,
  0x8001fc069e9587b07e7caa0e7b57fc587ff5a5957ff341e87ffd0ad77fff3eee8001a91d7ffed012,
  0x8000def48001212c80007a9d8000164e8000022b8000013b800001c08000005b800023d08000002e,
  0x80000bf4800003a27fffefc77fffc09f80002f6a8000d98c8000461480011189800056f38000ef26,
  0xaa79ff7c8001fc0680016ae780059fef8004655c8015524a800b8b8b86713ebb7f940ed37d9daed8,
  0x80849ca080709fa183deb2357fe2dde07fff3efe7ffe98dc7ff9500c7ffb21457b6fca8f7ec6ad7f,
  0x8007f678800a168280033796800536038025ec4d801984f6800e16677ff377e280a004878076d8df,
  0x7ec6ad7f8000002e7ffffcd97fffe7a97fffe89f800032127fffb600800b82f08015bb0b7b55dfa3,
  0x80108b108037e77a800497cf8004102f7ffd0ad47ff340b17ff6a3d67b5a5f1a7eb96d4b9f5e412a,
  0x80017c58800164c67ffe1ce67ff7ae098004cb238022728b800a4839802bc19380065a708029af54,
  0x7b6fca8f800023d080000e7a80002db57ffffbb380042f418000304f80155278801f55e07ff0175b,
  0x800b4c93800b3b8b8006394a7fff73ef7ff341ce7ff656f37b5aa1e77eb935fe9f6274707eb96d4b,
  0x80009cd080007a037fffcce77ffcccd380028208800ca8fe8002a8a58010e6b680051e76800a4734,
  0x7ffb21458000005b7ffffcdf7fffff1c7ffffff47ffffb697fffe8688004669280064ec17ff1da21,
  0x800595d8800ea40a8001637a8000d6867ff5a58f7b587aba7eb934b89f5e3ac57eb935fe7b5a5f1a,
  0x80006e35800062c47fff6d727ffda36080016f828009b7328002eeb2800c777a8001d70b800b02d4,
  0x7ff9500c800001c08000009f8000117d7fffff2580002da07fffe7ba8005a101800498197ffc6893,
  0x80036724800559058001601c800084a47b57fccc7eb7a25d9f5e41f87eb934b87b5aa1e77ff6a3d6,
  0x8000314d800011247fffbcbe7ffed79c8000bc9380040aaf80012f96800533c98001222b8004493e,
  0x7ffe98dc8000013b800001f38000009e7ffffce280000e7f7ffffcde80016b2b80015c5e7ffe1962,
  0x8001599f800309678000699e8000f27d7e7caa2a9ea8b4147eb7a25d7b587aba7ff656f37ff340b1,
  0x800017a480000fb37fffd66b7fff78c28000530d80020aa08000a3808002967a80006dfe80026afe,
  0x7fff3efe8000022b8000013b800001be8000005b800023dc8000002a8001fbed8001a9257ffed014,
  0x8000def88001212780007a9d8000164e9e9587687e7caa2a7b57fccc7ff5a58f7ff341ce7ffd0ad4,
  0x80000bf4800003a27fffefc77fffc09f80002f6a8000d98b8000461680011187800056f48000ef23,
  0x7fe2dde08000164e8000f27c800084a48000d6867fff73ef800410367fe2ddf08030b8d7a58fbfe9,
  0x801c96d9805915158129a100985149618000164e8000f27d800084a48000d6867fff73ef8004102f,
  0x8006eaaf8010d1187ffa9d397fe045f6801e591b80c0e89e801246a0801d7f4d80675aa18406d39f,
  0x83deb23580007a9d8000699e8001601c8001637580063948800497e683deb25e83e7e0d380dff118,
  0x7ffecc568003d490818d01aa8129a10080007a9d8000699e8001601c8001637a8006394a800497cf,
  0x8003a6e680008a3c7ffd6bae7ff7f9fc801791528016cdd67fffd3097ffeb2e98091da31806086d6,
  0x80709fa18001212c8003093a800558cb800ea5ac800b3d108037e189807097e27d7dece37a5df95f,
  0x7dd6ed78a82b95538003d49080591515800121278003096780055905800ea40a800b3b8b8037e77a,
  0x80033af67fd86c4b7ff908397f7423017fff444980b9e29480378abc7b58ae4880b2b15898bb0ace,
  0x80849ca08000def4800159968003673e800595fb800b4cb680108b1680849c0d7a2544ec804a7cda,
  0xa01751a17dd6ed787ffecc56801c96d98000def88001599f80036724800595d8800b4c9380108b10,
  0x800b39ee7fe2af997feca8a47fd1db47829081e77fbe80187bdbd31f7e6fed1b826e35f47f7217ca,
  0x8076d8df8000ef2680026ae08004491e800b03de800a48368029ab8f8076d3537fcc192a823fe256,
  0x7f7217ca98bb0ace806086d68406d39f8000ef2380026afe8004493e800b02d4800a47348029af54,
  0x8006f15b7fe0ecc97ff3d9d97f492f658029961d81ce860d8018e42c7f13bb4880b7f90a901bc78d,
  0x80a00487800056f380006dfe800122338001d70880051e7b80065a5280a00402841399058027307f,
  0x826e35f480b2b1588091da3180675aa1800056f480006dfe8001222b8001d70b80051e7680065a70,
  0x800705167ffa33337ff415be7fe857ed804a84988023561e7fd894a07fe837ba80ad43c480b7f90a,
  0x7ff377e28001118980029668800533d1800c77ca8010e733802bc1197ff372bf801d5db680649b26,
  0x7e6fed1b7b58ae487ffeb2e9801d7f4d800111878002967a800533c9800c777a8010e6b6802bc193,
  0x7fff8b017fa87b377ffeb59d7c855b5a805be62a8ca01e537f69def994f81f347fe837ba7f13bb48,
  0x800e1667800046148000a38380012f848002ee508002a9e3800a498a800e10958011a4a2801755fa,
  0x7bdbd31f80378abc7fffd309801246a0800046168000a38080012f968002eeb28002a8a5800a4839,
  0x813be3237ff4ec867db1352e7f4c4ca081170f6e7fff12e08fe743ee7f69def97fd894a08018e42c,
  0x801984f68000d98c80020a9180040ab08009b78b800ca97c802271b2801980be801c19ab80b1e376,
  0x7fbe801880b9e2948016cdd680c0e89e8000d98b80020aa080040aaf8009b732800ca8fe8022728b,
  0x800b21b77fd5502a7febfb1a7dd73dcc805a878988033ad97fff12e08ca01e538023561e81ce860d,
  0x8025ec4d80002f6a8000530c8000bc9580016f808002822e8004cb338025eb7480292fa280186df7,
  0x829081e77fff444980179152801e591b80002f6a8000530d8000bc9380016f82800282088004cb23,
  0x801f4a557ffad46a7fc6148c7fd179ad805e3029805a878981170f6e805be62a804a84988029961d,
  0x800536037fffc09f7fff78c67ffed79c7ffda3557ffccca77ff7ae1d800537347fd0ef438002494a,
  0x7fd1db477f7423017ff7f9fc7fe045f67fffc09f7fff78c27ffed79c7ffda3607ffcccd37ff7ae09,
  0x7ff6812c80ccf96a802642e381db87d57fd179ad7dd73dcc7f4c4ca07c855b5a7fe857ed7f492f65,
  0x800337967fffefc77fffd66a7fffbcc07fff6d877fffccb87ffe1c958003385b7ff60ba97ffbe5a8,
  0x7feca8a47ff908397ffd6bae7ffa9d397fffefc77fffd66b7fffbcbe7fff6d727fffcce77ffe1ce6,
  0x7fd092a88005512180618a7d802642e37fc6148c7febfb1a7db1352e7ffeb59d7ff415be7ff3d9d9,
  0x800a1682800003a280000fb380001123800062c980007a07800164b6800a16657fecef75802332a0,
  0x7fe2af997fd86c4b80008a3c8010d118800003a280000fb380001124800062c480007a03800164c6,
  0x800456c4807a42ad8005512180ccf96a7ffad46a7fd5502a7ff4ec867fa87b377ffa33337fe0ecc9,
  0x8007f67880000bf4800017a48000314c80006e2f80009cec80017c6d8007f5ef8007678780073e9c,
  0x800b39ee80033af68003a6e68006eaaf80000bf4800017a48000314d80006e3580009cd080017c58,
  0x801a6d2b800456c47fd092a87ff6812c801f4a55800b21b7813be3237fff8b01800705168006f15b]

private def factor0 : ℕ := chunks [
  0x158001f0002e0005c0007800ed001d6002840011800210001e0144c01e3801a0ffe25ffeb40549,
  0x60400be80100ffeddffe23ffd18080d00b1200933fec68000b000160002c0004800090000a000ac,
  0x2a5ffdbbffd27ffa3010be0003c00078000f0000e0001c0001800450008a000bc000280004ffffa0,
  0x3000060000c0005800110001600014000480005000760011c001d7ffff00015ffffc00b38017f00,
  0xa800130001a0003400408006f000d6000c400108001d00576009cc012b7ffbafff71fff140699800,
  0x40043802d50035a03c8401d984c8efed49ff7743e0f80838fb4220001c0002800050003a00054000,
  0x28141d30804b505c85ffa1c14a1803af06e9602134584a800eb0098600bf40c99806350e5bdfa23,
  0x360005400048000b0001600234004480062ffffa000040002801f900d29ff4fbfcb083cb309922,
  0x2f3004e600683fff57fff100006015fc000080003000060001400038000500006000140002800190,
  0x6e7ffe30000e0001c00038001b0003600064000980013000220023400468006f0006a000d4001780,
  0x2400048000900052000ac00148001d0003e00074006d800dd001ae0015400298004f0095600e5401,
  0xa00104001f8003f003560067c00cb800c500176002cc041f805a30089a0006400048000900012000,
  0xfff8a0115bfe908162100f15fe4bbfb17801230002600044000880013000260004c00288004f0009,
  0xff77033c606e342c9d7fa7cfd5fe02bdc00af8014d00c7a0114c0fbd8066b097da000a40003800c2,
  0x168002d000420078c00e18013700082000c4000b806aafe2e1fe9941e088134d0032e03fd40e867,
  0x9dbfffe80003000160219c0002800050000a0004400088000d0001a00034000580053000aa000fc0,
  0x12000240005800290005600094000e8001f0003600354006b800a9000aa0015c00258047d0078200,
  0x90004a000a400128001b000360006c0065800cf0018e00114002280041008ae00d6401537ffab000,
  0x8003700316005fc00bc800a3001360025403d480539007f9ffedc000480009000120002400048000,
  0xfe9d815f300ff9fe583fa72800db000220004400088001100022000440025800490008e000e4001b,
  0x1c3409d18005f02852036d400ad8014d00c62011440f9e8067f0969e000a40003800c0fff920113b,
  0x9e003e400148002500096006c400a08059cfe2f9fef7c1b0b80c37004fe0375c022b7ff9300f760,
  0x39001ae0016c000d800030000600034000280005000120003c00078002b0001a00034000d8005100,
  0x1800030000a0001400018000d0001a0002400068000d00012000fc001f8002b0005600094000b801,
  0xc000280003000160003400058000d0001e0002c001d8003f0006e000ac001280019002820000c000,
  0x7c000d8001b000ea001a400328006700086000cc00fe800010000200004000180003000060000,
  0xff6e000640949800d6ff4b20000c0001800030000e000140002800090000e0001c000b800150002a,
  0x19b010ee009440dd580037001960031c020880291023ae0014c000b8006f0009a00934006580b86f,
  0x6280037000460010c000b801490088dffadbff5d80c0b018860068c04d2800f300e0e000b4035280,
  0xe4006c8005b0001e0000c000380003000060001c00018000d000460002c00058001900012000fc00,
  0x60000c00018000500006000340006800090001a0003400048003f0007e000ac00128002100026004,
  0xa0000c00058000d000160002c00068000b00076000fc001b800250003e0005c00a2800030000,
  0x1d0003200064003980069000c600174001d8002d0040200004000080001000060000c000180003,
  0xfd9800170252e002d3fd2380003000060000c0002800050000a0001c0003800070002e00054000a8,
  0x6b4043f8023f0373e000dc0065800c70082200a3408ec8004b0002e001bc00268024d0019202e23f,
  0x8e000f4001b800450003a0005c023c7fed2ffd8a0302c0629801a701336003f403868003300d7600,
  0x3002760036c002d800110000e0000c000180007000060000c00118000d0001600064000580009001,
  0x8000300006000140002800030001a0003400048000d0001a00024001f80041000560009c00108001,
  0x180005000060002c00068000b000160003400058003b0007e000dc00128001f0002e0050c0001,
  0x54000e8001900032001cc003480063000ba000ec0016801ff0000200004000080003000060000c,
  0x711ffecc000b8129700169fe91c00018000300006000140002800050000e0001c0003800170002a0,
  0xa90032e021d4012681ba30006e0032c0063804110051a04764002580017000de001340126800c901,
  0x7800eb000160002c00268004b0008e01743ff697fec7018120313400d38099f001e601c240016806,
  0x4004e80069000220003400038015d000020000400058000300006000a4000180003000320003c000,
  0x14000180003000060001c0003800070000e0001c0002800250004a000740008800130001e002f,
  0x60000c0003800070000e00014000280005000460008c00108000f0001e0003c005b8008f000e2,
  0xb000160002c0021800410007e00084000f8001f0028a00374005480011000060000c0001800030,
  0xd800b70008200d7c009f80012ffd19fff5c000180003000060000c0001800030001a00034000680,
  0x5c009980175006420023c01a0803c100072000fc0080800e9009f20083405d180009000120008c00,
  0x60000c0007800ab000160002c001d8000900092010bbfec67ff410120e00a5c003a802b500172001,
  0x220003c005980095000c60004c0006800070029600004000380001000060007c0001800030002,
  0xad0010e001ac000380003000060000c0003800070000e0001c000380005000460008c000d80011,
  0x180003000060000c0001800070000e0001c0002800050000a000840010800210001e0003c00078,
  0x3400068000d000160002c00058003f0007a000f400108001f0003a004cc0068800a1000260000c0,
  0x120002400118001b0016a0010401ad8013b00025ff95bffe680003000060000c0001800030000600,
  0xb0056200314002d8013b0030e00cf40047803290076e000e4001f800ff001ce013cc010580b95000,
  0x80003000060004c000180003001560003400058003b000160002402187fdb4ffe9602414014e8007,
  0x1180023000360004400098000f001660025c0031800130001e0001c00a6800070000200004000f,
  0x8400078000f0001a002b400438006b0000e0000c0001800030000e0001c0003800070000e00014,
  0x1a200284000980003000060000c000180003000060001c0003800070000a00014000280021000420,
  0x3000060000c00018000d0001a0003400058000b00016000fc001e8003d000420007c000e8013300,
  0x3804f30041602e54000480009000460006c005a80041006b6004f400097fe56fff9a0000c0001800,
  0x3ffa68090300532001ec0158800b9000b2004cc00bc8031d0011e00cec01dc800390007e003fc007,
  0x740000800010007200004000080017000060000c007180003000060012c00068000d00b95ff6d,
  0x20000400018000300006000140002800050001a00034000480015000220002c001a800250001e,
  0x3000060000c0002800050000a0002c00058000b0002a0004400068003500002000040000800010,
  0x480015000260004c00138001b0002a0014c00008000100002000040000800010000200004000080,
  0x1c000c7ff19000020000400008000100002000040001800030000600014000280005000160002400,
  0x6012f400068002500062002dc005a80307001760001400098000f000c6000b400f2800270003200c,
  0x6e0000c00058041afff3dffef4013d8022300096006f400198012900032004a400398016b0012,
  0x110001e00024001a80025000220005400008001d00002000040009800010000600294000180003,
  0x5800370000200004000080001000020000400018000300006000140002800030001a0003400048,
  0x40000800010000200004000080003000060000c0002800050000a0002c00068000b00022000340,
  0x6000140002800050001200024000480015000260004c00108001700022001540000800010000200,
  0xf000c6000b400f2800250002e00c2400037ff0f00002000040000800010000200004000180003000,
  0x8012d0003a004d4003e8016d00112012dc0006800250005e002dc0059803070016e0001400098000,
  0x98000100002002940001800030006e0000c00018041afff5dfff0c013d8022b0009a006e4001b,
  0xc0002800050000600034000680009000220003c0004800350004a00044000b8001d0000200004,
  0xa0001400058000b000160004400068000b0006a000040000800010000200004000080003000060,
  0x210002e00044002a8000100002000040000800010000200004000080001000060000c00018000500,
  0x800010000200004000080003000060000c0002800050000a000240004800090002a0004c0009800,
  0xc005b800b30060e002dc0002800130001e0018c0016801e50004a0005c018480006ffe1e00004000,
  0xffebbffe18027b0044e0013400dc800330025600064009680071002d20023c025c8000d0004a000b,
  0x260001c0002800030007e000040000800270000200004007480001000020012400018000300b95,
  0x10000200004000180003000060000c0001800010000e0001c0003800050000a0000c00118001d0,
  0x80003000060000c000080003000020001c0003800070000a000140001800230003600054000280,
  0xc00018000d0001a000340003800070000e000ec00148001f0001200004000080001000020000400,
  0x2000b400488003700071fff43fff6800010000200004000080001000020000c00018000300006000,
  0xa200234001880095001e60002c00068002f000660037c0046801f7000060000c00038000b0004,
  0x10014a00004000080035000020000c020c7ff8afffb60069c004880017001220008c001180035,
  0x800070000e00014000280005000060007c000d800110000e00014000180037000020005400008,
  0x1c0003800030000a0000c000f800170002600014000080001000020000c000180001000020000c0,
  0x6a00094000e800090000200004000080001000020000400008000300002000040000800010000e00,
  0x10000200004000080001000060000c000180003000060000c00058000b000160001c000380007000,
  0x80033001ba0022c00f880003000060001c0005800210005a0023c001a80038fff75fff9c00008000,
  0xffcd7ffdf0034e00254000d8008f0004e00094001b800590012e000c40045800ef00016000340016,
  0x7c000d800110000e000140001800390002a000040000800a50000200004001a800010000201063,
  0x2600014000080001000020000c000180001000020000c0000800070000e00014000280005000060,
  0x1000020000400008000300002000040000800010000e0001c0003800030000a0000c000f8001700,
  0x180003000060000c00058000b000160001c0003800070006a00094000e8000900002000040000800,
  0xc0005800210005a0023c001a80038fff75fff9c0000800010000200004000080001000060000c000,
  0x94001a8005300116000c40048800f10001600034001680033001ba0022c00f880003000060001,
  0x16000040000801470000200004001f8000100002016e3ffcd7ffdf0034a0024c000d8008f00046,
  0x10000200004000080001000060000c000080003000060000c0003800050000a0002c0003800030,
  0x80001000020000c000180003000060000c0001800070000a000140005800010000200004000080,
  0xc0002800050000a0003400048000700022000040000800010000200004000080001000020000400,
  0xa00013ffec8000100002000040000800010000200004000080001000020000400008000300006000,
  0x1ca0000c00048000d0004a000bc004880043000020001400018001300016001640008800090011,
  0x350000200004020c7ffe6fffe20022c00348000f000b20002c001b80009000720007c002180025,
  0x180003000020000c0001800030000a0001400018000b0000e0000c0004800010014e0000400008,
  0x400018000300006000140002800030001600004000080001000020000400008000100002000040,
  0xe000140008800010000200004000080001000020000400008000100002000040000800010000600,
  0x100002000040000800010000200004000080001000020000c0001800030000a0001400028000b000,
  0x8002f0012200104000080005000060004c000580059000220002400467fffcfffaa0000400008000,
  0xfff98008b000d60003c002b8000d0007200024001e800210008a0008400718000300012000340012,
  0xc0001800050000a0000c000580007000060002400538000100002000d400008000100831fffb3,
  0xa0001400018000b00002000040000800010000200004000080001000020000c000180001000060,
  0x1000020000400008000100002000040000800010000200004000080003000020000c00018000300,
  0x800010000200004000080001000060000c0001800050000a000140004800070000a000440000800,
  0x4000280003000260002c002c800110001200233fffe7ffd500002000040000800010000200004000,
  0x15c00058003700012000ec000e80043000460038c0001800090001a00094001780091000820000,
  0xe000140001800030000200034000080001000f6000040000805d8fffd9fffd400458006b0001e,
  0x300002000040000800010000200004000080001000020000c00018000300002000040000800090,
  0x800010000200004000080001000020000400018000300006000040000800010000e0001c000280,
  0x4000080001000060000c000180003000060000c0006800090000e0000c000080001000020000400,
  0xa0001c00078001b0001600053fffd7fffb0000200004000080001000020000400008000100002000,
  0x160004c000e8000f0003a000f40001800030001200034001580025000be000040000800030000,
  0x300006000040005800010007e00004000080424fffd1fffe4002b800230000a0008400038000b,
  0x800010000200004000080001000020000400018000300002000040000800010000e0001400028,
  0x40000800010000200004000080003000060000c000080001000020001c00028000500006000040,
  0x20000c000180003000060000c00018000b0000e0001c00018000100002000040000800010000200,
  0xf000360002c000a7fff4ffff20000400008000100002000040000800010000200004000080001000,
  0x8001f0001e0006c001e80003000060002400068002b0004a00174000080001000060001400038000,
  0x18000100016000fc00008000100849fffb3fffc80057000460001c001080009000160002c000a,
  0x40000800010000200004000080001000060000c00008000100002000040003800050000a0000c,
  0x200004000080001000020000c00018000300002000040000800070000a00014000180001000020,
  0x3000060000c000180003000060002c0003800070000600004000080001000020000400008000100,
  0xd8000b00029fffd3fffc800010000200004000080001000020000400008000100002000040000800,
  0xc00078001d0007a0000c0001800090001a000ac00128005d00002000040001800050000e0003c000,
  0xc0000800030000200004021a7ffecffff600154001180007000420001c00058000b000260006,
  0x20000400008000100002000040000800010000200004000080001000020000c00018000100006,
  0x1000020000400008000100002000040000800010000200004000180003000020000c0000800010,
  0x800010000200004000080001000060000c00018000500002000040000800010000200004000080,
  0x1400018001d00001fffe400008000100002000040000800010000200004000080001000020000400,
  0x20003c000480031000020000c0001800090001a0007c000980001000020000400028000300026000,
  0x60000c000080003000020109bfffd7fffd000420005c000280015000060003400018000d0001,
  0x1000020000400008000100002000040000800010000200004000080001000020000c000180001,
  0x80001000020000400008000100002000040000800010000200004000180001000020000c00008,
  0x40000800010000200004000080001000060000c000180005000020000400008000100002000040,
  0x260001400018001cffffdfffdc000080001000020000400008000100002000040000800010000200,
  0xf000120003c000480031000020000c0001800090001a0007c0009800010000200004000280003000,
  0x80003000020000c000180001000060109bfffd7fffd0004200064000280013000060003400018000,
  0x18000100002000040000800010000200004000080001000020000400008000100002000040001,
  0x40000800010000200004000080001000020000400008000100002000040000800030000200004,
  0x2000040000800010000200004000080001000020000c0001800030000a00004000080001000020,
  0x5000060004c00028000300039ffffbfffb800010000200004000080001000020000400008000100,
  0x6800030001a0002400078000900062000040001800030001200034000f8001300002000040000800,
  0xc00378005b00ae2012240179800270003a0004c05187fffaffffe00084000b80005000260000c000,
  0x115401ab802a6fff520002c00058000d00062000cc0015800250004a0007c00818010300192001b,
  0x12000240004800090001200094001380025000360006c000c800cb0019a0031c0021800430007e,
  0x4b000920011c001c800370006e0063400bf801790014a0026c004a807ab00a7200ff3ffdc800090,
  0x148000700181fff2402277fd3b02be601ff3fcb07f4e5001b6000440008800110002200044000880,
  0xfc06eb80456fff2601eec0386813a3000be050a406da8015b0029a018c4022881f3d00cfe12d3c00,
  0xe0004c000980021000d6001a400848003d000660014401088016d00b49fc5f3fdef836170186e009,
  0x16000ec001f80037000560008c000c801410000a000140006800050000a00024000a800150005,
  0x4300066007f4000080001000020000c000180003000060001400018000b0001a0002c00068000f,
  0x1800070000a000140004800070000e0005c000a800150003e0006c000d80075000d20019400338,
  0x440148811d7000a60005c00378004d0049a0032c05c37ffb70003204a4c006b7fa59000060000c0,
  0x6dffaec060580c4300346026940079807070005a01a9400cd80877004a206eac001b800cb0018e01,
  0x500012000140008800270001e00044000f8000d000b20037c0023800330009a0006400d980466ffd,
  0x8000b0001a0002c00058000d00016000ec001f800370004a0007c000b801430000a0002400028000,
  0xc80073000d20018c002e8003b0005a00804000080001000020000c00018000300006000140001,
  0x4a5c005a7fa47000060000c0001800050000a000140003800070000e0005c000a800150003a00064,
  0x49a06e8c001b800cb0018e010440146811d9000960005c00378004d0049a0032405c47ffb30002e0,
  0x47000aa00094000c804b6ffda5ffb1c060480c4d0034e0267c0079807090005a01aa400cb8087500,
  0xf8001700286000240002800050001200014000280027000220003c000f800110001a0037c002a800,
  0x4000180003000060000c000280003000160003400058000b0001a0002c001d8003f0006e00094000,
  0x1c000b800150002a00074000c80019000ea001a400318005d00076000b4010080001000020000,
  0x9a00934006480b88fff660005c094b800b4ff48e0000c0001800030000e000140002800070000e,
  0xfd00e1a000cc035d801ad010fe008fc0dcf80037001960031c02088028d023b20012c000b8006f0,
  0x38001d00056000ac0080800170002e0015c006d800b700be9ffb4bff6280c0b018a60069c04cd80,
  0x8c0011800210001e0003c0007800b70011a001c400018000300006000340004800090005a0001c00,
  0xe00514006e800a9000220000c000180003000060000c0001800070000e0001c0002800050000a000,
  0x60000c000180003000060003400068000d000160002c00058004300082000fc00108001f0003,
  0x101001d2013e4010680ba3000120002400118001b0016e0010401af8013f00025ffa33ffeb80003,
  0x2337fd8cffe820241c014b800750056a002e4002b80133002ea00c8400478034100782000e4001f8,
  0x1c00018000700006000240011800070000e0005c0003800290018e0007c000b80045000220034c0,
  0x60000c0003800070000e00014000280005000420008400108000f0001e00034005680085000d600,
  0xb000160002c001f8003d0007a00084000f8001d0026600344005080013000060000c000180003000,
  0x800b50008200d6c009e80012ffcadfff34000180003000060000c0001800030001a0003400068000,
  0x99801790063a0023c019d803b900072000fc007f800e7009e60082c05ca80009000120008c000d,
  0x3feda7ff4d0120600a64003d802b10017200164]

private def factor30 : ℕ := chunks [
  0x380007000060000c0011800090000e0005c0003800070018e000a4000f800450002a00044023c,
  0xc0001800070000e0001c0002800050000a000840010800210001e0003c0006800ad0010a001ac,
  0x160002c00058003f0007a000f400108001f0003a004d40068800a10002a0000c000180003000060,
  0x1b0016a0010401ad8013b00025ff95bffe680003000060000c000180003000060003400068000d00,
  0xd8013b0030e00cf40047803290076e000e4001f800ff001ce013cc010580b9500012000240011800,
  0x4000280005001ca0001c00038004d000260004c02e67fdb4ffe9602414014e8007b0056200314002,
  0xc0002800050000a0002c00058000b00026000440006800350000200004001c80003000060006,
  0x260004c00138001b0002a0014c0000800010000200004000080001000020000400008000300006,
  0xf1900002000040000800030000200004000180003000060001400028000500016000240004800150,
  0x68002500062002dc005a80307001760001400098000f000c6000b400f2800270003200c1c000c7f,
  0x1400078041cfff3dffef4013d8022300096006f400198012900032004a400398016b00126012f400,
  0x60002c00088000d00016000d400008001d000020000c000980001000060029400018000500072000,
  0x2000040000800010000200004000080001000020000c0001800030000a0001400028000b0001,
  0x1000060000c0001800050000a000140004800090001200054000980013000420005c000880055,
  0x5b80005000260003c00318002d003ca00094000b803090000dffc3c000080001000020000400008,
  0x89c0026801b900066004ac000c8012d000e2005a40047804b90001a000940017800b70016600c1c0,
  0x6a00074000080001000260000c0000800a5000060000c001c800050000a01073ffd77ffc3004f600,
  0x10000200004000080001000060000c0001800050000a0001400058000b000160004400068000b000,
  0x800050000a000240004800090002a0004c0009800210002e00044002a80001000020000400008000,
  0x16801e50004a0005c018480006ffe1e000040000800010000200004000080003000060000c0002,
  0x74009a8007d002da00224025b8000d0004a000bc005b800b30060e002dc0002800130001e0018c,
  0x60000c007480003000060012400048000900b99ffebbffe18027b004560013400dc800370025a0,
  0x300002000040000800070000e0001c0002800050000600084000d800150000a0000400008002700,
  0x68000d0000e0001c00038003b000520007c0004800010000200004000080001000020000c0001800,
  0xc001c7ffd0fffda000040000800010000200004000080003000060000c0001800030000600034000,
  0x25400798000b0001a000bc0019800df0011a007dc0001800030000e0002c00108002d00122000d,
  0x6000d400008000700835ffe2bffed801a7001220005c00488002300046000d400288008d00062,
  0x10000e0001c000380003000060000c000f800170002600014000080015000020000c0053800030,
  0x3800070006a00094000e80009000020000400008000100002000040000800030000200004000080,
  0x9c0000800010000200004000080001000060000c000180003000060000c00058000b000160001c00,
  0x600034001680033001ba0022c00f880003000060001c0005800210005a0023c001a80038fff75fff,
  0x20106bffcd7ffdf0034a0024c000d8008f0004600094001a8005300116000c40048800f10001,
  0x70000e0000c0001800030003e0005c0009800050002a000040000800a7000060000c001a80003,
  0x1a800250003a0002c0000800010000200004000080001000020000c000080001000020000400038,
  0x40000800010000200004000180003000060000c000180003000160002c0005800070000e0001c0,
  0x5a000cc006e8008b003e20000c000180007000160008400168008f0006a000e3ffdd7ffe70000200,
  0x8fff35fff7c00d380095000360023c0013800250006e00164004b8003100116003bc00058000d000,
  0x80003000060000c0001800070000a00014000580001000020051c0000800010007e000040000805b,
  0x480007000220000400008000100002000040000800010000200004000080001000020000c0001,
  0x400008000100002000040000800010000200004000080003000060000c0002800050000a00034,
  0x4a000bc004880043000020001400018001300016001640008800090011a00013ffec80001000020,
  0xe6fffe20022c00348000f000b20002c001b80009000720007c002180025001ca0000c00048000d00,
  0x180001000060000c0001800050000a0000c0005800010014e000040000800350000200004020c7ff,
  0xc0003800050002200004000080001000020000400008000100002000040000800010000200004000,
  0x400008000100002000040000800010000200004000080003000060000c0002800050000a0002,
  0x4a000bc0048800410000200014000180013000160016400088000900119ffff3ffea8000100002,
  0xfecfffea0022c00358000f000ae0002c001b800090007600074002180023001c60000c00048000d0,
  0x80003000020000c0001800030000a0001400018000b0014e000040000800350000200004020c7f,
  0x140005800070000a0004400008000100002000040000800010000200004000080001000020000400,
  0x20000400008000100002000040000800010000200004000080001000060000c0001800050000a000,
  0x1a000940017800910008200004000280003000260002c002c800110001200233fffe7ffd50000,
  0x5d8fffd9fffcc00458006b0001e0015c00068003900012000f4001080045000420038c000180009,
  0x80001000060000c00018000100002000040003800070000a0000c000080001000f60000400008,
  0xc0001800030001a000240003800030000200004000080001000020000400008000100002000040,
  0xf5fffec0000800010000200004000080001000020000400008000100002000040001800030000600,
  0xd000060000c00048000d0005600094002f80001000020000c0002800070001e0006c000580014fff,
  0x800010000201093fff47fff9000ae0008c0002800210000e0002c0005800130003a0003c000e8003,
  0x800010000200004000080003000060000c000080001000020001c0002800050000600004001f,
  0xc000180003000060000c00018000b0000e0001c00018000100002000040000800010000200004,
  0x360002c000a7fff4ffff20000400008000100002000040000800010000200004000080001000020,
  0x1b0001e00074001e80003000060002400068002b0004a00174000080001000060001400038000f00,
  0x28000500006000fc00008000100849fffb3fffd80055000460001c001080007000160002c0009800,
  0x400008000100002000040000800010000200004000080003000060000c000080001000020001c000,
  0x4000080001000020000c000180003000060000c00018000b0000e0001c000180001000020000,
  0x60001400038000f000360002c000a7fff4ffff200004000080001000020000400008000100002,
  0x9000160002c000a8001f0001e0006c001e80003000060002400068002b0004a001740000800010,
  0x800010000200004000180003000020000c00008000100869fffb3fffc80057000460001c001080,
  0xc000180005000020000400008000100002000040000800010000200004000080001000020000400,
  0x20000400008000100002000040000800010000200004000080001000020000400008000100006000,
  0x1a0007c0009800010000200004000280003000260001400018001d00001fffe40000800010000,
  0xfffd000420005c000280015000060003400018000d000120003c000480031000020000c000180009,
  0x80001000020000400008000100002000040000800010000600004000080003000020109bfffd7,
  0x400008000100002000040001800030000600014000080001000020000400008000100002000040,
  0x600073ffff7fff70000200004000080001000020000400008000100002000040000800010000200,
  0xf00012000c4000080003000060002400068001f00026000040000800010000a0000c000980005000,
  0x800030000200004000180426ffff5ffffc0010800170000a0004c00018000d000060003400048000,
  0x8000100002000040000800010000200004000080001000020000400008000100002000040000,
  0x400008000100002000040000800010000200004000080001000020000c0001800030000a00004,
  0x200004000080005000060004c00028000300039ffffbfffb800010000200004000080001000020,
  0x5000260000c0006800030001e0002400078000900062000040001800030001200034000f8001300,
  0x180023000460005c000c800170018a0030c005d800390005a0008c022f7fffaffffa00084000c800,
  0x4003b8006f000d20015c001c8002b004360000c0001800030000e0001c0003800070000e0001c001,
  0x29bfd8480003000060000c0002800050000a0001c0003800070002e00054000a8001b000320006,
  0x266e000dc0066800c90083600a5c0902800530002e001c40026802530019a02e93ffdb8000302582,
  0x3f0025a0039c02137fed0ff622030fc0af780229004ca017dc08bc8021b0441e016f4118a802030,
  0x1800030000e0000c000180007000160002c001080009000120005c001b800390017e0006c000d80,
  0xc00068000d0001a0002c00058000b0008600104002080025000460008400a3800df001560007c00,
  0x6000240003800230002e002d400168035f0024dfffc3ff457ffed000060000c00018000300006000,
  0xba00a0c0268800e900832018dc070380130ff9b600a74001c8003f001fe003840278801ed0173,
  0x210001600024000b800090007200304001b8001d0007e0006400978043effb71ffb7404e88042d,
  0x218004100082000940011800230029200384005680023000060001c0001800030000e0000c00058,
  0xd8c00948000cffd11fff84000180003000060000c0001800030001a0003400068000d000160002c0,
  0xda0040bfe78802e100072000fc0080800e9009fa0082c05d680009000120008c000d800b70007e00,
  0xf0006e000d4001f8001b000320119bfed97fee3013de010ac002f802a50097e003740208805ff01b,
  0x80147001c2002ac001080007000060000c000380003000060008400058000b0002e000240004800b,
  0x180003000060000c00018000d0001a0003400058000b000160010c0021800410004a0008c0010,
  0x3fc0070804f1003da02e6c000480007000460005c005a8002d006ba0049bfff87fe8afffd60000c,
  0x835ff6e3ff71809cf008320016c0148804bf001aa0104402fe80deb001fdff39c0156800390007e0,
  0x1000020001c0001800030003a0000c0001800130000e0001c0052800070000e000dc000f8001f00,
  0x80003000060000c0002800050000a000240004800090002a0004c0009800210002e00044002a800,
  0xc0002800130001e001740015801cd000520004c017080004ffe7e000040000800010000200004000,
  0x174003880141005b60025402f2801bd00b820008401818000d0004a000bc0057800b1005c6002e,
  0x3a0000c000180013000060001c0052800070000e000dc00038001f00835ffebbff918027500772,
  0x50000a00014000480009000120005c000a80013000420005c00088005b000020001c0000800030,
  0x318002d003d20009c00098030f0000dffcb40000800010000200004000080001000060000c000180,
  0x2400478059900366015ec0013803650001a000940018800b90016a00c34005c80005000260003c00,
  0x60000c0001800a50000e0001c001b800070000e0106bffd67ff2d0052200ed4002f800a10026200b,
  0x12000240004800150002a0004c001080017000220015c00038000100002000740001800030002,
  0x270002600b8400027ff3d000020000400008000100002000040001800030000600014000280005,
  0xd9805730004200c740006800250005e002bc0058802e1001760001400098000f000ba000ac00e68,
  0x28c0001800030006a0002400048041afff5dffcbc013a8039d000b6002140099802bb00122016540,
  0x160002c0003800070000e000dc00138001d000160000400008001d00002000040009800030000600,
  0x100051fff13fff9800010000200004000080001000020000c000180003000060000c00018000d000,
  0x7ff7d0012a0002c00068002d0005e00364003d801ef000060000c000380009000420008c00488003,
  0x1800350000600024020d7ff9cfff86006fc007580015000d600384002b800b7002da009ac004b,
  0x2c0004800090000e000e400138001f0001a00004000e80001000020004c000080003001460000c,
  0x71fff0bfff6800010000200004000080001000020000c000180003000060000c00018000d0001a0,
  0x87001760002c00068002f00066003740046801f5000060000c00038000b00042000b400488003300,
  0x180035000060000c020d7ff9afff8a00734007580017000fe003640028800b30029a0097c003e7ff,
  0x40005800090000e0001c001c800270003a0002c000e80001000020004c000080001001460000c000,
  0xa3ffe27fff300002000040000800010000200004000180003000060000c0001800030001a0003,
  0xff020027400058000d0005a000bc006c8007b003de0000c000180007000120008400118008f00066,
  0x10006a00004000080418fff39fff1c00de800e10002a001cc006c8004b001660052c012f80078f,
  0x1800030000600014000280005000120001c00028000f0000200004000a800010000200294000080,
  0x4400038007cffff9fff8400008000100002000040000800010000200004000080001000020000400,
  0xe0042bfffe80085000060001c0005800210005a002040020800010000a0000c00088000b0009e000,
  0x200004001a800010000201063fff67ffd70010e002cc0008800170008e0021400138011f000e,
  0x1000020000c0001800030000a0001400028000b0000e000140008800010002a000040000800a5,
  0x580059000220001c00467fffefffb6000040000800010000200004000080001000020000400008,
  0x94008180071001e1ffffc005480003000120003400128002f0012600104000080005000060004c0,
  0x20000400528000100002000d400008000100831fffabffed80091001620004c001480041000fa00,
  0x10000200004000080001000020000c0001800030000a0001400028000b0000e00014000780015000,
  0x80005000060004400058004f000220001c003d7fffcfffbe00004000080001000020000400008000,
  0xf80041000f200094008080071001d9ffff40046800030000e0002c00108002d00102001040000,
  0x1c000380003000020000400538000100002000d400008000100831fffb3ffed800870014e00044,
  0x20000400008000100002000040000800010000200004000180003000060000c000180003000160,
  0xb000520007c002d80001000020000c000180007000160006c00048000efffedffff400008000100,
  0x77fff3000ae000dc0002800150005a00064001180057000ee000bbfff480021000060000c0004800,
  0xc000180003000060000c0005800090000e000140000800a70000200004001a800010000201063fff,
  0x53fffb7fffb000020000400008000100002000040000800010000200004000080001000060000,
  0xffda000bc0001800030001200034001580025000be000040000800030000a0001c00078001b00016,
  0x10006a00004000080418fffd9fffd4002e800370000e0006c001580017000460012c003980026f,
  0x800010000200004000080003000060000c000180003000060002c000480007000060029c000080,
  0x40001800030000e0002c000d800090001dfffdbfffe800010000200004000080001000020000400,
  0xe000ac000a8002300096001cc00127ffeb0004a0000c00018000900016000a4000f8005b00002000,
  0x20000c000180003000060000400008003f000020000402127ffeefffea0015c0019800050002,
  0x10000200004000080001000020000400008000100002000040000800010000200004000080001,
  0x1800030000e0002c000d800130000200004000080003000060003c0002800030002dffffbfffd8,
  0x402127fffafffee0007c0012800050000a00044000d8000b0007e0007c001c7ffff00032000040,
  0x20000400008000100002000040000800010000200004000180003000060001400008003f0000200,
  0x10000a0000c000980005000060007bffff7fff900002000040000800010000200004000080001000,
  0x8001900012000d4000e8002effffe0009c000080003000060002400068001f000260000400008000,
  0x80001000060000c0001800030007e00004000080424ffff5fffe40011800250000a0002c0007,
  0xffec0000800010000200004000080001000020000400008000100002000040000800010000200004,
  0x20000c000180007000160006400098000100002000040001800030001e00014000180016ffffdf,
  0x3fffd7fff90003e0008c0002800070001e0005c0004800330003a000b3ffff8001d00]

private def factor65 : ℕ := chunks [
  0x8000100002000040000800010000200004000080001000060000c00018000100002000040213,
  0x4000080003000060001c000180004ffffdffffc00008000100002000040000800010000200004,
  0x160001c0004800150003200033fffe8000900002000040001800030001200024000a80001000020,
  0x10000200004000080001000060000c000180001000020109bfffe7fffd000260003400018000500,
  0x180006ffffdffffc0000800010000200004000080001000020000400008000100002000040000800,
  0xbfffe8000b00002000040001800030001200024000a8000100002000040000800030000a0001c000,
  0xc000180003000020109bfffe7ffff0002a00034000180007000160001c000480013000320002,
  0x20000400008000100002000040000800010000200004000080001000020000400008000100002,
  0x300006000240004800150000200004000080001000060000c00038000300009ffffbffff800010,
  0x677fffcffffe0004c0006800030000a0002c000380009000260006400057fffd0001200004000080,
  0x2400048000b000160002c00178002d00056000a4001280025001fe003bc00728006700086000cc02,
  0xa0014c000b800710009a00944006580ba2fff6a0000c0960800a6ff6120000c00018000300016000,
  0x2bde008a40132805f7022f20086c1107805bd0462a0080c099b800370019a00324020d802970240,
  0x110004e0003c00078001b000b20015c006e8002f0005a0013c00d68012700879ffb43fd8880c3f,
  0x3800230002e002d400158035b0024dfffc3ff457ffed0000a000140004800050000a0002400088,
  0xa0c0268800e900832018dc070380130ff9b600a74001c8003f001fe003840279801ed0173a000240,
  0x220003c000d8000f000b20037400298002f000a2000a400d780464ffb71ffb7404e88042d000ba00,
  0x30002e002d400168035d0024dfffc3ff457ffeb0000a000240002800050001200014000880027000,
  0x800d500822017f406f5800feff9ce00ab4001c8003f001fe003840278801ed017360002400038002,
  0xe8000f0001e00384002a80053000a6000b40015804b4ffb71ffb8c04e780419000b600a44025f,
  0x6c005b8003f006c2004a400067fe88fffc20002400028000500012000140002800290002200044,
  0x1ba0104402ff80ded00205ff3c401708003900082004040074804fd0041602eb4000480009000460,
  0x13000120002400528000b00016000ec0014800270083dff6cbff71809ef008560017c0152804bf00,
  0x78005d0005600734001380013005c200013ff9f80001000020001c0001800030003a0000c0001800,
  0x4016d8009500bca006f402e080021006060003400128002f0015e002c40171800bb0000a0004c000,
  0x4c0001800090014a0002400058003b00016000a4020f7ffaeffe46009d401dc8005d000e20050,
  0x260003c002e8002b0039a0009c0009802e100009ffcf4000080007000020000c000e8000300006,
  0x850026600aec00488059500366015cc00108031d0001a000940017800af0016200b84005d800050,
  0x180003000260000c0001800a70001200024001d8000b0001601083ffd77ff2f004ea00e74002d80,
  0x3c005c80005000260003c00318002d003d20009400098030f0000dffcb4000380001000020007400,
  0x200ed4002f800a10026200b2400478059900366015ec0013803650001a000940018800b90016a00c,
  0x200074000080001000260000c0001800a5000060000c001b8000f0001e01073ffd67ff2d0052,
  0x2d0005e00364003d801ef000060000c000380009000420008c00478003100051fff13fff980001,
  0x20e7ff9cfff86006fc007580015000d600384002b800b7002da009ac004b7ff7d0012a0002c00068,
  0xcc00147ffc4fffe600004000e80001000020004c0000800030014a0000c000180037000060003c0,
  0xf1ffe04004e8000b0001a000b40017800d9000f6007bc0001800030000e000240010800230011e00,
  0x300006000dc00018000300839ffe73ffe3801bd001c2000540039800d900096002cc00a58025f000,
  0x80007000160008400168009100066000e3ffe17ffed0003a00004000080013000020000400528000,
  0x6c800510016600534012f8007cfff0e002ec00058000d0005e000cc006e8008d003ea0000c0001,
  0x4000a8000100002002940000800010006a0000c000180418fff35fff1400e6800eb0002e001fc,
  0x1600084001680083000820000400028000300022000240027800110000e001f3fffe7ffe1000020,
  0x18fffd9fff5c0043800b3000220005c0023800850004e0047c003b8010affffa0021400018000700,
  0x48004f000220001c003d7fffcfffbe00004000a8000100002002940000800010006a000040001804,
  0x4008080071001d9ffff40046800030000e0002c00108002d00102001040000800050000600044000,
  0x400528000100002000d400008000100831fffb3ffed800870014e00044000f80041000f20009,
  0x4a000bc0049800410000200014000180013000160016400088000700119ffffbffed8001500002,
  0xfeafffb6002440058800130005200104003e8002500206001c400787ffff001520000c00048000d0,
  0x180007000160006c00048000efffedffff40000800010014e000040000800350000200004020c7f,
  0x64001180057000ee000bbfff480021000060000c00048000b000520007c002d80001000020000c00,
  0xdffff40000800a70000200004001a800010000201063fff77fff3000ae000dc0002800150005a000,
  0x60000c00048000b000520007c002d80001000020000c000180007000160006c00048000efffe,
  0x10000201063fff77fff5000ae000cc000280017000560005400118004b000e600093fff580025,
  0x128005f00002000040001800050000e0003c000d8000b00029fffdbfffd800a70000200004001a8,
  0x174001b8000700036000ac000b8002300096001cc00137ffed0005e0000c0001800090001a000ac0,
  0x20000c00018000f0000a0000c000b7fffeffff60000400008003f000020000402127ffecfffea00,
  0x1000360002c001f8001f00071ffffc000c80001000060000c00038000b000360004c000080001000,
  0x80005000060005bffff7fffb00002000fc00008000100849fffebfffb8001f0004a0001400028001,
  0xe8002cffffe00074000080003000060001c0005800190002600004000080001000060000c0007,
  0x7bffff7fff90007e00004000080424ffff5fffe4000f800230000a0001c00078001700012000cc,
  0xffe0009c000080003000060002400068001f00026000040000800010000a0000c000980005000060,
  0xfeffffe00004000080426ffff5fffe40011800250000a0002c00078001900012000d4000e8002eff,
  0x480001000020000c000180009000120005400008000100002000040001800030000e0000c00027ff,
  0xbffff800010084dffff3fffe800130001a0000c00028000b0000e00024000a8001900019ffff4000,
  0x400008000300006000240004800150000200004000080001000060000c00038000300009ffff,
  0xfffdffffc02137fffcffffe0004c0006800030000a0002c000380009000260006400057fffd00012,
  0xb00002000040001800030001200024000a8000100002000040000800030000a0001c000180006f,
  0x297382cfc56e15bb3fffe7ffff0002a00034000180007000160001c000480013000320002bfffe80,
  0xc3ff966e234ffe55fe42bff0b7d9ff008c1d330c23c07ff3eff709ff6c3f3f47fc16f0a9e0635c04,
  0x213bf394b27ae111284a58ad3fe927f4dcf7295e63e3f82579e61001adf0a5c03c37ee8300e4df58,
  0xfd279f13a40bdc6f7eefd0adfcf23fb817c75cfd0d9b6fcc08bd52564ffdbe006dbfd0480c76fb38,
  0x77000a2009d4006c80c58fff65ffeb409f67f034ff59584063e3d27d2e2f2b56013a40d0d7cd2c,
  0x92e81e9f0abe2022c46770809af1a75a037abee7b8003b001b200354022d802c10263a0017c000c8,
  0x354026b801cd017060001c00038001f000220029c000d8035701059ffa9bf19780ba50a5660170be,
  0xb5feb8c09cb813d6fe8320291435937fa64fd74205f4429eb7fb34fa8c2001f4001b8003b001f200,
  0x2fa74e0003c001c8003f001fa0039c02748020d016fa0003c0006800430005a005cc003580732ff7,
  0x800390004e005040037806bcffba5ff5a407db80b2cfff8e012e40ea08008502c8e06af429b57fb3,
  0xfca68062f01a4a009d41073805c504029fff7bfd588000d0004e000c4005d800b90062e003040005,
  0x2c00068002d00062003640043801ed000520006c00758005300badffeabfdb6802a701a720037b,
  0x1da0013402e97ffa0ffe9e00a8c014280007000b60136c006d8039300c0e0349c00947f936fff760,
  0xef00292008c4004d805b5003660153bffcc7ff1f00006000240006800230005e0023400218001d00,
  0xf7ffe7000060000c00048000b0005600084002e800eb0009a0172bfff67ff35001360093c00127fe,
  0x4000e80013000b201773fff77ffd5000fa0025400027fffd001c60012c0050801610048a00243ff6,
  0x94003980006fffa2001240033800270022e001cc007c7ffdcfffae000040001800030000e0003,
  0x2e00084002a8007100059fff2bfffc80001000020000c000180009000120005402ef7fffafffb2,
  0xb32fa74e0003c001f800450023a003e402cd8022301ab1ffff3fffa8001b000460000bfffe8002f0,
  0xa8004d000920065c007880766ffba5ff5a407db80b2cfff8e012e40ea08008502c8e06af429b57f,
  0x44003b80632fff55fedb4015380d39001bdfe534031780d25004ea0839c02e282014fffbdfeac400,
  0x5ffe83ffa7802a30050a0001c002d804db001b600e4c030380d2700251fe4dbffdd800330004e004,
  0xffe6a0026c012780024ffdde0052401188009b00b6a006cc02a77ff98ffe3e0007c00788005500bb,
  0xffd5000fa0025400027fffd001c60012c0050801610048a00243ff6f7ffe7001da0013402e77ffec,
  0xffd7ffd90004a001cc00037ffd1000920019c001380117000e6003e3ffee7ffd7000b201773fff77,
  0x8a4327c7fffcfffea0006c001180002ffffa000bc000b80021000aa001c400167ffcaffff20177bf,
  0xcdd8ce254978b26f406d9ffe8c0feb80578f41e9fe4e430de7f1acf9199ffccb5bba81a14d6a95f5,
  0x10064a0616c297e92f7d01ea9f7d240300821beff5d9ffacbddd27de74fe669f465bb9bb82294da5,
  0x7d3690d311fc45bfca6811b30402de70d3fffd85fa6ff749f4cb40123810b6ffc21f32fc04338472,
  0xfdd48011efd5a1f741bf6d77c0a08cc2a397950b46800650857dfed53f3a57fb2ef4b39ebf531492,
  0xa394923f79968fe15a0a73c0d4779c5aff1e604abbfdfe7de89014f242d540c0a7515b022ea0bcf3,
  0x3e5e7343f9ef8db82ffc75b8d1c022a83834fe5b1fe9fbda1d7952587a59ff7cbf13f7f88ece525e,
  0x6228d7cf4738]

private def degree (i : ℕ) := (degrees >>> (3 * i)) &&& 7

private def coord (p : ℕ) :=
  if p < 92 then p else (positions >>> (10 * (p - 92))) &&& 127

private def power (p : ℕ) :=
  if p < 92 then 0 else (positions >>> (10 * (p - 92) + 7)) &&& 7

private def slot (i a : ℕ) :=
  if a = 0 then i else (slots >>> (7 * ((a - 1) * 92 + i))) &&& 127

private def field (bits p : ℕ) : ℚ :=
  ((((bits >>> (32 * p)) &&& 4294967295 : ℕ) : ℤ) - 2147483648 : ℤ) / (4294967296 : ℚ)

private def port (k i j : ℕ) : ℚ :=
  if 90 ≤ i ∧ 90 ≤ j then field sources (4 * k + 2 * (i - 90) + (j - 90)) else 0

private def aux (i a j b : ℕ) : ℚ :=
  if a = 0 ∨ b = 0 ∨ degree i < a ∨ degree j < b then 0 else
    let p := slot i a - 92
    let q := slot j b - 92
    field potential (30 * min p q + max p q)

/-- Put each lag on the first row or column of its degree rectangle. -/
private def mainTerm (i a j b : ℕ) : ℚ :=
  if a = 0 then
    (if b = 0 then base i j else shift (b - 1) i j) +
      port b i j
  else if b = 0 then shift (a - 1) j i + port a j i else 0

private def rawCell (i a j b : ℕ) : ℚ :=
  mainTerm i a j b + (aux i a j b - aux i (a + 1) j (b + 1))

/-- Skip the correction and the source block on a degree-zero axis. -/
private def cell (i a j b : ℕ) : ℚ :=
  if degree i = 0 ∨ degree j = 0 then
    if a = 0 then
      if b = 0 then base i j else shift (b - 1) i j
    else if b = 0 then shift (a - 1) j i else 0
  else rawCell i a j b

private def entryQ (p q : ℕ) := cell (coord p) (power p) (coord q) (power q)

private def factor (j : ℕ) :=
  let start := if j < 30 then 0 else if j < 65 then 30 else 65
  let bits := if j < 30 then factor0 else if j < 65 then factor30 else factor65
  bits >>> (19 * ((j - start) * (245 - j - start) / 2))

set_option maxHeartbeats 24000000 in
-- Share the rounded inputs across the 122 congruence rows.
set_option maxRecDepth 4096 in
private theorem factor_ok : Certificate.check 122 entryQ factor (2 ^ 129) = true := by
  decide +kernel

private lemma indices (p : Fin 122) :
    coord p < 92 ∧ power p ≤ degree (coord p) ∧ slot (coord p) (power p) = p.val := by
  revert p
  decide +kernel

private lemma inverse_slot (i : Fin 92) :
    degree i ≤ 4 ∧ ∀ a < degree i + 1,
      slot i a < 122 ∧ coord (slot i a) = i.val ∧ power (slot i a) = a := by
  revert i
  decide +kernel

private def axis (p : Fin 122) : Fin 92 := ⟨coord p, (indices p).1⟩

set_option maxRecDepth 4096 in
private lemma expand (f : Fin 92 → ℕ → ℝ) :
    ∑ p : Fin 122, f (axis p) (power p) =
      ∑ i : Fin 92, ∑ a ∈ range (degree i + 1), f i a := by
  rw [sum_sigma']
  have key (u : Σ _ : Fin 92, ℕ)
      (hu : u ∈ univ.sigma (fun i : Fin 92 => range (degree i + 1))) :=
    (inverse_slot u.1).2 u.2 (by simpa only [mem_sigma, mem_univ, true_and, mem_range] using hu)
  refine sum_bij' (fun p _ => ⟨axis p, power p⟩)
    (fun u hu => ⟨slot u.1 u.2, (key u hu).1⟩) ?_ (fun _ _ => mem_univ _) ?_ ?_ ?_
  · intro p _
    exact mem_sigma.mpr ⟨mem_univ _, mem_range.mpr (Nat.lt_succ_of_le (indices p).2.1)⟩
  · intro p _
    exact Fin.ext (indices p).2.2
  · intro u hu
    exact Sigma.ext (Fin.ext (key u hu).2.1) (heq_of_eq (key u hu).2.2)
  · intros
    rfl

set_option maxHeartbeats 12000000 in
-- Exhaust the four possible positive lags for each pair of cell coordinates.
private theorem tails : (every 92 fun i => every 92 fun j => every 4 fun k =>
    decide (k < degree j ∨ shift k i j = 0)) = true := by
  decide +kernel

private lemma tail_zero (i j : Fin 92) (k : ℕ) (hk : k < 4) :
    k < degree j ∨ shift k i j = 0 :=
  of_decide_eq_true (all_lt (all_lt (all_lt tails _ i.isLt) _ j.isLt) k hk)

private lemma source_degree : ∀ p : Fin 92, 90 ≤ p.val → degree p = 4 := by decide +kernel

private lemma cell_eq (i j : Fin 92) (a b : ℕ) : cell i a j b = rawCell i a j b := by
  unfold cell
  split
  · rename_i h
    have hp : ¬(90 ≤ i.val ∧ 90 ≤ j.val) := by
      rintro ⟨hi, hj⟩
      have := source_degree i hi
      have := source_degree j hj
      omega
    have hp' : ¬(90 ≤ j.val ∧ 90 ≤ i.val) := fun he => hp he.symm
    have hz (a b : ℕ) : aux i a j b = 0 := by
      unfold aux
      exact ite_eq_left (by omega)
    simp only [rawCell, mainTerm, hz, port, ite_eq_right hp, ite_eq_right hp', add_zero,
      sub_zero]
  · rfl

private lemma aux_symm (i a j b : ℕ) : aux i a j b = aux j b i a := by
  unfold aux
  split
  · exact (ite_eq_left (by omega)).symm
  · rw [ite_eq_right (by omega)]
    simp only [min_comm, max_comm]

private lemma main_symm (i j : Fin 92) (a b : ℕ) :
    mainTerm i a j b = mainTerm j b i a := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
    simp only [mainTerm, ha, hb, ↓reduceIte]
  have hp : port 0 i j = port 0 j i := by
    by_cases hi : i.val < 90
    · simp [port, hi.not_ge]
    by_cases hj : j.val < 90
    · simp [port, hj.not_ge]
    obtain hi' : i = 90 ∨ i = 91 := by omega
    obtain hj' : j = 90 ∨ j = 91 := by omega
    rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl <;> decide +kernel
  rw [hp]
  simp only [base, min_comm, max_comm]

private lemma symmQ (i : ℕ) (hi : i < 122) (j : ℕ) (hj : j < 122) :
    entryQ i j = entryQ j i := by
  let x := axis ⟨i, hi⟩
  let y := axis ⟨j, hj⟩
  change cell x (power i) y (power j) = cell y (power j) x (power i)
  rw [cell_eq, cell_eq, rawCell, rawCell, main_symm, aux_symm x, aux_symm x]

private def gram : Matrix (Fin 122) (Fin 122) ℝ := of fun i j => (entryQ i j : ℝ)

private lemma gram_pos : gram.PosDef :=
  Certificate.sound (by decide +kernel) (by decide +kernel) (by decide +kernel) symmQ factor_ok

/-! ## Lag sums -/

private def along (l : ℤ) (a b : ℕ) (x : ℚ) : ℚ :=
  if (b : ℤ) - a = l then x else 0

/-- Moving both degrees by one preserves the lag. The potential vanishes
on the first row and column and just past the last row and column. -/
private lemma telescope (l : ℤ) (i j : Fin 92) :
    (∑ a ∈ range (degree i + 1), ∑ b ∈ range (degree j + 1),
      along l a b (cell i a j b)) =
     ∑ a ∈ range (degree i + 1), ∑ b ∈ range (degree j + 1),
      along l a b (mainTerm i a j b) := by
  let f := fun a b => along l a b (aux i a j b)
  have h (a b : ℕ) : along l a b (cell i a j b) =
      along l a b (mainTerm i a j b) + (f a b - f (a + 1) (b + 1)) := by
    simp only [f, along, cell_eq, rawCell, Nat.cast_add, Nat.cast_one, add_sub_add_right_eq_sub]
    split <;> simp
  have edge (a : ℕ) :
      (∑ b ∈ range (degree j + 1), f a b) = ∑ b ∈ range (degree j + 1), f a (b + 1) := by
    rw [sum_range_succ', sum_range_succ (f := fun b => f a (b + 1))]
    simp [f, along, aux]
  simp only [h, sum_add_distrib, sum_sub_distrib, add_eq_left, sub_eq_zero]
  rw [sum_range_succ', sum_range_succ (f := fun a =>
    ∑ b ∈ range (degree j + 1), f (a + 1) (b + 1))]
  simp only [edge]
  congr 1
  simp [f, along, aux]

private def ray (l : ℤ) (i j : Fin 92) : ℚ :=
  if 0 < l ∧ l.natAbs ≤ 4 then shift (l.natAbs - 1) i j +
    port l.natAbs i j else 0

private lemma ray_eq (l : ℤ) (i j : Fin 92) :
    (∑ b ∈ range (degree j), if (b : ℤ) + 1 = l then
      shift b i j + port (b + 1) i j else 0) = ray l i j := by
  have hd := (inverse_slot j).1
  by_cases h : 0 < l ∧ l.natAbs ≤ 4
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, l = (k : ℤ) + 1 := ⟨l.toNat - 1, by omega⟩
    have hk : k < 4 := by omega
    have he : ((k : ℤ) + 1).natAbs = k + 1 := by omega
    rw [ray, ite_eq_left h]
    simp only [he, Nat.add_sub_cancel, add_left_inj, Int.ofNat_inj,
      sum_ite_eq', mem_range]
    split
    · rfl
    · rename_i hn
      have hj : j.val < 90 := by
        by_contra! hh
        exact hn ((source_degree j hh).symm ▸ hk)
      simp [port, hj.not_ge, ((tail_zero i j k hk).resolve_left hn)]
  · rw [ray, ite_eq_right h]
    refine sum_eq_zero fun k hk => ite_eq_right ?_
    have := mem_range.mp hk
    omega

private def diagSum (l : ℤ) (i j : Fin 92) : ℚ :=
  ∑ a ∈ range (degree i + 1), ∑ b ∈ range (degree j + 1), along l a b (cell i a j b)

private lemma diagSum_eq (l : ℤ) (i j : Fin 92) :
    diagSum l i j = ray (-l) j i + (ray l i j +
      if 0 = l then base i j + port 0 i j else 0) := by
  rw [diagSum, telescope, sum_range_succ', ← ray_eq, ← ray_eq]
  congr 1
  · refine sum_congr rfl fun a _ => ?_
    rw [sum_range_succ']
    have e : -1 + -(↑a : ℤ) = l ↔ (a : ℤ) + 1 = -l := by omega
    simp [mainTerm, along, e]
  · rw [sum_range_succ']
    simp [mainTerm, along]

/-! ## Sum of translates of the Gram form -/

private def sites (u : Cells) : Finset ℤ :=
  u.support.biUnion fun m => (range 5).image fun a : ℕ => m + (a : ℤ)

/-- Contribution of site `m` to the window at `r`. -/
private def impulse (u : Cells) (r m : ℤ) (p : Fin 122) : ℝ :=
  if r = m + power p then (u m (axis p)).re else 0

private lemma collect (u : Cells) (m n : ℤ) (hm : m ∈ u.support) (p q : Fin 122) :
    (∑ r ∈ sites u, impulse u r m p * (gram p q * impulse u r n q)) =
    (u m (axis p)).re * ((along (m - n) (power p) (power q) (entryQ p q) : ℝ) *
      (u n (axis q)).re) := by
  have hp := (indices p).2.1.trans (inverse_slot (axis p)).1
  have he : m + (power p : ℤ) ∈ sites u :=
    mem_biUnion.mpr ⟨m, hm, mem_image.mpr ⟨power p, mem_range.mpr (by omega), rfl⟩⟩
  rw [sum_eq_single_of_mem _ he]
  · have e : m + (power p : ℤ) = n + power q ↔ (power q : ℤ) - power p = m - n := by
      omega
    simp only [impulse, e, ↓reduceIte, gram, of_apply, along, apply_ite Rat.cast, Rat.cast_zero]
    split <;> simp
  · intro r _ hr
    simp [impulse, hr]

private lemma expand₂ (f : Fin 92 → ℕ → Fin 92 → ℕ → ℝ) :
    (∑ p : Fin 122, ∑ q : Fin 122, f (axis p) (power p) (axis q) (power q)) =
    ∑ i : Fin 92, ∑ j : Fin 92,
      ∑ a ∈ range (degree i + 1), ∑ b ∈ range (degree j + 1), f i a j b := by
  rw [expand (fun i a => ∑ q : Fin 122, f i a (axis q) (power q))]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s := univ) (t := range (degree i + 1))]
  exact sum_congr rfl fun a _ => expand (f i a)

private def block (u : Cells) (m n : ℤ) :=
  ∑ i, ∑ j, (u m i).re * ((diagSum (m - n) i j : ℝ) * (u n j).re)

private lemma block_eq (u : Cells) (m n : ℤ) (hm : m ∈ u.support) :
    (∑ r ∈ sites u, impulse u r m ⬝ᵥ (gram *ᵥ impulse u r n)) = block u m n := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  rw [sum_comm]
  simp_rw [sum_comm (s := sites u), collect u m n hm]
  erw [expand₂ (fun i a j b => (u m i).re *
    ((along (m - n) a b (cell i a j b) : ℝ) * (u n j).re))]
  simp only [block, diagSum, Rat.cast_sum, Finset.sum_mul, Finset.mul_sum]

private lemma gram_sum (u : Cells) :
    0 ≤ ∑ m ∈ u.support, ∑ n ∈ u.support, block u m n := by
  have h : 0 ≤ ∑ r ∈ sites u, (∑ m ∈ u.support, impulse u r m) ⬝ᵥ
      (gram *ᵥ ∑ n ∈ u.support, impulse u r n) := by
    refine sum_nonneg fun r _ => ?_
    simpa only [star_trivial] using gram_pos.posSemidef.dotProduct_mulVec_nonneg
      (∑ m ∈ u.support, impulse u r m)
  simp only [sum_dotProduct] at h
  simp only [mulVec_sum, dotProduct_sum] at h
  rw [sum_comm] at h
  refine h.trans_eq (sum_congr rfl fun m hm => ?_)
  rw [sum_comm]
  exact sum_congr rfl fun n _ => block_eq u m n hm

private def extra (l : ℤ) (i j : Fin 92) : ℚ :=
  if l.natAbs ≤ 4 then
    if l < 0 then port l.natAbs j i else port l.natAbs i j
  else 0

private lemma split_entry (l : ℤ) (i j : Fin 92) :
    (diagSum l i j : ℝ) = (lineKernel l i j).re + extra l i j := by
  rw [diagSum_eq]
  rcases lt_trichotomy l 0 with h | rfl | h
  · by_cases hk : l.natAbs ≤ 4 <;>
      simp [lineKernel, ray, extra, hk, h, h.ne, h.ne', h.not_gt]
  · simp [ray, lineKernel, extra]
  · by_cases hk : l.natAbs ≤ 4 <;>
      simp [lineKernel, ray, extra, hk, h, h.ne, h.ne', h.not_gt]

private lemma only_origin {u : Cells} {x : Fin 2 → ℝ} (h : WithSource u x)
    (m n : ℤ) (i j : Fin 92) :
    (u m i).re * ((extra (m - n) i j : ℝ) * (u n j).re) =
    if m = 0 then if n = 0 then (u 0 i).re * ((port 0 i j : ℝ) * (u 0 j).re)
      else 0 else 0 := by
  have vanish (p : Fin 92) (hp : 90 ≤ p.val) (t : ℤ) (ht : t ≠ 0) : u t p = 0 := by
    let q : Fin 2 := ⟨p.val - 90, by omega⟩
    have he : p = right q := Fin.ext (show p.val = 90 + (p.val - 90) by omega)
    rw [he, h.2, ite_eq_right ht]
  by_cases hi : 90 ≤ i.val
  · by_cases hj : 90 ≤ j.val
    · by_cases hm : m = 0
      · subst m
        by_cases hn : n = 0
        · subst n
          simp [extra]
        · simp [hn, vanish j hj n hn]
      · simp [hm, vanish i hi m hm]
    · simp [extra, port, hj]
  · simp [extra, port, hi]

private def supplement (u : Cells) : ℝ :=
  ∑ i : Fin 92, ∑ j : Fin 92, (u 0 i).re * ((port 0 i j : ℝ) * (u 0 j).re)

private lemma block_split {u : Cells} {x : Fin 2 → ℝ} (h : WithSource u x) (m n : ℤ) :
    block u m n = (star (u m) ⬝ᵥ (lineKernel (m - n) *ᵥ u n)).re +
      if m = 0 then if n = 0 then supplement u else 0 else 0 := by
  have hr (t : ℤ) (i : Fin 92) : (u t i).im = 0 := Complex.conj_eq_iff_im.mp (h.1 t i)
  simp only [block, split_entry, add_mul, mul_add, only_origin h, sum_add_distrib,
    sum_ite_irrel, sum_const_zero, supplement, mulVec, dotProduct, Finset.mul_sum,
    Complex.re_sum, Complex.mul_re, Pi.star_apply, Complex.star_def, h.1, hr, zero_mul,
    mul_zero, sub_zero]

private lemma time_bound {u : Cells} {x : Fin 2 → ℝ}
    (h : WithSource u x) : 0 ≤ (toeplitzQuad lineKernel u).re + supplement u := by
  have hs := gram_sum u
  simp only [block_split h, sum_add_distrib, sum_ite_irrel, sum_const_zero,
    sum_ite_eq'] at hs
  by_cases hu : 0 ∈ u.support
  · simpa only [hu, ↓reduceIte, toeplitzQuad, Complex.re_sum] using hs
  · have he : supplement u = 0 := by
      simp [supplement, Finsupp.notMem_support_iff.mp hu]
    simpa only [he, hu, ↓reduceIte, toeplitzQuad, Complex.re_sum] using hs

/-! ## The zero-lag source block and the inner bound -/

/-- The source block after summing the equal-degree entries and undoing the gauge. -/
@[expose] def gramU0 : PairMatrix :=
  !![10409054575 / 2415919104, 16586785 / 536870912;
     16586785 / 536870912, 3279215 / 536870912]

private lemma sum_ports (f : Fin 92 → ℝ) (hf : ∀ i : Fin 90, f (left i) = 0) :
    ∑ i, f i = ∑ i : Fin 2, f (right i) := by
  rw [← (finSumFinEquiv (m := 90) (n := 2)).sum_comp f, Fintype.sum_sum_type]
  change (∑ i, f (left i)) + (∑ i, f (right i)) = _
  simp only [hf, sum_const_zero, zero_add]

private lemma source_eq_gram {u : Cells} {x : Fin 2 → ℝ} (h : WithSource u x) :
    supplement u = x ⬝ᵥ (gramU0 *ᵥ x) := by
  have hl (i : Fin 90) : ¬90 ≤ (left i).val := i.isLt.not_ge
  have e (i : Fin 92) :
      (∑ j : Fin 92, (u 0 i).re * ((port 0 i j : ℝ) * (u 0 j).re)) =
        ∑ j : Fin 2, (u 0 i).re * ((port 0 i (right j) : ℝ) * (u 0 (right j)).re) :=
    sum_ports _ fun j => by simp [port, hl]
  rw [supplement, sum_ports _ (fun i => by simp [port, hl])]
  have p : port 0 (right 0) (right 0) = 416362183 / 4294967296 ∧
      port 0 (right 0) (right 1) = 9952071 / 2147483648 ∧
      port 0 (right 1) (right 0) = 9952071 / 2147483648 ∧
      port 0 (right 1) (right 1) = 3279215 / 536870912 := by decide +kernel
  simp_rw [e]
  simp only [gramU0, dotProduct, mulVec, Fin.sum_univ_two, p.1, p.2.1, p.2.2.1, p.2.2.2,
    h.2, ↓reduceIte]
  norm_num [ungauge, gauge, Complex.div_re, Complex.normSq_apply]
  ring

private lemma positive_pair {a b c : ℝ} (ha : 0 < a) (hd : 0 < a * c - b ^ 2) :
    (!![a, b; b, c] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos
  · rw [isHermitian_iff_isSymm]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  intro v hv
  have hp : 0 < (a * v 0 + b * v 1) ^ 2 + (a * c - b ^ 2) * v 1 ^ 2 := by
    by_cases h : v 1 = 0
    · have hx : v 0 ≠ 0 := by
        intro he
        apply hv
        ext i
        fin_cases i
        · exact he
        · exact h
      simpa [h] using sq_pos_of_ne_zero (mul_ne_zero ha.ne' hx)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hd (sq_pos_of_ne_zero h))
  apply pos_of_mul_pos_right _ ha.le
  simp [star_trivial, mulVec, dotProduct, Fin.sum_univ_two]
  linarith only [hp]

/-- The slack is positive in both source directions. -/
theorem outerMatrix_sub_gramU0_posDef : (outerMatrix - gramU0).PosDef := by
  let a := (m0 : ℝ) - 10409054575 / 2415919104
  let b := (m1 : ℝ) - 16586785 / 536870912
  let c := (m2 : ℝ) - 3279215 / 536870912
  have he : outerMatrix - gramU0 = !![a, b; b, c] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [he]
  exact positive_pair (by norm_num [a, m0]) (by norm_num [a, b, c, m0, m1, m2])

/-- Domination of the two-source variational form for every finite tree test. -/
theorem outerGram_variational_bound {label : Label} (hl : PackingIdentity label)
    (x : Fin 2 → ℝ) (v : Test) :
    2 * pairing x v - treeForm v ≤ x ⬝ᵥ (gramU0 *ᵥ x) := by
  have h := time_bound (pack_source label x v)
  rw [hl, source_eq_gram (pack_source label x v)] at h
  linarith only [h, branch_comparison v]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma gram_lift {n : ℕ} {w : Column 2 H} {x : Fin n → Fin 2 → ℝ}
    (hx : ∀ i j, ⟪w i, w j⟫ = ∑ a, x a i * x a j) (M : PairMatrix) :
    ⟪w, matrixLift M w⟫ = ∑ a, x a ⬝ᵥ (M *ᵥ x a) := by
  simp only [PiLp.inner_apply, matrixLift, inner_sum, real_inner_smul_right, hx,
    dotProduct, mulVec, Finset.mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun a _ => by ring

/-- A representation by finite tests suffices for the bound by `outerMatrix`. -/
theorem hinner_unconditional {label : Label} (hl : PackingIdentity label)
    {P D : H →L[ℝ] H} {Ainv : H → H} (hr : InnerRepresentation P D Ainv)
    (v : Column 2 H) :
    let w := diagAct P v
    ⟪sourceRow D w, Ainv (sourceRow D w)⟫ ≤ ⟪w, matrixLift outerMatrix w⟫ := by
  intro w
  refine le_trans ?_ (matrixLift_le outerMatrix_sub_gramU0_posDef.posSemidef w)
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨n, x, u, hx, he⟩ := hr v ε hε
  refine he.trans (add_le_add_left ?_ _)
  rw [gram_lift hx]
  exact sum_le_sum fun a _ => outerGram_variational_bound hl (x a) (u a)

end Gram

end Fiber

/-! ## Packing the weighted kernel

Keep the existing tree labels. We check the entries in those coordinates,
including the two sources and the replacement blocks on the four branches.
-/

namespace Fiber.Packing

open Realization.Packing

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
      rw [zpow_neg, zpow_one]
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
    rw [neg_add_rev, zpow_add, Equiv.Perm.mul_apply]
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hr.1 rfl).elim
    · simp only [↓reduceIte, neg_neg, zpow_one]
      rfl
    · simp only [show (1 : Fin 4) ≠ 0 by decide +kernel, ↓reduceIte, zpow_neg, zpow_one]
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

private def localList (i : Fin 90) : List (Fin 4) :=
  if i.val < 2 then List.replicate i.val 0 else
    let b := (i.val - 2) / 22
    let c : Fin 4 := ⟨2 + b % 2, by omega⟩
    let s : Fin 22 := ⟨(i.val - 2) % 22, by omega⟩
    List.replicate (b / 2) 0 ++ c :: (retainedVertex c s).val

private lemma local_reduced (i : Fin 90) : isReduced (localList i) = true :=
  (show ∀ j, isReduced (localList j) = true by decide +kernel) i

private def localVertex (i : Fin 90) : FreeFourInv := ⟨_, local_reduced i⟩

private lemma local_word (i : Fin 90) : (localVertex i).val.map Fin.val = word i :=
  (show ∀ j, (localVertex j).val.map Fin.val = word j by decide +kernel) i

private lemma local_branch (a : Fin 2) (c : Fin 4) (s : Fin 22) (hc : c = 2 ∨ c = 3) :
    (localVertex (branchSlot a c s)).val =
      List.replicate a.val 0 ++ c :: (retainedVertex c s).val := by
  have e : 2 + (2 * a.val + c.val % 2) * 22 + s.val - 2 =
      (2 * a.val + c.val % 2) * 22 + s.val := by omega
  have hc' : 2 + c.val % 2 = c.val := by omega
  change localList _ = _
  simp only [localList, branchSlot, e, show ¬ 2 + (2 * a.val + c.val % 2) * 22 + s.val < 2
    by omega, ↓reduceIte]
  congr 1
  · congr 1
    omega
  · have he : (⟨2 + ((2 * a.val + c.val % 2) * 22 + s.val) / 22 % 2, by omega⟩ : Fin 4)
        = c := Fin.ext (by dsimp; omega)
    rw [he]
    congr 3
    exact Fin.ext (by dsimp; omega)

private lemma none_tail (x : FreeFourInv) (h : (spineAddress x).1.2 = none) :
    (spineAddress x).2 = rootWord := by
  apply Subtype.ext
  change (x.val.dropWhile onLine).head? = none at h
  change (x.val.dropWhile onLine).tail = []
  rw [List.head?_eq_none_iff.mp h]
  rfl

private lemma local_tail (x : FreeFourInv) (a : Fin 2) (hx : inSpineCells 8 x) :
    (localVertex (slotAt a (spineAddress x).1.2 (spineAddress x).2)).val =
      List.replicate a.val 0 ++ (spineAddress x).1.2.toList ++ (spineAddress x).2.val := by
  cases h : (spineAddress x).1.2 with
  | none =>
    rw [none_tail x h]
    fin_cases a <;> rfl
  | some c =>
    obtain ⟨s, hs⟩ := show (spineAddress x).2 ∈ Set.range (retainedVertex c) by
      rw [range_retainedVertex]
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

private lemma decode (x : FreeFourInv) (hx : inSpineCells 8 x) :
    x = (period ^ (-(label x).1)) (localVertex (label x).2) := by
  conv_lhs => rw [reconstruct_act x, address_act _ _ (line_data x).1 (line_data x).2]
  apply congrArg ((period ^ (-(label x).1)) : Equiv.Perm FreeFourInv)
  let a := (address (spineAddress x).1.1).2
  rw [← act_root (localVertex (label x).2)]
  change _ = act (localVertex (slotAt a (spineAddress x).1.2 (spineAddress x).2)).val _
  rw [local_tail x a hx, act_append, act_append, act_root (spineAddress x).2]

/-! ### Tree entries and the two-color distance test -/

private def W (x y : FreeFourInv) : ℝ :=
  (r : ℝ) * altKernelEntry (fun k => (kernel k : ℝ)) x y

private lemma W_symm (x y : FreeFourInv) : W x y = W y x := by
  rw [W, W, altKernelEntry_symm]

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
  simp only [W, altKernelEntry, strip_left]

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
    rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    exact (W_left 0 _ _).trans ((W_left 1 _ _).trans ih)
  | pred n ih =>
    rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg, zpow_one, Equiv.Perm.mul_apply,
      Equiv.Perm.mul_apply]
    exact (W_left 1 _ _).trans ((W_left 0 _ _).trans ih)

private def mask (l : List (Fin 4)) := Paley.Higher.Row13Tree.letters (l.map Fin.val)

private lemma mask_lt (l : List (Fin 4)) : mask l < 2 ^ 4 := by
  induction l with
  | nil => decide +kernel
  | cons c l ih =>
    change (1 <<< c.val) ||| mask l < 2 ^ 4
    apply Nat.or_lt_two_pow _ ih
    fin_cases c <;> decide +kernel

private lemma mask_bit (l : List (Fin 4)) (c : Fin 4) :
    (mask l).testBit c.val = true ↔ c ∈ l := by
  induction l with
  | nil => simp [mask, Paley.Higher.Row13Tree.letters]
  | cons d l ih =>
    change ((1 <<< d.val) ||| mask l).testBit c.val = true ↔ _
    rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq, ih, List.mem_cons, Fin.val_inj, eq_comm (a := d)]

private def good (m : ℕ) : Bool :=
  let n := m &&& (m - 1)
  n &&& (n - 1) == 0

private lemma good_mask (l k : List (Fin 4)) :
    good (mask l ||| mask k) = true ↔ twoColors (l.reverse ++ k) := by
  have h : ∀ m : Fin 16, good m.val = true ↔ ∃ a b : Fin 4, a ≠ b ∧
      ∀ c : Fin 4, m.val.testBit c.val = true → c = a ∨ c = b := by decide +kernel
  simpa only [twoColors, List.mem_append, List.mem_reverse, Nat.testBit_or, Bool.or_eq_true,
    mask_bit] using h ⟨_, Nat.or_lt_two_pow (mask_lt l) (mask_lt k)⟩

private lemma weight_zero (k : ℕ) (h : 8 < k) : weight k = 0 := by
  obtain ⟨n,rfl⟩ : ∃ n, k = n + 9 := ⟨k - 9, by omega⟩
  simp [weight, kernel, d]

private lemma distance_apart (l k : List (Fin 4))
    (h : ∀ c, l.head? = some c → k.head? ≠ some c) :
    distance (l.map Fin.val) (k.map Fin.val) =
      if good (mask l ||| mask k) then l.length + k.length else 9 := by
  cases l with
  | nil =>
    cases k <;> simp [distance, good, mask, Paley.Higher.Row13Tree.letters]
  | cons a l =>
    cases k with
    | nil => simp [distance, good, mask, Paley.Higher.Row13Tree.letters]
    | cons b k =>
      have hn : a.val ≠ b.val := fun e => h a rfl (by rw [Fin.ext e]; rfl)
      simp [distance, hn, good, mask, Paley.Higher.Row13Tree.letters, Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm,
        show 2 + (l.length + k.length) = 1 + (1 + (l.length + k.length)) by omega]

private lemma distance_weight (x y : FreeFourInv) :
    (weight (distance (x.val.map Fin.val) (y.val.map Fin.val)) : ℝ) = W x y := by
  have apart (u v : FreeFourInv) (h : ∀ c, u.val.head? = some c → inBranch c v) :
      (weight (distance (u.val.map Fin.val) (v.val.map Fin.val)) : ℝ) = W u v := by
    rw [distance_apart _ _ h, W, altKernelEntry]
    simp only [strip_disjoint u v h, List.length_append, List.length_reverse, good_mask]
    by_cases hc : twoColors (u.val.reverse ++ v.val)
    · rw [ite_eq_left hc]
      by_cases hl : u.val.length + v.val.length ≤ 8
      · simp [weight, hc, hl]
      · simp [weight_zero _ (by omega : 8 < u.val.length + v.val.length), hl]
    · simp [hc, weight_zero 9 (by decide +kernel)]
  obtain ⟨l, hl⟩ := x
  induction l generalizing y with
  | nil => exact apart _ _ (by simp)
  | cons a l ih =>
    obtain ⟨k, hk⟩ := y
    cases k with
    | nil => exact apart _ _ (fun _ _ => rootWord_inBranch _)
    | cons b k =>
      by_cases h : a = b
      · subst b
        have he := W_left a ⟨a :: l, hl⟩ ⟨a :: k, hk⟩
        simp only [leftMul, ↓reduceDIte] at he
        rw [← he]
        simp only [List.map_cons, distance, beq_self_eq_true, ↓reduceIte]
        exact ih ⟨k, isReduced_tail hk⟩ (isReduced_tail hl)
      · exact apart _ _ (by simp [inBranch, Ne.symm h])

/-! ### Interactions across cells

After a translation by a positive number of periods, at most the initial zero can cancel.
A surviving path containing both axis colors cannot contain either attachment color.
-/

private def path (k : ℕ) := altWordList 0 1 (2 * k)

private lemma path_succ (k : ℕ) : path (k + 1) = 0 :: 1 :: path k := by
  rw [path, Nat.mul_succ]
  rfl

private lemma path_length (k : ℕ) : (path k).length = 2 * k := altWordList_length ..

private lemma path_word (k : ℕ) : (path k).map Fin.val = alternating 0 1 (2 * k) := by
  have aux (n : ℕ) : (altWordList 0 1 n).map Fin.val = alternating 0 1 n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [altWordList_succ_right, List.map_append, ih, alternating, alternating,
        List.range_succ, List.map_append, List.map_singleton, List.map_singleton]
      split <;> rfl
  exact aux _

private lemma local_head (i : Fin 90) :
    inBranch 1 (localVertex i) ∧
    ((localVertex i).val.head? = some 0 ↔ i.val = 1 ∨ 46 ≤ i.val) ∧
    ((localVertex i).val.tail.head? ≠ some 1 ∨ (localVertex i).val.head? ≠ some 0) ∧
    (2 ≤ i.val → 2 ∈ (localVertex i).val ∨ 3 ∈ (localVertex i).val) :=
  (show ∀ j : Fin 90, inBranch 1 (localVertex j) ∧
    ((localVertex j).val.head? = some 0 ↔ j.val = 1 ∨ 46 ≤ j.val) ∧
    ((localVertex j).val.tail.head? ≠ some 1 ∨ (localVertex j).val.head? ≠ some 0) ∧
    (2 ≤ j.val → 2 ∈ (localVertex j).val ∨ 3 ∈ (localVertex j).val)
    by decide +kernel) i

private lemma period_val (i : Fin 90) (k : ℕ) :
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
    rw [leftMul_inBranch_head (leftMul_mem_inBranch_of_ne (by decide +kernel : (1 : Fin 4) ≠ 0) h),
      leftMul_inBranch_head h, ih]
    rfl

private lemma colors_axis {l : List (Fin 4)} (h : twoColors l)
    (h0 : 0 ∈ l) (h1 : 1 ∈ l) : 2 ∉ l ∧ 3 ∉ l := by
  obtain ⟨a, b, _, hc⟩ := h
  have ha := hc 0 h0
  have hb := hc 1 h1
  constructor
  · intro h2
    have := hc 2 h2
    omega
  · intro h3
    have := hc 3 h3
    omega

private lemma W_data {x y : FreeFourInv} (h : W x y ≠ 0)
    (hd : ∀ c, x.val.head? = some c → inBranch c y) :
    twoColors (x.val.reverse ++ y.val) ∧ x.val.length + y.val.length ≤ 8 := by
  simp only [W, altKernelEntry, strip_disjoint x y hd, List.length_append,
    List.length_reverse] at h
  split at h
  · assumption
  · simp at h

private lemma lag_bounds (i j : Fin 90) (k : ℕ)
    (h : W (localVertex i) ((period ^ (k + 1)) (localVertex j)) ≠ 0) :
    k < 4 ∧ ((i.val < 2 ∧ j.val < 2) ∨
      k = 0 ∧ (i.val = 1 ∨ 46 ≤ i.val) ∧ j.val < 46) := by
  let u := localVertex i
  let v := (period ^ (k + 1)) (localVertex j)
  have hv : v.val = 0 :: 1 :: (path k ++ (localVertex j).val) := by
    unfold v
    rw [period_val, path_succ]
    rfl
  have both {l : List (Fin 4)} (hc : twoColors l) (h0 : 0 ∈ l) (h1 : 1 ∈ l)
      (hu : ∀ c, c = 2 ∨ c = 3 → c ∈ u.val → c ∈ l)
      (hj : ∀ c ∈ (localVertex j).val, c ∈ l) : i.val < 2 ∧ j.val < 2 := by
    obtain ⟨ha,hb⟩ := colors_axis hc h0 h1
    constructor
    · by_contra! hi
      exact ((local_head i).2.2.2 hi).elim
        (fun e => ha (hu 2 (.inl rfl) e)) (fun e => hb (hu 3 (.inr rfl) e))
    · by_contra! hj'
      exact ((local_head j).2.2.2 hj').elim (fun e => ha (hj 2 e)) (fun e => hb (hj 3 e))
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
    refine ⟨by omega, ?_⟩
    by_cases hz : k = 0 ∧ j.val < 46
    · exact .inr ⟨hz.1, (local_head i).2.1.mp h0, hz.2⟩
    have hm : (0 : Fin 4) ∈ path k ++ (localVertex j).val := by
      cases k with
      | succ k => simp [path_succ]
      | zero =>
        have hh := (local_head j).2.1.mpr (Or.inr (by omega))
        exact List.mem_append_right _ (List.mem_of_mem_head? (by rw [hh]; simp))
    refine Or.inl (both hc (by simp [hm])
      (by simp) ?_ (fun c h => by simp [h]))
    intro c hne hmem
    have ht : c ∈ u.val.tail := by
      generalize u.val = l at h0 hmem ⊢
      cases l with
      | nil => contradiction
      | cons d l =>
        obtain rfl : d = 0 := Option.some.inj h0
        exact (List.mem_cons.mp hmem).resolve_left (by omega)
    simp [ht]
  · have hd : ∀ c, u.val.head? = some c → inBranch c v := by
      simp only [inBranch, hv, List.head?_cons, ne_eq, Option.some.injEq]
      rintro c hc rfl
      exact h0 hc
    obtain ⟨hc, hl⟩ := W_data h hd
    rw [hv] at hc hl
    simp only [List.length_cons, List.length_append, path_length] at hl
    refine ⟨by omega, Or.inl (both hc (by simp) (by simp) ?_ ?_)⟩
    · intro c _ hm
      simp [hm]
    · intro c hm
      simp [hm]

private lemma shift_eq (i j : Fin 90) (k : ℕ) :
    (shift k i j : ℝ) = W (localVertex i) ((period ^ (k + 1)) (localVertex j)) := by
  rw [shift, ite_eq_right (by omega), ite_eq_right (by omega)]
  split
  · rw [← distance_weight, period_val, List.map_append, path_word, local_word, local_word]
  · rename_i h
    rw [Rat.cast_zero]
    symm
    by_contra hn
    exact h (lag_bounds i j k hn).2

/-! ### Only retained vertices can interact across a branch cut -/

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
    (hv : inBranch c v) (h : W (leftMul c u) v ≠ 0) : isRetained c 8 u := by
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
    (hy : (spineAddress y).1 ≠ (spineAddress x).1) : inSpineCells 8 x := by
  intro c hc
  have ho : onLine c = false := by
    rcases spineAddress_offLine x hc with rfl | rfl <;> decide +kernel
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

/-! ### Entrywise comparison with the real Toeplitz kernel -/

private def K (l : ℤ) (i j : ℕ) : ℝ :=
  if l = 0 then (base i j : ℝ)
  else if l.natAbs ≤ 4 then
    if 0 < l then (shift (l.natAbs - 1) i j : ℝ) else (shift (l.natAbs - 1) j i : ℝ)
  else 0

private lemma K_symm (l : ℤ) (i j : ℕ) : K l i j = K (-l) j i := by
  rcases lt_trichotomy l 0 with h | rfl | h
  · simp [K, h.ne, h.not_gt, h]
  · simp [K, base, min_comm, max_comm]
  · simp [K, h.ne', h, h.not_gt]

private lemma K_pos (l : ℤ) (hl : 0 < l) (i j : Fin 90) :
    K l i j = W (localVertex i) ((period ^ l) (localVertex j)) := by
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, l = ((k + 1 : ℕ) : ℤ) := ⟨l.toNat - 1, by omega⟩
  rw [K, ite_eq_right hl.ne', Int.natAbs_natCast, zpow_natCast]
  split
  · rw [Nat.add_sub_cancel, shift_eq]
  · rename_i h
    symm
    by_contra hn
    exact h (lag_bounds i j k hn).1

private lemma K_remote (x y : FreeFourInv) (hx : inSpineCells 8 x) (hy : inSpineCells 8 y)
    (h : (label y).1 < (label x).1) :
    K ((label x).1 - (label y).1) (label x).2 (label y).2 = W x y := by
  rw [K_pos _ (sub_pos.mpr h) (label x).2 (label y).2]
  conv_rhs => rw [decode x hx, decode y hy]
  rw [← W_period (label x).1 ((period ^ (-(label x).1)) _),
    ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← zpow_add, ← zpow_add, add_neg_cancel,
    zpow_zero, Equiv.Perm.one_apply, sub_eq_add_neg]

private def attached (i j : Fin 90) : Prop :=
  2 ≤ i.val ∧ 2 ≤ j.val ∧ (i.val - 2) / 22 = (j.val - 2) / 22

private lemma K_separate (i j : Fin 90) (h : ¬ attached i j) :
    K 0 i j = W (localVertex i) (localVertex j) := by
  have aux (u v : Fin 90) (hle : u.val ≤ v.val) (hn : ¬ attached u v) :
      K 0 u v = W (localVertex u) (localVertex v) := by
    unfold attached at hn
    rw [K, ite_eq_left rfl, base, min_eq_left hle, max_eq_right hle, upper,
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ← distance_weight, local_word, local_word]
  rcases le_total i.val j.val with hle | hle
  · exact aux i j hle h
  · rw [K_symm, neg_zero, W_symm]
    exact aux j i hle (by unfold attached at *; omega)

private def retainedW (s t : Fin 22) : ℝ :=
  (r : ℝ) * WeightedTree.S s t + if s = t then (r : ℝ) * (delta : ℝ) else 0

private lemma retainedW_symm (s t : Fin 22) : retainedW s t = retainedW t s := by
  have hs : WeightedTree.S t s = WeightedTree.S s t := by
    simpa using degree8_branchStiffness_posDef.isHermitian.apply s t
  simp only [retainedW, hs, eq_comm (a := s) (b := t)]

private lemma K_same (a : Fin 2) (c : Fin 4) (s t : Fin 22) :
    K 0 (branchSlot a c s) (branchSlot a c t) = retainedW s t := by
  have aux (u v : Fin 22) (hle : u.val ≤ v.val) :
      K 0 (branchSlot a c u) (branchSlot a c v) = retainedW u v := by
    let i := (branchSlot a c u).val
    let j := (branchSlot a c v).val
    have hi : i ≤ j := by unfold i j branchSlot; dsimp; omega
    have hj : j < 90 := (branchSlot a c v).isLt
    have he : 2 ≤ i ∧ (i - 2) / 22 = (j - 2) / 22 := by
      unfold i j branchSlot; dsimp; omega
    have hu : (i - 2) % 22 = u.val := by unfold i branchSlot; dsimp; omega
    have hv : (j - 2) % 22 = v.val := by unfold j branchSlot; dsimp; omega
    have heq : i = j ↔ u = v := by
      rw [Fin.ext_iff]
      unfold i j branchSlot
      dsimp
      omega
    change K 0 i j = _
    rw [K, ite_eq_left rfl, base, min_eq_left hi, max_eq_right hi, upper,
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left he, hu, hv, retainedW]
    by_cases e : u = v <;> simp [heq, branch, loss, WeightedTree.S, e]
  rcases le_total s.val t.val with h | h
  · exact aux s t h
  · rw [K_symm, neg_zero, retainedW_symm]
    exact aux t s h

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
    simp only [slotAt, attached, Fin.val_castLE] at ha
    omega
  | some c =>
    cases hy : (spineAddress y).1.2 with
    | none =>
      rw [hy] at ha
      simp only [slotAt, attached, Fin.val_castLE] at ha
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

private lemma K_cross (x y : FreeFourInv) (hx : inSpineCells 8 x) (hy : inSpineCells 8 y)
    (h : ¬ ((spineAddress x).1 = (spineAddress y).1 ∧ (spineAddress x).1.2 ≠ none)) :
    K ((label x).1 - (label y).1) (label x).2 (label y).2 = W x y := by
  rcases lt_trichotomy (label x).1 (label y).1 with he | he | he
  · rw [K_symm, neg_sub, K_remote y x hy hx he, W_symm]
  · rw [he, sub_self, K_separate _ _ (fun ha => h (match_slots x y he ha))]
    conv_rhs => rw [decode x hx, decode y hy, he, W_period]
  · exact K_remote x y hx hy he

open scoped Classical in
private def newW (c : Fin 4) (u v : FreeFourInv) : ℝ :=
  if isRetained c 8 u ∧ isRetained c 8 v then retainedW (raySlot c u) (raySlot c v) else 0

private def oldBlock (p : SpineKey) (u v : FreeFourInv) : ℝ :=
  match p.2 with
  | none => 0
  | some _ => W u v

private def newBlock (p : SpineKey) (u v : FreeFourInv) : ℝ :=
  match p.2 with
  | none => 0
  | some c => newW c u v

private def sameBlock (B : SpineKey → FreeFourInv → FreeFourInv → ℝ)
    (x y : FreeFourInv) : ℝ :=
  if (spineAddress x).1 = (spineAddress y).1 then
    B (spineAddress x).1 (spineAddress x).2 (spineAddress y).2 else 0

open scoped Classical in
private def packedW (x y : FreeFourInv) : ℝ :=
  if inSpineCells 8 x ∧ inSpineCells 8 y then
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
        inSpineCells 8 z ↔ isRetained c 8 (spineAddress z).2 := by
      simp [inSpineCells, spineKept, hz]
    simp only [hkept x hc, hkept y hd]
    split
    · simp only [label, he, hd, sub_self, slotAt, K_same]
    · rfl
  · have hz (B : SpineKey → FreeFourInv → FreeFourInv → ℝ)
        (hb : ∀ p : SpineKey, p.2 = none → ∀ u v, B p u v = 0) :
        sameBlock B x y = 0 := by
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

private def quad (A : FreeFourInv → FreeFourInv → ℝ) (v : Test) :=
  ∑ x ∈ v.support, ∑ y ∈ v.support, v x * v y * A x y

private lemma quad_W (v : Test) : quad W v = treeForm v := by
  simp only [quad, W, treeForm, degree8TreeQuad, altKernelQuad, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma piece_sum (v : Test) (g : SpineKey → FreeFourInv → ℝ → ℝ) :
    (spinePieces v).sum (fun p u => u.sum (g p)) =
      ∑ w ∈ v.support, g (spineAddress w).1 (spineAddress w).2 (v w) := by
  rw [spinePieces, Finsupp.sum_curry_index, Finsupp.sum_mapDomain_index_inj spineAddress_injective]
  rfl

private lemma quad_piece (B : SpineKey → FreeFourInv → FreeFourInv → ℝ) (v : Test) :
    quad (sameBlock B) v = (spinePieces v).sum (fun p u => quad (B p) u) := by
  let f := fun (p : SpineKey) (u : FreeFourInv) (a : ℝ) =>
    ∑ y ∈ v.support, a * v y *
      (if p = (spineAddress y).1 then B p u (spineAddress y).2 else 0)
  change (∑ x ∈ v.support, f (spineAddress x).1 (spineAddress x).2 (v x)) = _
  rw [← piece_sum v f]
  unfold Finsupp.sum
  refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun u _ => ?_
  let a := spinePieces v p u
  let g := fun (q : SpineKey) (w : FreeFourInv) (b : ℝ) =>
    a * b * (if p = q then B p u w else 0)
  change (∑ y ∈ v.support, g (spineAddress y).1 (spineAddress y).2 (v y)) = _
  rw [← piece_sum v g]
  unfold Finsupp.sum
  rw [Finset.sum_eq_single_of_mem p hp]
  · simp [g, a]
  · intro q _ hq
    simp [g, Ne.symm hq]

private lemma quad_old (v : Test) : quad (sameBlock oldBlock) v = (spinePieces v).sum original := by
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

private lemma sum_slots (c : Fin 4) (v : Test) (F : FreeFourInv → ℝ)
    (hv : ∀ u, v u = 0 → F u = 0) (hk : ∀ u, ¬ isRetained c 8 u → F u = 0) :
    ∑ u ∈ v.support, F u = ∑ s, F (retainedVertex c s) := by
  let A := Finset.univ.image (retainedVertex c)
  have he : ∑ u ∈ A, F u = ∑ s, F (retainedVertex c s) :=
    Finset.sum_image (retainedVertex_injective c).injOn
  rw [← he]
  trans ∑ u ∈ v.support ∩ A, F u
  · symm
    refine Finset.sum_subset Finset.inter_subset_left fun u hu hn => hk u ?_
    intro h
    have hr : u ∈ Set.range (retainedVertex c) := by rw [range_retainedVertex]; exact h
    exact hn (Finset.mem_inter.mpr ⟨hu, by simpa [A] using hr⟩)
  · refine Finset.sum_subset Finset.inter_subset_right fun u hu hn => hv u ?_
    exact Finsupp.notMem_support_iff.mp fun hm => hn (Finset.mem_inter.mpr ⟨hm, hu⟩)

private lemma newW_slots (c : Fin 4) (v : Test) :
    quad (newW c) v =
      ∑ s, ∑ t, v (retainedVertex c s) * v (retainedVertex c t) * retainedW s t := by
  unfold quad
  rw [sum_slots c v _ (by intro u hu; simp [hu]) (by intro u hu; simp [newW, hu])]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [sum_slots c v _ (by intro u hu; simp [hu]) (by intro u hu; simp [newW, hu])]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [newW, (retainedVertex_mem c s).2, (retainedVertex_mem c t).2,
    and_self, ↓reduceIte, raySlot_eq]

private lemma kept_sq (p : SpineKey) (v : Test) {c : Fin 4} (hc : p.2 = some c) :
    keptSq 8 p v = ∑ s, v (retainedVertex c s) ^ 2 := by
  classical
  have he (x : FreeFourInv) : spineKept 8 p x ↔ isRetained c 8 x := by
    simp [spineKept, hc]
  simp only [keptSq, Finsupp.sum, he]
  rw [sum_slots c v _ (by intro u hu; simp [hu]) (by intro u hu; simp [hu])]
  exact Finset.sum_congr rfl fun s _ => ite_eq_left (retainedVertex_mem c s).2

private lemma quad_new (v : Test) :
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
    simp only [retainedW, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, degree8RetainedQuad,
      Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    · exact Finset.sum_congr rfl fun _ _ => by ring

private lemma packed_quad (v : Test) :
    quad packedW v =
      treeForm v - (spinePieces v).sum original + (spinePieces v).sum replacement := by
  rw [← quad_W, ← quad_old, ← quad_new]
  simp only [quad, packed_pair, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]

/-! ### The two source columns

Pairing a packed vector with a test function separates the two border coordinates
from the negative of the retained tree vector. Apply this identity in each argument
of the Toeplitz form.
-/

private def sample (u : Cells) (f : ℤ → Fin 92 → ℝ) : ℝ :=
  u.sum fun m z => ∑ i, (z i).re * f m i

private def ports (x : Fin 2 → ℝ) (f : ℤ → Fin 92 → ℝ) : ℝ :=
  x 0 / (gauge : ℝ) * f 0 (right 0) + x 1 * f 0 (right 1)

open scoped Classical in
private def sites (v : Test) (f : ℤ → Fin 92 → ℝ) : ℝ :=
  ∑ w ∈ v.support with inSpineCells 8 w, v w * f (label w).1 (left (label w).2)

private lemma sample_spine (v : Test) (f : ℤ → Fin 92 → ℝ) :
    (spineCells 8 label v).sum (fun m z => ∑ i, (z i).re * f m (left i)) = sites v f := by
  classical
  let u := v.filter (inSpineCells 8)
  have hu : (u.support : Set FreeFourInv) ⊆ {w | inSpineCells 8 w} :=
    fun _ hw => (Finset.mem_filter.mp hw).2
  let a := u.mapDomain label
  rw [spineCells, Finsupp.sum_mapRange_index (by simp)]
  have he (m : ℤ) (z : Fin 90 →₀ ℝ) :
      (∑ i, (z i : ℂ).re * f m (left i)) = z.sum (fun i b => b * f m (left i)) := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp
  change a.curry.sum (fun m z => ∑ i, (z i : ℂ).re * f m (left i)) = _
  simp_rw [he]
  rw [Finsupp.sum_curry_index a (fun m i b => b * f m (left i))]
  unfold Finsupp.sum a
  rw [Finsupp.mapDomain_support_of_injOn u (label_inj.mono hu),
    Finset.sum_image (label_inj.mono hu)]
  change _ = ∑ w ∈ u.support, v w * f (label w).1 (left (label w).2)
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [Finsupp.mapDomain_apply' _ u hu label_inj (hu hw)]
  exact congrArg (· * f _ _) (Finsupp.filter_apply_pos _ _ (hu hw))

private lemma sample_pack (x : Fin 2 → ℝ) (v : Test) (f : ℤ → Fin 92 → ℝ) :
    sample (pack label x v) f = ports x f - sites v f := by
  let e := finSumFinEquiv (m := 90) (n := 2)
  have split_sum (g : Fin 92 → ℝ) :
      ∑ i, g i = (∑ i, g (left i)) + ∑ j, g (right j) := by
    rw [← Equiv.sum_comp e g, Fintype.sum_sum_type]
    rfl
  have hl (i : Fin 90) : e.symm (left i) = Sum.inl i := e.symm_apply_apply (Sum.inl i)
  have hr (i : Fin 2) : e.symm (right i) = Sum.inr i := e.symm_apply_apply (Sum.inr i)
  have hs (m : ℤ) (z : Fin 90 → ℂ) :
      (∑ i, ((Sum.elim (-z) (0 : Fin 2 → ℂ) ∘ e.symm) i).re * f m i) =
        -(∑ i, (z i).re * f m (left i)) := by
    rw [split_sum]
    simp [hl, hr]
  have ht (z : Fin 2 → ℂ) :
      (∑ i, ((Sum.elim (0 : Fin 90 → ℂ) z ∘ e.symm) i).re * f 0 i) =
        ∑ i, (z i).re * f 0 (right i) := by
    rw [split_sum]
    simp [hl, hr]
  rw [sample, pack, Finsupp.sum_add_index' (by simp) (by
    intro m a b
    simp [add_mul, Finset.sum_add_distrib]), Finsupp.sum_single_index (by simp),
    Finsupp.sum_mapRange_index (by simp)]
  change (spineCells 8 label v).sum (fun m z =>
    ∑ i, ((Sum.elim (-z) (0 : Fin 2 → ℂ) ∘ e.symm) i).re * f m i) +
    (∑ i, ((Sum.elim (0 : Fin 90 → ℂ) (ungauge fun j => ↑(x j)) ∘ e.symm) i).re * f 0 i) = _
  rw [ht, ← sample_spine, ports]
  simp only [hs, Finsupp.sum, Finset.sum_neg_distrib, add_comm, sub_eq_add_neg]
  have hd : ((x 0 : ℂ) / (gauge : ℂ)).re = x 0 / (gauge : ℝ) := by
    rw [← Complex.ofReal_ratCast, ← Complex.ofReal_div, Complex.ofReal_re]
  simp [Fin.sum_univ_two, ungauge, hd]

private def entry (m : ℤ) (i : Fin 92) (n : ℤ) (j : Fin 92) := K (m - n) i j

private lemma entry_symm (m : ℤ) (i : Fin 92) (n : ℤ) (j : Fin 92) :
    entry m i n j = entry n j m i := by
  rw [entry, K_symm, neg_sub, entry]

private lemma K_cast (l : ℤ) (i j : Fin 92) : lineKernel l i j = (K l i j : ℂ) := by
  unfold lineKernel K
  split_ifs <;> simp_all

private lemma sample_quad (x : Fin 2 → ℝ) (v : Test) :
    let u := pack label x v
    (toeplitzQuad lineKernel u).re = sample u (fun m i => sample u (entry m i)) := by
  intro u
  have hr (m : ℤ) (i : Fin 92) : u m i = ((u m i).re : ℂ) :=
    (Complex.conj_eq_iff_re.mp ((pack_source label x v).1 m i)).symm
  simp only [toeplitzQuad, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum,
    Complex.re_sum, sample, Finsupp.sum, entry]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun n _ =>
    Finset.sum_congr rfl fun j _ => ?_
  rw [K_cast, hr m i, hr n j]
  simp [mul_comm]

private lemma port_entry (x : Fin 2 → ℝ) (m : ℤ) (i : Fin 90) :
    ports x (entry m (left i)) =
      (if (m,i) = (0,0) then x 0 + x 1 * ((gam : ℝ) / 2) else 0) +
      (if (m,i) = (0,1) then x 1 * ((eta : ℝ) / 4) else 0) +
      (if (m,i) = (1,1) then x 1 * ((eta : ℝ) / 4) else 0) +
      (if (m,i) = (0,2) then x 1 * ((eta : ℝ) / 4) else 0) +
      (if (m,i) = (0,24) then x 1 * ((eta : ℝ) / 4) else 0) := by
  have hg : (gauge : ℝ) ≠ 0 := by norm_num [gauge]
  change x 0 / (gauge : ℝ) * K (m - 0) i 90 + x 1 * K (m - 0) i 91 = _
  rw [sub_zero]
  by_cases hm : m = 0
  · subst m
    simp only [K, ↓reduceIte, base, min_eq_left (by omega : i.val ≤ 90),
      max_eq_right (by omega : i.val ≤ 90), min_eq_left (by omega : i.val ≤ 91),
      max_eq_right (by omega : i.val ≤ 91), upper, Prod.mk.injEq, Fin.ext_iff,
      true_and, false_and, show (0 : ℤ) ≠ 1 by decide +kernel, show (90 : ℕ) ≠ 91 by decide +kernel]
    split_ifs <;> first | omega | (push_cast; field_simp; ring)
  · simp only [K, hm, ↓reduceIte, shift, Prod.mk.injEq, false_and, true_and, and_false, Fin.ext_iff,
      show (90 : ℕ) ≠ 91 by decide +kernel]
    split_ifs <;> first | omega | (push_cast; ring)

private lemma root_slot : label rootWord = (0,0) := rfl

private lemma neighbor_slots :
    label (leftMul 0 rootWord) = (0,1) ∧ label (leftMul 1 rootWord) = (1,1) ∧
    label (leftMul 2 rootWord) = (0,2) ∧ label (leftMul 3 rootWord) = (0,24) := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · change (0, branchSlot 0 2 (raySlot 2 (retainedVertex 2 0))) = _
    rw [raySlot_eq]
    rfl
  · change (0, branchSlot 0 3 (raySlot 3 (retainedVertex 3 0))) = _
    rw [raySlot_eq]
    rfl

private lemma root_kept : inSpineCells 8 rootWord := by
  intro i hi
  contradiction

private lemma neighbor_kept (c : Fin 4) : inSpineCells 8 (leftMul c rootWord) := by
  intro i hi
  fin_cases c
  · contradiction
  · contradiction
  · exact Or.inl rfl
  · exact Or.inl rfl

private lemma port_site (x : Fin 2 → ℝ) (w : FreeFourInv) (hw : inSpineCells 8 w) :
    ports x (entry (label w).1 (left (label w).2)) =
      (if w = rootWord then x 0 + x 1 * ((gam : ℝ) / 2) else 0) +
      ∑ c : Fin 4, if w = leftMul c rootWord then x 1 * ((eta : ℝ) / 4) else 0 := by
  have he (u : FreeFourInv) (hu : inSpineCells 8 u) : label w = label u ↔ w = u :=
    ⟨label_inj hw hu, congrArg label⟩
  obtain ⟨h₀, h₁, h₂, h₃⟩ := neighbor_slots
  rw [port_entry]
  simp only [Prod.mk.eta, ← root_slot, ← h₀, ← h₁, ← h₂, ← h₃,
    he _ root_kept, he _ (neighbor_kept _)]
  rw [show (∑ c : Fin 4, if w = leftMul c rootWord then x 1 * ((eta : ℝ) / 4) else 0) =
    _ from Fin.sum_univ_four _]
  simp only [add_assoc]

private lemma sites_ports (x : Fin 2 → ℝ) (v : Test) :
    sites v (fun m i => ports x (entry m i)) = pairing x v := by
  classical
  let s := v.support.filter (inSpineCells 8)
  have he (u : FreeFourInv) (hu : inSpineCells 8 u) (a : ℝ) :
      (∑ w ∈ s, v w * (if w = u then a else 0)) = v u * a := by
    by_cases hv : v u = 0 <;> simp [s, mul_ite, hu, Finsupp.mem_support_iff, hv]
  have ht (w : FreeFourInv) (hw : w ∈ s) :=
    congrArg (v w * ·) (port_site x w (Finset.mem_filter.mp hw).2)
  rw [sites, Finset.sum_congr (s₁ := s) rfl ht]
  simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib, he _ root_kept]
  rw [Finset.sum_comm]
  simp only [he _ (neighbor_kept _), pairing, ← Finset.sum_mul]
  ring

private lemma sites_sites (v : Test) :
    sites v (fun m i => sites v (entry m i)) = quad packedW v := by
  classical
  simp only [sites, entry, quad, packedW, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hu : inSpineCells 8 u
  · rw [ite_eq_left hu]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : inSpineCells 8 w <;> simp [hu, hw, left, mul_assoc]
  · simp [hu]

private lemma ports_sites (x : Fin 2 → ℝ) (v : Test) :
    ports x (fun m i => sites v (entry m i)) = pairing x v := by
  rw [← sites_ports]
  simp only [ports, sites, Finset.mul_sum, mul_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [entry_symm 0 (right 0), entry_symm 0 (right 1)]
  ring

private lemma ports_ports (x : Fin 2 → ℝ) :
    ports x (fun m i => ports x (entry m i)) = 0 := by
  have h (i j : Fin 2) : entry 0 (right i) 0 (right j) = 0 := by
    fin_cases i <;> fin_cases j <;> norm_num [entry, right, K, base, upper]
  simp only [ports, h, mul_zero, add_zero]

/-- Geometric packing for the two-source bordered Toeplitz operator. -/
theorem packing_identity : PackingIdentity label := by
  intro x v
  have ht (f g : ℤ → Fin 92 → ℝ) :
      ports x (fun m i => f m i - g m i) = ports x f - ports x g := by
    simp only [ports]
    ring
  have hs (f g : ℤ → Fin 92 → ℝ) :
      sites v (fun m i => f m i - g m i) = sites v f - sites v g := by
    simp only [sites, mul_sub, Finset.sum_sub_distrib]
  rw [sample_quad]
  simp only [sample_pack]
  rw [ht (fun m i => ports x (entry m i)) (fun m i => sites v (entry m i)),
    hs (fun m i => ports x (entry m i)) (fun m i => sites v (entry m i)),
    ports_ports, ports_sites, sites_ports, sites_sites, packed_quad]
  ring

end Fiber.Packing

/-! ## Resolvent on the weighted tree and its amplification -/

open Fiber
open Realization (TreeH Blocks embed embed_dense embed_inner embed_apply embed_norm Ω
  omega_unit treeBasis_inner stringOp stringOp_apply S_apply S_symm amplify amplify_symm
  vacuum vacuum_compression gram_decomposition treeProj X)
open scoped lp

/-- Sum of the path operators with the exact weights of the branch certificate. -/
@[expose] def shellOp : TreeH →L[ℝ] TreeH :=
  (kernel 0 : ℝ) • 1 + (kernel 1 : ℝ) • (∑ c, Realization.S c) +
    ∑ k ∈ Finset.range 7, (kernel (k + 2) : ℝ) •
      ∑ p ∈ Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 ≠ p.2),
        stringOp (altWordList p.1 p.2 (k + 2))

/-- Self-adjoint representative of the scaled form used in the variational test. -/
@[expose] def precisionOp : TreeH →L[ℝ] TreeH :=
  ((r : ℝ) / 2) • (shellOp + ContinuousLinearMap.adjoint shellOp)

theorem precision_symm : SymOp precisionOp := by
  intro x y
  simp only [precisionOp, smul_apply, add_apply,
    real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right, add_comm]

theorem shellOp_form (u : Test) : ⟪embed u, shellOp (embed u)⟫ = degree8TreeQuad u := by
  rw [degree8TreeQuad, altKernelQuad_eq_altOp]
  simp only [shellOp, add_apply, smul_apply,
    one_apply_eq_self, sum_apply, inner_add_right,
    real_inner_smul_right, inner_sum, sq, embed_inner, stringOp_apply, S_apply,
    genOp, altOp, embed_apply]

theorem precision_form (u : Test) : ⟪embed u, precisionOp (embed u)⟫ = treeForm u := by
  rw [precisionOp, smul_apply, add_apply,
    real_inner_smul_right, inner_add_right, ContinuousLinearMap.adjoint_inner_right,
    real_inner_comm (embed u), shellOp_form, treeForm]
  ring

theorem precision_coercive (x : TreeH) :
    ((r : ℝ) * (delta : ℝ)) * ⟪x, x⟫ ≤ ⟪x, precisionOp x⟫ := by
  refine embed_dense.induction_on x (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro u
  rw [precision_form, embed_norm]
  exact degree8_normalized_tree_coercivity u

theorem precision_pos : PosOp precisionOp := by
  intro x
  exact (mul_nonneg (mul_nonneg degree8_r_pos.le degree8_delta_pos.le)
    (real_inner_self_nonneg)).trans (precision_coercive x)

theorem precision_bilin : IsCoercive ((innerSL ℝ).comp precisionOp) := by
  refine ⟨_, mul_pos degree8_r_pos degree8_delta_pos, fun x => ?_⟩
  change _ ≤ ⟪precisionOp x, x⟫
  rw [precision_symm x x, mul_assoc, ← sq, ← real_inner_self_eq_norm_sq]
  exact precision_coercive x

private lemma equiv_right (U : TreeH ≃L[ℝ] TreeH) (x : TreeH) :
    U (U.symm.toContinuousLinearMap x) = x := U.apply_symm_apply x

private lemma lax_right (T : TreeH →L[ℝ] TreeH) (h : IsCoercive ((innerSL ℝ).comp T))
    (x : TreeH) : T (h.continuousLinearEquivOfBilin.symm.toContinuousLinearMap x) = x := by
  rw [h.unique_continuousLinearEquivOfBilin (f := T _) (fun _ => rfl)]
  exact equiv_right _ x

private lemma lax_inverse (T : TreeH →L[ℝ] TreeH) (h : IsCoercive ((innerSL ℝ).comp T)) :
    ∃ R : TreeH →L[ℝ] TreeH, (∀ x, T (R x) = x) ∧ ∀ x, R (T x) = x := by
  refine ⟨_, lax_right T h, fun x => ?_⟩
  rw [h.unique_continuousLinearEquivOfBilin (v := x) (f := T x) (fun _ => rfl)]
  exact h.continuousLinearEquivOfBilin.symm_apply_apply x

theorem bounded_inverse_exists :
    ∃ R : TreeH →L[ℝ] TreeH, precisionOp * R = 1 ∧ R * precisionOp = 1 := by
  obtain ⟨R, h, k⟩ := lax_inverse _ precision_bilin
  exact ⟨R, ContinuousLinearMap.ext h, ContinuousLinearMap.ext k⟩

/-- The bounded tree resolvent, on the whole Hilbert space. -/
@[expose] def resolvent : TreeH →L[ℝ] TreeH := bounded_inverse_exists.choose

theorem inverse_identities : precisionOp * resolvent = 1 ∧ resolvent * precisionOp = 1 :=
  bounded_inverse_exists.choose_spec

theorem precision_resolvent (x : TreeH) : precisionOp (resolvent x) = x := by
  change (precisionOp * resolvent) x = x
  rw [inverse_identities.1]
  rfl

/-- The second source letter. -/
@[expose] def D : TreeH →L[ℝ] TreeH :=
  ((gam : ℝ) / 2) • 1 + ((eta : ℝ) / 4) • ∑ c, Realization.S c

theorem D_symm : SymOp D := by
  intro x y
  simp only [D, add_apply, smul_apply, one_apply_eq_self, sum_apply, inner_add_left,
    inner_add_right, real_inner_smul_left, real_inner_smul_right, sum_inner, inner_sum,
    S_symm _ _ _]

/-- The two source columns applied to real coordinates. -/
@[expose] def rhs (x : Fin 2 → ℝ) := x 0 • Ω + x 1 • D Ω

theorem rhs_pairing (x : Fin 2 → ℝ) (u : Test) : ⟪rhs x, embed u⟫ = pairing x u := by
  rw [rhs, inner_add_left, real_inner_smul_left, real_inner_smul_left, D_symm Ω,
    Ω, treeBasis_inner, treeBasis_inner, embed_apply, pairing]
  congr 2
  simp only [D, add_apply, smul_apply, one_apply_eq_self, sum_apply, lp.coeFn_add,
    lp.coeFn_smul, lp.coeFn_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_apply, embed_apply, S_apply, genOp]
  rfl

theorem tree_approximation (x : Fin 2 → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : Test, ⟪rhs x, resolvent (rhs x)⟫ ≤ 2 * pairing x u - treeForm u + ε := by
  let y := rhs x
  let s := {t : TreeH | ⟪y, resolvent y⟫ < 2 * ⟪y, t⟫ - ⟪t, precisionOp t⟫ + ε}
  have hn : s.Nonempty := by
    refine ⟨resolvent y, ?_⟩
    change ⟪y, resolvent y⟫ < 2 * ⟪y, _⟫ - ⟪_, precisionOp _⟫ + ε
    rw [precision_resolvent, real_inner_comm y (resolvent y)]
    linarith
  obtain ⟨u, hu⟩ := embed_dense.exists_mem_open
    (show IsOpen s from isOpen_lt continuous_const (by fun_prop)) hn
  refine ⟨u, ?_⟩
  rw [← precision_form, ← rhs_pairing]
  exact le_of_lt hu

variable {I E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma compressed_pair {e : E} (he : ⟪e, e⟫ = 1)
    (T B : E →L[ℝ] E) (hb : SymOp B) (v : Column 2 (Blocks I E))
    {n : ℕ} {x : Fin n → Fin 2 → ℝ}
    (hx : ∀ i j, ⟪amplify I (vacuum e) (v i), amplify I (vacuum e) (v j)⟫ =
      ∑ a, x a i * x a j) :
    let w := diagAct (amplify I (vacuum e)) v
    let y := sourceRow (amplify I B) w
    ⟪y, amplify I T y⟫ =
      ∑ a, let t := x a 0 • e + x a 1 • B e
           ⟪t, T t⟫ := by
  intro w y
  have ht (L : E →L[ℝ] E) (i j : Fin 2) :
      ⟪w i, amplify I L (w j)⟫ = ⟪e, L e⟫ * ∑ a, x a i * x a j := by
    rw [← hx]
    exact vacuum_compression he L (v i) (v j)
  have hB := amplify_symm hb I
  unfold y sourceRow
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, hB _ _, hB _ _]
  have hm (A L : E →L[ℝ] E) (z : Blocks I E) :
      amplify I A (amplify I L z) = amplify I (A * L) z := rfl
  simp only [hm, ht, mul_apply_eq_comp, ← hb _ _, Finset.mul_sum,
    map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- The finite Gram matrix is preserved exactly even when the tails have infinite support. -/
theorem inner_representation (I : Type) :
    InnerRepresentation (treeProj I) (amplify I D) (amplify I resolvent) := by
  intro v w ε hε
  obtain ⟨n, x, hx⟩ := gram_decomposition w
  have hpos : 0 < ε / ((n : ℝ) + 1) := by positivity
  choose u hu using fun a => tree_approximation (x a) hpos
  refine ⟨n, x, u, hx, ?_⟩
  refine (compressed_pair omega_unit resolvent D D_symm v (x := x) hx).le.trans ?_
  refine (Finset.sum_le_sum fun a _ => hu a).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  gcongr
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith

theorem D_linear (x : TreeH) : D x = ((gam : ℝ) / 2) • x + (eta : ℝ) • X x := by
  simp only [D, X, add_apply, smul_apply, one_apply_eq_self, smul_smul, mul_one_div]

theorem product_hinner_unconditional (I : Type) (v : Column 2 (Blocks I TreeH)) :
    let w := diagAct (treeProj I) v
    ⟪sourceRow (amplify I D) w, amplify I resolvent (sourceRow (amplify I D) w)⟫ ≤
      ⟪w, matrixLift outerMatrix w⟫ :=
  Gram.hinner_unconditional Packing.packing_identity (inner_representation I) v

end WeightedTree

namespace Realization

open WeightedInverse

section CubicTest

open WeightedTree (r m0 m1 m2 gam eta)

set_option maxRecDepth 4096

/-- Row 9 uses the tree with the primed parameters of the vertex witness. -/
@[expose] def weightedB : H cubicLaw →L[ℝ] H cubicLaw :=
  comparisonB weighted (Xlift cubicLaw) (amplify _ WeightedTree.precisionOp) r

/-- Right inverse in the coordinates of the cubic test. -/
@[expose] def weightedInv : H cubicLaw →L[ℝ] H cubicLaw :=
  (r : ℝ) • amplify _ WeightedTree.resolvent

/-- Match the real face data to the rational degree-eight tree data. -/
theorem weighted_parameters :
    weighted.z = (WeightedTree.z' : ℝ) ∧ weighted.lam = (WeightedTree.lam' : ℝ) ∧
    weighted.M = moment m0 m1 m2 gam eta := by
  norm_num [weighted, WeightedTree.z', WeightedTree.lam', m0, m1, m2, gam, eta,
    VertexFiber.m0, VertexFiber.m1, VertexFiber.m2, VertexFiber.gam, VertexFiber.eta]

/-- Row 9 inverse moment in the sources $(I,X)$. -/
theorem weighted_hinner_unconditional (v : Column 2 (H cubicLaw)) :
    let w := diagAct (P₁ cubicLaw) v
    ⟪sourceRow (Xlift cubicLaw) w, weightedInv (sourceRow (Xlift cubicLaw) w)⟫ ≤
      ⟪w, matrixLift weighted.M w⟫ := by
  rw [weighted_parameters.2.2]
  let I := VertexTail (emptyLetter cubicLaw)
  apply hinner_of_bilinear_hinner (D := amplify I WeightedTree.D)
    (R := amplify I WeightedTree.resolvent) (r := (r : ℝ))
    (by simp [r]) WeightedTree.degree8_r_pos (by norm_num [eta]) _
    (WeightedTree.product_hinner_unconditional I)
  exact fun x => lp.ext <| funext fun t => WeightedTree.D_linear (x t)

/-- Row 9 on the unscaled cubic comparison space. -/
theorem weighted_sandwich_posOp_unconditional :
    PosOp (-weightedFaceTest.sandwich (Z cubicLaw) (Xlift cubicLaw) weightedB
      weighted.z weighted.lam (weightedData.g / (weightedData.D : ℝ))) := by
  let I := VertexTail (emptyLetter cubicLaw)
  have hi (x : H cubicLaw) :
      amplify I WeightedTree.precisionOp (amplify I WeightedTree.resolvent x) = x :=
    lp.ext <| funext fun t => WeightedTree.precision_resolvent (x t)
  obtain ⟨hb, hp, ha⟩ := comparison_facts (R := amplify I WeightedTree.resolvent)
    weighted (Xlift_symm cubicLaw) (amplify_symm WeightedTree.precision_symm I)
    (amplify_pos WeightedTree.precision_pos I) WeightedTree.degree8_r_pos hi
  exact weighted_sandwich_posOp (Ainv := weightedInv) weighted_compression
    (first_proj _) (second_proj _) (projection_cover _) (Xlift_symm _) hb hp ha
    weighted_hinner_unconditional

variable {μ : Measure ℝ} {ν : Measure (Fin 5 → ℝ)} [IsProbabilityMeasure μ]
  [IsProbabilityMeasure ν]

/-- Row 9 needs only the clique and face data and positivity of the state. -/
theorem weighted_two_projections_contradiction
    {ρ : (H cubicLaw →L[ℝ] H cubicLaw) →ₗ[ℝ] ℝ}
    (hρpos : ∀ T : H cubicLaw →L[ℝ] H cubicLaw, PosOp T → 0 ≤ ρ T)
    (law : CliqueFaceLaw μ (65785 / 100000)) (faces : ExchangeableFaces μ ν)
    (hρ : FaceIdentities μ ν (65785 / 100000) ρ (Z cubicLaw) (Xlift cubicLaw)
      (B₀lift cubicLaw) weightedB) : False :=
  weighted_projection_contradiction law faces hρ (Xlift_sq cubicLaw)
    (hρpos _ weighted_sandwich_posOp_unconditional)

end CubicTest

/-! ## Identification of the two deterministic letters

On finite tree vectors the shift and multiplier cancel. What remains in each
block is the primed quadratic term and the full self-energy polynomial.
-/

private lemma comparison_form (p : Test) (T : TreeH →L[ℝ] TreeH)
    {r : ℝ} (hr : 0 < r) (b : ℚ) (d K : ℕ → ℚ)
    (ht : ∀ v : FreeFourInv →₀ ℝ,
      ⟪embed v, T (embed v)⟫ = r * altKernelQuad (fun k => (K k : ℝ)) v)
    (hk : ∀ f : ℕ → ℝ,
      p.z * f 0 - p.lam * f 1 -
        (∑ k ∈ Finset.range 9, (if k = 0 then 1 else if k = 1 then 4 else 12 : ℝ) *
          (K k : ℝ) * f k) =
        3 * (1 - (b : ℝ)) / 4 * f 2 + ∑ k ∈ Finset.range 9, (d k : ℝ) * f k)
    (v : FreeFourInv →₀ ℝ) :
    ⟪embed v, comparisonB p X T r (embed v)⟫ =
      ∑ w ∈ v.support, v w * (3 * (1 - (b : ℝ)) / 4 * treeChebAvg 2 v w +
        ∑ k ∈ Finset.range 9, (d k : ℝ) * treeChebAvg k v w) := by
  have hv : ⇑(embed v) = ⇑v := funext (embed_apply v)
  simp only [comparisonB, sub_apply, smul_apply, one_apply_eq_self, inner_sub_right,
    real_inner_smul_right, ht, inv_mul_cancel_left₀ hr.ne', altKernelQuad_eq_treeChebAvg,
    embed_inner, X_first, hv]
  rw [Finset.mul_sum, Finset.mul_sum (a := p.lam), ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  have e := hk (fun k => treeChebAvg k v w)
  simp only [treeChebAvg_zero] at e
  linear_combination v w * e

theorem comparisonB_amplify (I : Type) (p : Test) (T : TreeH →L[ℝ] TreeH) (r : ℝ) :
    amplify I (comparisonB p X T r) =
      comparisonB p (amplify I X) (amplify I T) r := by
  simp only [comparisonB, map_sub, map_smul, map_one]

section

open Degree8 (b' d kernel z' lam' r)

theorem semiweightB_block :
    semiweightB = amplify (VertexTail (emptyLetter semicircle))
      (comparisonB semiweight X precisionOp r) :=
  (comparisonB_amplify ..).symm

theorem semiweightB_tree_form (v : FreeFourInv →₀ ℝ) :
    ⟪embed v, comparisonB semiweight X precisionOp r (embed v)⟫ =
      ∑ w ∈ v.support, v w * (3 * (1 - (b' : ℝ)) / 4 * treeChebAvg 2 v w +
        ∑ k ∈ Finset.range 9, (d k : ℝ) * treeChebAvg k v w) := by
  refine comparison_form _ _ degree8_r_pos b' d kernel precision_form ?_ v
  intro f
  change (z' : ℝ) * f 0 - (lam' : ℝ) * f 1 - _ = _
  norm_num [kernel, Finset.sum_range_succ]
  ring

end

section

open WeightedTree (b' d kernel z' lam' r)

theorem weightedB_block :
    weightedB = amplify (VertexTail (emptyLetter cubicLaw))
      (comparisonB weighted X WeightedTree.precisionOp r) :=
  (comparisonB_amplify ..).symm

theorem weightedB_tree_form (v : FreeFourInv →₀ ℝ) :
    ⟪embed v, comparisonB weighted X WeightedTree.precisionOp r (embed v)⟫ =
      ∑ w ∈ v.support, v w * (3 * (1 - (b' : ℝ)) / 4 * treeChebAvg 2 v w +
        ∑ k ∈ Finset.range 9, (d k : ℝ) * treeChebAvg k v w) := by
  refine comparison_form _ _ WeightedTree.degree8_r_pos b' d kernel
    WeightedTree.precision_form ?_ v
  intro f
  rw [weighted_parameters.1, weighted_parameters.2.1]
  norm_num [kernel, Finset.sum_range_succ]
  ring

end

end Realization

end Paley.Tree
