/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Paley.Higher.PhaseInverseCert

import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gram bounds and interval reductions for the three final certificates

The extra forms follow `forms.py` and the scalar substitutions follow `minimal.py`.
The positivity checks here concern the three extra dual matrices in each certificate.
The other matrix tests and the derivation of the input moment inequalities are separate.
-/

public section

namespace Paley.Higher

open Matrix Paley.Tree
open scoped RealInnerProductSpace

section Forms

/-- Gram matrix of the columns W, a', v', F. The argument z4 is slot 4. -/
@[expose] noncomputable def gramC (c one H z4 m1 h6 z0 t0 j0 l0 : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  let e := z4 - c ^ 3 * one - 2 * c * H
  let f := j0 - c ^ 2 * H - c ^ 2 * m1 - c * z0
  let g := l0 - c ^ 4 * one - 2 * c ^ 2 * H - c ^ 2 * m1 - 2 * c * t0 + c ^ 2 * h6
  let d := t0 - c * h6
  !![(1 - c ^ 2) * one, -c * H, e, H;
     -c * H, h6 - c ^ 2 * m1, f, z0;
     e, f, g, d;
     H, z0, d, h6]

/-- Gram matrix of the same columns with weight f². -/
@[expose] noncomputable def gramD (c H h6 h8 z0 t0 u v w r t : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  let d := t0 - c * h6
  !![H, z0, d, h6;
     z0, u, v, r;
     d, v, w, t;
     h6, r, t, h8]

/-- The complementary weight is 1 − f². -/
@[expose] noncomputable def gramCSubD (c one H z4 m1 h6 h8 z0 t0 j0 l0 u v w r t : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  gramC c one H z4 m1 h6 z0 t0 j0 l0 - gramD c H h6 h8 z0 t0 u v w r t

/-- Schur complement for the two projected matrices in Appendix E. -/
@[expose] noncomputable def schurK (c b m1 m2 k34 k46 k48 k28 k30 k38 : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  !![m2 - k34, m1 - k46; m1 - k46, b - k48] -
    (c ^ 2 / (1 - c ^ 2)) • !![k28, k30; k30, k38]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {c one H z4 m1 m2 h6 h8 z0 t0 j0 l0 u v w r t b k34 k46 k48 k28 k30 k38 : ℝ}

theorem gramC_isSymm : (gramC c one H z4 m1 h6 z0 t0 j0 l0).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem gramD_isSymm : (gramD c H h6 h8 z0 t0 u v w r t).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem gramCSubD_isSymm :
    (gramCSubD c one H z4 m1 h6 h8 z0 t0 j0 l0 u v w r t).IsSymm :=
  gramC_isSymm.sub gramD_isSymm

theorem gramD_psd_of_vectors (x : Fin 4 → E)
    (hD : ∀ i j, gramD c H h6 h8 z0 t0 u v w r t i j = ⟪x i, x j⟫) :
    (gramD c H h6 h8 z0 t0 u v w r t).PosSemidef := by
  rw [show gramD c H h6 h8 z0 t0 u v w r t = gram ℝ x from Matrix.ext hD]
  exact posSemidef_gram ℝ x

/-- The two summands lie in orthogonal subspaces, so all cross pairings vanish. -/
theorem gramCSubD_psd_of_orthogonal_split (x y z : Fin 4 → E)
    (hs : ∀ i, x i = y i + z i) (ho : ∀ i j, ⟪y i, z j⟫ = 0)
    (hC : ∀ i j, gramC c one H z4 m1 h6 z0 t0 j0 l0 i j = ⟪x i, x j⟫)
    (hD : ∀ i j, gramD c H h6 h8 z0 t0 u v w r t i j = ⟪y i, y j⟫) :
    gramCSubD c one H z4 m1 h6 h8 z0 t0 j0 l0 u v w r t = gram ℝ z ∧
      (gramCSubD c one H z4 m1 h6 h8 z0 t0 j0 l0 u v w r t).PosSemidef := by
  suffices he : gramCSubD c one H z4 m1 h6 h8 z0 t0 j0 l0 u v w r t = gram ℝ z from
    ⟨he, he.symm ▸ posSemidef_gram ℝ z⟩
  ext i j
  rw [gramCSubD, Matrix.sub_apply, hC, hD, hs, hs, inner_add_left, inner_add_right,
    inner_add_right, ho, real_inner_comm (y j) (z i), ho, gram_apply]
  ring

/-- Compress the pivot (1 − c²)I to a direction d in the space of the two mean columns.
This retains their full Gram matrix even when the columns are linearly independent. -/
@[expose] noncomputable def projectionBlock (c b m1 m2 k34 k46 k48 : ℝ) (p q d : E) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  !![(1 - c ^ 2) * ⟪d, d⟫, c * ⟪d, p⟫, c * ⟪d, q⟫;
     c * ⟪d, p⟫, m2 - k34, m1 - k46;
     c * ⟪d, q⟫, m1 - k46, b - k48]

/-- Eliminate the first block along the linear combination of mean columns being tested. -/
theorem schurK_psd_of_block (hc : 0 < c) (hc1 : c < 1) (p q : E)
    (hp : ⟪p, p⟫ = k28) (hpq : ⟪p, q⟫ = k30) (hq : ⟪q, q⟫ = k38)
    (h : ∀ d, (projectionBlock c b m1 m2 k34 k46 k48 p q d).PosSemidef) :
    (schurK c b m1 m2 k34 k46 k48 k28 k30 k38).PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x => ?_⟩
  · apply IsHermitian.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rw [star_trivial] <;> rfl
  · have ha : 0 < 1 - c ^ 2 := by nlinarith
    have he := (h (x 0 • p + x 1 • q)).dotProduct_mulVec_nonneg
      ![-c / (1 - c ^ 2), x 0, x 1]
    have hqp : ⟪q, p⟫ = k30 := (real_inner_comm _ _).trans hpq
    convert he using 1
    simp only [projectionBlock, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hp, hpq, hqp, hq]
    simp [dotProduct, mulVec, Fin.sum_univ_two, Fin.sum_univ_three, schurK]
    field_simp
    ring

/-- For scalar mean columns a single 3 × 3 block suffices. Rescale the first
coordinate to obtain every compression used in the general theorem. -/
theorem schurK_psd_of_scalar_block (hc : 0 < c) (hc1 : c < 1) (p q : ℝ)
    (h : (!![1 - c ^ 2, c * p, c * q;
             c * p, m2 - k34, m1 - k46;
             c * q, m1 - k46, b - k48]).PosSemidef) :
    (schurK c b m1 m2 k34 k46 k48 (p ^ 2) (p * q) (q ^ 2)).PosSemidef := by
  refine schurK_psd_of_block hc hc1 p q (by rw [Real.inner_apply, sq])
    (Real.inner_apply p q) (by rw [Real.inner_apply, sq]) fun d => ?_
  convert h.conjTranspose_mul_mul_same (diagonal ![d, 1, 1]) using 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [projectionBlock, Matrix.mul_apply, diagonal_apply] <;> ring

/-- Apply the Schur product theorem to the all-ones vector. -/
theorem trace_inner_nonneg_of_psd {ι : Type*} [Fintype ι] {V W : Matrix ι ι ℝ}
    (hV : V.PosSemidef) (hW : W.PosSemidef) : 0 ≤ ∑ i, ∑ j, V i j * W i j := by
  simpa [dotProduct, mulVec, hadamard_apply] using
    (hV.hadamard hW).dotProduct_mulVec_nonneg (fun _ => 1)

theorem trace_inner_nonneg_of_posDef_psd {ι : Type*} [Fintype ι] {V W : Matrix ι ι ℝ}
    (hV : V.PosDef) (hW : W.PosSemidef) : 0 ≤ ∑ i, ∑ j, V i j * W i j :=
  trace_inner_nonneg_of_psd hV.posSemidef hW

end Forms

section Addons

/-- Store each finite decimal matrix as its exact integer numerator and one denominator. -/
@[expose] noncomputable def addonMatrix {n : ℕ} (d : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin n) (Fin n) ℝ :=
  A.map fun a => (a : ℝ) / d

private theorem addon_posDef {n d : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hd : 0 < d) (hs : ∀ i j, A j i = A i j) (hp : checkPD A = true) :
    (addonMatrix d A).PosDef := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  refine checkPD_scaled_posDef (IsSymm.ext hs) hp hd' fun i j => ?_
  exact mul_div_cancel₀ _ hd'.ne'

-- force95.json, in the order D, C − D, K.

@[expose] noncomputable def lowAddonD : Matrix (Fin 4) (Fin 4) ℝ :=
  addonMatrix 10000000000000000000
    !![2429486820367125, 20315099377130733, 33176695908869680, -88798323430179450;
       20315099377130733, 262971600370475180, 285376368996146240, -813634940833552200;
       33176695908869680, 285376368996146240, 570656145836306000, -977066550069265000;
       -88798323430179450, -813634940833552200, -977066550069265000, 3850879160356085500]

theorem lowAddonD_posDef : lowAddonD.PosDef :=
  addon_posDef (by decide +kernel)
    (by intro i j; fin_cases i <;> fin_cases j <;> rfl) (by decide +kernel)

@[expose] noncomputable def lowAddonCSubD : Matrix (Fin 4) (Fin 4) ℝ :=
  addonMatrix 5000000000000000000000
    !![2739281986060482, 30051408499538545, 83965836314646685, 24295212274637705;
       30051408499538545, 2645833301409744500, 751712419553466300, -2067654886852122500;
       83965836314646685, 751712419553466300, 3223718422586805000, 1337570537129804000;
       24295212274637705, -2067654886852122500, 1337570537129804000, 3010791994724047000]

theorem lowAddonCSubD_posDef : lowAddonCSubD.PosDef :=
  addon_posDef (by decide +kernel)
    (by intro i j; fin_cases i <;> fin_cases j <;> rfl) (by decide +kernel)

@[expose] noncomputable def lowAddonK : Matrix (Fin 2) (Fin 2) ℝ :=
  addonMatrix 2000000000000000000000
    !![8319486857794332, 1377645973926787;
       1377645973926787, 160658236082149160]

theorem lowAddonK_posDef : lowAddonK.PosDef :=
  addon_posDef (by decide +kernel)
    (by intro i j; fin_cases i <;> fin_cases j <;> rfl) (by decide +kernel)

-- midforce395.json, in the order D, C − D, K.

@[expose] noncomputable def midAddonD : Matrix (Fin 4) (Fin 4) ℝ :=
  addonMatrix 50000000000000000000
    !![45981236542071835, -20917357653280812, 283697965005530800, -846537987342447000;
       -20917357653280812, 526443756726917300, 71026360137645170, 418409926077722200;
       283697965005530800, 71026360137645170, 2118446750669377200, -4600763309506863500;
       -846537987342447000, 418409926077722200, -4600763309506863500, 16949996723834137500]

theorem midAddonD_posDef : midAddonD.PosDef :=
  addon_posDef (by decide +kernel)
    (by intro i j; fin_cases i <;> fin_cases j <;> rfl) (by decide +kernel)

@[expose] noncomputable def midAddonCSubD : Matrix (Fin 4) (Fin 4) ℝ :=
  addonMatrix 50000000000000000000000
    !![14935896316930183, 187149328438496820, 413450243138290000, 431371311269664500;
       187149328438496820, 29914468988731910000, -1468864462071707250, -31277163529465550000;
       413450243138290000, -1468864462071707250, 20730395306963243000, 32515305623734530000;
       431371311269664500, -31277163529465550000, 32515305623734530000, 80697793981235215000]

theorem midAddonCSubD_posDef : midAddonCSubD.PosDef :=
  addon_posDef (by decide +kernel)
    (by intro i j; fin_cases i <;> fin_cases j <;> rfl) (by decide +kernel)

@[expose] noncomputable def midAddonK : Matrix (Fin 2) (Fin 2) ℝ :=
  addonMatrix 5000000000000000000000
    !![19734258207255280, -1652320640762301;
       -1652320640762301, 257158444874744450]

theorem midAddonK_posDef : midAddonK.PosDef :=
  addon_posDef (by decide +kernel)
    (by intro i j; fin_cases i <;> fin_cases j <;> rfl) (by decide +kernel)

-- high38.json, in the order D, C − D, K.

@[expose] noncomputable def highAddonD : Matrix (Fin 4) (Fin 4) ℝ :=
  addonMatrix 10000000000000000000
    !![16054675887226305, -23295583015676366, 26441638121119280, -163209291766448040;
       -23295583015676366, 74756029373545850, -59429319637304100, 214280018772999850;
       26441638121119280, -59429319637304100, 82215406452894000, -221346025398970050;
       -163209291766448040, 214280018772999850, -221346025398970050, 1718277505512056000]

theorem highAddonD_posDef : highAddonD.PosDef :=
  addon_posDef (by decide +kernel)
    (by intro i j; fin_cases i <;> fin_cases j <;> rfl) (by decide +kernel)

@[expose] noncomputable def highAddonCSubD : Matrix (Fin 4) (Fin 4) ℝ :=
  addonMatrix 10000000000000000000000
    !![3071509164624571, 94736000783066650, 139798023745668510, 192541369339716540;
       94736000783066650, 4480031609945494400, 6501692107917410000, 8986373728976612000;
       139798023745668510, 6501692107917410000, 9646556298481684000, 13327640450904428000;
       192541369339716540, 8986373728976612000, 13327640450904428000, 18489901011728928000]

theorem highAddonCSubD_posDef : highAddonCSubD.PosDef :=
  addon_posDef (by decide +kernel)
    (by intro i j; fin_cases i <;> fin_cases j <;> rfl) (by decide +kernel)

@[expose] noncomputable def highAddonK : Matrix (Fin 2) (Fin 2) ℝ :=
  addonMatrix 500000000000000000
    !![12934080547197257, -11142419928317080;
       -11142419928317080, 9601852101871082]

theorem highAddonK_posDef : highAddonK.PosDef :=
  addon_posDef (by decide +kernel)
    (by intro i j; fin_cases i <;> fin_cases j <;> rfl) (by decide +kernel)

end Addons

section Bounds

/-- Slot zero homogenizes the secant. A zero upper endpoint selects Jensen's bound. -/
@[expose] noncomputable def intervalBound (c one H m1 lo hi : ℝ) : ℝ :=
  if hi = 0 then m1 else ((lo + hi) * H - lo * hi * one) / c ^ 2

theorem quad_upper_bound_interval {c lo hi H : ℝ} (hc : 0 < c)
    (hl : lo ≤ H) (hu : H ≤ hi) :
    H ^ 2 / c ^ 2 ≤ ((lo + hi) * H - lo * hi) / c ^ 2 := by
  rw [← sub_nonneg, ← sub_div, show (lo + hi) * H - lo * hi - H ^ 2 =
    (hi - H) * (H - lo) by ring]
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)) (sq_pos_of_pos hc).le

theorem intervalBound_secant {c lo hi H : ℝ} (hc : 0 < c) (hhi : hi ≠ 0)
    (hl : lo ≤ H) (hu : H ≤ hi) (m1 : ℝ) :
    H ^ 2 / c ^ 2 ≤ intervalBound c 1 H m1 lo hi := by
  rw [intervalBound, ite_eq_right hhi, mul_one]
  exact quad_upper_bound_interval hc hl hu

theorem quad_upper_bound_self {c H : ℝ} (hc : 0 < c) (hH : 0 ≤ H) (hu : H ≤ c ^ 2) :
    H ^ 2 / c ^ 2 ≤ H := by
  rw [div_le_iff₀ (sq_pos_of_pos hc), sq H]
  exact mul_le_mul_of_nonneg_left hu hH

/-- On the last interval the second moment of the conditional mean bounds (H/c)². -/
theorem intervalBound_jensen {ι : Type*} [Fintype ι] (w x : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) {H c m1 : ℝ} (lo : ℝ)
    (hm : ∑ i, w i * x i = H / c) (hm2 : ∑ i, w i * x i ^ 2 = m1) :
    H ^ 2 / c ^ 2 ≤ intervalBound c 1 H m1 lo 0 := by
  simp only [intervalBound, ite_true, ← div_pow]
  have h : 0 ≤ ∑ i, w i * (x i - H / c) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  simp_rw [show ∀ i, w i * (x i - H / c) ^ 2 =
    w i * x i ^ 2 - w i * x i * (2 * (H / c)) + w i * (H / c) ^ 2 by intro i; ring,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hm2, hm, hs] at h
  linarith only [h]

end Bounds

section Absorption

/-- Coefficients on the slots touched by absorption. All omitted slots are unchanged. -/
structure FinalCharges where
  v0 : ℝ
  v1 : ℝ
  v7 : ℝ
  v8 : ℝ
  v9 : ℝ
  v11 : ℝ
  v22 : ℝ
  v25 : ℝ
  v38 : ℝ
  v48 : ℝ
  v55 : ℝ

/-- Evaluate at slot zero equal to one. The last four arguments are slots 22, 25, 38, 48. -/
@[expose] noncomputable def FinalCharges.eval (v : FinalCharges)
    (H m1 m2 h6 h8 t0 t3 y1 y2 k48 : ℝ) : ℝ :=
  v.v0 + v.v1 * H + v.v7 * m1 + v.v8 * m2 + v.v9 * h6 + v.v11 * t0 +
    v.v22 * t3 + v.v25 * y1 + v.v38 * y2 + v.v48 * k48 + v.v55 * h8

/-- The three target coefficients of H in Lemma 21.4. -/
@[expose] noncomputable def lowTarget : ℝ := -9683192899 / 1000000000
@[expose] noncomputable def midTarget : ℝ := -2791301295179 / 1000000000000
@[expose] noncomputable def highTarget : ℝ := -1278930583703 / 1000000000000

/-- The low interval ends at the revised split, before the original endpoint 0.003. -/
@[expose] noncomputable def lowSlope (c : ℝ) (v : FinalCharges) : ℝ :=
  v.v1 + (v.v8 / c ^ 2 + |v.v11| / c + v.v48 * (161 / 100000) / c ^ 2)

/-- Clear slots 7, 8, 9, 11, 25, 38, 48, 55 and pay the fee at the upper endpoint. -/
@[expose] noncomputable def absorbLow (c : ℝ) (v : FinalCharges) : FinalCharges :=
  { v with
    v0 := v.v0 + 161 / 100000 * max 0 (lowSlope c v - lowTarget)
    v1 := lowTarget
    v7 := 0
    v8 := 0
    v9 := 0
    v11 := 0
    v22 := v.v22 + v.v25
    v25 := 0
    v38 := 0
    v48 := 0
    v55 := 0 }

/-- The secant changes the slope before the lower multiplier is adjusted. -/
@[expose] noncomputable def midSlope (c : ℝ) (v : FinalCharges) : ℝ :=
  v.v1 - v.v8 * (161 / 100000 + 6 / 1000) / c ^ 2

@[expose] noncomputable def absorbMid (c : ℝ) (v : FinalCharges) : FinalCharges :=
  { v with
    v0 := v.v0 + v.v8 * (161 / 100000) * (6 / 1000) / c ^ 2 -
      (midTarget - midSlope c v) * (161 / 100000)
    v1 := midTarget
    v7 := v.v7 + 2 * v.v8
    v8 := 0
    v9 := 0
    v55 := 0 }

@[expose] noncomputable def absorbHigh (v : FinalCharges) : FinalCharges :=
  { v with
    v0 := v.v0 - (highTarget - v.v1) * (6 / 1000)
    v1 := highTarget
    v7 := v.v7 + v.v8
    v8 := 0
    v9 := 0
    v55 := 0 }

private theorem fee_bound {H h : ℝ} (hH : 0 ≤ H) (hu : H ≤ h) (s t : ℝ) :
    s * H ≤ h * max 0 (s - t) + t * H := by
  rw [← sub_le_iff_le_add, ← sub_mul, mul_comm h]
  exact mul_le_mul (le_max_right _ _) hu hH (le_max_left _ _)

variable {H m1 m2 h6 h8 t0 t3 y1 y2 k48 c : ℝ}

/-- Slot 48 uses the fourth weighted moment bound. Slots 7, 9 and 38 are nonnegative
moments, so their remaining nonpositive multiples may be discarded. -/
theorem absorb_low_le (v : FinalCharges) (hc : 0 < c) (hH : 0 ≤ H) (hu : H ≤ 161 / 100000)
    (h6n : 0 ≤ h6) (h86 : h8 ≤ h6) (ht : |t0 - c * h6| ≤ H / c)
    (hy : y1 ≤ t3) (hm1 : 0 ≤ m1) (hm2 : m2 ≤ H / c ^ 2) (hy2 : 0 ≤ y2)
    (hk : c ^ 2 * k48 ≤ H ^ 2)
    (h55 : 0 ≤ v.v55) (h8v : 0 ≤ v.v8) (h48 : 0 ≤ v.v48) (h25 : 0 ≤ v.v25)
    (h7 : v.v7 ≤ 0) (h38 : v.v38 ≤ 0) (h9 : v.v9 + v.v55 + v.v11 * c ≤ 0) :
    v.eval H m1 m2 h6 h8 t0 t3 y1 y2 k48 ≤
      (absorbLow c v).eval H m1 m2 h6 h8 t0 t3 y1 y2 k48 := by
  have htk : v.v11 * (t0 - c * h6) ≤ |v.v11| * (H / c) := by
    exact (le_abs_self _).trans ((abs_mul _ _).le.trans
      (mul_le_mul_of_nonneg_left ht (abs_nonneg _)))
  have hkk : k48 ≤ (161 / 100000) * H / c ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hc), mul_comm k48]
    exact hk.trans (by rw [sq]; exact mul_le_mul_of_nonneg_right hu hH)
  have hf := fee_bound hH hu (lowSlope c v) lowTarget
  have hm := mul_le_mul_of_nonneg_left hm2 h8v
  have hw := mul_le_mul_of_nonneg_left hkk h48
  simp only [FinalCharges.eval, absorbLow, lowSlope, div_eq_mul_inv] at hf hm hw htk ⊢
  linarith only [hf, hm, hw, htk, mul_le_mul_of_nonneg_left h86 h55,
    mul_le_mul_of_nonneg_left hy h25, mul_nonpos_of_nonpos_of_nonneg h7 hm1,
    mul_nonpos_of_nonpos_of_nonneg h38 hy2, mul_nonpos_of_nonpos_of_nonneg h9 h6n]

private theorem drop_h6 (v : FinalCharges) (h6n : 0 ≤ h6) (h86 : h8 ≤ h6)
    (h55 : 0 ≤ v.v55) (h9 : v.v9 + v.v55 ≤ 0) : v.v9 * h6 + v.v55 * h8 ≤ 0 := by
  calc
    _ ≤ v.v9 * h6 + v.v55 * h6 := by gcongr
    _ ≤ 0 := by rw [← add_mul]; exact mul_nonpos_of_nonpos_of_nonneg h9 h6n

/-- The input already contains lower times (H − lo). Compare with the charge before
this term was added, since the replacement multiplier can be smaller than the original. -/
theorem absorb_mid_le (v : FinalCharges) (lower : ℝ) (hl : 161 / 100000 ≤ H)
    (h6n : 0 ≤ h6) (h86 : h8 ≤ h6)
    (hm : 2 * m1 - ((161 / 100000 + 6 / 1000) * H - 161 / 100000 * (6 / 1000)) / c ^ 2 ≤ m2)
    (h8v : v.v8 ≤ 0) (h55 : 0 ≤ v.v55) (h9 : v.v9 + v.v55 ≤ 0)
    (hadj : 0 ≤ lower + (midTarget - midSlope c v)) :
    v.eval H m1 m2 h6 h8 t0 t3 y1 y2 k48 - lower * (H - 161 / 100000) ≤
      (absorbMid c v).eval H m1 m2 h6 h8 t0 t3 y1 y2 k48 := by
  have hm' := mul_le_mul_of_nonpos_left hm h8v
  have ha := mul_nonneg hadj (sub_nonneg.mpr hl)
  simp only [FinalCharges.eval, absorbMid, midSlope, div_eq_mul_inv] at hm' ha ⊢
  linarith only [ha, hm', drop_h6 v h6n h86 h55 h9]

/-- The last interval uses M₂ ≥ M₁ instead of a secant. -/
theorem absorb_high_le (v : FinalCharges) (lower : ℝ) (hl : 6 / 1000 ≤ H)
    (h6n : 0 ≤ h6) (h86 : h8 ≤ h6) (hm : m1 ≤ m2)
    (h8v : v.v8 ≤ 0) (h55 : 0 ≤ v.v55) (h9 : v.v9 + v.v55 ≤ 0)
    (hadj : 0 ≤ lower + (highTarget - v.v1)) :
    v.eval H m1 m2 h6 h8 t0 t3 y1 y2 k48 - lower * (H - 6 / 1000) ≤
      (absorbHigh v).eval H m1 m2 h6 h8 t0 t3 y1 y2 k48 := by
  have ha := mul_nonneg hadj (sub_nonneg.mpr hl)
  simp only [FinalCharges.eval, absorbHigh]
  linarith only [ha, mul_le_mul_of_nonpos_left hm h8v, drop_h6 v h6n h86 h55 h9]

end Absorption

section Cover

/-- Pull back an endpoint at ratio r to the original ratio c. -/
@[expose] noncomputable def pullbackH (c r x : ℝ) : ℝ := c * (x / r + r - c)

/-- The condition on H is exactly the one needed to apply the thinning lower bound. -/
theorem pullbackH_le_iff {c r x H : ℝ} (hc : 0 < c) (hr : 0 < r) :
    pullbackH c r x ≤ H ↔ x ≤ r * (H / c + c - r) := by
  rw [pullbackH, mul_comm c, ← le_div_iff₀ hc, mul_comm r, ← div_le_iff₀ hr]
  constructor <;> intro h <;> linarith only [h]

theorem pullbackH_self {c : ℝ} (hc : 0 < c) (x : ℝ) : pullbackH c c x = x := by
  rw [pullbackH, add_sub_cancel_right, mul_div_cancel₀ _ hc.ne']

theorem pullback_strict_overlap :
    pullbackH (59395 / 100000) (59380 / 100000) (6 / 1000) =
      7021593747 / 1187600000000 ∧
    pullbackH (59395 / 100000) (59380 / 100000) (6 / 1000) < 6 / 1000 := by
  norm_num [pullbackH]

/-- The first two tests keep the original ratio. Only the last uses thinning. -/
theorem pullback_covers_final {H : ℝ}
    (hH : H ∈ Set.Icc 0 (1 - (59395 / 100000 : ℝ) ^ 2)) :
    H ∈ Set.Icc 0 (161 / 100000) ∨ H ∈ Set.Icc (161 / 100000) (6 / 1000) ∨
      pullbackH (59395 / 100000) (59380 / 100000) (6 / 1000) ≤ H := by
  rcases le_total H (161 / 100000) with hl | hl
  · exact .inl ⟨hH.1, hl⟩
  rcases le_total H (6 / 1000) with hm | hm
  · exact .inr (.inl ⟨hl, hm⟩)
  exact .inr (.inr (pullback_strict_overlap.2.le.trans hm))

/-- Squared off-diagonal entries of the four-point Jacobi matrix in replay order. -/
@[expose] noncomputable def fourPointRule (v A b : ℝ) : Fin 3 → ℝ :=
  ![v, (v - A) * (b ^ 2 - v) / v, A * b ^ 2 / v]

/-- All three files use mix = −0.2. Check the inverse comparison parameters and the
three entries returned by the full replay's four-point rule. -/
theorem fourPoint_parameter_match :
    phaseV = 2608 / 10000 ∧ phaseA = 2177 / 10000 ∧ phaseRadius = 32 / 10 ∧
    (-0.2 : ℝ) = -1 / 5 ∧
    fourPointRule phaseV phaseA phaseRadius = ![163 / 625, 2688147 / 1630000, 34832 / 4075] := by
  norm_num [phaseV, phaseA, phaseRadius, fourPointRule]

end Cover

end Paley.Higher
