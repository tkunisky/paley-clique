/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Projectivization.Action
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Paley.Basic.ConferenceMatrix
public import Paley.Frozen.Defs.PaleyGraph
public import Paley.Frozen.Defs.ProjConferenceMatrix
public import Paley.Incidence.MobiusChart

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.Positivity

/-!
# Projective Switching, Localized Set `D`, and Clique Frame Estimate (`lem:frame`)

Implements the projective switching identity (`eq:switch`), the cardinality
`|D| = (q - 5) / 4` of the localized set `D = Q_q ∩ (1 + Q_q)`, the factorial moment sums `E_4`
and `E_5` from `Paley.rich_projectivities`, and Lemma `lem:frame` :
- `optionEquivProj`: canonical bijection `Option K ≃ ℙ K (Fin 2 → K)`.
- `projConferenceMatrix_switching`: `C_{g x, g y} = χ(det g) ε_x ε_y C_{x, y}` (`eq:switch`).
- `localSet` and `card_localSet`: `|D| = (q - 5) / 4` for `q ≡ 1 (mod 4)`.
- `cliqueChart_maps_to_localSet`: normalizing any ordered triple `T` of a clique `S = A ∪ {∞}`
 sends `S \ T` into `D`.
- `sum_descFactorial_four_five_le`: `E_4 ≪ n^6`, `E_5 ≪ n^6 log (2 n)`
 from `Paley.rich_projectivities`.
- `cliqueFrame`, `tau_cliqueFrame`, `tau_cliqueFrame_sq_eq`, `frame_proj_cauchy_schwarz`
 (`lem:frame`).
-/

open scoped LinearAlgebra.Projectivization MatrixGroups Pointwise

public section

namespace Paley.Spectral

open Finset Paley.Basic Paley.Incidence

section OptionProjAndSwitching

variable {K : Type*} [Field K]

/-- Representative vector in `K²` for `Option K`: `none ↦ ![1, 0]`, `some x ↦ ![x, 1]`. -/
def optionRep : Option K → Fin 2 → K
  | none => ![1, 0]
  | some x => ![x, 1]

lemma optionRep_ne_zero (u : Option K) : optionRep u ≠ 0 := by
  cases u with
  | none =>
    intro h
    have := congrFun h 0
    simp [optionRep] at this
  | some x =>
    intro h
    have := congrFun h 1
    simp [optionRep] at this

/-- Canonical equivalence `Option K ≃ ℙ K (Fin 2 → K)` matching `projConferenceMatrix`. -/
noncomputable def optionEquivProj : Option K ≃ ℙ K (Fin 2 → K) :=
  Equiv.ofBijective (fun u => Projectivization.mk K (optionRep u) (optionRep_ne_zero u))
    (by
      constructor
      · intro u v huv
        cases u with
        | none =>
          cases v with
          | none => rfl
          | some y =>
            exfalso
            rw [Projectivization.mk_eq_mk_iff] at huv
            rcases huv with ⟨c, hc⟩
            have h1 := congrFun hc 1
            simp [optionRep, Units.smul_def] at h1
        | some x =>
          cases v with
          | none =>
            exfalso
            rw [Projectivization.mk_eq_mk_iff] at huv
            rcases huv with ⟨c, hc⟩
            have h1 := congrFun hc 1
            simp [optionRep] at h1
          | some y =>
            congr 1
            rw [Projectivization.mk_eq_mk_iff] at huv
            rcases huv with ⟨c, hc⟩
            have h0 := congrFun hc 0
            have h1 := congrFun hc 1
            simp [optionRep, Units.smul_def] at h0 h1
            simp [h1] at h0
            exact h0.symm
      · intro x
        refine Projectivization.ind (fun v hv => ?_) x
        by_cases h1 : v 1 = 0
        · refine ⟨none, ?_⟩
          have h0 : v 0 ≠ 0 := fun h0 => hv (by ext i; fin_cases i <;> simp [h0, h1])
          rw [Projectivization.mk_eq_mk_iff]
          refine ⟨Units.mk0 (v 0)⁻¹ (inv_ne_zero h0), ?_⟩
          ext i; fin_cases i <;> simp [optionRep, Units.smul_def, h1, inv_mul_cancel₀ h0]
        · refine ⟨some (v 0 / v 1), ?_⟩
          rw [Projectivization.mk_eq_mk_iff]
          refine ⟨Units.mk0 (v 1)⁻¹ (inv_ne_zero h1), ?_⟩
          ext i; fin_cases i
          · simp [optionRep, Units.smul_def, div_eq_inv_mul]
          · simp [optionRep, Units.smul_def, inv_mul_cancel₀ h1])

/-- Action of `PGL₂(K)` on `Option K` transported through `optionEquivProj`. -/
noncomputable def pgl2Act (g : PGL(Fin 2, K)) (u : Option K) : Option K :=
  optionEquivProj.symm (g • optionEquivProj u)

lemma optionEquivProj_apply (u : Option K) :
    optionEquivProj u = Projectivization.mk K (optionRep u) (optionRep_ne_zero u) := by
  rfl

lemma optionEquivProj_pgl2Act (g : PGL(Fin 2, K)) (u : Option K) :
    optionEquivProj (pgl2Act g u) = g • optionEquivProj u := by
  simp [pgl2Act]

lemma pgl2Act_one (u : Option K) : pgl2Act (1 : PGL(Fin 2, K)) u = u := by
  simp [pgl2Act]

lemma pgl2Act_mul (g h : PGL(Fin 2, K)) (u : Option K) :
    pgl2Act (g * h) u = pgl2Act g (pgl2Act h u) := by
  simp [pgl2Act, mul_smul]

lemma pgl2Act_bijective (g : PGL(Fin 2, K)) : Function.Bijective (pgl2Act g) := by
  refine ⟨fun u v h => ?_, fun v => ⟨pgl2Act g⁻¹ v, ?_⟩⟩
  · have h1 := congrArg optionEquivProj h
    simp only [pgl2Act, Equiv.apply_symm_apply] at h1
    exact optionEquivProj.injective (smul_left_cancel g h1)
  · rw [← pgl2Act_mul, mul_inv_cancel, pgl2Act_one]

private lemma exists_switchScale (G : GL (Fin 2) K) (u : Option K) :
    ∃ c : Kˣ, c • optionRep (pgl2Act (Matrix.ProjGenLinGroup.mk G) u) = G • optionRep u := by
  have hv_ne : G • optionRep u ≠ 0 := by
    intro h0
    apply optionRep_ne_zero u
    have := congrArg (G⁻¹ • ·) h0
    simpa using this
  have heq : Projectivization.mk K (G • optionRep u) hv_ne =
      Projectivization.mk K (optionRep (pgl2Act (Matrix.ProjGenLinGroup.mk G) u))
        (optionRep_ne_zero _) := by
    have h1 : Matrix.ProjGenLinGroup.mk G • optionEquivProj u =
        optionEquivProj (pgl2Act (Matrix.ProjGenLinGroup.mk G) u) := by
      simp [pgl2Act]
    change Projectivization.mk K (G • optionRep u) hv_ne =
      optionEquivProj (pgl2Act (Matrix.ProjGenLinGroup.mk G) u)
    rw [← h1]
    change Projectivization.mk K (G • optionRep u) hv_ne =
      Matrix.ProjGenLinGroup.mk G • Projectivization.mk K (optionRep u) (optionRep_ne_zero u)
    exact (Projectivization.PGL.mk_smul_mk G (optionRep_ne_zero u)).symm
  rcases (Projectivization.mk_eq_mk_iff K _ _ _ _).mp heq with ⟨c, hc⟩
  exact ⟨c, hc⟩

/-- Switching scalar `s ∈ Kˣ` such that `G *ᵥ optionRep u = s • optionRep (pgl2Act (mk G) u)`. -/
noncomputable def switchScale (G : GL (Fin 2) K) (u : Option K) : Kˣ :=
  Classical.choose (exists_switchScale G u)

lemma switchScale_spec (G : GL (Fin 2) K) (u : Option K) :
    (switchScale G u : K) • optionRep (pgl2Act (Matrix.ProjGenLinGroup.mk G) u) =
      Matrix.mulVec (G : Matrix (Fin 2) (Fin 2) K) (optionRep u) := by
  simpa [switchScale, Units.smul_def] using Classical.choose_spec (exists_switchScale G u)

/-- Projective switching identity (`eq:switch`):
`C_{g u, g v} = χ(det G) * χ(s_u) * χ(s_v) * C_{u, v}` where `s_u = switchScale G u ∈ Kˣ`. -/
theorem projConferenceMatrix_switching {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) (G : GL (Fin 2) K) (u v : Option K) :
    projConferenceMatrix K hq
        (pgl2Act (Matrix.ProjGenLinGroup.mk G) u)
        (pgl2Act (Matrix.ProjGenLinGroup.mk G) v) =
      quadraticChar K (G : Matrix (Fin 2) (Fin 2) K).det *
        quadraticChar K (switchScale G u : K) *
        quadraticChar K (switchScale G v : K) *
        projConferenceMatrix K hq u v := by
  let g := Matrix.ProjGenLinGroup.mk G
  let M : Matrix (Fin 2) (Fin 2) K := (G : Matrix (Fin 2) (Fin 2) K)
  let su : K := (switchScale G u : K)
  let sv : K := (switchScale G v : K)
  have hsu_ne : su ≠ 0 := (switchScale G u).ne_zero
  have hsv_ne : sv ≠ 0 := (switchScale G v).ne_zero
  have hdet_mul :
      su * sv * Matrix.det ![optionRep (pgl2Act g u), optionRep (pgl2Act g v)] =
        M.det * Matrix.det ![optionRep u, optionRep v] := by
    have hu := switchScale_spec G u
    have hv := switchScale_spec G v
    have hu0 := congrFun hu 0
    have hu1 := congrFun hu 1
    have hv0 := congrFun hv 0
    have hv1 := congrFun hv 1
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      at hu0 hu1 hv0 hv1
    rw [Matrix.det_fin_two M,
      Matrix.det_fin_two (A := ![optionRep (pgl2Act g u), optionRep (pgl2Act g v)]),
      Matrix.det_fin_two (A := ![optionRep u, optionRep v])]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 : (su * optionRep (pgl2Act g u) 0) * (sv * optionRep (pgl2Act g v) 1) -
        (su * optionRep (pgl2Act g u) 1) * (sv * optionRep (pgl2Act g v) 0) =
        (M 0 0 * optionRep u 0 + M 0 1 * optionRep u 1) *
          (M 1 0 * optionRep v 0 + M 1 1 * optionRep v 1) -
        (M 1 0 * optionRep u 0 + M 1 1 * optionRep u 1) *
          (M 0 0 * optionRep v 0 + M 0 1 * optionRep v 1) := by
      dsimp only [su, sv, g, M]
      rw [hu0, hu1, hv0, hv1]
    linear_combination h1
  have hchar := congrArg (quadraticChar K) hdet_mul
  simp only [map_mul] at hchar
  have hrep_eq : ∀ x y : Option K,
      projConferenceMatrix K hq x y = quadraticChar K (Matrix.det ![optionRep x, optionRep y]) := by
    intro x y
    unfold projConferenceMatrix
    dsimp only
    congr 2
    ext i j
    fin_cases i <;> cases x <;> cases y <;> rfl
  rw [hrep_eq, hrep_eq]
  have hsu2 : quadraticChar K su * quadraticChar K su = 1 := by
    simpa [pow_two] using quadraticChar_sq_one hsu_ne
  have hsv2 : quadraticChar K sv * quadraticChar K sv = 1 := by
    simpa [pow_two] using quadraticChar_sq_one hsv_ne
  have hmul : quadraticChar K su * quadraticChar K sv *
        (quadraticChar K su * quadraticChar K sv *
          quadraticChar K (Matrix.det ![optionRep (pgl2Act g u), optionRep (pgl2Act g v)])) =
      quadraticChar K su * quadraticChar K sv *
        (quadraticChar K M.det * quadraticChar K (Matrix.det ![optionRep u, optionRep v])) :=
    congrArg (quadraticChar K su * quadraticChar K sv * ·) hchar
  have hcancel : quadraticChar K su * quadraticChar K sv *
        (quadraticChar K su * quadraticChar K sv *
          quadraticChar K (Matrix.det ![optionRep (pgl2Act g u), optionRep (pgl2Act g v)])) =
      quadraticChar K (Matrix.det ![optionRep (pgl2Act g u), optionRep (pgl2Act g v)]) := by
    calc _ = (quadraticChar K su * quadraticChar K su) *
              (quadraticChar K sv * quadraticChar K sv) *
              quadraticChar K (Matrix.det ![optionRep (pgl2Act g u), optionRep (pgl2Act g v)]) := by
            ring
      _ = _ := by rw [hsu2, hsv2]; ring
  rw [hcancel] at hmul
  linarith [show quadraticChar K su * quadraticChar K sv *
      (quadraticChar K M.det * quadraticChar K (Matrix.det ![optionRep u, optionRep v])) =
    quadraticChar K M.det * quadraticChar K su * quadraticChar K sv *
      quadraticChar K (Matrix.det ![optionRep u, optionRep v]) by ring]

/-- Triangle product identity: for any three distinct points `u, v, w ∈ Option K` and `G ∈ GL₂(K)`,
`C_{gu, gv} C_{gv, gw} C_{gw, gu} = χ(det G) * C_{u, v} C_{v, w} C_{w, u}`. -/
lemma projConferenceMatrix_triangle_switching {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) (G : GL (Fin 2) K) (u v w : Option K) :
    projConferenceMatrix K hq (pgl2Act (Matrix.ProjGenLinGroup.mk G) u)
        (pgl2Act (Matrix.ProjGenLinGroup.mk G) v) *
      projConferenceMatrix K hq (pgl2Act (Matrix.ProjGenLinGroup.mk G) v)
        (pgl2Act (Matrix.ProjGenLinGroup.mk G) w) *
      projConferenceMatrix K hq (pgl2Act (Matrix.ProjGenLinGroup.mk G) w)
        (pgl2Act (Matrix.ProjGenLinGroup.mk G) u) =
      quadraticChar K (G : Matrix (Fin 2) (Fin 2) K).det *
        (projConferenceMatrix K hq u v *
          projConferenceMatrix K hq v w *
          projConferenceMatrix K hq w u) := by
  rw [projConferenceMatrix_switching hq G u v, projConferenceMatrix_switching hq G v w,
    projConferenceMatrix_switching hq G w u]
  have hd2 : quadraticChar K (G : Matrix (Fin 2) (Fin 2) K).det ^ 2 = 1 :=
    quadraticChar_sq_one (Matrix.GeneralLinearGroup.det_ne_zero G)
  have hu2 : quadraticChar K (switchScale G u : K) ^ 2 = 1 :=
    quadraticChar_sq_one (switchScale G u).ne_zero
  have hv2 : quadraticChar K (switchScale G v : K) ^ 2 = 1 :=
    quadraticChar_sq_one (switchScale G v).ne_zero
  have hw2 : quadraticChar K (switchScale G w : K) ^ 2 = 1 :=
    quadraticChar_sq_one (switchScale G w).ne_zero
  calc _ = (quadraticChar K (G : Matrix (Fin 2) (Fin 2) K).det ^ 2) *
            (quadraticChar K (switchScale G u : K) ^ 2) *
            (quadraticChar K (switchScale G v : K) ^ 2) *
            (quadraticChar K (switchScale G w : K) ^ 2) *
            (quadraticChar K (G : Matrix (Fin 2) (Fin 2) K).det *
              (projConferenceMatrix K hq u v *
                projConferenceMatrix K hq v w *
                projConferenceMatrix K hq w u)) := by ring
    _ = _ := by rw [hd2, hu2, hv2, hw2]; ring

end OptionProjAndSwitching

section LocalizedSet

/-- The localized vertex set `D = Q_q ∩ (1 + Q_q) = {x ∈ K | χ(x) = 1 ∧ χ(x - 1) = 1}`. -/
@[expose] def localSet (K : Type*) [Field K] [Fintype K] [DecidableEq K] : Finset K :=
  Finset.univ.filter (fun x : K => quadraticChar K x = 1 ∧ quadraticChar K (x - 1) = 1)

/-- Cardinality of `D = Q_q ∩ (1 + Q_q)`: `4 |D| = q - 5` for `q ≡ 1 (mod 4)`. -/
theorem four_mul_card_localSet {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) :
    4 * (localSet K).card = Fintype.card K - 5 := by
  have h2 : ringChar K ≠ 2 := ringChar_ne_two_of_card_mod_four hq
  have h5 : 5 ≤ Fintype.card K := card_ge_five_of_card_mod_four hq
  let U : Finset K := (Finset.univ.erase (0 : K)).erase (1 : K)
  have h01 : (0 : K) ≠ 1 := zero_ne_one
  have hU_card : U.card = Fintype.card K - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ 1⟩),
      Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
    omega
  have hsum_ind : ∑ x ∈ U, (1 + quadraticChar K x) * (1 + quadraticChar K (x - 1)) =
      4 * ((localSet K).card : ℤ) := by
    have hterm : ∀ x ∈ U, (1 + quadraticChar K x) * (1 + quadraticChar K (x - 1)) =
        if x ∈ localSet K then (4 : ℤ) else 0 := by
      intro x hx
      have hx1 : x ≠ 1 := (Finset.mem_erase.mp hx).1
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      rcases quadraticChar_dichotomy (F := K) hx0 with hcx | hcx
      · rcases quadraticChar_dichotomy (F := K) (sub_ne_zero.mpr hx1) with hcx1 | hcx1
        · have hmem : x ∈ localSet K :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ x, hcx, hcx1⟩
          rw [ite_eq_left hmem, hcx, hcx1]; norm_num
        · have hnot : x ∉ localSet K := by
            simp only [localSet, Finset.mem_filter, Finset.mem_univ, true_and, hcx, hcx1]
            norm_num
          rw [ite_eq_right hnot, hcx, hcx1]; norm_num
      · have hnot : x ∉ localSet K := by
          simp only [localSet, Finset.mem_filter, Finset.mem_univ, true_and, hcx]
          norm_num
        rw [ite_eq_right hnot, hcx]; norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
    have hsub : localSet K ⊆ U := by
      intro x hx
      rcases (Finset.mem_filter.mp hx).2 with ⟨hcx, hcx1⟩
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ x⟩⟩
      · rintro rfl; simp at hcx1
      · rintro rfl; simp at hcx
    rw [Finset.inter_eq_right.mpr hsub]
    ring
  have hsum_val : ∑ x ∈ U, (1 + quadraticChar K x) * (1 + quadraticChar K (x - 1)) =
      (Fintype.card K : ℤ) - 5 := by
    have hexp : ∀ x : K, (1 + quadraticChar K x) * (1 + quadraticChar K (x - 1)) =
        1 + quadraticChar K x + quadraticChar K (x - 1) +
          quadraticChar K x * quadraticChar K (x - 1) := fun x => by ring
    simp_rw [hexp, Finset.sum_add_distrib]
    have hs1 : ∑ _x ∈ U, (1 : ℤ) = (Fintype.card K : ℤ) - 2 := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, hU_card]
      omega
    have hs2 : ∑ x ∈ U, quadraticChar K x = -1 := by
      have htot := quadraticChar_sum_zero h2
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K)),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ 1⟩)] at htot
      simp only [quadraticChar_zero, map_one, zero_add] at htot
      linarith
    have hs3 : ∑ x ∈ U, quadraticChar K (x - 1) = -1 := by
      have htot : ∑ x : K, quadraticChar K (x - 1) = 0 := by
        have h1 : ∑ x : K, quadraticChar K (x - 1) =
            ∑ x : K, quadraticChar K ((Equiv.subRight (1 : K)) x) := rfl
        rw [h1, Fintype.sum_equiv (Equiv.subRight (1 : K)) _ _ (fun _ => rfl)]
        exact quadraticChar_sum_zero h2
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K)),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ 1⟩)] at htot
      simp only [zero_sub, sub_self, quadraticChar_zero,
        quadraticChar_neg_one_of_card_mod_four hq, zero_add] at htot
      linarith
    have hs4 : ∑ x ∈ U, quadraticChar K x * quadraticChar K (x - 1) = -1 := by
      have htot := sum_quadraticChar_mul_sub hq h01
      have hrew : ∑ x : K, quadraticChar K (0 - x) * quadraticChar K (x - 1) =
          ∑ x : K, quadraticChar K x * quadraticChar K (x - 1) := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [zero_sub]
        have : -x = (-1 : K) * x := by ring
        rw [this, map_mul, quadraticChar_neg_one_of_card_mod_four hq, one_mul]
      rw [hrew, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K)),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ 1⟩)] at htot
      simp only [quadraticChar_zero, sub_self, zero_mul, mul_zero, zero_add] at htot
      exact htot
    omega
  have hint : 4 * ((localSet K).card : ℤ) = (Fintype.card K : ℤ) - 5 :=
    hsum_ind.symm.trans hsum_val
  omega

theorem card_localSet {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) :
    (localSet K).card = (Fintype.card K - 5) / 4 := by
  have h := four_mul_card_localSet hq
  omega

/-- Normalizing any ordered distinct triple `(t₀, t₁, t₂)` of a clique `S = A ∪ {∞}` to `(∞, 0, 1)`
by `g ∈ PGL₂(K)` maps every remaining point `u ∈ S \ {t₀, t₁, t₂}` into `some '' localSet K`. -/
theorem cliqueChart_maps_to_localSet {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) {A : Finset K} (hA : (paleyGraph K hq).IsClique (A : Set K))
    {t₀ t₁ t₂ : Option K}
    (ht₀ : t₀ ∈ insert none (A.image some))
    (ht₁ : t₁ ∈ insert none (A.image some))
    (ht₂ : t₂ ∈ insert none (A.image some))
    (h01 : t₀ ≠ t₁) (h02 : t₀ ≠ t₂) (h12 : t₁ ≠ t₂)
    {g : PGL(Fin 2, K)}
    (hg₀ : pgl2Act g t₀ = none) (hg₁ : pgl2Act g t₁ = some 0) (hg₂ : pgl2Act g t₂ = some 1)
    {u : Option K} (hu : u ∈ insert none (A.image some))
    (hu₀ : u ≠ t₀) (hu₁ : u ≠ t₁) (hu₂ : u ≠ t₂) :
    ∃ x ∈ localSet K, pgl2Act g u = some x := by
  obtain ⟨G, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective g
  have hdet1 : quadraticChar K (G : Matrix (Fin 2) (Fin 2) K).det = 1 := by
    have htri := projConferenceMatrix_triangle_switching hq G t₀ t₁ t₂
    rw [hg₀, hg₁, hg₂,
      projConferenceMatrix_none_some hq 0,
      projConferenceMatrix_some_some hq 0 1,
      projConferenceMatrix_some_none hq 1,
      projConferenceMatrix_on_clique hq hA ht₀ ht₁, ite_eq_right h01,
      projConferenceMatrix_on_clique hq hA ht₁ ht₂, ite_eq_right h12,
      projConferenceMatrix_on_clique hq hA ht₂ ht₀, ite_eq_right h02.symm] at htri
    simp only [zero_sub, quadraticChar_neg_one_of_card_mod_four hq, mul_one] at htri
    exact htri.symm
  have hgu_ne_none : pgl2Act (Matrix.ProjGenLinGroup.mk G) u ≠ none := by
    intro h0
    exact hu₀ ((pgl2Act_bijective _).1 (h0.trans hg₀.symm))
  cases hgu : pgl2Act (Matrix.ProjGenLinGroup.mk G) u with
  | none => exact absurd hgu hgu_ne_none
  | some x =>
    refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_, ?_⟩, rfl⟩
    · -- `χ(x) = 1` from the triangle `(t₀, t₁, u)` mapped to `(∞, 0, x)`
      have htri := projConferenceMatrix_triangle_switching hq G t₀ t₁ u
      rw [hg₀, hg₁, hgu, hdet1, one_mul,
        projConferenceMatrix_none_some hq 0,
        projConferenceMatrix_some_some hq 0 x,
        projConferenceMatrix_some_none hq x,
        projConferenceMatrix_on_clique hq hA ht₀ ht₁, ite_eq_right h01,
        projConferenceMatrix_on_clique hq hA ht₁ hu, ite_eq_right hu₁.symm,
        projConferenceMatrix_on_clique hq hA hu ht₀, ite_eq_right hu₀] at htri
      rw [quadraticChar_sub_comm hq 0 x, sub_zero] at htri
      simpa using htri
    · -- `χ(x - 1) = 1` from the triangle `(t₀, t₂, u)` mapped to `(∞, 1, x)`
      have htri := projConferenceMatrix_triangle_switching hq G t₀ t₂ u
      rw [hg₀, hg₂, hgu, hdet1, one_mul,
        projConferenceMatrix_none_some hq 1,
        projConferenceMatrix_some_some hq 1 x,
        projConferenceMatrix_some_none hq x,
        projConferenceMatrix_on_clique hq hA ht₀ ht₂, ite_eq_right h02,
        projConferenceMatrix_on_clique hq hA ht₂ hu, ite_eq_right hu₂.symm,
        projConferenceMatrix_on_clique hq hA hu ht₀, ite_eq_right hu₀] at htri
      rw [quadraticChar_sub_comm hq 1 x] at htri
      simpa using htri

end LocalizedSet

section RichMomentsAndFrame

/-- Summation by parts for falling factorials:
`∑_g (r_g)_j = ∑_{k=j}^n j * (k - 1)_{j - 1} * |{g | k ≤ r_g}|`. -/
private lemma sum_descFactorial_eq_sum_tail {α : Type*} [Fintype α]
    {r : α → ℕ} {n j : ℕ} (hj : 1 ≤ j) (hr_le : ∀ g, r g ≤ n) :
    (∑ g : α, (Nat.descFactorial (r g) j : ℝ)) =
      ∑ k ∈ Finset.Icc j n,
        (j : ℝ) * (Nat.descFactorial (k - 1) (j - 1) : ℝ) *
          ((Finset.univ.filter (fun g => k ≤ r g)).card : ℝ) := by
  have htele : ∀ m : ℕ,
      (Nat.descFactorial m j : ℝ) =
        ∑ k ∈ Finset.Icc j m, (j : ℝ) * (Nat.descFactorial (k - 1) (j - 1) : ℝ) := by
    intro m
    induction m with
    | zero =>
      rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty,
        Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]; simp
    | succ m ih =>
      by_cases hm : m + 1 < j
      · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty,
          Nat.descFactorial_eq_zero_iff_lt.mpr hm]; simp
      · have hsplit : Finset.Icc j (m + 1) = insert (m + 1) (Finset.Icc j m) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp [Finset.mem_Icc]), ← ih]
        have hstep : Nat.descFactorial (m + 1) j =
            Nat.descFactorial m j + j * Nat.descFactorial m (j - 1) := by
          cases j with
          | zero => omega
          | succ j' =>
            simp only [Nat.add_sub_cancel]
            rw [Nat.succ_descFactorial_succ]
            have h2 : Nat.descFactorial m (j' + 1) = (m - j') * Nat.descFactorial m j' := by
              rw [Nat.descFactorial_succ, mul_comm]
            have hle : j' ≤ m := by omega
            rw [h2]; zify [hle]; ring
        rw [hstep, Nat.add_sub_cancel]; push_cast; ring
  have h1 : (∑ g : α, (Nat.descFactorial (r g) j : ℝ)) =
      ∑ g : α, ∑ k ∈ Finset.Icc j n,
        if k ≤ r g then (j : ℝ) * (Nat.descFactorial (k - 1) (j - 1) : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [htele (r g), ← Finset.sum_filter]
    congr 1; ext k; simp only [Finset.mem_Icc, Finset.mem_filter]; have := hr_le g; omega
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Factorial summation by parts for `E_j = ∑_{g ∈ PGL₂(𝔽_p)} (|S ∩ g • S|)_j` (`j ≥ 4`):
if `|{g | k ≤ r_g}| ≤ C n^6 / k^5` for `3 ≤ k ≤ n`, then `E_4 ≤ 4 C n^6` and
`E_5 ≤ 5 C n^6 (1 + log n)`. -/
theorem sum_descFactorial_four_five_le {α : Type*} [Fintype α]
    {r : α → ℕ} {n : ℕ} {C : ℝ} (hC : 0 ≤ C) (hn : 4 ≤ n)
    (hr_le : ∀ g, r g ≤ n)
    (hrich : ∀ k : ℕ, 3 ≤ k → k ≤ n →
      (((Finset.univ.filter (fun g => k ≤ r g)).card : ℝ)) ≤ C * (n : ℝ) ^ 6 / (k : ℝ) ^ 5) :
    (∑ g : α, (Nat.descFactorial (r g) 4 : ℝ)) ≤ 4 * C * (n : ℝ) ^ 6 ∧
    (∑ g : α, (Nat.descFactorial (r g) 5 : ℝ)) ≤
      5 * C * (n : ℝ) ^ 6 * (1 + Real.log (n : ℝ)) := by
  have hsum_parts : ∀ (j : ℕ) (hj : 1 ≤ j),
      (∑ g : α, (Nat.descFactorial (r g) j : ℝ)) =
        ∑ k ∈ Finset.Icc j n,
          (j : ℝ) * (Nat.descFactorial (k - 1) (j - 1) : ℝ) *
            ((Finset.univ.filter (fun g => k ≤ r g)).card : ℝ) := fun j hj =>
    sum_descFactorial_eq_sum_tail hj hr_le
  constructor
  · -- `E_4 ≤ 4 C n^6`: use `(k - 1)_3 / k^5 ≤ 1 / (k * (k - 1)) = 1/(k-1) - 1/k`
    rw [hsum_parts 4 (by omega)]
    have hterm : ∀ k ∈ Finset.Icc 4 n,
        (4 : ℝ) * (Nat.descFactorial (k - 1) 3 : ℝ) *
            ((Finset.univ.filter (fun g => k ≤ r g)).card : ℝ) ≤
          4 * C * (n : ℝ) ^ 6 * (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
        have : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
        linarith
      have hdesc : (Nat.descFactorial (k - 1) 3 : ℝ) ≤ (k : ℝ) ^ 3 := by
        have hnat : Nat.descFactorial (k - 1) 3 ≤ k ^ 3 := by
          have : Nat.descFactorial (k - 1) 3 = (k - 1) * (k - 2) * (k - 3) := by
            simp [Nat.descFactorial_succ, Nat.sub_sub]; ring
          rw [this]
          have h1 : k - 1 ≤ k := Nat.sub_le _ _
          have h2 : k - 2 ≤ k := Nat.sub_le _ _
          have h3 : k - 3 ≤ k := Nat.sub_le _ _
          calc (k - 1) * (k - 2) * (k - 3) ≤ k * k * k :=
                Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
            _ = k ^ 3 := by ring
        exact_mod_cast hnat
      have hfrac : (k : ℝ) ^ 3 / (k : ℝ) ^ 5 ≤ 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) := by
        have hdiff : 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) = 1 / (((k : ℝ) - 1) * (k : ℝ)) := by
          field_simp [ne_of_gt hk_pos, ne_of_gt hk1_pos]; ring
        rw [hdiff]
        have hpow : (k : ℝ) ^ 3 / (k : ℝ) ^ 5 = 1 / ((k : ℝ) * (k : ℝ)) := by
          field_simp [ne_of_gt hk_pos]
        rw [hpow]
        exact one_div_le_one_div_of_le (mul_pos hk1_pos hk_pos) (by nlinarith)
      calc (4 : ℝ) * (Nat.descFactorial (k - 1) 3 : ℝ) *
              ((Finset.univ.filter (fun g => k ≤ r g)).card : ℝ)
          ≤ 4 * (k : ℝ) ^ 3 * (C * (n : ℝ) ^ 6 / (k : ℝ) ^ 5) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hdesc (by norm_num))
                (hrich k (by omega) hk.2) (by positivity) (by positivity)
        _ = 4 * C * (n : ℝ) ^ 6 * ((k : ℝ) ^ 3 / (k : ℝ) ^ 5) := by ring
        _ ≤ 4 * C * (n : ℝ) ^ 6 * (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) :=
              mul_le_mul_of_nonneg_left hfrac (by positivity)
    calc ∑ k ∈ Finset.Icc 4 n, _
        ≤ ∑ k ∈ Finset.Icc 4 n,
            4 * C * (n : ℝ) ^ 6 * (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = 4 * C * (n : ℝ) ^ 6 *
            ∑ k ∈ Finset.Icc 4 n, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by
          rw [← Finset.mul_sum]
      _ ≤ 4 * C * (n : ℝ) ^ 6 * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have htele : ∀ m : ℕ, 4 ≤ m →
              ∑ k ∈ Finset.Icc 4 m, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) =
                1 / 3 - 1 / (m : ℝ) := by
            intro m hm
            induction m with
            | zero => omega
            | succ m ih =>
              by_cases h4 : m < 4
              · have hm3 : m = 3 := by omega
                subst hm3
                simp [Finset.Icc_self]
                norm_num
              · have hsplit : Finset.Icc 4 (m + 1) = insert (m + 1) (Finset.Icc 4 m) := by
                  ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                rw [hsplit, Finset.sum_insert (by simp [Finset.mem_Icc]), ih (by omega)]
                push_cast; ring
          rw [htele n hn]
          have : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
          linarith
      _ = 4 * C * (n : ℝ) ^ 6 := mul_one _
  · -- `E_5 ≤ 5 C n^6 (1 + log n)`: use `(k - 1)_4 / k^5 ≤ 1 / k` and `∑_{k=5}^n 1/k ≤ log n`
    rw [hsum_parts 5 (by omega)]
    have hterm : ∀ k ∈ Finset.Icc 5 n,
        (5 : ℝ) * (Nat.descFactorial (k - 1) 4 : ℝ) *
            ((Finset.univ.filter (fun g => k ≤ r g)).card : ℝ) ≤
          5 * C * (n : ℝ) ^ 6 * (1 / (k : ℝ)) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hdesc : (Nat.descFactorial (k - 1) 4 : ℝ) ≤ (k : ℝ) ^ 4 := by
        have hnat : Nat.descFactorial (k - 1) 4 ≤ k ^ 4 := by
          have : Nat.descFactorial (k - 1) 4 = (k - 1) * (k - 2) * (k - 3) * (k - 4) := by
            simp [Nat.descFactorial_succ, Nat.sub_sub]; ring
          rw [this]
          have h1 : k - 1 ≤ k := Nat.sub_le _ _
          have h2 : k - 2 ≤ k := Nat.sub_le _ _
          have h3 : k - 3 ≤ k := Nat.sub_le _ _
          have h4 : k - 4 ≤ k := Nat.sub_le _ _
          calc (k - 1) * (k - 2) * (k - 3) * (k - 4) ≤ k * k * k * k :=
                Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4
            _ = k ^ 4 := by ring
        exact_mod_cast hnat
      calc (5 : ℝ) * (Nat.descFactorial (k - 1) 4 : ℝ) *
              ((Finset.univ.filter (fun g => k ≤ r g)).card : ℝ)
          ≤ 5 * (k : ℝ) ^ 4 * (C * (n : ℝ) ^ 6 / (k : ℝ) ^ 5) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hdesc (by norm_num))
                (hrich k (by omega) hk.2) (by positivity) (by positivity)
        _ = 5 * C * (n : ℝ) ^ 6 * (1 / (k : ℝ)) := by
              field_simp [ne_of_gt hk_pos]
    calc ∑ k ∈ Finset.Icc 5 n, _
        ≤ ∑ k ∈ Finset.Icc 5 n, 5 * C * (n : ℝ) ^ 6 * (1 / (k : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = 5 * C * (n : ℝ) ^ 6 * ∑ k ∈ Finset.Icc 5 n, (1 / (k : ℝ)) := by
          rw [← Finset.mul_sum]
      _ ≤ 5 * C * (n : ℝ) ^ 6 * (1 + Real.log (n : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          -- Elementary harmonic bound: `1 / k ≤ log k - log (k - 1)` for `k ≥ 2`!
          have hstep : ∀ k ∈ Finset.Icc 5 n,
              1 / (k : ℝ) ≤ Real.log (k : ℝ) - Real.log ((k : ℝ) - 1) := by
            intro k hk
            rw [Finset.mem_Icc] at hk
            have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
            have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
              have : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
              linarith
            have hlog := Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos)
            rw [Real.log_div (ne_of_gt hk1_pos) (ne_of_gt hk_pos)] at hlog
            have hsub : ((k : ℝ) - 1) / (k : ℝ) - 1 = -(1 / (k : ℝ)) := by
              field_simp [ne_of_gt hk_pos]; ring
            linarith
          have hsum_log : ∑ k ∈ Finset.Icc 5 n, (Real.log (k : ℝ) - Real.log ((k : ℝ) - 1)) ≤
              1 + Real.log (n : ℝ) := by
            by_cases hn5 : n < 5
            · have hIcc : Finset.Icc 5 n = ∅ := Finset.Icc_eq_empty (by omega)
              rw [hIcc, Finset.sum_empty]
              have hlog0 : 0 ≤ Real.log (n : ℝ) :=
                Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
              linarith
            · have htele : ∀ m : ℕ, 5 ≤ m →
                  ∑ k ∈ Finset.Icc 5 m, (Real.log (k : ℝ) - Real.log ((k : ℝ) - 1)) =
                    Real.log (m : ℝ) - Real.log 4 := by
                intro m hm
                induction m with
                | zero => omega
                | succ m ih =>
                  by_cases h5 : m < 5
                  · have hm4 : m = 4 := by omega
                    subst hm4
                    simp [Finset.Icc_self]
                    norm_num
                  · have hsplit : Finset.Icc 5 (m + 1) = insert (m + 1) (Finset.Icc 5 m) := by
                      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                    rw [hsplit, Finset.sum_insert (by simp [Finset.mem_Icc]), ih (by omega)]
                    push_cast
                    rw [add_sub_cancel_right]
                    ring
              rw [htele n (by omega)]
              have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
              linarith
          exact (Finset.sum_le_sum hstep).trans hsum_log

/-- Trace Cauchy–Schwarz for real symmetric matrices:
`((A * B).trace)^2 ≤ (A * A).trace * (B * B).trace`. -/
lemma trace_mul_sq_le {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℝ} (hA : A.IsSymm) (hB : B.IsSymm) :
    ((A * B).trace) ^ 2 ≤ (A * A).trace * (B * B).trace := by
  have hAB : (A * B).trace = ∑ i : ι, ∑ j : ι, A i j * B i j := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [hB.apply i j]
  have hAA : (A * A).trace = ∑ i : ι, ∑ j : ι, (A i j) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [hA.apply i j, sq]
  have hBB : (B * B).trace = ∑ i : ι, ∑ j : ι, (B i j) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [hB.apply i j, sq]
  rw [hAB, hAA, hBB]
  have hpair := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × ι))
    (fun p => A p.1 p.2) (fun p => B p.1 p.2)
  simpa [Fintype.sum_prod_type] using hpair

/-- Frame projection bound (second conclusion of `lem:frame`):
for any symmetric frame `F` and symmetric orthogonal projection `E` (`E * E = E`) on a space of
dimension `N > 0`, `τ(F E) ≤ √(τ(F²) τ(E))` where `τ(M) = N⁻¹ Tr(M)`. -/
theorem frame_proj_cauchy_schwarz {ι : Type*} [Fintype ι]
    {F E : Matrix ι ι ℝ} (hF : F.IsSymm) (hE : E.IsSymm) (hE2 : E * E = E)
    (hN : 0 < Fintype.card ι) :
    ((F * E).trace / (Fintype.card ι : ℝ)) ≤
      Real.sqrt (((F * F).trace / (Fintype.card ι : ℝ)) *
        (E.trace / (Fintype.card ι : ℝ))) := by
  have hNpos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr hN
  have hcs := trace_mul_sq_le hF hE
  rw [hE2] at hcs
  have hsq : ((F * E).trace / (Fintype.card ι : ℝ)) ^ 2 ≤
      ((F * F).trace / (Fintype.card ι : ℝ)) * (E.trace / (Fintype.card ι : ℝ)) := by
    rw [div_pow, div_mul_div_comm, ← pow_two (Fintype.card ι : ℝ)]
    exact div_le_div_of_nonneg_right hcs (sq_nonneg _)
  exact Real.le_sqrt_of_sq_le hsq

end RichMomentsAndFrame

section CliqueFrame

/-- Ordered distinct triples in a finset `S`. -/
@[expose] def orderedTriples {α : Type*} [DecidableEq α] (S : Finset α) : Finset (α × α × α) :=
  (S ×ˢ S ×ˢ S).filter (fun T => T.1 ≠ T.2.1 ∧ T.1 ≠ T.2.2 ∧ T.2.1 ≠ T.2.2)

lemma card_orderedTriples {α : Type*} [DecidableEq α] (S : Finset α) :
    (orderedTriples S).card = Nat.descFactorial S.card 3 := by
  have h1 : (orderedTriples S).card =
      ∑ a ∈ S, ∑ b ∈ S.erase a, ((S.erase a).erase b).card := by
    have hbij : (orderedTriples S).card =
        (S.sigma (fun a => (S.erase a).sigma (fun b => (S.erase a).erase b))).card := by
      refine Finset.card_bij
        (fun T _ => ⟨T.1, ⟨T.2.1, T.2.2⟩⟩) ?_ ?_ ?_
      · intro ⟨a, b, c⟩ hT
        simp only [orderedTriples, Finset.mem_filter, Finset.mem_product] at hT
        rw [Finset.mem_sigma, Finset.mem_sigma]
        exact ⟨hT.1.1, Finset.mem_erase.mpr ⟨hT.2.1.symm, hT.1.2.1⟩,
          Finset.mem_erase.mpr ⟨hT.2.2.2.symm, Finset.mem_erase.mpr ⟨hT.2.2.1.symm, hT.1.2.2⟩⟩⟩
      · intro ⟨a₁, b₁, c₁⟩ _ ⟨a₂, b₂, c₂⟩ _ h
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
        rcases h with ⟨rfl, h2⟩
        rcases h2 with ⟨rfl, rfl⟩
        rfl
      · rintro ⟨a, ⟨b, c⟩⟩ h
        rw [Finset.mem_sigma, Finset.mem_sigma] at h
        rcases h with ⟨ha, hb, hc⟩
        rcases Finset.mem_erase.mp hb with ⟨hba, hbS⟩
        rcases Finset.mem_erase.mp hc with ⟨hcb, hcaS⟩
        rcases Finset.mem_erase.mp hcaS with ⟨hca, hcS⟩
        refine ⟨(a, b, c), ?_, rfl⟩
        simp only [orderedTriples, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨ha, hbS, hcS⟩, hba.symm, hca.symm, hcb.symm⟩
    rw [hbij, Finset.card_sigma]
    refine Finset.sum_congr rfl (fun a _ => Finset.card_sigma _ _)
  rw [h1]
  have hinner : ∀ a ∈ S, ∑ b ∈ S.erase a, ((S.erase a).erase b).card =
      (S.card - 1) * (S.card - 2) := by
    intro a ha
    have hterm : ∀ b ∈ S.erase a, ((S.erase a).erase b).card = S.card - 2 := by
      intro b hb
      rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]
      omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem ha, smul_eq_mul]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero]
  ring

private lemma exists_pgl2Act_map_three {K : Type*} [Field K] {t₀ t₁ t₂ : Option K}
    (h01 : t₀ ≠ t₁) (h02 : t₀ ≠ t₂) (h12 : t₁ ≠ t₂) :
    ∃ g : PGL(Fin 2, K), pgl2Act g t₀ = none ∧ pgl2Act g t₁ = some 0 ∧ pgl2Act g t₂ = some 1 := by
  obtain ⟨g₁, hg10, hg11, hg12⟩ := exists_pgl2_map_three
    (fun h => h01 (optionEquivProj.injective h))
    (fun h => h02 (optionEquivProj.injective h))
    (fun h => h12 (optionEquivProj.injective h))
  obtain ⟨g₂, hg20, hg21, hg22⟩ := exists_pgl2_map_three
    (show optionEquivProj (none : Option K) ≠ optionEquivProj (some (0 : K)) from
      fun h => by cases optionEquivProj.injective h)
    (show optionEquivProj (none : Option K) ≠ optionEquivProj (some (1 : K)) from
      fun h => by cases optionEquivProj.injective h)
    (show optionEquivProj (some (0 : K)) ≠ optionEquivProj (some (1 : K)) from
      fun h => zero_ne_one (Option.some.inj (optionEquivProj.injective h)))
  refine ⟨g₂⁻¹ * g₁, ?_, ?_, ?_⟩
  · simp only [pgl2Act, mul_smul, hg10, ← hg20, inv_smul_smul, Equiv.symm_apply_apply]
  · simp only [pgl2Act, mul_smul, hg11, ← hg21, inv_smul_smul, Equiv.symm_apply_apply]
  · simp only [pgl2Act, mul_smul, hg12, ← hg22, inv_smul_smul, Equiv.symm_apply_apply]

/-- The unique `PGL₂(K)` element sending a distinct triple `(t₀, t₁, t₂)` to `(∞, 0, 1)`. -/
noncomputable def tripleChart {K : Type*} [Field K] {t₀ t₁ t₂ : Option K}
    (h01 : t₀ ≠ t₁) (h02 : t₀ ≠ t₂) (h12 : t₁ ≠ t₂) : PGL(Fin 2, K) :=
  Classical.choose (exists_pgl2Act_map_three h01 h02 h12)

lemma tripleChart_spec {K : Type*} [Field K] {t₀ t₁ t₂ : Option K}
    (h01 : t₀ ≠ t₁) (h02 : t₀ ≠ t₂) (h12 : t₁ ≠ t₂) :
    pgl2Act (tripleChart h01 h02 h12) t₀ = none ∧
    pgl2Act (tripleChart h01 h02 h12) t₁ = some 0 ∧
    pgl2Act (tripleChart h01 h02 h12) t₂ = some 1 :=
  Classical.choose_spec (exists_pgl2Act_map_three h01 h02 h12)

lemma pgl2Act_eq_of_eq_three {K : Type*} [Field K] {g₁ g₂ : PGL(Fin 2, K)}
    {t₀ t₁ t₂ : Option K} (h01 : t₀ ≠ t₁) (h02 : t₀ ≠ t₂) (h12 : t₁ ≠ t₂)
    (he0 : pgl2Act g₁ t₀ = pgl2Act g₂ t₀)
    (he1 : pgl2Act g₁ t₁ = pgl2Act g₂ t₁)
    (he2 : pgl2Act g₁ t₂ = pgl2Act g₂ t₂) : g₁ = g₂ :=
  pgl2_eq_of_smul_eq_three
    (fun h => h01 (optionEquivProj.injective h))
    (fun h => h02 (optionEquivProj.injective h))
    (fun h => h12 (optionEquivProj.injective h))
    (by simpa [pgl2Act] using congrArg optionEquivProj he0)
    (by simpa [pgl2Act] using congrArg optionEquivProj he1)
    (by simpa [pgl2Act] using congrArg optionEquivProj he2)

/-- Elementary factorial identity `(r)_3 * (r - 3)^2 = (r)_5 + (r)_4` for all `r : ℕ`. -/
lemma descFactorial_three_mul_sq (r : ℕ) :
    Nat.descFactorial r 3 * (r - 3) ^ 2 = Nat.descFactorial r 5 + Nat.descFactorial r 4 := by
  by_cases hr : r < 4
  · interval_cases r <;> decide
  · have h4 : Nat.descFactorial r 4 = (r - 3) * Nat.descFactorial r 3 := by
      rw [Nat.descFactorial_succ]
    have h5 : Nat.descFactorial r 5 = (r - 4) * Nat.descFactorial r 4 := by
      rw [Nat.descFactorial_succ]
    rw [h5, h4]
    have hsub : r - 4 + 1 = r - 3 := by omega
    calc Nat.descFactorial r 3 * (r - 3) ^ 2
        = ((r - 4) + 1) * ((r - 3) * Nat.descFactorial r 3) := by rw [hsub]; ring
      _ = (r - 4) * ((r - 3) * Nat.descFactorial r 3) + (r - 3) * Nat.descFactorial r 3 := by ring

/-- Normalized indicator vector `v_T` on `D = localSet K` for an ordered triple `T` of a clique
`S = insert none (A.image some)` (`|S| ≥ 4`). -/
@[expose] noncomputable def cliqueChartVec {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (S : Finset (Option K)) (T : Option K × Option K × Option K) : localSet K → ℝ :=
  if h : T ∈ orderedTriples S then
    let hT := (Finset.mem_filter.mp h).2
    let gT := tripleChart hT.1 hT.2.1 hT.2.2
    fun x =>
      if pgl2Act gT⁻¹ (some x.val) ∈ S \ {T.1, T.2.1, T.2.2} then
        (Real.sqrt ((S.card - 3 : ℕ) : ℝ))⁻¹
      else 0
  else 0

/-- The normalized clique frame `F = N * E_T[v_T v_T^*]` on `D = localSet K` (`lem:frame`). -/
@[expose] noncomputable def cliqueFrame {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (S : Finset (Option K)) : Matrix (localSet K) (localSet K) ℝ :=
  fun x y =>
    ((localSet K).card : ℝ) / ((orderedTriples S).card : ℝ) *
      ∑ T ∈ orderedTriples S, cliqueChartVec S T x * cliqueChartVec S T y

lemma cliqueFrame_isSymm {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (S : Finset (Option K)) : (cliqueFrame S).IsSymm := by
  ext x y
  simp only [Matrix.transpose_apply, cliqueFrame]
  congr 1
  refine Finset.sum_congr rfl (fun T _ => mul_comm _ _)

/-- Support count and unit norm of `cliqueChartVec S T` for `T ∈ orderedTriples S`. -/
lemma sum_sq_cliqueChartVec {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) {A : Finset K} (hA : (paleyGraph K hq).IsClique (A : Set K))
    (hcard : 4 ≤ (insert none (A.image some)).card)
    {T : Option K × Option K × Option K}
    (hT : T ∈ orderedTriples (insert none (A.image some))) :
    ∑ x : localSet K, (cliqueChartVec (insert none (A.image some)) T x) ^ 2 = 1 := by
  let S := insert none (A.image some)
  have hTf := Finset.mem_filter.mp hT
  have hTmem := Finset.mem_product.mp hTf.1
  have hTmem2 := Finset.mem_product.mp hTmem.2
  have h01 := hTf.2.1
  have h02 := hTf.2.2.1
  have h12 := hTf.2.2.2
  let gT := tripleChart h01 h02 h12
  have hgT := tripleChart_spec h01 h02 h12
  let rem : Finset (Option K) := S \ {T.1, T.2.1, T.2.2}
  have hrem_card : rem.card = S.card - 3 := by
    have hsub : ({T.1, T.2.1, T.2.2} : Finset (Option K)) ⊆ S := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact hTmem.1
      · exact hTmem2.1
      · exact hTmem2.2
    have h3 : ({T.1, T.2.1, T.2.2} : Finset (Option K)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
        Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, h3]
  have hsupp_card : (Finset.univ.filter (fun x : localSet K =>
      pgl2Act gT⁻¹ (some x.val) ∈ rem)).card = S.card - 3 := by
    rw [← hrem_card]
    refine Finset.card_bij (fun x _ => pgl2Act gT⁻¹ (some x.val)) ?_ ?_ ?_
    · intro x hx; exact (Finset.mem_filter.mp hx).2
    · intro x₁ _ x₂ _ heq
      exact Subtype.ext (Option.some.inj ((pgl2Act_bijective gT⁻¹).1 heq))
    · intro u hu
      have huS : u ∈ S := (Finset.mem_sdiff.mp hu).1
      have hunot : u ∉ ({T.1, T.2.1, T.2.2} : Finset (Option K)) := (Finset.mem_sdiff.mp hu).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hunot
      obtain ⟨x, hxD, hgu⟩ := cliqueChart_maps_to_localSet hq hA hTmem.1 hTmem2.1 hTmem2.2
        h01 h02 h12 hgT.1 hgT.2.1 hgT.2.2 huS hunot.1 hunot.2.1 hunot.2.2
      refine ⟨⟨x, hxD⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rwa [← hgu, ← pgl2Act_mul, inv_mul_cancel, pgl2Act_one]
      · rw [← hgu, ← pgl2Act_mul, inv_mul_cancel, pgl2Act_one]
  have hterm : ∀ x : localSet K, (cliqueChartVec S T x) ^ 2 =
      if pgl2Act gT⁻¹ (some x.val) ∈ rem then ((S.card - 3 : ℕ) : ℝ)⁻¹ else 0 := by
    intro x
    unfold cliqueChartVec
    rw [dite_eq_left hT]
    by_cases hx : pgl2Act gT⁻¹ (some x.val) ∈ rem
    · rw [ite_eq_left hx, ite_eq_left hx, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    · rw [ite_eq_right hx, ite_eq_right hx, zero_pow (by norm_num)]
  rw [Finset.sum_congr rfl (fun x _ => hterm x), Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, hsupp_card, nsmul_eq_mul]
  have hpos : ((S.card - 3 : ℕ) : ℝ) ≠ 0 := by
    have h4 : 4 ≤ S.card := hcard
    have : 0 < S.card - 3 := by omega
    exact_mod_cast Nat.ne_of_gt this
  exact mul_inv_cancel₀ hpos

/-- Inner product of two clique chart vectors: `⟨v_T, v_{T'}⟩ = (r_g - 3) / (n - 3)` where
`g = g_{T'}⁻¹ * g_T` and `r_g = |S ∩ g • S|`. -/
lemma inner_cliqueChartVec {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) {A : Finset K} (hA : (paleyGraph K hq).IsClique (A : Set K))
    {T T' : Option K × Option K × Option K}
    (hT : T ∈ orderedTriples (insert none (A.image some)))
    (hT' : T' ∈ orderedTriples (insert none (A.image some))) :
    let S := insert none (A.image some)
    let hTf := (Finset.mem_filter.mp hT).2
    let hT'f := (Finset.mem_filter.mp hT').2
    let g := (tripleChart hT'f.1 hT'f.2.1 hT'f.2.2)⁻¹ * tripleChart hTf.1 hTf.2.1 hTf.2.2
    ∑ x : localSet K, cliqueChartVec S T x * cliqueChartVec S T' x =
      (((S ∩ S.image (pgl2Act g)).card - 3 : ℕ) : ℝ) / ((S.card - 3 : ℕ) : ℝ) := by
  dsimp only
  let S := insert none (A.image some)
  have hTf := Finset.mem_filter.mp hT
  have hT'f := Finset.mem_filter.mp hT'
  have hTmem := Finset.mem_product.mp hTf.1
  have hTmem2 := Finset.mem_product.mp hTmem.2
  have hT'mem := Finset.mem_product.mp hT'f.1
  have hT'mem2 := Finset.mem_product.mp hT'mem.2
  let gT := tripleChart hTf.2.1 hTf.2.2.1 hTf.2.2.2
  let gT' := tripleChart hT'f.2.1 hT'f.2.2.1 hT'f.2.2.2
  have hgT := tripleChart_spec hTf.2.1 hTf.2.2.1 hTf.2.2.2
  have hgT' := tripleChart_spec hT'f.2.1 hT'f.2.2.1 hT'f.2.2.2
  let g := gT'⁻¹ * gT
  have hg_T0 : pgl2Act g T.1 = T'.1 := by
    apply (pgl2Act_bijective gT').1
    rw [← pgl2Act_mul, show gT' * g = gT by simp [g], hgT.1, hgT'.1]
  have hg_T1 : pgl2Act g T.2.1 = T'.2.1 := by
    apply (pgl2Act_bijective gT').1
    rw [← pgl2Act_mul, show gT' * g = gT by simp [g], hgT.2.1, hgT'.2.1]
  have hg_T2 : pgl2Act g T.2.2 = T'.2.2 := by
    apply (pgl2Act_bijective gT').1
    rw [← pgl2Act_mul, show gT' * g = gT by simp [g], hgT.2.2, hgT'.2.2]
  let rem := S \ {T.1, T.2.1, T.2.2}
  let rem' := S \ {T'.1, T'.2.1, T'.2.2}
  have hcommon : (Finset.univ.filter (fun x : localSet K =>
      pgl2Act gT⁻¹ (some x.val) ∈ rem ∧ pgl2Act gT'⁻¹ (some x.val) ∈ rem')).card =
      (S ∩ S.image (pgl2Act g)).card - 3 := by
    have hsub3 : ({T'.1, T'.2.1, T'.2.2} : Finset (Option K)) ⊆ S ∩ S.image (pgl2Act g) := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hT'mem.1, Finset.mem_image.mpr ⟨T.1, hTmem.1, hg_T0⟩⟩
      · exact Finset.mem_inter.mpr ⟨hT'mem2.1, Finset.mem_image.mpr ⟨T.2.1, hTmem2.1, hg_T1⟩⟩
      · exact Finset.mem_inter.mpr ⟨hT'mem2.2, Finset.mem_image.mpr ⟨T.2.2, hTmem2.2, hg_T2⟩⟩
    have hcard3 : ({T'.1, T'.2.1, T'.2.2} : Finset (Option K)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hT'f.2.1, hT'f.2.2.1]),
        Finset.card_insert_of_notMem (by simp [hT'f.2.2.2]), Finset.card_singleton]
    rw [← hcard3, ← Finset.inter_eq_left.mpr hsub3, ← Finset.card_sdiff]
    refine Finset.card_bij (fun x _ => pgl2Act gT'⁻¹ (some x.val)) ?_ ?_ ?_
    · intro x hx
      rcases (Finset.mem_filter.mp hx).2 with ⟨hx1, hx2⟩
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hx2).1, ?_⟩,
        (Finset.mem_sdiff.mp hx2).2⟩
      refine Finset.mem_image.mpr ⟨pgl2Act gT⁻¹ (some x.val), (Finset.mem_sdiff.mp hx1).1, ?_⟩
      rw [← pgl2Act_mul, show g * gT⁻¹ = gT'⁻¹ by simp [g]]
    · intro x₁ _ x₂ _ heq
      exact Subtype.ext (Option.some.inj ((pgl2Act_bijective gT'⁻¹).1 heq))
    · intro v hv
      have hv_inter := (Finset.mem_sdiff.mp hv).1
      have hv_not := (Finset.mem_sdiff.mp hv).2
      have hvS : v ∈ S := (Finset.mem_inter.mp hv_inter).1
      obtain ⟨u, huS, hguv⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hv_inter).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv_not
      obtain ⟨x, hxD, hgv⟩ := cliqueChart_maps_to_localSet hq hA hT'mem.1 hT'mem2.1 hT'mem2.2
        hT'f.2.1 hT'f.2.2.1 hT'f.2.2.2 hgT'.1 hgT'.2.1 hgT'.2.2 hvS
        hv_not.1 hv_not.2.1 hv_not.2.2
      have hv_back : pgl2Act gT'⁻¹ (some x) = v := by
        rw [← hgv, ← pgl2Act_mul, inv_mul_cancel, pgl2Act_one]
      have hu_back : pgl2Act gT⁻¹ (some x) = u := by
        have hgu : pgl2Act gT u = some x := by
          rw [← hgv, ← hguv, ← pgl2Act_mul, show gT' * g = gT by simp [g]]
        rw [← hgu, ← pgl2Act_mul, inv_mul_cancel, pgl2Act_one]
      have hu_not : u ∉ ({T.1, T.2.1, T.2.2} : Finset (Option K)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨?_, ?_, ?_⟩
        · rintro rfl; exact hv_not.1 (hguv.symm.trans hg_T0)
        · rintro rfl; exact hv_not.2.1 (hguv.symm.trans hg_T1)
        · rintro rfl; exact hv_not.2.2 (hguv.symm.trans hg_T2)
      refine ⟨⟨x, hxD⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, hv_back⟩
      · rw [hu_back]; exact Finset.mem_sdiff.mpr ⟨huS, hu_not⟩
      · rw [hv_back]; exact Finset.mem_sdiff.mpr ⟨hvS, (Finset.mem_sdiff.mp hv).2⟩
  have hterm : ∀ x : localSet K, cliqueChartVec S T x * cliqueChartVec S T' x =
      if pgl2Act gT⁻¹ (some x.val) ∈ rem ∧ pgl2Act gT'⁻¹ (some x.val) ∈ rem' then
        ((S.card - 3 : ℕ) : ℝ)⁻¹
      else 0 := by
    intro x
    unfold cliqueChartVec
    rw [dite_eq_left hT, dite_eq_left hT']
    change (if pgl2Act gT⁻¹ (some x.val) ∈ rem then (Real.sqrt ((S.card - 3 : ℕ) : ℝ))⁻¹ else 0) *
        (if pgl2Act gT'⁻¹ (some x.val) ∈ rem' then (Real.sqrt ((S.card - 3 : ℕ) : ℝ))⁻¹ else 0) = _
    by_cases h1 : pgl2Act gT⁻¹ (some x.val) ∈ rem
    · by_cases h2 : pgl2Act gT'⁻¹ (some x.val) ∈ rem'
      · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h1, h2⟩, ← sq, inv_pow,
          Real.sq_sqrt (Nat.cast_nonneg _)]
      · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (fun h => h2 h.2), mul_zero]
    · simp [h1]
  rw [Finset.sum_congr rfl (fun x _ => hterm x), Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, hcommon, nsmul_eq_mul, div_eq_mul_inv]

/-- First part of `lem:frame`: `τ(F) = 1` whenever `|S| ≥ 4` and `|D| > 0`. -/
theorem tau_cliqueFrame {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) {A : Finset K} (hA : (paleyGraph K hq).IsClique (A : Set K))
    (hcard : 4 ≤ (insert none (A.image some)).card) (hD : 0 < (localSet K).card) :
    (cliqueFrame (insert none (A.image some))).trace / ((localSet K).card : ℝ) = 1 := by
  let S := insert none (A.image some)
  have hDpos : ((localSet K).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD)
  have hTpos : ((orderedTriples S).card : ℝ) ≠ 0 := by
    rw [card_orderedTriples]
    have h4 : 4 ≤ S.card := hcard
    have hpos : 0 < Nat.descFactorial S.card 3 :=
      Nat.descFactorial_pos.mpr (by omega)
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
  have htr : (cliqueFrame S).trace = ((localSet K).card : ℝ) := by
    simp only [Matrix.trace, Matrix.diag, cliqueFrame, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hsum1 : ∑ T ∈ orderedTriples S, ∑ x : localSet K,
        cliqueChartVec S T x * cliqueChartVec S T x = ((orderedTriples S).card : ℝ) := by
      have hterm : ∀ T ∈ orderedTriples S,
          ∑ x : localSet K, cliqueChartVec S T x * cliqueChartVec S T x = 1 := by
        intro T hT
        simpa [sq] using sum_sq_cliqueChartVec hq hA hcard hT
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum1, div_mul_cancel₀ _ hTpos]
  rw [htr, div_self hDpos]

/-- Exact trace-of-square formula in `lem:frame` :
`τ(F²) = N (E_5 + E_4) / ((n)_3^2 (n - 3)^2)`. -/
theorem tau_cliqueFrame_sq_eq {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Fintype (PGL(Fin 2, K))]
    (hq : Fintype.card K % 4 = 1) {A : Finset K} (hA : (paleyGraph K hq).IsClique (A : Set K))
    (hcard : 4 ≤ (insert none (A.image some)).card) (hD : 0 < (localSet K).card) :
    let S := insert none (A.image some)
    let r : PGL(Fin 2, K) → ℕ := fun g => (S ∩ S.image (pgl2Act g)).card
    ((cliqueFrame S * cliqueFrame S).trace / ((localSet K).card : ℝ)) =
      ((localSet K).card : ℝ) *
          (∑ g : PGL(Fin 2, K),
            ((Nat.descFactorial (r g) 5 : ℝ) + (Nat.descFactorial (r g) 4 : ℝ))) /
        (((Nat.descFactorial S.card 3 : ℝ) ^ 2) * (((S.card - 3 : ℕ) : ℝ) ^ 2)) := by
  classical
  dsimp only
  let S := insert none (A.image some)
  let r : PGL(Fin 2, K) → ℕ := fun g => (S ∩ S.image (pgl2Act g)).card
  have hDpos : ((localSet K).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD)
  have hTcard : (orderedTriples S).card = Nat.descFactorial S.card 3 := card_orderedTriples S
  have hScard4 : 4 ≤ S.card := hcard
  have hTpos : ((orderedTriples S).card : ℝ) ≠ 0 := by
    rw [hTcard]; exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.descFactorial_pos.mpr (by omega)))
  -- Step 1: Expand `Tr(F²) = (N / |Triples|)^2 * ∑_{T, T'} ⟨v_T, v_{T'}⟩^2`.
  have htr_sq : (cliqueFrame S * cliqueFrame S).trace =
      (((localSet K).card : ℝ) / ((orderedTriples S).card : ℝ)) ^ 2 *
        ∑ T ∈ orderedTriples S, ∑ T' ∈ orderedTriples S,
          (∑ x : localSet K, cliqueChartVec S T x * cliqueChartVec S T' x) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, cliqueFrame]
    have hterm : ∀ x y : localSet K,
        (((localSet K).card : ℝ) / ((orderedTriples S).card : ℝ) *
            ∑ T ∈ orderedTriples S, cliqueChartVec S T x * cliqueChartVec S T y) *
          (((localSet K).card : ℝ) / ((orderedTriples S).card : ℝ) *
            ∑ T' ∈ orderedTriples S, cliqueChartVec S T' y * cliqueChartVec S T' x) =
        (((localSet K).card : ℝ) / ((orderedTriples S).card : ℝ)) ^ 2 *
          ∑ T ∈ orderedTriples S, ∑ T' ∈ orderedTriples S,
            (cliqueChartVec S T x * cliqueChartVec S T' x) *
              (cliqueChartVec S T y * cliqueChartVec S T' y) := by
      intro x y
      rw [show ∀ a b d : ℝ, (a * b) * (a * d) = a ^ 2 * (b * d) by intros; ring,
        Finset.sum_mul_sum]
      congr 1
      refine Finset.sum_congr rfl (fun T _ => Finset.sum_congr rfl (fun T' _ => by ring))
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    calc ∑ x : localSet K, ∑ y : localSet K, ∑ T ∈ orderedTriples S, ∑ T' ∈ orderedTriples S,
            (cliqueChartVec S T x * cliqueChartVec S T' x) *
              (cliqueChartVec S T y * cliqueChartVec S T' y)
        = ∑ x : localSet K, ∑ T ∈ orderedTriples S, ∑ T' ∈ orderedTriples S,
            ∑ y : localSet K,
              (cliqueChartVec S T x * cliqueChartVec S T' x) *
                (cliqueChartVec S T y * cliqueChartVec S T' y) := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun T _ => Finset.sum_comm)
      _ = ∑ T ∈ orderedTriples S, ∑ T' ∈ orderedTriples S,
            ∑ x : localSet K, ∑ y : localSet K,
              (cliqueChartVec S T x * cliqueChartVec S T' x) *
                (cliqueChartVec S T y * cliqueChartVec S T' y) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun T _ => Finset.sum_comm)
      _ = ∑ T ∈ orderedTriples S, ∑ T' ∈ orderedTriples S,
            (∑ x : localSet K, cliqueChartVec S T x * cliqueChartVec S T' x) ^ 2 := by
          refine Finset.sum_congr rfl (fun T _ => Finset.sum_congr rfl (fun T' _ => ?_))
          rw [sq, Finset.sum_mul_sum]
  -- Step 2: Group `(T, T')` by relative map `g = g_{T'}⁻¹ * g_T`: fiber size is `(r g)_3`.
  let relMap : (Option K × Option K × Option K) × (Option K × Option K × Option K) →
      PGL(Fin 2, K) := fun p =>
    if h : p.1 ∈ orderedTriples S ∧ p.2 ∈ orderedTriples S then
      let h1 := (Finset.mem_filter.mp h.1).2
      let h2 := (Finset.mem_filter.mp h.2).2
      (tripleChart h2.1 h2.2.1 h2.2.2)⁻¹ * tripleChart h1.1 h1.2.1 h1.2.2
    else 1
  have hfiber : ∀ g : PGL(Fin 2, K),
      ((orderedTriples S ×ˢ orderedTriples S).filter (fun p => relMap p = g)).card =
        Nat.descFactorial (r g) 3 := by
    intro g
    rw [← card_orderedTriples (S ∩ S.image (pgl2Act g))]
    refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
    · intro ⟨T, T'⟩ hp
      have hp' := Finset.mem_filter.mp hp; have hmem := Finset.mem_product.mp hp'.1
      have hT := hmem.1; have hT' := hmem.2
      have hTf := Finset.mem_filter.mp hT; have hT'f := Finset.mem_filter.mp hT'
      have hTmem := Finset.mem_product.mp hTf.1; have hTmem2 := Finset.mem_product.mp hTmem.2
      have hT'mem := Finset.mem_product.mp hT'f.1; have hT'mem2 := Finset.mem_product.mp hT'mem.2
      have hrel : (tripleChart hT'f.2.1 hT'f.2.2.1 hT'f.2.2.2)⁻¹ *
          tripleChart hTf.2.1 hTf.2.2.1 hTf.2.2.2 = g := by
        simpa [relMap, hT, hT'] using hp'.2
      have hgT := tripleChart_spec hTf.2.1 hTf.2.2.1 hTf.2.2.2
      have hgT' := tripleChart_spec hT'f.2.1 hT'f.2.2.1 hT'f.2.2.2
      have h0 : pgl2Act g T.1 = T'.1 := by
        apply (pgl2Act_bijective (tripleChart hT'f.2.1 hT'f.2.2.1 hT'f.2.2.2)).1
        rw [← pgl2Act_mul, ← hrel, mul_inv_cancel_left, hgT.1, hgT'.1]
      have h1 : pgl2Act g T.2.1 = T'.2.1 := by
        apply (pgl2Act_bijective (tripleChart hT'f.2.1 hT'f.2.2.1 hT'f.2.2.2)).1
        rw [← pgl2Act_mul, ← hrel, mul_inv_cancel_left, hgT.2.1, hgT'.2.1]
      have h2 : pgl2Act g T.2.2 = T'.2.2 := by
        apply (pgl2Act_bijective (tripleChart hT'f.2.1 hT'f.2.2.1 hT'f.2.2.2)).1
        rw [← pgl2Act_mul, ← hrel, mul_inv_cancel_left, hgT.2.2, hgT'.2.2]
      simp only [orderedTriples, Finset.mem_filter, Finset.mem_product, Finset.mem_inter]
      refine ⟨⟨⟨hT'mem.1, Finset.mem_image.mpr ⟨T.1, hTmem.1, h0⟩⟩,
        ⟨hT'mem2.1, Finset.mem_image.mpr ⟨T.2.1, hTmem2.1, h1⟩⟩,
        ⟨hT'mem2.2, Finset.mem_image.mpr ⟨T.2.2, hTmem2.2, h2⟩⟩⟩, hT'f.2⟩
    · intro ⟨T₁, T'₁⟩ h1 ⟨T₂, T'₂⟩ h2 heq
      dsimp only at heq
      subst heq
      have hf1 := Finset.mem_filter.mp h1
      have hf2 := Finset.mem_filter.mp h2
      have hm1 := Finset.mem_product.mp hf1.1
      have hm2 := Finset.mem_product.mp hf2.1
      have hT1f := Finset.mem_filter.mp hm1.1
      have hT2f := Finset.mem_filter.mp hm2.1
      have hT'f := Finset.mem_filter.mp hm1.2
      have hrel1 : (tripleChart hT'f.2.1 hT'f.2.2.1 hT'f.2.2.2)⁻¹ *
          tripleChart hT1f.2.1 hT1f.2.2.1 hT1f.2.2.2 = g := by
        simpa [relMap, hm1.1, hm1.2] using hf1.2
      have hrel2 : (tripleChart hT'f.2.1 hT'f.2.2.1 hT'f.2.2.2)⁻¹ *
          tripleChart hT2f.2.1 hT2f.2.2.1 hT2f.2.2.2 = g := by
        simpa [relMap, hm2.1, hm1.2] using hf2.2
      have hchart_eq : tripleChart hT1f.2.1 hT1f.2.2.1 hT1f.2.2.2 =
          tripleChart hT2f.2.1 hT2f.2.2.1 hT2f.2.2.2 :=
        mul_left_cancel (hrel1.trans hrel2.symm)
      have hsp1 := tripleChart_spec hT1f.2.1 hT1f.2.2.1 hT1f.2.2.2
      have hsp2 := tripleChart_spec hT2f.2.1 hT2f.2.2.1 hT2f.2.2.2
      rw [hchart_eq] at hsp1
      have e0 := (pgl2Act_bijective _).1 (hsp1.1.trans hsp2.1.symm)
      have e1 := (pgl2Act_bijective _).1 (hsp1.2.1.trans hsp2.2.1.symm)
      have e2 := (pgl2Act_bijective _).1 (hsp1.2.2.trans hsp2.2.2.symm)
      exact Prod.ext (Prod.ext e0 (Prod.ext e1 e2)) rfl
    · intro T' hT'
      have hT'f := Finset.mem_filter.mp hT'
      have hT'm := Finset.mem_product.mp hT'f.1
      have hT'm2 := Finset.mem_product.mp hT'm.2
      have hT'_S : T' ∈ orderedTriples S := by
        simp only [orderedTriples, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨(Finset.mem_inter.mp hT'm.1).1, (Finset.mem_inter.mp hT'm2.1).1,
          (Finset.mem_inter.mp hT'm2.2).1⟩, hT'f.2⟩
      let T : Option K × Option K × Option K :=
        (pgl2Act g⁻¹ T'.1, pgl2Act g⁻¹ T'.2.1, pgl2Act g⁻¹ T'.2.2)
      have hT_S : T ∈ orderedTriples S := by
        have hmem_inv : ∀ u ∈ S ∩ S.image (pgl2Act g), pgl2Act g⁻¹ u ∈ S := by
          intro u hu
          obtain ⟨v, hvS, hgv⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hu).2
          rwa [← hgv, ← pgl2Act_mul, inv_mul_cancel, pgl2Act_one]
        simp only [orderedTriples, Finset.mem_filter, Finset.mem_product, T]
        exact ⟨⟨hmem_inv _ hT'm.1, hmem_inv _ hT'm2.1, hmem_inv _ hT'm2.2⟩,
          fun h => hT'f.2.1 ((pgl2Act_bijective g⁻¹).1 h),
          fun h => hT'f.2.2.1 ((pgl2Act_bijective g⁻¹).1 h),
          fun h => hT'f.2.2.2 ((pgl2Act_bijective g⁻¹).1 h)⟩
      refine ⟨(T, T'), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hT_S, hT'_S⟩, ?_⟩, rfl⟩
      simp only [relMap, dite_eq_left (And.intro hT_S hT'_S)]
      have hTf := (Finset.mem_filter.mp hT_S).2
      have hT'f' := (Finset.mem_filter.mp hT'_S).2
      have hspT := tripleChart_spec hTf.1 hTf.2.1 hTf.2.2
      have hspT' := tripleChart_spec hT'f'.1 hT'f'.2.1 hT'f'.2.2
      have hmul_eq : tripleChart hT'f'.1 hT'f'.2.1 hT'f'.2.2 * g =
          tripleChart hTf.1 hTf.2.1 hTf.2.2 := by
        apply pgl2Act_eq_of_eq_three hTf.1 hTf.2.1 hTf.2.2
        · rw [pgl2Act_mul, hspT.1]; simp only [T, ← pgl2Act_mul, mul_inv_cancel, pgl2Act_one,
            hspT'.1]
        · rw [pgl2Act_mul, hspT.2.1]; simp only [T, ← pgl2Act_mul, mul_inv_cancel, pgl2Act_one,
            hspT'.2.1]
        · rw [pgl2Act_mul, hspT.2.2]; simp only [T, ← pgl2Act_mul, mul_inv_cancel, pgl2Act_one,
            hspT'.2.2]
      rw [← hmul_eq, inv_mul_cancel_left]
  -- Step 3: Substitute `inner_cliqueChartVec`, partition by `relMap`.
  have hsum_pairs : ∑ T ∈ orderedTriples S, ∑ T' ∈ orderedTriples S,
        (∑ x : localSet K, cliqueChartVec S T x * cliqueChartVec S T' x) ^ 2 =
      (∑ g : PGL(Fin 2, K),
          ((Nat.descFactorial (r g) 5 : ℝ) + (Nat.descFactorial (r g) 4 : ℝ))) /
        (((S.card - 3 : ℕ) : ℝ) ^ 2) := by
    rw [← Finset.sum_product']
    have hrew : ∀ p ∈ orderedTriples S ×ˢ orderedTriples S,
        (∑ x : localSet K, cliqueChartVec S p.1 x * cliqueChartVec S p.2 x) ^ 2 =
          (((r (relMap p) - 3 : ℕ) : ℝ) / ((S.card - 3 : ℕ) : ℝ)) ^ 2 := by
      intro p hp
      have hm := Finset.mem_product.mp hp
      have hinner := inner_cliqueChartVec hq hA hm.1 hm.2
      simp only [relMap, dite_eq_left hm]; rw [hinner]
    rw [Finset.sum_congr rfl hrew,
      ← Finset.sum_fiberwise_of_maps_to (g := relMap) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
    have hfib_sum : ∀ g ∈ (Finset.univ : Finset (PGL(Fin 2, K))),
        ∑ p ∈ (orderedTriples S ×ˢ orderedTriples S).filter (fun p => relMap p = g),
          (((r (relMap p) - 3 : ℕ) : ℝ) / ((S.card - 3 : ℕ) : ℝ)) ^ 2 =
        ((Nat.descFactorial (r g) 5 : ℝ) + (Nat.descFactorial (r g) 4 : ℝ)) /
          (((S.card - 3 : ℕ) : ℝ) ^ 2) := by
      intro g _
      have hconst : ∀ p ∈ (orderedTriples S ×ˢ orderedTriples S).filter (fun p => relMap p = g),
          (((r (relMap p) - 3 : ℕ) : ℝ) / ((S.card - 3 : ℕ) : ℝ)) ^ 2 =
            (((r g - 3 : ℕ) : ℝ) / ((S.card - 3 : ℕ) : ℝ)) ^ 2 := by
        intro p hp; rw [(Finset.mem_filter.mp hp).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, hfiber g, nsmul_eq_mul, div_pow]
      have hid : (Nat.descFactorial (r g) 3 : ℝ) * ((r g - 3 : ℕ) : ℝ) ^ 2 =
          (Nat.descFactorial (r g) 5 : ℝ) + (Nat.descFactorial (r g) 4 : ℝ) := by
        exact_mod_cast descFactorial_three_mul_sq (r g)
      rw [mul_div_assoc', hid]
    rw [Finset.sum_congr rfl hfib_sum, ← Finset.sum_div]
  rw [htr_sq, hsum_pairs, hTcard]
  field_simp [hDpos, show (Nat.descFactorial S.card 3 : ℝ) ≠ 0 by rwa [← hTcard]]
  rfl

/-- Quantitative frame bound (`lem:frame`): given the `k`-rich projectivities
bound with constant `C ≥ 0` for `S = A ∪ {∞}` (`n = |S| ≥ 6`),
`τ(F²) ≤ 36 * C * (q / n^2) * (1 + log n)`. -/
theorem tau_cliqueFrame_sq_le {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Fintype (PGL(Fin 2, K))]
    (hq : Fintype.card K % 4 = 1) {A : Finset K} (hA : (paleyGraph K hq).IsClique (A : Set K))
    (hcard : 6 ≤ (insert none (A.image some)).card) (hD : 0 < (localSet K).card)
    {C : ℝ} (hC : 0 ≤ C)
    (hrich : ∀ k : ℕ, 3 ≤ k → k ≤ (insert none (A.image some)).card →
      (((Finset.univ.filter (fun g : PGL(Fin 2, K) =>
          k ≤ (insert none (A.image some) ∩
            (insert none (A.image some)).image (pgl2Act g)).card)).card : ℝ)) ≤
        C * ((insert none (A.image some)).card : ℝ) ^ 6 / (k : ℝ) ^ 5) :
    let S := insert none (A.image some)
    ((cliqueFrame S * cliqueFrame S).trace / ((localSet K).card : ℝ)) ≤
      36 * C * ((Fintype.card K : ℝ) / ((S.card : ℝ) ^ 2)) *
        (1 + Real.log (S.card : ℝ)) := by
  classical
  dsimp only
  let S := insert none (A.image some)
  let n := S.card
  let r : PGL(Fin 2, K) → ℕ := fun g => (S ∩ S.image (pgl2Act g)).card
  have hn6 : 6 ≤ n := hcard
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hrmom := sum_descFactorial_four_five_le (r := r) (n := n) hC (by omega)
    (fun g => Finset.card_le_card Finset.inter_subset_left) hrich
  have hE_sum : (∑ g : PGL(Fin 2, K),
        ((Nat.descFactorial (r g) 5 : ℝ) + (Nat.descFactorial (r g) 4 : ℝ))) ≤
      9 * C * (n : ℝ) ^ 6 * (1 + Real.log (n : ℝ)) := by
    rw [Finset.sum_add_distrib]
    have hlog_nonneg : 0 ≤ Real.log (n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hCn6 : 0 ≤ C * (n : ℝ) ^ 6 := by positivity
    nlinarith [hrmom.1, hrmom.2]
  have hN_le : ((localSet K).card : ℝ) ≤ (Fintype.card K : ℝ) / 4 := by
    have h4 := four_mul_card_localSet hq
    have h4R : 4 * ((localSet K).card : ℝ) ≤ (Fintype.card K : ℝ) := by
      exact_mod_cast (by omega : 4 * (localSet K).card ≤ Fintype.card K)
    linarith
  have hden_ge : (n : ℝ) ^ 8 / 16 ≤
      ((Nat.descFactorial n 3 : ℝ) ^ 2) * (((n - 3 : ℕ) : ℝ) ^ 2) := by
    have h4 : (n : ℝ) ^ 4 ≤ 4 * ((Nat.descFactorial n 3 : ℝ) * ((n - 3 : ℕ) : ℝ)) := by
      have hdesc : (Nat.descFactorial n 3 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
        have hnat : Nat.descFactorial n 3 = n * (n - 1) * (n - 2) := by
          simp [Nat.descFactorial_succ, mul_assoc]; ring
        rw [hnat]
        have h1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
        have h2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega : 2 ≤ n)]; norm_num
        push_cast [h1, h2]; ring
      have h3 : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by
        rw [Nat.cast_sub (by omega : 3 ≤ n)]; norm_num
      rw [hdesc, h3]
      have hnR : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn6
      have hpoly : 0 ≤ 3 * (n : ℝ) ^ 3 - 24 * (n : ℝ) ^ 2 + 44 * (n : ℝ) - 24 := by
        have hq1 : 8 ≤ 3 * (n : ℝ) ^ 2 - 24 * (n : ℝ) + 44 := by nlinarith
        nlinarith
      nlinarith
    have hsq := pow_le_pow_left₀ (by positivity) h4 2
    nlinarith
  have hden_pos : 0 < ((Nat.descFactorial n 3 : ℝ) ^ 2) * (((n - 3 : ℕ) : ℝ) ^ 2) := by
    have : 0 < (n : ℝ) ^ 8 / 16 := by positivity
    linarith
  rw [tau_cliqueFrame_sq_eq hq hA (by omega) hD]
  have hnum_le : ((localSet K).card : ℝ) *
        (∑ g : PGL(Fin 2, K),
          ((Nat.descFactorial (r g) 5 : ℝ) + (Nat.descFactorial (r g) 4 : ℝ))) ≤
      ((Fintype.card K : ℝ) / 4) * (9 * C * (n : ℝ) ^ 6 * (1 + Real.log (n : ℝ))) := by
    refine mul_le_mul hN_le hE_sum ?_ (by positivity)
    exact Finset.sum_nonneg (fun _ _ => by positivity)
  have hdiv_le : ((localSet K).card : ℝ) *
        (∑ g : PGL(Fin 2, K),
          ((Nat.descFactorial (r g) 5 : ℝ) + (Nat.descFactorial (r g) 4 : ℝ))) /
        (((Nat.descFactorial n 3 : ℝ) ^ 2) * (((n - 3 : ℕ) : ℝ) ^ 2)) ≤
      (((Fintype.card K : ℝ) / 4) * (9 * C * (n : ℝ) ^ 6 * (1 + Real.log (n : ℝ)))) /
        ((n : ℝ) ^ 8 / 16) := by
    calc _ ≤ (((Fintype.card K : ℝ) / 4) * (9 * C * (n : ℝ) ^ 6 * (1 + Real.log (n : ℝ)))) /
            (((Nat.descFactorial n 3 : ℝ) ^ 2) * (((n - 3 : ℕ) : ℝ) ^ 2)) :=
          div_le_div_of_nonneg_right hnum_le (le_of_lt hden_pos)
      _ ≤ _ := by
          refine div_le_div_of_nonneg_left ?_ (by positivity) hden_ge
          have hlog_nonneg : 0 ≤ Real.log (n : ℝ) :=
            Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
          positivity
  have hsimp : (((Fintype.card K : ℝ) / 4) * (9 * C * (n : ℝ) ^ 6 * (1 + Real.log (n : ℝ)))) /
        ((n : ℝ) ^ 8 / 16) =
      36 * C * ((Fintype.card K : ℝ) / (n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) := by
    field_simp [ne_of_gt hn_pos]
    ring
  rwa [hsimp] at hdiv_le

end CliqueFrame

end Paley.Spectral

end
