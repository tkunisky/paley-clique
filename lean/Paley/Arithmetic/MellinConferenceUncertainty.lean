/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinByConference
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite discrepancies in a conference identity

A function with small support whose transform is almost constant is zero.
On the torus a quadratic character term may also be removed.
The bounds are uniform in the coefficient values.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinByConference

open Finset

noncomputable section

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {R : Type*} [Field R]

local notation "q" => Fintype.card K

theorem H_sub (b : R) (F G : K → R) : H b (F - G) = H b F - H b G := by
  rw [eq_sub_iff_add_eq, ← H_add, sub_add_cancel]

theorem chi_norm_le (x : K) : ‖chi ℂ x‖ ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  rcases quadraticChar_dichotomy hx with h | h <;> simp [chi, h]

omit [Field K] [DecidableEq K] in
theorem sum_bound (F : K → ℂ) (S : Finset K) (hs : ∀ x ∉ S, F x = 0)
    {M : ℝ} (hm : ∀ x, ‖F x‖ ≤ M) : ‖∑ x, F x‖ ≤ S.card * M := by
  rw [← sum_subset (subset_univ S) (fun x _ h => hs x h)]
  exact (norm_sum_le _ _).trans ((sum_le_sum (fun x _ => hm x)).trans_eq (by
    rw [sum_const, nsmul_eq_mul]))

theorem H_bound (b : ℂ) (F : K → ℂ) (S : Finset K) (hs : ∀ x ∉ S, F x = 0)
    {M : ℝ} (hm : ∀ x, ‖F x‖ ≤ M) (t : K) : ‖H b F t‖ ≤ ‖b‖ * (S.card * M) := by
  rw [H, norm_mul, norm_neg]
  gcongr
  apply sum_bound _ S (fun x hx => by simp [hs x hx])
  intro x
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (chi_norm_le _)).trans (hm x)

omit [Field K] [DecidableEq K] in
theorem norm_sq_card {b : ℂ} (hb : b ^ 2 * q = 1) : ‖b‖ ^ 2 * q = 1 := by
  simpa [norm_mul, norm_pow] using congrArg norm hb

/-- No lower bound on the norm of a nonzero entry is needed. -/
theorem uncertainty (hq : q % 4 = 1) {b : ℂ} (hb : b ^ 2 * q = 1)
    (F : K → ℂ) (S T : Finset K) (c : ℂ) (hs : ∀ x ∉ S, F x = 0)
    (ht : ∀ x ∉ T, H b F x = c)
    (hsize : (2 * T.card + 1) * (S.card + 1) < q) : F = 0 := by
  obtain ⟨x, _, hm⟩ := univ.exists_max_image (fun y => ‖F y‖) univ_nonempty
  have hmax (z : K) : ‖F z‖ ≤ ‖F x‖ := hm z (mem_univ z)
  have hbnd := H_bound b F S hs hmax
  have hT : T.card < q := by nlinarith
  obtain ⟨y, _, hy⟩ := exists_mem_notMem_of_card_lt_card
    (show T.card < (univ : Finset K).card by simpa)
  have hc := hbnd y
  rw [ht y hy] at hc
  have hg := H_bound b (H b F - fun _ => c) T
    (fun z hz => sub_eq_zero.mpr (ht z hz)) (fun z =>
      (norm_sub_le (H b F z) c).trans (add_le_add (hbnd z) hc)) x
  rw [H_sub, H_const hq, sub_zero, H_H hq hb] at hg
  have hh := norm_le_norm_sub_add (F x) (b ^ 2 * ∑ z, F z)
  rw [norm_mul, norm_pow] at hh
  have he := hh.trans (add_le_add hg (mul_le_mul_of_nonneg_left (sum_bound F S hs hmax)
    (sq_nonneg ‖b‖)))
  have h0 : ‖F x‖ = 0 := by
    by_contra hn
    have hp := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)
    have hq' : ((2 : ℝ) * T.card + 1) * (S.card + 1 : ℝ) < q := by exact_mod_cast hsize
    have hb' : 0 < ‖b‖ ^ 2 := by
      have := norm_sq_card hb
      exact lt_of_le_of_ne (sq_nonneg _) fun e => by rw [← e, zero_mul] at this; norm_num at this
    have he' : (2 * (T.card : ℝ) + 1) * S.card < q := by linarith
    have hl := mul_lt_mul_of_pos_left he' (mul_pos hb' hp)
    nlinarith [congrArg (· * ‖F x‖) (norm_sq_card hb)]
  funext z
  exact norm_le_zero_iff.mp ((hmax z).trans h0.le)


/-- Subtract a spike at zero to absorb a quadratic character term. -/
theorem uncertainty_torus (hq : q % 4 = 1) {b : ℂ} (hb : b ^ 2 * q = 1)
    (F : K → ℂ) (S T : Finset K) (a d : ℂ)
    (hs : ∀ x ∉ S, x ≠ 0 → F x = 0)
    (ht : ∀ x ∉ T, x ≠ 0 → H b F x = a + chi ℂ x * d)
    (hsize : (2 * T.card + 3) * (S.card + 2) < q) :
    ∀ x, x ≠ 0 → F x = 0 := by
  have hn : b ≠ 0 := by rintro rfl; simp at hb
  have he : F + spike 0 (d / b) = 0 := by
    apply uncertainty hq hb _ (insert 0 S) (insert 0 T) a
    · intro x hx
      simp only [mem_insert, not_or] at hx
      simp [spike, hx.1, hs x hx.2 hx.1]
    · intro x hx
      simp only [mem_insert, not_or] at hx
      rw [H_add, Pi.add_apply, H_spike, sub_zero, ht x hx.2 hx.1]
      field_simp
      ring
    · refine lt_of_le_of_lt (Nat.mul_le_mul ?_ ?_) hsize
      · have := card_insert_le 0 T
        omega
      · have := card_insert_le 0 S
        omega
  intro x hx
  simpa [spike, hx] using congrFun he x

/-- A generic forward identity and a generic reverse identity imply the full one. -/
theorem H_extend (hq : q % 4 = 1) {b : ℂ} (hb : b ^ 2 * q = 1)
    (F G : K → ℂ) (S T : Finset K) (a d : ℂ)
    (hs : ∀ x ∉ S, H b F x = G x + a) (ht : ∀ x ∉ T, H b G x = F x + d)
    (hsize : (2 * T.card + 1) * (S.card + 1) < q) :
    H b F = G + fun _ => a := by
  apply sub_eq_zero.mp
  refine uncertainty hq hb _ S T (-(b ^ 2 * ∑ x, F x) - d) (fun x hx =>
    sub_eq_zero.mpr (hs x hx)) ?_ hsize
  intro x hx
  rw [H_sub, H_add, H_const hq, add_zero, Pi.sub_apply, H_H hq hb, ht x hx]
  ring

theorem H_reverse (hq : q % 4 = 1) {b : R} (hb : b ^ 2 * q = 1) (F G : K → R)
    (a : R) (he : H b F = G + fun _ => a) :
    H b G = F + fun _ => -(b ^ 2 * ∑ x, F x) := by
  have hh := congrArg (H b) he
  rw [H_add, H_const hq, add_zero] at hh
  rw [← hh]
  funext t
  rw [H_H hq hb, Pi.add_apply, sub_eq_add_neg]

theorem map_H {S : Type*} [Field S] (ι : R →+* S) (b : R) (F : K → R) (x : K) :
    ι (H b F x) = H (ι b) (ι ∘ F) x := by
  simp [H, chi, map_sum]

/-- The extension argument also works in the algebraic closure of the coefficient field. -/
theorem H_extend_map (ι : R →+* ℂ) (hq : q % 4 = 1) {b : R} (hb : b ^ 2 * q = 1)
    (F G : K → R) (S T : Finset K) (a d : R)
    (hs : ∀ x ∉ S, H b F x = G x + a) (ht : ∀ x ∉ T, H b G x = F x + d)
    (hsize : (2 * T.card + 1) * (S.card + 1) < q) :
    H b F = G + fun _ => a := by
  have hi : ι b ^ 2 * q = 1 := by simpa using congrArg ι hb
  have he := H_extend hq hi (ι ∘ F) (ι ∘ G) S T (ι a) (ι d)
    (fun x hx => by rw [← map_H, hs x hx, map_add, Function.comp_apply])
    (fun x hx => by rw [← map_H, ht x hx, map_add, Function.comp_apply]) hsize
  funext x
  apply ι.injective
  rw [map_H, he, Pi.add_apply, Pi.add_apply, Function.comp_apply, map_add]



/-- Jacobi convolution with the same normalization as H. -/
def J (b : R) (F : K → R) := H b (mask 0 F 0)

theorem J_sub (b : R) (F G : K → R) : J b (F - G) = J b F - J b G := by
  have e : mask 0 (F - G) 0 = mask 0 F 0 - mask 0 G 0 := by
    funext x
    simp [mul_sub]
  rw [J, e, H_sub]
  rfl

theorem J_shift (hq : q % 4 = 1) (b : R) (F : K → R) (c : R) {x : K} (hx : x ≠ 0) :
    J b (F + fun _ => c) x = J b F x + b * c := H_mask_shift hq b F c hx

theorem J_extend (ι : R →+* ℂ) (hq : q % 4 = 1) {b : R} (hb : b ^ 2 * q = 1)
    (F G : K → R) (S T : Finset K) (a d : R)
    (hs : ∀ x ∉ S, x ≠ 0 → F x = G x)
    (ht : ∀ x ∉ T, x ≠ 0 → J b F x - J b G x = a + chi R x * d)
    (hsize : (2 * T.card + 3) * (S.card + 2) < q) :
    ∀ x, x ≠ 0 → F x = G x := by
  have hi : ι b ^ 2 * q = 1 := by simpa using congrArg ι hb
  have he : ∀ x, x ≠ 0 → (ι ∘ mask 0 (F - G) 0) x = 0 := by
    refine uncertainty_torus hq hi _ S T (ι a) (ι d) ?_ ?_ hsize
    · intro x hx hn
      simp [hs x hx hn]
    · intro x hx hn
      rw [← map_H]
      change ι (J b (F - G) x) = _
      rw [J_sub, Pi.sub_apply, ht x hx hn, map_add, map_mul, chi, map_intCast]
      rfl
  intro x hx
  have hc : chi R x ≠ 0 := by
    intro h
    have hi' := chi_sq (R := R) hx
    rw [h] at hi'
    simp at hi'
  have h := ι.injective ((he x hx).trans (map_zero ι).symm)
  simpa [hc, sub_eq_zero] using h

/-- To extend the corrected signed sum, test the generic equality again after J. -/
theorem C_extend (ι : R →+* ℂ) (hq : q % 4 = 1) {b : R} (hb : b ^ 2 * q = 1)
    (F G : K → R) (S T : Finset K) (c a d : R)
    (hs : ∀ x ∉ S, x ≠ 0 → C b F x = G x + c)
    (ht : ∀ x ∉ T, x ≠ 0 → J b (C b F) x - J b G x = a + chi R x * d)
    (hsize : (2 * T.card + 3) * (S.card + 2) < q) :
    ∀ x, x ≠ 0 → C b F x = G x + c := by
  refine J_extend ι hq hb (C b F) (G + fun _ => c) S T (a - b * c) d hs ?_ hsize
  intro x hx hn
  rw [J_shift hq b G c hn, ← sub_sub, ht x hx hn]
  ring


end

end Paley.Arithmetic.MellinByConference
