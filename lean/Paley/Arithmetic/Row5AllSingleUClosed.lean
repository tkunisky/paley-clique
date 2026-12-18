/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.Row5ResidualSingleMellin
public import Paley.Arithmetic.WeilQuadraticPolyBound
import Mathlib.Tactic

/-!
# Single-`U` gaps in Row 5 via Weil's bound

This module extends `Row5ResidualSingleMellinPush`. Everything here is unconditional and holds
over every finite field with `q ≡ 1 (mod 4)`; the only arithmetic input is Weil's bound for
quadratic character sums of polynomials (`WeilQuadraticPolyBound`), which holds in every odd
characteristic. Nothing uses that `q` is prime, so no statement here distinguishes `p` from `p²`:
these are cancellation bounds for single words of the trace expansion, not clique bounds.

* Section 1 (`L²` traces). With `D(t) = ∑ₓ M(t x, x)` and a convolution `C_h` of operator norm
 `β`, Cauchy–Schwarz gives `|Tr(C_h M)| ≤ β (∑_t D(t)²)^{1/2}`. If `|D(t)| ≤ B` off a set `Bad`
 and `|D(t)| ≤ √q` on it, then `|τ(E_{a,b} g)| ≤ √(B² + |Bad|) (a + 1)(b + 1) √q / (q - 1)`
 (`abs_openPathNormTrace_mellin_gap_le_of_exceptional`), and likewise with a second Mellin
 letter at the end (`abs_openPathNormTrace_mellin_gap_mellin_le_of_exceptional`).
* Sections 2–5 (non-squares). For the Klein gap `[d₀^{b₀} d₁^{b₁}, U, d₀^{c₀} d₁^{c₁}, R_π]`
 with `R_π x = N(x) / D(x)`, the diagonal entries off `x = 1` are `q^{-1/2} χ(P_t(x))` with
 `P_t = (t X)^{b₀} (1 - t X)^{b₁} (t X D - N) D (N D)^{c₀} ((D - N) D)^{c₁}`
 (`gapPath_diag_eq_gapPoly`). `P_t` is not a constant times a square as soon as it has a
 squarefree factor of positive degree coprime to the rest (`mul_ne_C_mul_sq`). This holds for
 all six `π` and all masks, except the triples `(1, d₀, 1)`, `(d₀, 1, 1)` and the zero triples
 `(1, 1, 1)`, `(d₀, d₀, 1)`, as soon as `t ∉ {1, -1, 4, 1/4}`: the witness factor is
 `t X² - 1` (`R_j`), `(t + 1) X - 1` (`R_r`), `t X (1 - X) - 1` (`R_j R_r`),
 `t X² - X + 1` (`R_r R_j`), `t X - (t + 1)` (`R_x`), and `1 - t X` or `1 - X` (`π = 1`).
* Sections 6–7 (diagonal sums). Weil's bound with `deg P_t ≤ 9` gives `|D(t)| ≤ 8 + 3 / √q`
 for those `t` (`abs_diagSum_gapPath_le_of_nonDegenerate`); the zero triples have `D = 0`.
 Mask lists `h₁ U h₂ [R_π]` change `D(t)` by at most `4 / √q`, so every non-degenerate
 single-`U` gap has `|D(t)| ≤ 12` off `{1, -1, 4, 1/4}`
 (`abs_diagSum_le_of_nonDegenerateSingleUGap`) and `|D(t)| ≤ √q` everywhere.
* Section 8 (traces). `|τ(E_{a,b} g)| ≤ 17 (a + 1)(b + 1) / √q` and
 `|τ(E_{a,b} g E_{c,d})| ≤ 17 (a + 1)(b + 1)(c + 1)(d + 1) / √q` for every non-degenerate
 single-`U` gap `g`. In particular `|τ([E_{1,0}, d₁, U, R_j])| ≤ 34 / √q` and
 `|τ([E_{1,0}, d₁, U, R_j, E_{1,0}])| ≤ 68 / √q` (`abs_openPathNormTrace_E10_d1_U_Rj_le`,
 `abs_openPathNormTrace_E10_d1_U_Rj_E10_le`).
* Section 9 (classification). `openWordCancellationOn_of_exceptional_diag` turns an
 exceptional-set diagonal bound into `thm:open` on all rotations of `E_{a,b} g` and
 `E_{a,b} g E_{c,d}`. `IsSingleUClosedShape` is that family for the non-degenerate single-`U`
 gaps; it contains the mask-list family of the earlier module. `thm:open` holds on it with no
 hypothesis (`openWordCancellationOn_singleUClosedShape`). The post-single-`U` residual
 family is the ultra-residual family minus these shapes.
* Section 10 (witnesses). `[E_{1,0}, d₁, U, R_j]` and `[E_{1,0}, d₁, U, R_j, E_{1,0}]` were
 ultra-residual and are now closed (`openWitnesses_closed`), so the family strictly shrinks.
 `[E_{1,0}, d₁, U, R_j, E_{1,0}, U]`, with two conference steps, is still residual
 (`isPostSingleUResidual_postWitnessPath`).
* Section 11. The literal frozen Row 5 conjunction
 `c_* ≤ √(4 · 0.35330 / 3) ∧ √(4 · 0.35330 / 3) < 0.68634297` from `lem:marginal` and
 `thm:open` on the post-single-`U` residual family
 (`cliqueBound_c68634297_of_marginal_and_postSingleUResidual`, with a decimal form).

What this module does not do.
* It does not treat the degenerate triples `(1, d₀, 1)` and `(d₀, 1, 1)`, whose polynomial is a
 constant times a square, so `D(t)` has size `√q` for every `t ≠ 1`.
* The exceptional set `{1, -1, 4, 1/4}` is taken uniformly in `π`; each `π` needs only one of
 these values excluded. The degree bound `9` is crude (after removing squares the degree is at
 most `5`), so the constants `12` and `17` are not sharp.
* A closed shape here has the gap in the literal mask-list form `h₁ U h₂` or `h₁ U h₂ R_π`, up to
 rotation of the whole word. The module does not prove any description of what remains in the
 post-single-`U` residual family beyond the witness above.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.Arithmetic.Row5AllSingleUClosed

open Polynomial
open Paley.FreeProb Paley.Arithmetic.Row5ExactFrozen Paley.Arithmetic.Row5ResidualSingleMellin
open AppendixAAdmissible AppendixAMellinStep AppendixAMellinMulti

section Arithmetic

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-! ## Section 1: the `L²` trace bound -/

section L2

/-- The diagonal sum `D(t) = ∑ₓ M(t x, x)` of a matrix on the torus. -/
def diagSum (M : Matrix Kˣ Kˣ ℝ) (t : Kˣ) : ℝ := ∑ x, M (t * x) x

/-- A convolution with operator norm at most `β` has kernel of `ℓ²` norm at most `β`. -/
theorem sum_sq_le_of_matOpNormLe {h : Kˣ → ℝ} {β : ℝ}
    (hB : Quartet.matOpNormLe (convMat h) β) : ∑ t, h t ^ 2 ≤ β ^ 2 := by
  set v := Matrix.mulVec (convMat h) (Pi.single 1 1)
  have hv (t : Kˣ) : v t = h t⁻¹ := by
    simp [v]
  have hvv : dotProduct v v ≤ β ^ 2 := by
    simpa [v] using hB.2 (Pi.single 1 1)
  have he : ∑ t, h t ^ 2 = dotProduct v v := by
    simp only [dotProduct, hv, ← sq]
    exact Fintype.sum_equiv (Equiv.inv Kˣ) _ _ fun _ ↦ by simp
  rw [he]
  exact hvv

/-- **Cauchy–Schwarz for convolution traces**:
`|Tr(C_h M)| ≤ β (∑_t D(t)²)^{1/2}` when `‖C_h‖ ≤ β`. -/
theorem abs_trace_convMat_mul_le_l2 (h : Kˣ → ℝ) (M : Matrix Kˣ Kˣ ℝ) {β : ℝ}
    (hop : Quartet.matOpNormLe (convMat h) β) :
    |(convMat h * M).trace| ≤ β * Real.sqrt (∑ t, diagSum M t ^ 2) := by
  rw [trace_convMat_mul_eq]
  have hc := Quartet.abs_dotProduct_le_sqrt h (diagSum M)
  have h1 : dotProduct h (diagSum M) = ∑ t, h t * ∑ x, M (t * x) x := rfl
  have h2 : dotProduct h h = ∑ t, h t ^ 2 := by simp [dotProduct, sq]
  have h3 : dotProduct (diagSum M) (diagSum M) = ∑ t, diagSum M t ^ 2 := by
    simp [dotProduct, sq]
  rw [h1, h2, h3] at hc
  refine hc.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  exact (Real.sqrt_le_sqrt (sum_sq_le_of_matOpNormLe hop)).trans_eq (Real.sqrt_sq hop.1)

/-- Diagonal sums bounded by `B` off an exceptional set, and by `√q` on it, have
`∑_t D(t)² ≤ (B² + |Bad|) q`. -/
theorem sum_sq_le_of_exceptional (hq : Fintype.card K % 4 = 1) {D : Kˣ → ℝ} {B : ℝ}
    (Bad : Finset Kˣ) (hB : ∀ t, t ∉ Bad → |D t| ≤ B)
    (htriv : ∀ t, |D t| ≤ Real.sqrt (Fintype.card K)) :
    ∑ t, D t ^ 2 ≤ (B ^ 2 + Bad.card) * Fintype.card K := by
  have hq0 : (0 : ℝ) ≤ Fintype.card K := Nat.cast_nonneg _
  have hpt (t : Kˣ) : D t ^ 2 ≤ B ^ 2 + (if t ∈ Bad then (Fintype.card K : ℝ) else 0) := by
    by_cases ht : t ∈ Bad
    · simp only [ht, ↓reduceIte]
      have h := pow_le_pow_left₀ (abs_nonneg _) (htriv t) 2
      rw [sq_abs, Real.sq_sqrt hq0] at h
      nlinarith [sq_nonneg B]
    · simp only [ht, ↓reduceIte, add_zero]
      have h := pow_le_pow_left₀ (abs_nonneg _) (hB t ht) 2
      rwa [sq_abs] at h
  have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => hpt t
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    Finset.filter_mem_eq_inter, Finset.univ_inter, card_units_real hq] at hsum
  nlinarith [sq_nonneg B]

theorem sqrt_mul_card_div (hq : Fintype.card K % 4 = 1) (A β : ℝ) (hA : 0 ≤ A) :
    β * Real.sqrt (A * Fintype.card K) / (Fintype.card Kˣ : ℝ) =
      Real.sqrt A * β * Real.sqrt (Fintype.card K) / ((Fintype.card K : ℝ) - 1) := by
  rw [card_units_real hq, Real.sqrt_mul hA]
  ring

/-- **The `L²` bound for one Mellin letter**: if `|D(t)| ≤ B` off `Bad` and `|D(t)| ≤ √q`
everywhere, then `|τ(E_{a,b} g)| ≤ √(B² + |Bad|) (a + 1)(b + 1) √q / (q - 1)`. -/
theorem abs_openPathNormTrace_mellin_gap_le_of_exceptional (hq : Fintype.card K % 4 = 1)
    (a b : ℕ) (g : OpenPath) {B : ℝ} (Bad : Finset Kˣ)
    (hB : ∀ t, t ∉ Bad → |diagSum (evalOpenPath K hq g) t| ≤ B)
    (htriv : ∀ t, |diagSum (evalOpenPath K hq g) t| ≤ Real.sqrt (Fintype.card K)) :
    |openPathNormTrace K hq (.mellin a b :: g)| ≤
      Real.sqrt (B ^ 2 + Bad.card) * ((a : ℝ) + 1) * ((b : ℝ) + 1) *
        Real.sqrt (Fintype.card K) / ((Fintype.card K : ℝ) - 1) := by
  have hop := matOpNormLe_mellinOp_uncond hq a b
  rw [mellinOp_eq_convMat_mellinKernel] at hop
  have hn := card_units_real_pos (K := K)
  rw [openPathNormTrace]
  simp only [evalOpenPath, evalOpenLetter]
  rw [mellinOp_eq_convMat_mellinKernel, abs_div, abs_of_pos hn]
  have hA : 0 ≤ B ^ 2 + (Bad.card : ℝ) := by positivity
  have hs := sum_sq_le_of_exceptional hq Bad hB htriv
  calc |(convMat (AppendixASheaf.mellinKernel K hq a b) * evalOpenPath K hq g).trace| /
        (Fintype.card Kˣ : ℝ)
      ≤ ((a : ℝ) + 1) * ((b : ℝ) + 1) *
          Real.sqrt ((B ^ 2 + Bad.card) * Fintype.card K) / (Fintype.card Kˣ : ℝ) := by
        refine div_le_div_of_nonneg_right ((abs_trace_convMat_mul_le_l2 _ _ hop).trans ?_)
          hn.le
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs) hop.1
    _ = _ := by
        rw [sqrt_mul_card_div hq _ _ hA]
        ring

/-- **The `L²` bound for two Mellin letters**, by cyclicity:
`|τ(E_{a,b} g E_{c,d})| ≤ √(B² + |Bad|) (a + 1)(b + 1)(c + 1)(d + 1) √q / (q - 1)`. -/
theorem abs_openPathNormTrace_mellin_gap_mellin_le_of_exceptional
    (hq : Fintype.card K % 4 = 1) (a b c d : ℕ) (g : OpenPath) {B : ℝ} (Bad : Finset Kˣ)
    (hB : ∀ t, t ∉ Bad → |diagSum (evalOpenPath K hq g) t| ≤ B)
    (htriv : ∀ t, |diagSum (evalOpenPath K hq g) t| ≤ Real.sqrt (Fintype.card K)) :
    |openPathNormTrace K hq (.mellin a b :: (g ++ [.mellin c d]))| ≤
      Real.sqrt (B ^ 2 + Bad.card) * ((a : ℝ) + 1) * ((b : ℝ) + 1) * ((c : ℝ) + 1) *
        ((d : ℝ) + 1) * Real.sqrt (Fintype.card K) / ((Fintype.card K : ℝ) - 1) := by
  obtain ⟨h, he, hop⟩ := exists_convMat_mellin_mul hq a b c d
  have htr : (evalOpenPath K hq (.mellin a b :: (g ++ [.mellin c d]))).trace =
      (convMat h * evalOpenPath K hq g).trace := by
    rw [show (.mellin a b :: (g ++ [.mellin c d]) : OpenPath) =
      [.mellin a b] ++ g ++ [.mellin c d] by simp]
    rw [evalOpenPath_append, evalOpenPath_append, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    simp only [evalOpenPath, evalOpenLetter, Matrix.mul_one]
    rw [he]
  have hn := card_units_real_pos (K := K)
  rw [openPathNormTrace, htr, abs_div, abs_of_pos hn]
  have hA : 0 ≤ B ^ 2 + (Bad.card : ℝ) := by positivity
  have hs := sum_sq_le_of_exceptional hq Bad hB htriv
  calc |(convMat h * evalOpenPath K hq g).trace| / (Fintype.card Kˣ : ℝ)
      ≤ ((((c : ℝ) + 1) * ((d : ℝ) + 1)) * (((a : ℝ) + 1) * ((b : ℝ) + 1))) *
          Real.sqrt ((B ^ 2 + Bad.card) * Fintype.card K) / (Fintype.card Kˣ : ℝ) := by
        refine div_le_div_of_nonneg_right ((abs_trace_convMat_mul_le_l2 _ _ hop).trans ?_)
          hn.le
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs) hop.1
    _ = _ := by
        rw [sqrt_mul_card_div hq _ _ hA]
        ring

end L2


/-! ## Section 2: non-squares -/

section NonSquare

omit [Fintype K] [DecidableEq K]

/-- `f` when `b` holds, else `1`. -/
def optFactor (b : Bool) (f : K[X]) : K[X] := if b then f else 1

theorem isCoprime_optFactor {Q f : K[X]} (b : Bool) (h : IsCoprime Q f) :
    IsCoprime Q (optFactor b f) := by
  cases b
  · exact isCoprime_one_right
  · exact h

theorem isCoprime_C {Q : K[X]} {a : K} (ha : a ≠ 0) : IsCoprime Q (C a) :=
  ⟨0, C a⁻¹, by rw [zero_mul, zero_add, ← C_mul, inv_mul_cancel₀ ha, C_1]⟩

theorem isCoprime_X_sub_C {Q : K[X]} {r : K} (h : Q.eval r ≠ 0) : IsCoprime Q (X - C r) :=
  ((irreducible_X_sub_C r).coprime_iff_not_dvd.mpr fun hd => h (dvd_iff_isRoot.mp hd)).symm

/-- A linear factor `a (X - r)` is coprime to `Q` when `Q(r) ≠ 0`. -/
theorem isCoprime_of_eq_linear {Q ℓ : K[X]} {a r : K} (ha : a ≠ 0) (hℓ : ℓ = C a * (X - C r))
    (h : Q.eval r ≠ 0) : IsCoprime Q ℓ :=
  hℓ ▸ (isCoprime_C ha).mul_right (isCoprime_X_sub_C h)

theorem isCoprime_X {Q : K[X]} (h : Q.eval 0 ≠ 0) : IsCoprime Q X :=
  isCoprime_of_eq_linear one_ne_zero (by simp) h

theorem isCoprime_one_sub_X {Q : K[X]} (h : Q.eval 1 ≠ 0) : IsCoprime Q (1 - X) :=
  isCoprime_of_eq_linear (neg_ne_zero.mpr one_ne_zero) (by simp) h

theorem isCoprime_X_sub_one {Q : K[X]} (h : Q.eval 1 ≠ 0) : IsCoprime Q (X - 1) :=
  isCoprime_of_eq_linear one_ne_zero (by simp) h

theorem isCoprime_C_mul_X {Q : K[X]} {t : K} (ht : t ≠ 0) (h : Q.eval 0 ≠ 0) :
    IsCoprime Q (C t * X) :=
  isCoprime_of_eq_linear ht (by simp) h

theorem isCoprime_one_sub_C_mul_X {Q : K[X]} {t : K} (ht : t ≠ 0) (h : Q.eval t⁻¹ ≠ 0) :
    IsCoprime Q (1 - C t * X) := by
  refine isCoprime_of_eq_linear (neg_ne_zero.mpr ht) ?_ h
  rw [mul_sub, ← C_mul, show -t * t⁻¹ = -1 by field_simp]
  simp only [C_neg, C_1]
  ring

/-- **Non-square criterion.** If `Q` is squarefree of positive degree and coprime to `L`, then
`Q L` is not a constant times a square: an irreducible factor of `Q` would divide `Q L` to an
even power, hence divide `Q` twice. -/
theorem mul_ne_C_mul_sq {Q L : K[X]} (hQ : Squarefree Q) (hdeg : 0 < Q.natDegree)
    (hcop : IsCoprime Q L) (c : K) (R : K[X]) : Q * L ≠ C c * R ^ 2 := by
  intro h
  have hQ0 : Q ≠ 0 := hQ.ne_zero
  have hQu : ¬ IsUnit Q := not_isUnit_of_natDegree_pos Q hdeg
  by_cases hc : c = 0
  · rw [hc, C_0, zero_mul, mul_eq_zero] at h
    rcases h with h | h
    · exact hQ0 h
    · rw [h] at hcop
      exact hQu (isCoprime_zero_right.mp hcop)
  obtain ⟨f, hf, hfQ⟩ := WfDvdMonoid.exists_irreducible_factor hQu hQ0
  have hfL : IsCoprime f L := hcop.of_isCoprime_of_dvd_left hfQ
  have hfR : f ∣ R := by
    have h1 : f ∣ C c * R ^ 2 := h ▸ dvd_mul_of_dvd_left hfQ L
    rcases hf.prime.dvd_or_dvd h1 with h2 | h2
    · exact absurd (isUnit_of_dvd_unit h2 (isUnit_C.mpr (Ne.isUnit hc))) hf.not_isUnit
    · exact hf.prime.dvd_of_dvd_pow h2
  have hff : f * f ∣ Q * L := by
    rw [h, sq]
    exact dvd_mul_of_dvd_right (mul_dvd_mul hfR hfR) _
  exact hf.not_isUnit (hQ f ((hfL.mul_left hfL).dvd_of_dvd_mul_right hff))

theorem squarefree_linear {a b : K} (ha : a ≠ 0) : Squarefree (C a * X + C b) :=
  (irreducible_of_degree_eq_one (degree_linear ha)).squarefree

/-- A quadratic with nonzero discriminant is separable, hence squarefree. -/
theorem squarefree_quadratic {a b c : K} (hΔ : b ^ 2 - 4 * a * c ≠ 0) :
    Squarefree (C a * X ^ 2 + C b * X + C c) := by
  refine Separable.squarefree ((separable_def' _).mpr ⟨C (-4 * a * (b ^ 2 - 4 * a * c)⁻¹),
    C ((b ^ 2 - 4 * a * c)⁻¹) * (C (2 * a) * X + C b), ?_⟩)
  have hd : derivative (C a * X ^ 2 + C b * X + C c) = C (2 * a) * X + C b := by
    simp only [derivative_add, derivative_C_mul_X_sq, derivative_C_mul_X, derivative_C,
      add_zero, C_mul, C_ofNat]
    ring
  rw [hd]
  have key : C (-4 * a * (b ^ 2 - 4 * a * c)⁻¹) * (C a * X ^ 2 + C b * X + C c) +
      C ((b ^ 2 - 4 * a * c)⁻¹) * (C (2 * a) * X + C b) * (C (2 * a) * X + C b) =
      C ((b ^ 2 - 4 * a * c)⁻¹ * (b ^ 2 - 4 * a * c)) := by
    simp only [C_mul, C_sub, C_pow, C_neg, C_ofNat]
    ring
  rw [key, inv_mul_cancel₀ hΔ, C_1]

end NonSquare

/-! ## Section 3: the polynomial of a Klein gap -/

section GapPoly

omit [Fintype K] [DecidableEq K]

/-- The polynomial `P_t` of the Klein gap `[d₀^{b₀} d₁^{b₁}, U, d₀^{c₀} d₁^{c₁}, R_π]`, where
`R_π` acts by `x ↦ N(x) / D(x)`:
`(t X)^{b₀} (1 - t X)^{b₁} (t X D - N) D (N D)^{c₀} ((D - N) D)^{c₁}`. -/
def gapPoly (b₀ b₁ c₀ c₁ : Bool) (N D : K[X]) (t : K) : K[X] :=
  optFactor b₀ (C t * X) * optFactor b₁ (1 - C t * X) * ((C t * X * D - N) * D) *
    optFactor c₀ (N * D) * optFactor c₁ ((D - N) * D)

/-- The cofactor of `t X D - N` in `gapPoly`. -/
def gapCofactor (b₀ b₁ c₀ c₁ : Bool) (N D : K[X]) (t : K) : K[X] :=
  optFactor b₀ (C t * X) * optFactor b₁ (1 - C t * X) * D * optFactor c₀ (N * D) *
    optFactor c₁ ((D - N) * D)

theorem gapPoly_eq (b₀ b₁ c₀ c₁ : Bool) (N D : K[X]) (t : K) :
    gapPoly b₀ b₁ c₀ c₁ N D t = (C t * X * D - N) * gapCofactor b₀ b₁ c₀ c₁ N D t := by
  unfold gapPoly gapCofactor
  ring

theorem natDegree_optFactor_le {b : Bool} {f : K[X]} {n : ℕ} (h : f.natDegree ≤ n) :
    (optFactor b f).natDegree ≤ n := by
  cases b
  · simp [optFactor]
  · exact h

theorem natDegree_gapPoly_le (b₀ b₁ c₀ c₁ : Bool) {N D : K[X]} (hN : N.natDegree ≤ 1)
    (hD : D.natDegree ≤ 1) (t : K) : (gapPoly b₀ b₁ c₀ c₁ N D t).natDegree ≤ 9 := by
  have h1 : (C t * X : K[X]).natDegree ≤ 1 := (natDegree_C_mul_le t X).trans natDegree_X_le
  have h2 : (1 - C t * X : K[X]).natDegree ≤ 1 :=
    natDegree_sub_le_of_le (natDegree_one.trans_le zero_le_one) h1
  have h3 : ((C t * X * D - N) * D).natDegree ≤ 3 :=
    natDegree_mul_le_of_le (natDegree_sub_le_of_le (natDegree_mul_le_of_le h1 hD)
      (hN.trans one_le_two)) hD
  have h4 : (N * D).natDegree ≤ 2 := natDegree_mul_le_of_le hN hD
  have h5 : ((D - N) * D).natDegree ≤ 2 :=
    natDegree_mul_le_of_le (natDegree_sub_le_of_le hD hN) hD
  unfold gapPoly
  exact natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_mul_le_of_le
    (natDegree_mul_le_of_le (natDegree_optFactor_le h1) (natDegree_optFactor_le h2)) h3)
    (natDegree_optFactor_le h4)) (natDegree_optFactor_le h5)

/-- **The non-square criterion for gap polynomials.** If `t X D - N = Q M` with `Q` squarefree
of positive degree, and `Q` is coprime to `M`, `N`, `D`, `D - N`, `t X` and `1 - t X`, then
`P_t` is not a constant times a square. -/
theorem gapPoly_ne_of_factor (b₀ b₁ c₀ c₁ : Bool) {N D Q M : K[X]} {t : K}
    (hmain : C t * X * D - N = Q * M) (hsq : Squarefree Q) (hdeg : 0 < Q.natDegree)
    (hM : IsCoprime Q M) (hN : IsCoprime Q N) (hD : IsCoprime Q D) (hDN : IsCoprime Q (D - N))
    (hX : IsCoprime Q (C t * X)) (hX' : IsCoprime Q (1 - C t * X)) (c : K) (R : K[X]) :
    gapPoly b₀ b₁ c₀ c₁ N D t ≠ C c * R ^ 2 := by
  rw [gapPoly_eq, hmain, mul_assoc]
  refine mul_ne_C_mul_sq hsq hdeg (hM.mul_right ?_) c R
  unfold gapCofactor
  exact ((((isCoprime_optFactor b₀ hX).mul_right (isCoprime_optFactor b₁ hX')).mul_right
    hD).mul_right (isCoprime_optFactor c₀ (hN.mul_right hD))).mul_right
    (isCoprime_optFactor c₁ (hDN.mul_right hD))

end GapPoly

/-! ## Section 4: the six mark permutations -/

section Mobius

omit [Fintype K] [DecidableEq K]

open Paley.Arithmetic.AppendixAS3

/-- `R_π` acts off `{0, 1, ∞}` by `x ↦ N(x) / D(x)`, with `N(x), D(x) ≠ 0`. -/
def HasMobius (π : Equiv.Perm (Fin 3)) (N D : K[X]) : Prop :=
  ∀ x : K, x ≠ 0 → x ≠ 1 → N.eval x ≠ 0 ∧ D.eval x ≠ 0 ∧
    Spectral.pgl2Act (Quartet.permPGL π) (some x) = some (N.eval x / D.eval x)

theorem hasMobius_one : HasMobius (K := K) 1 X 1 := fun x hx0 _ =>
  ⟨by simpa using hx0, by simp, by simp [pgl2Act_permPGL_one]⟩

theorem hasMobius_Rj : HasMobius (K := K) permRj 1 X := fun x hx0 _ =>
  ⟨by simp, by simpa using hx0, by simp [pgl2Act_permPGL_permRj hx0]⟩

theorem hasMobius_Rr : HasMobius (K := K) permRr (1 - X) 1 := fun x _ hx1 =>
  ⟨by simpa [sub_eq_zero] using hx1.symm, by simp, by simp [pgl2Act_permPGL_permRr]⟩

theorem hasMobius_RjRr : HasMobius (K := K) (permRj * permRr) 1 (1 - X) := fun x _ hx1 => by
  have h : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  refine ⟨by simp, by simpa using h, ?_⟩
  rw [pgl2Act_permPGL_mul, pgl2Act_permPGL_permRr, pgl2Act_permPGL_permRj h]
  simp

theorem hasMobius_RrRj : HasMobius (K := K) (permRr * permRj) (X - 1) X := fun x hx0 hx1 => by
  have h : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
  refine ⟨by simpa using h, by simpa using hx0, ?_⟩
  rw [pgl2Act_permPGL_mul, pgl2Act_permPGL_permRj hx0, pgl2Act_permPGL_permRr]
  simp only [eval_sub, eval_X, eval_one, Option.some.injEq]
  field_simp

theorem hasMobius_Rx : HasMobius (K := K) permRx X (X - 1) := fun x hx0 hx1 => by
  have h : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
  refine ⟨by simpa using hx0, by simpa using h, ?_⟩
  rw [pgl2Act_permRx hx0 hx1]
  simp only [eval_sub, eval_X, eval_one, Option.some.injEq]
  field_simp

/-- The six elements of `S_3`. -/
theorem perm_cases (π : Equiv.Perm (Fin 3)) :
    π = 1 ∨ π = permRj ∨ π = permRr ∨ π = permRj * permRr ∨ π = permRr * permRj ∨
      π = permRx := by
  revert π
  decide

end Mobius

/-! ## Section 5: non-square gap polynomials, permutation by permutation -/

section Cases

omit [Fintype K] [DecidableEq K]

theorem eval_quad (a b c y : K) : (C a * X ^ 2 + C b * X + C c).eval y = a * y ^ 2 + b * y + c := by
  simp

theorem eval_lin (a b y : K) : (C a * X + C b).eval y = a * y + b := by
  simp

/-- `R_j` (`N = 1`, `D = X`): `t X² - 1` is squarefree (discriminant `4 t`) and coprime to
`X`, `X - 1` and `1 - t X` when `t ≠ 1`. -/
theorem gapPoly_Rj_ne (h2 : (2 : K) ≠ 0) (b₀ b₁ c₀ c₁ : Bool) {t : K} (ht0 : t ≠ 0)
    (ht1 : t ≠ 1) (c : K) (R : K[X]) : gapPoly b₀ b₁ c₀ c₁ 1 X t ≠ C c * R ^ 2 := by
  have hQ : C t * X * X - 1 = (C t * X ^ 2 + C 0 * X + C (-1)) * 1 := by
    simp only [C_0, C_neg, C_1]
    ring
  have e0 : (C t * X ^ 2 + C 0 * X + C (-1)).eval 0 ≠ 0 := by simp
  have e1 : (C t * X ^ 2 + C 0 * X + C (-1)).eval 1 ≠ 0 := by
    rw [eval_quad, show t * 1 ^ 2 + 0 * 1 + -1 = t - 1 by ring]
    exact sub_ne_zero.mpr ht1
  have et : (C t * X ^ 2 + C 0 * X + C (-1)).eval t⁻¹ ≠ 0 := by
    rw [eval_quad, show t * t⁻¹ ^ 2 + 0 * t⁻¹ + -1 = t⁻¹ - 1 by
      linear_combination t⁻¹ * mul_inv_cancel₀ ht0]
    exact sub_ne_zero.mpr (fun h => ht1 (inv_eq_one.mp h))
  have hΔ : (0 : K) ^ 2 - 4 * t * -1 ≠ 0 := by
    rw [show (0 : K) ^ 2 - 4 * t * -1 = 2 * 2 * t by ring]
    exact mul_ne_zero (mul_ne_zero h2 h2) ht0
  exact gapPoly_ne_of_factor b₀ b₁ c₀ c₁ hQ (squarefree_quadratic hΔ)
    (by rw [natDegree_quadratic ht0]; norm_num) isCoprime_one_right isCoprime_one_right
    (isCoprime_X e0) (isCoprime_X_sub_one e1) (isCoprime_C_mul_X ht0 e0)
    (isCoprime_one_sub_C_mul_X ht0 et) c R

/-- `R_r` (`N = 1 - X`, `D = 1`): `(t + 1) X - 1` has a simple root when `t ≠ -1`. -/
theorem gapPoly_Rr_ne (b₀ b₁ c₀ c₁ : Bool) {t : K} (ht0 : t ≠ 0) (ht1 : t + 1 ≠ 0) (c : K)
    (R : K[X]) : gapPoly b₀ b₁ c₀ c₁ (1 - X) 1 t ≠ C c * R ^ 2 := by
  have hQ : C t * X * 1 - (1 - X) = (C (t + 1) * X + C (-1)) * 1 := by
    simp only [C_add, C_neg, C_1]
    ring
  have e0 : (C (t + 1) * X + C (-1)).eval 0 ≠ 0 := by simp
  have e1 : (C (t + 1) * X + C (-1)).eval 1 ≠ 0 := by simpa using ht0
  have et : (C (t + 1) * X + C (-1)).eval t⁻¹ ≠ 0 := by
    rw [eval_lin, show (t + 1) * t⁻¹ + -1 = t⁻¹ by linear_combination mul_inv_cancel₀ ht0]
    exact inv_ne_zero ht0
  have hDN : IsCoprime (C (t + 1) * X + C (-1)) (1 - (1 - X)) := by
    rw [sub_sub_cancel]
    exact isCoprime_X e0
  exact gapPoly_ne_of_factor b₀ b₁ c₀ c₁ hQ (squarefree_linear ht1)
    (by rw [natDegree_linear ht1]; norm_num) isCoprime_one_right (isCoprime_one_sub_X e1)
    isCoprime_one_right hDN (isCoprime_C_mul_X ht0 e0) (isCoprime_one_sub_C_mul_X ht0 et) c R

/-- `R_j R_r` (`N = 1`, `D = 1 - X`): `t X (1 - X) - 1` is squarefree when `t ≠ 4`. -/
theorem gapPoly_RjRr_ne (b₀ b₁ c₀ c₁ : Bool) {t : K} (ht0 : t ≠ 0) (ht4 : t ≠ 4) (c : K)
    (R : K[X]) : gapPoly b₀ b₁ c₀ c₁ 1 (1 - X) t ≠ C c * R ^ 2 := by
  have hQ : C t * X * (1 - X) - 1 = (C (-t) * X ^ 2 + C t * X + C (-1)) * 1 := by
    simp only [C_neg, C_1]
    ring
  have e0 : (C (-t) * X ^ 2 + C t * X + C (-1)).eval 0 ≠ 0 := by simp
  have e1 : (C (-t) * X ^ 2 + C t * X + C (-1)).eval 1 ≠ 0 := by simp
  have et : (C (-t) * X ^ 2 + C t * X + C (-1)).eval t⁻¹ ≠ 0 := by
    rw [eval_quad, show -t * t⁻¹ ^ 2 + t * t⁻¹ + -1 = -t⁻¹ by
      linear_combination (1 - t⁻¹) * mul_inv_cancel₀ ht0]
    exact neg_ne_zero.mpr (inv_ne_zero ht0)
  have hΔ : t ^ 2 - 4 * -t * -1 ≠ 0 := by
    rw [show t ^ 2 - 4 * -t * -1 = t * (t - 4) by ring]
    exact mul_ne_zero ht0 (sub_ne_zero.mpr ht4)
  have hDN : IsCoprime (C (-t) * X ^ 2 + C t * X + C (-1)) (1 - X - 1) := by
    rw [show (1 - X - 1 : K[X]) = -X by ring]
    exact (isCoprime_X e0).neg_right
  exact gapPoly_ne_of_factor b₀ b₁ c₀ c₁ hQ (squarefree_quadratic hΔ)
    (by rw [natDegree_quadratic (neg_ne_zero.mpr ht0)]; norm_num) isCoprime_one_right
    isCoprime_one_right (isCoprime_one_sub_X e1) hDN (isCoprime_C_mul_X ht0 e0)
    (isCoprime_one_sub_C_mul_X ht0 et) c R

/-- `R_r R_j` (`N = X - 1`, `D = X`): `t X² - X + 1` is squarefree when `4 t ≠ 1`. -/
theorem gapPoly_RrRj_ne (b₀ b₁ c₀ c₁ : Bool) {t : K} (ht0 : t ≠ 0) (ht4 : 4 * t ≠ 1) (c : K)
    (R : K[X]) : gapPoly b₀ b₁ c₀ c₁ (X - 1) X t ≠ C c * R ^ 2 := by
  have hQ : C t * X * X - (X - 1) = (C t * X ^ 2 + C (-1) * X + C 1) * 1 := by
    simp only [C_neg, C_1]
    ring
  have e0 : (C t * X ^ 2 + C (-1) * X + C 1).eval 0 ≠ 0 := by simp
  have e1 : (C t * X ^ 2 + C (-1) * X + C 1).eval 1 ≠ 0 := by simpa using ht0
  have et : (C t * X ^ 2 + C (-1) * X + C 1).eval t⁻¹ ≠ 0 := by
    rw [eval_quad, show t * t⁻¹ ^ 2 + -1 * t⁻¹ + 1 = 1 by
      linear_combination t⁻¹ * mul_inv_cancel₀ ht0]
    exact one_ne_zero
  have hΔ : (-1 : K) ^ 2 - 4 * t * 1 ≠ 0 := by
    rw [show (-1 : K) ^ 2 - 4 * t * 1 = 1 - 4 * t by ring]
    exact sub_ne_zero.mpr (Ne.symm ht4)
  have hDN : IsCoprime (C t * X ^ 2 + C (-1) * X + C 1) (X - (X - 1)) := by
    rw [sub_sub_cancel]
    exact isCoprime_one_right
  exact gapPoly_ne_of_factor b₀ b₁ c₀ c₁ hQ (squarefree_quadratic hΔ)
    (by rw [natDegree_quadratic ht0]; norm_num) isCoprime_one_right (isCoprime_X_sub_one e1)
    (isCoprime_X e0) hDN (isCoprime_C_mul_X ht0 e0) (isCoprime_one_sub_C_mul_X ht0 et) c R

/-- `R_x` (`N = X`, `D = X - 1`): `t X (X - 1) - X = X (t X - (t + 1))`, and `t X - (t + 1)`
has a simple root when `t ≠ -1`. -/
theorem gapPoly_Rx_ne (b₀ b₁ c₀ c₁ : Bool) {t : K} (ht0 : t ≠ 0) (ht1 : t + 1 ≠ 0) (c : K)
    (R : K[X]) : gapPoly b₀ b₁ c₀ c₁ X (X - 1) t ≠ C c * R ^ 2 := by
  have hQ : C t * X * (X - 1) - X = (C t * X + C (-(t + 1))) * X := by
    simp only [C_neg, C_add, C_1]
    ring
  have e0 : (C t * X + C (-(t + 1))).eval 0 ≠ 0 := by
    rw [eval_lin, show t * 0 + -(t + 1) = -(t + 1) by ring]
    exact neg_ne_zero.mpr ht1
  have e1 : (C t * X + C (-(t + 1))).eval 1 ≠ 0 := by simp
  have et : (C t * X + C (-(t + 1))).eval t⁻¹ ≠ 0 := by
    rw [eval_lin, show t * t⁻¹ + -(t + 1) = -t by linear_combination mul_inv_cancel₀ ht0]
    exact neg_ne_zero.mpr ht0
  have hDN : IsCoprime (C t * X + C (-(t + 1))) (X - 1 - X) := by
    rw [show (X - 1 - X : K[X]) = C (-1) by simp]
    exact isCoprime_C (neg_ne_zero.mpr one_ne_zero)
  exact gapPoly_ne_of_factor b₀ b₁ c₀ c₁ hQ (squarefree_linear ht0)
    (by rw [natDegree_linear ht0]; norm_num) (isCoprime_X e0) (isCoprime_X e0)
    (isCoprime_X_sub_one e1) hDN (isCoprime_C_mul_X ht0 e0) (isCoprime_one_sub_C_mul_X ht0 et)
    c R

/-- The factor `(t X - X) · 1` of the identity case, coprime to `Q` when `Q(0) ≠ 0`. -/
theorem isCoprime_id_main {Q : K[X]} {t : K} (ht1 : t ≠ 1) (h : Q.eval 0 ≠ 0) :
    IsCoprime Q ((C t * X * 1 - X) * 1) := by
  refine isCoprime_of_eq_linear (r := 0) (sub_ne_zero.mpr ht1) ?_ h
  simp only [C_sub, C_1, C_0, sub_zero]
  ring

/-- The identity with a mask `d₁` before `U`: `1 - t X` has a simple root. -/
theorem gapPoly_one_b1_ne (b₀ c₀ c₁ : Bool) {t : K} (ht0 : t ≠ 0) (ht1 : t ≠ 1) (c : K)
    (R : K[X]) : gapPoly b₀ true c₀ c₁ X 1 t ≠ C c * R ^ 2 := by
  have hP : gapPoly b₀ true c₀ c₁ X 1 t = (C (-t) * X + C 1) * (optFactor b₀ (C t * X) *
      ((C t * X * 1 - X) * 1) * optFactor c₀ (X * 1) * optFactor c₁ ((1 - X) * 1)) := by
    unfold gapPoly
    rw [show optFactor true (1 - C t * X) = 1 - C t * X from rfl]
    simp only [C_neg, C_1]
    ring
  have e0 : (C (-t) * X + C 1).eval 0 ≠ 0 := by simp
  have e1 : (C (-t) * X + C 1).eval 1 ≠ 0 := by
    simpa [neg_add_eq_sub, sub_eq_zero] using ht1.symm
  rw [hP]
  refine mul_ne_C_mul_sq (squarefree_linear (neg_ne_zero.mpr ht0))
    (by rw [natDegree_linear (neg_ne_zero.mpr ht0)]; norm_num) ?_ c R
  refine (((isCoprime_optFactor b₀ (isCoprime_C_mul_X ht0 e0)).mul_right
    (isCoprime_id_main ht1 e0)).mul_right (isCoprime_optFactor c₀ ?_)).mul_right
    (isCoprime_optFactor c₁ ?_)
  · rw [mul_one]
    exact isCoprime_X e0
  · rw [mul_one]
    exact isCoprime_one_sub_X e1

/-- The identity with a mask `d₁` after `U` and none before: `1 - X` has a simple root. -/
theorem gapPoly_one_c1_ne (b₀ c₀ : Bool) {t : K} (ht0 : t ≠ 0) (ht1 : t ≠ 1) (c : K)
    (R : K[X]) : gapPoly b₀ false c₀ true X 1 t ≠ C c * R ^ 2 := by
  have hP : gapPoly b₀ false c₀ true X 1 t = (C (-1) * X + C 1) * (optFactor b₀ (C t * X) *
      ((C t * X * 1 - X) * 1) * optFactor c₀ (X * 1)) := by
    unfold gapPoly
    rw [show optFactor false (1 - C t * X) = 1 from rfl,
      show optFactor true ((1 - X) * 1) = (1 - X) * 1 from rfl]
    simp only [C_neg, C_1]
    ring
  have e0 : (C (-1) * X + C 1 : K[X]).eval 0 ≠ 0 := by simp
  rw [hP]
  refine mul_ne_C_mul_sq (squarefree_linear (neg_ne_zero.mpr one_ne_zero))
    (by rw [natDegree_linear (neg_ne_zero.mpr one_ne_zero)]; norm_num) ?_ c R
  refine ((isCoprime_optFactor b₀ (isCoprime_C_mul_X ht0 e0)).mul_right
    (isCoprime_id_main ht1 e0)).mul_right (isCoprime_optFactor c₀ ?_)
  rw [mul_one]
  exact isCoprime_X e0

end Cases

/-! ## Section 6: diagonal sums of Klein gaps through Weil's bound -/

section Weil

theorem quadraticChar_eval_optFactor (b : Bool) (f : K[X]) (y : K) :
    (quadraticChar K ((optFactor b f).eval y) : ℝ) =
      if b then (quadraticChar K (f.eval y) : ℝ) else 1 := by
  cases b <;> simp [optFactor]

/-- **Diagonal entries of a Klein gap off the puncture**: for `x ≠ 1`,
`[m₁, U, m₂, R_π](t x, x) = q^{-1/2} χ(P_t(x))`. -/
theorem gapPath_diag_eq_gapPoly (hq : Fintype.card K % 4 = 1) (b₀ b₁ c₀ c₁ : Bool)
    {π : Equiv.Perm (Fin 3)} {N D : K[X]} (hM : HasMobius π N D) (t x : Kˣ) (hx : x ≠ 1) :
    evalOpenPath K hq (gapPath b₀ b₁ c₀ c₁ π) (t * x) x =
      (Real.sqrt (Fintype.card K))⁻¹ *
        (quadraticChar K ((gapPoly b₀ b₁ c₀ c₁ N D t).eval (x : K)) : ℝ) := by
  obtain ⟨hn, hd, hact⟩ := hM x x.ne_zero (val_ne_one_of_ne_one hx)
  rw [gapPath_diag_of_eq hq b₀ b₁ c₀ c₁ π t x (Units.mk0 _ (div_ne_zero hn hd)) hact]
  congr 1
  have e1 : (quadraticChar K ((t : K) * x - N.eval (x : K) / D.eval (x : K)) : ℝ) =
      quadraticChar K (((t : K) * x * D.eval (x : K) - N.eval (x : K)) * D.eval (x : K)) :=
    quadraticChar_eq_of_eq_sq_mul (inv_ne_zero hd) (by field_simp)
  have e2 : (quadraticChar K (N.eval (x : K) / D.eval (x : K)) : ℝ) =
      quadraticChar K (N.eval (x : K) * D.eval (x : K)) :=
    quadraticChar_eq_of_eq_sq_mul (inv_ne_zero hd) (by field_simp)
  have e3 : (quadraticChar K (1 - N.eval (x : K) / D.eval (x : K)) : ℝ) =
      quadraticChar K ((D.eval (x : K) - N.eval (x : K)) * D.eval (x : K)) :=
    quadraticChar_eq_of_eq_sq_mul (inv_ne_zero hd) (by field_simp)
  simp only [maskVal, Units.val_mul, Units.val_mk0, e1, e2, e3]
  simp only [gapPoly, eval_mul, map_mul, Int.cast_mul, quadraticChar_eval_optFactor, eval_sub,
    eval_C, eval_X, eval_one]
  ring

/-- Every entry of `diag(f₁) U diag(f₂) R_π` is at most `q^{-1/2}` when `|f₁|, |f₂| ≤ 1`. -/
theorem abs_triple_entry_le (hq : Fintype.card K % 4 = 1) {f₁ f₂ : Kˣ → ℝ}
    (hf₁ : ∀ x, |f₁ x| ≤ 1) (hf₂ : ∀ x, |f₂ x| ≤ 1) (π : Equiv.Perm (Fin 3)) (y x : Kˣ) :
    |(Matrix.diagonal f₁ * (confTorusOp K * (Matrix.diagonal f₂ * permTorusMat K π))) y x| ≤
      (Real.sqrt (Fintype.card K))⁻¹ := by
  rw [triple_entry]
  have hs : 0 ≤ (Real.sqrt (Fintype.card K))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  calc |∑ z, f₁ y * f₂ z * (confTorusOp K y z * permTorusMat K π z x)|
      ≤ ∑ z, |f₁ y * f₂ z * (confTorusOp K y z * permTorusMat K π z x)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ z, (Real.sqrt (Fintype.card K))⁻¹ * permTorusMat K π z x := by
        refine Finset.sum_le_sum fun z _ => ?_
        have h3 := abs_confTorusOp_le hq y z
        have h4 := permTorusMat_nonneg π z x
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg h4]
        calc |f₁ y| * |f₂ z| * (|confTorusOp K y z| * permTorusMat K π z x)
            ≤ 1 * 1 * ((Real.sqrt (Fintype.card K))⁻¹ * permTorusMat K π z x) := by
              gcongr
              · exact hf₁ y
              · exact hf₂ z
          _ = _ := by ring
    _ = (Real.sqrt (Fintype.card K))⁻¹ * ∑ z, permTorusMat K π z x := by
        rw [Finset.mul_sum]
    _ ≤ (Real.sqrt (Fintype.card K))⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left (sum_col_permTorusMat_le π x) hs
    _ = _ := mul_one _

/-- **The trivial bound** `|D(t)| ≤ (q - 1) / √q ≤ √q` for `diag(f₁) U diag(f₂) R_π`. -/
theorem abs_diagSum_triple_le_sqrt (hq : Fintype.card K % 4 = 1) {f₁ f₂ : Kˣ → ℝ}
    (hf₁ : ∀ x, |f₁ x| ≤ 1) (hf₂ : ∀ x, |f₂ x| ≤ 1) (π : Equiv.Perm (Fin 3)) (t : Kˣ) :
    |diagSum (Matrix.diagonal f₁ * (confTorusOp K * (Matrix.diagonal f₂ *
      permTorusMat K π))) t| ≤ Real.sqrt (Fintype.card K) := by
  have hq0 : (0 : ℝ) < Fintype.card K := Nat.cast_pos.mpr Fintype.card_pos
  have hsq : 0 < Real.sqrt (Fintype.card K) := Real.sqrt_pos.mpr hq0
  unfold diagSum
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun x _ => abs_triple_entry_le hq hf₁ hf₂ π (t * x) x).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_units_real hq]
  rw [← div_eq_mul_inv, div_le_iff₀ hsq, Real.mul_self_sqrt hq0.le]
  linarith

theorem abs_gapPath_entry_le (hq : Fintype.card K % 4 = 1) (b₀ b₁ c₀ c₁ : Bool)
    (π : Equiv.Perm (Fin 3)) (y x : Kˣ) :
    |evalOpenPath K hq (gapPath b₀ b₁ c₀ c₁ π) y x| ≤ (Real.sqrt (Fintype.card K))⁻¹ := by
  rw [evalOpenPath_gapPath_eq]
  exact abs_triple_entry_le hq (Row5ResidualSingleMellin.abs_maskVal_le_one _ _)
    (Row5ResidualSingleMellin.abs_maskVal_le_one _ _) π y x

/-- **Weil's bound for a Klein gap**: if `P_t` is not a constant times a square, then
`|D(t)| ≤ 8 + 3 / √q`. -/
theorem abs_diagSum_gapPath_le_of_poly (hq : Fintype.card K % 4 = 1) (b₀ b₁ c₀ c₁ : Bool)
    {π : Equiv.Perm (Fin 3)} {N D : K[X]} (hM : HasMobius π N D) (hN : N.natDegree ≤ 1)
    (hD : D.natDegree ≤ 1) (t : Kˣ)
    (hns : ∀ (c : K) (R : K[X]), gapPoly b₀ b₁ c₀ c₁ N D (t : K) ≠ C c * R ^ 2) :
    |diagSum (evalOpenPath K hq (gapPath b₀ b₁ c₀ c₁ π)) t| ≤
      8 + 3 * (Real.sqrt (Fintype.card K))⁻¹ := by
  set s := (Real.sqrt (Fintype.card K))⁻¹ with hs_def
  set P := gapPoly b₀ b₁ c₀ c₁ N D (t : K) with hP_def
  set M := evalOpenPath K hq (gapPath b₀ b₁ c₀ c₁ π) with hM_def
  have hpt (x : Kˣ) : M (t * x) x = s * (quadraticChar K (P.eval (x : K)) : ℝ) +
      (if x = 1 then M (t * x) x - s * (quadraticChar K (P.eval (x : K)) : ℝ) else 0) := by
    split_ifs with h
    · ring
    · rw [add_zero]
      exact gapPath_diag_eq_gapPoly hq _ _ _ _ hM t x h
  have hsum : diagSum M t = s * ∑ x : Kˣ, (quadraticChar K (P.eval (x : K)) : ℝ) +
      (M (t * 1) 1 - s * (quadraticChar K (P.eval ((1 : Kˣ) : K)) : ℝ)) := by
    unfold diagSum
    rw [Finset.sum_congr rfl fun x _ => hpt x, Finset.sum_add_distrib, Finset.mul_sum,
      Finset.sum_ite_eq']
    simp
  have hk := Paley.Basic.ringChar_ne_two_of_card_mod_four hq
  have hW := WeilQuadraticPolyBound.abs_sum_quadraticChar_poly_units_le hk hns
  have hdeg : ((P.natDegree - 1 : ℕ) : ℝ) ≤ 8 := by
    have : P.natDegree ≤ 9 := natDegree_gapPoly_le b₀ b₁ c₀ c₁ hN hD (t : K)
    exact_mod_cast (by omega : P.natDegree - 1 ≤ 8)
  have hq0 : (0 : ℝ) < Fintype.card K := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrt : 0 < Real.sqrt (Fintype.card K) := Real.sqrt_pos.mpr hq0
  have hs0 : 0 ≤ s := inv_nonneg.mpr hsqrt.le
  have hss : s * Real.sqrt (Fintype.card K) = 1 := inv_mul_cancel₀ hsqrt.ne'
  have hW' : |∑ x : Kˣ, (quadraticChar K (P.eval (x : K)) : ℝ)| ≤
      8 * Real.sqrt (Fintype.card K) + 1 :=
    hW.trans (by gcongr)
  have hentry : |M (t * 1) 1| ≤ s := abs_gapPath_entry_le hq _ _ _ _ π _ _
  have hchi : |s * (quadraticChar K (P.eval ((1 : Kˣ) : K)) : ℝ)| ≤ s := by
    rw [abs_mul, abs_of_nonneg hs0]
    exact mul_le_of_le_one_right hs0 (Row5FiniteFieldChart.abs_quadraticChar_le_one _)
  rw [hsum]
  calc |s * ∑ x : Kˣ, (quadraticChar K (P.eval (x : K)) : ℝ) +
        (M (t * 1) 1 - s * (quadraticChar K (P.eval ((1 : Kˣ) : K)) : ℝ))|
      ≤ s * |∑ x : Kˣ, (quadraticChar K (P.eval (x : K)) : ℝ)| + (s + s) := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ((abs_sub _ _).trans
          (add_le_add hentry hchi)))
        rw [abs_mul, abs_of_nonneg hs0]
    _ ≤ s * (8 * Real.sqrt (Fintype.card K) + 1) + (s + s) := by gcongr
    _ = 8 + 3 * s := by linear_combination 8 * hss

end Weil

/-! ## Section 7: the non-degenerate triples -/

section Triples

omit [DecidableEq K] in
theorem two_ne_zero_of_card (hq : Fintype.card K % 4 = 1) : (2 : K) ≠ 0 :=
  Ring.two_ne_zero (Paley.Basic.ringChar_ne_two_of_card_mod_four hq)

omit [DecidableEq K] in
theorem four_ne_zero_of_card (hq : Fintype.card K % 4 = 1) : (4 : K) ≠ 0 := by
  rw [show (4 : K) = 2 * 2 by norm_num]
  exact mul_ne_zero (two_ne_zero_of_card hq) (two_ne_zero_of_card hq)

/-- The exceptional set `{1, -1, 4, 1/4}` of dilations `t`. -/
def badSet (hq : Fintype.card K % 4 = 1) : Finset Kˣ :=
  {1, -1, Units.mk0 4 (four_ne_zero_of_card hq), (Units.mk0 4 (four_ne_zero_of_card hq))⁻¹}

theorem card_badSet_le (hq : Fintype.card K % 4 = 1) : (badSet hq).card ≤ 4 :=
  Finset.card_le_four

theorem ne_of_not_mem_badSet (hq : Fintype.card K % 4 = 1) {t : Kˣ} (ht : t ∉ badSet hq) :
    (t : K) ≠ 1 ∧ (t : K) + 1 ≠ 0 ∧ (t : K) ≠ 4 ∧ 4 * (t : K) ≠ 1 := by
  simp only [badSet, Finset.mem_insert, Finset.mem_singleton, not_or] at ht
  obtain ⟨h1, h2, h3, h4⟩ := ht
  refine ⟨fun h => h1 (Units.ext h), fun h => h2 (Units.ext ?_), fun h => h3 (Units.ext h),
    fun h => h4 (Units.ext ?_)⟩
  · rw [Units.val_neg, Units.val_one]
    exact eq_neg_of_add_eq_zero_left h
  · rw [Units.val_inv_eq_inv_val, Units.val_mk0]
    exact eq_inv_of_mul_eq_one_right h

/-- The Klein triples `(1, d₀, 1)` and `(d₀, 1, 1)`, whose gap polynomial is
`(t - 1) t^{b₀} X²` up to the factor `(1 - X)`-free part: a constant times a square. -/
def degenerateTriples : List ((Bool × Bool) × (Bool × Bool) × Equiv.Perm (Fin 3)) :=
  [((false, false), (true, false), 1), ((true, false), (false, false), 1)]

omit [Fintype K] [DecidableEq K] in
theorem natDegree_one_sub_X_le : (1 - X : K[X]).natDegree ≤ 1 :=
  natDegree_sub_le_of_le (natDegree_one.trans_le zero_le_one) natDegree_X_le

omit [Fintype K] [DecidableEq K] in
theorem natDegree_X_sub_one_le : (X - 1 : K[X]).natDegree ≤ 1 :=
  natDegree_sub_le_of_le natDegree_X_le (natDegree_one.trans_le zero_le_one)

omit [Fintype K] [DecidableEq K] in
theorem natDegree_one_le : (1 : K[X]).natDegree ≤ 1 := natDegree_one.trans_le zero_le_one

/-- **Diagonal sums of the `94` non-degenerate Klein gaps.** For every Klein triple
`(m₁, m₂, π)` other than `(1, d₀, 1)` and `(d₀, 1, 1)`, and every `t ∉ {1, -1, 4, 1/4}`,
`|∑ₓ [m₁, U, m₂, R_π](t x, x)| ≤ 8 + 3 / √q`. -/
theorem abs_diagSum_gapPath_le_of_nonDegenerate (hq : Fintype.card K % 4 = 1)
    {k₁ k₂ : Bool × Bool} {π : Equiv.Perm (Fin 3)} (hnd : (k₁, k₂, π) ∉ degenerateTriples)
    (t : Kˣ) (ht : t ∉ badSet hq) :
    |diagSum (evalOpenPath K hq (gapPath k₁.1 k₁.2 k₂.1 k₂.2 π)) t| ≤
      8 + 3 * (Real.sqrt (Fintype.card K))⁻¹ := by
  obtain ⟨ht1, htm, ht4, ht4'⟩ := ne_of_not_mem_badSet hq ht
  have ht0 := t.ne_zero
  have h2 := two_ne_zero_of_card hq
  have hb : (0 : ℝ) ≤ 8 + 3 * (Real.sqrt (Fintype.card K))⁻¹ := by positivity
  obtain ⟨b₀, b₁⟩ := k₁
  obtain ⟨c₀, c₁⟩ := k₂
  dsimp only
  rcases perm_cases π with rfl | rfl | rfl | rfl | rfl | rfl
  · cases b₁
    · cases c₁
      · cases b₀ <;> cases c₀
        · rw [diagSum, diagSum_conf_eq_zero hq t, abs_zero]
          exact hb
        · exact absurd (by simp [degenerateTriples]) hnd
        · exact absurd (by simp [degenerateTriples]) hnd
        · rw [diagSum, diagSum_d0_conf_d0_eq_zero hq t, abs_zero]
          exact hb
      · exact abs_diagSum_gapPath_le_of_poly hq _ _ _ _ hasMobius_one natDegree_X_le
          natDegree_one_le t (gapPoly_one_c1_ne b₀ c₀ ht0 ht1)
    · exact abs_diagSum_gapPath_le_of_poly hq _ _ _ _ hasMobius_one natDegree_X_le
        natDegree_one_le t (gapPoly_one_b1_ne b₀ c₀ c₁ ht0 ht1)
  · exact abs_diagSum_gapPath_le_of_poly hq _ _ _ _ hasMobius_Rj natDegree_one_le
      natDegree_X_le t (gapPoly_Rj_ne h2 _ _ _ _ ht0 ht1)
  · exact abs_diagSum_gapPath_le_of_poly hq _ _ _ _ hasMobius_Rr natDegree_one_sub_X_le
      natDegree_one_le t (gapPoly_Rr_ne _ _ _ _ ht0 htm)
  · exact abs_diagSum_gapPath_le_of_poly hq _ _ _ _ hasMobius_RjRr natDegree_one_le
      natDegree_one_sub_X_le t (gapPoly_RjRr_ne _ _ _ _ ht0 ht4)
  · exact abs_diagSum_gapPath_le_of_poly hq _ _ _ _ hasMobius_RrRj natDegree_X_sub_one_le
      natDegree_X_le t (gapPoly_RrRj_ne _ _ _ _ ht0 ht4')
  · exact abs_diagSum_gapPath_le_of_poly hq _ _ _ _ hasMobius_Rx natDegree_X_le
      natDegree_X_sub_one_le t (gapPoly_Rx_ne _ _ _ _ ht0 htm)

/-- A mask-list gap `h₁ U h₂ [R_π]` whose Klein triple is not degenerate. -/
def IsNonDegenerateSingleUGap (g : List DetLetter) : Prop :=
  ∃ (k₁ k₂ : Bool × Bool) (π : Equiv.Perm (Fin 3)), IsMaskListGap g k₁ k₂ π ∧
    (k₁, k₂, π) ∉ degenerateTriples

/-- The trivial bound `|D(t)| ≤ √q` for every mask-list gap. -/
theorem abs_diagSum_maskListGap_le_sqrt (hq : Fintype.card K % 4 = 1) {g : List DetLetter}
    {k₁ k₂ : Bool × Bool} {π : Equiv.Perm (Fin 3)} (h : IsMaskListGap g k₁ k₂ π) (t : Kˣ) :
    |diagSum (evalOpenPath K hq (g.map OpenLetter.det)) t| ≤ Real.sqrt (Fintype.card K) := by
  obtain ⟨f₁, f₂, hf₁, hf₂, -, -, he⟩ := evalOpenPath_maskListGap hq h
  rw [he]
  exact abs_diagSum_triple_le_sqrt hq hf₁ hf₂ π t

omit [DecidableEq K] in
theorem inv_sqrt_card_le_half (hq : Fintype.card K % 4 = 1) :
    (Real.sqrt (Fintype.card K))⁻¹ ≤ 1 / 2 := by
  have h4 : (2 : ℝ) ≤ Real.sqrt (Fintype.card K) := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith [five_le_card hq])
  rw [one_div]
  exact inv_anti₀ (by norm_num) h4

/-- **Diagonal sums of non-degenerate mask-list gaps**: `|D(t)| ≤ 12` off `{1, -1, 4, 1/4}`,
from `8 + 3 / √q` for the Klein gap and `4 / √q` for the punctures. -/
theorem abs_diagSum_le_of_nonDegenerateSingleUGap (hq : Fintype.card K % 4 = 1)
    {g : List DetLetter} (hg : IsNonDegenerateSingleUGap g) (t : Kˣ) (ht : t ∉ badSet hq) :
    |diagSum (evalOpenPath K hq (g.map OpenLetter.det)) t| ≤ 12 := by
  obtain ⟨k₁, k₂, π, hgap, hnd⟩ := hg
  obtain ⟨f₁, f₂, hf₁, hf₂, he₁, he₂, he⟩ := evalOpenPath_maskListGap hq hgap
  have hcmp := abs_diagSum_sub_le hq π hf₁ hf₂
    (Row5ResidualSingleMellin.abs_maskVal_le_one k₁.1 k₁.2)
    (Row5ResidualSingleMellin.abs_maskVal_le_one k₂.1 k₂.2) he₁ he₂ t
  rw [← evalOpenPath_gapPath_eq hq, ← he] at hcmp
  have hb := abs_diagSum_gapPath_le_of_nonDegenerate hq hnd t ht
  have hs := inv_sqrt_card_le_half hq
  set A := diagSum (evalOpenPath K hq (g.map OpenLetter.det)) t
  set B := diagSum (evalOpenPath K hq (gapPath k₁.1 k₁.2 k₂.1 k₂.2 π)) t
  have hAB : |A - B| ≤ 4 * (Real.sqrt (Fintype.card K))⁻¹ := hcmp
  calc |A| = |(A - B) + B| := by rw [sub_add_cancel]
    _ ≤ |A - B| + |B| := abs_add_le _ _
    _ ≤ 12 := by linarith

end Triples

/-! ## Section 8: Mellin traces of non-degenerate single-`U` gaps -/

section Traces

omit [DecidableEq K] in
theorem sqrt_div_card_sub_one_le (hq : Fintype.card K % 4 = 1) :
    Real.sqrt (Fintype.card K) / ((Fintype.card K : ℝ) - 1) ≤
      (5 / 4) / Real.sqrt (Fintype.card K) := by
  have h5 := five_le_card hq
  have hq0 : (0 : ℝ) < Fintype.card K := by linarith
  have hs : 0 < Real.sqrt (Fintype.card K) := Real.sqrt_pos.mpr hq0
  rw [div_le_div_iff₀ (by linarith) hs, Real.mul_self_sqrt hq0.le]
  linarith

omit [DecidableEq K] in
/-- An exceptional-set bound `√(B² + |Bad|) β √q / (q - 1)` with `|Bad| ≤ E` is at most
`(5/4) √(B² + E) β / √q`. -/
theorem exceptional_bound_le (hq : Fintype.card K % 4 = 1) {B β : ℝ} {E : ℕ} (hβ : 0 ≤ β)
    (Bad : Finset Kˣ) (hE : Bad.card ≤ E) :
    Real.sqrt (B ^ 2 + Bad.card) * β * Real.sqrt (Fintype.card K) /
        ((Fintype.card K : ℝ) - 1) ≤
      (5 / 4) * Real.sqrt (B ^ 2 + E) * β / Real.sqrt (Fintype.card K) := by
  have hE' : Real.sqrt (B ^ 2 + Bad.card) ≤ Real.sqrt (B ^ 2 + E) :=
    Real.sqrt_le_sqrt (by gcongr)
  have h := sqrt_div_card_sub_one_le hq
  calc Real.sqrt (B ^ 2 + Bad.card) * β * Real.sqrt (Fintype.card K) /
        ((Fintype.card K : ℝ) - 1)
      = Real.sqrt (B ^ 2 + Bad.card) * β *
          (Real.sqrt (Fintype.card K) / ((Fintype.card K : ℝ) - 1)) := by ring
    _ ≤ Real.sqrt (B ^ 2 + E) * β * ((5 / 4) / Real.sqrt (Fintype.card K)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hE' hβ) h
          (div_nonneg (Real.sqrt_nonneg _) (by linarith [five_le_card hq])) (by positivity)
    _ = _ := by ring

theorem five_fourths_sqrt_148_le : 5 / 4 * Real.sqrt ((12 : ℝ) ^ 2 + (4 : ℕ)) ≤ 17 := by
  rw [show (12 : ℝ) ^ 2 + (4 : ℕ) = 148 by norm_num]
  have h1 := Real.sq_sqrt (show (0 : ℝ) ≤ 148 by norm_num)
  have h2 := Real.sqrt_nonneg (148 : ℝ)
  nlinarith

/-- **One Mellin letter before a non-degenerate single-`U` gap**, for all degrees:
`|τ(E_{a,b} h₁ U h₂ R_π)| ≤ 17 (a + 1)(b + 1) / √q`. -/
theorem abs_openPathNormTrace_mellin_nonDegenerateSingleUGap_le (hq : Fintype.card K % 4 = 1)
    (a b : ℕ) {g : List DetLetter} (hg : IsNonDegenerateSingleUGap g) :
    |openPathNormTrace K hq (.mellin a b :: g.map OpenLetter.det)| ≤
      17 * (((a : ℝ) + 1) * ((b : ℝ) + 1)) / Real.sqrt (Fintype.card K) := by
  obtain ⟨k₁, k₂, π, hgap, hnd⟩ := hg
  have h := abs_openPathNormTrace_mellin_gap_le_of_exceptional hq a b _ (badSet hq)
    (abs_diagSum_le_of_nonDegenerateSingleUGap hq ⟨k₁, k₂, π, hgap, hnd⟩)
    (abs_diagSum_maskListGap_le_sqrt hq hgap)
  have hβ : 0 ≤ ((a : ℝ) + 1) * ((b : ℝ) + 1) := by positivity
  have h2 := exceptional_bound_le hq (B := 12) hβ (badSet hq) (card_badSet_le hq)
  have hs : 0 ≤ Real.sqrt (Fintype.card K) := Real.sqrt_nonneg _
  calc _ ≤ _ := h
    _ = Real.sqrt (12 ^ 2 + ((badSet hq).card : ℝ)) * (((a : ℝ) + 1) * ((b : ℝ) + 1)) *
          Real.sqrt (Fintype.card K) / ((Fintype.card K : ℝ) - 1) := by ring
    _ ≤ _ := h2
    _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right five_fourths_sqrt_148_le hβ) hs

/-- **Two Mellin letters around a non-degenerate single-`U` gap**, for all degrees:
`|τ(E_{a,b} h₁ U h₂ R_π E_{c,d})| ≤ 17 (a + 1)(b + 1)(c + 1)(d + 1) / √q`. -/
theorem abs_openPathNormTrace_mellin_nonDegenerateSingleUGap_mellin_le
    (hq : Fintype.card K % 4 = 1) (a b c d : ℕ) {g : List DetLetter}
    (hg : IsNonDegenerateSingleUGap g) :
    |openPathNormTrace K hq (.mellin a b :: (g.map OpenLetter.det ++ [.mellin c d]))| ≤
      17 * (((a : ℝ) + 1) * ((b : ℝ) + 1) * ((c : ℝ) + 1) * ((d : ℝ) + 1)) /
        Real.sqrt (Fintype.card K) := by
  obtain ⟨k₁, k₂, π, hgap, hnd⟩ := hg
  have h := abs_openPathNormTrace_mellin_gap_mellin_le_of_exceptional hq a b c d _ (badSet hq)
    (abs_diagSum_le_of_nonDegenerateSingleUGap hq ⟨k₁, k₂, π, hgap, hnd⟩)
    (abs_diagSum_maskListGap_le_sqrt hq hgap)
  have hβ : 0 ≤ ((a : ℝ) + 1) * ((b : ℝ) + 1) * ((c : ℝ) + 1) * ((d : ℝ) + 1) := by
    positivity
  have h2 := exceptional_bound_le hq (B := 12) hβ (badSet hq) (card_badSet_le hq)
  have hs : 0 ≤ Real.sqrt (Fintype.card K) := Real.sqrt_nonneg _
  calc _ ≤ _ := h
    _ = Real.sqrt (12 ^ 2 + ((badSet hq).card : ℝ)) *
          (((a : ℝ) + 1) * ((b : ℝ) + 1) * ((c : ℝ) + 1) * ((d : ℝ) + 1)) *
          Real.sqrt (Fintype.card K) / ((Fintype.card K : ℝ) - 1) := by ring
    _ ≤ _ := h2
    _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right five_fourths_sqrt_148_le hβ) hs

/-- `[d₁, U, R_j]` has Klein triple `(d₁, 1, R_j)`, which is not degenerate. -/
theorem nonDegenerate_d1_conf_Rj :
    IsNonDegenerateSingleUGap [.mask false true, .confStep, .perm permRj] :=
  ⟨(false, true), (false, false), permRj, ⟨[.perm permRj], rfl, .inr rfl⟩, by decide⟩

/-- **`[E_{1,0}, d₁, U, R_j]` is closed**: `|τ| ≤ 34 / √q` over every finite field with
`q ≡ 1 (mod 4)`. -/
theorem abs_openPathNormTrace_E10_d1_U_Rj_le (hq : Fintype.card K % 4 = 1) :
    |openPathNormTrace K hq openSinglePath| ≤ 34 / Real.sqrt (Fintype.card K) := by
  have h := abs_openPathNormTrace_mellin_nonDegenerateSingleUGap_le hq 1 0
    nonDegenerate_d1_conf_Rj
  norm_num at h
  exact h

/-- **`[E_{1,0}, d₁, U, R_j, E_{1,0}]` is closed**: `|τ| ≤ 68 / √q` over every finite field
with `q ≡ 1 (mod 4)`. -/
theorem abs_openPathNormTrace_E10_d1_U_Rj_E10_le (hq : Fintype.card K % 4 = 1) :
    |openPathNormTrace K hq openMultiPath| ≤ 68 / Real.sqrt (Fintype.card K) := by
  have h := abs_openPathNormTrace_mellin_nonDegenerateSingleUGap_mellin_le hq 1 0 1 0
    nonDegenerate_d1_conf_Rj
  norm_num at h
  exact h

end Traces

end Arithmetic

/-! ## Section 9: `thm:open` from exceptional-set diagonal bounds -/

section Classification

open MellinOnlyPathClassification Paley.FreeProb.Row5FromMellinOnlyOpenWord

/-- Every gap satisfying `G` has, over every finite field with `q ≡ 1 (mod 4)`, diagonal sums
bounded by `B` off a set of at most `E` dilations, and by `√q` everywhere. -/
def ExceptionalDiagGap (B : ℝ) (E : ℕ) (G : OpenPath → Prop) : Prop :=
  ∀ g, G g → ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F % 4 = 1), ∃ Bad : Finset Fˣ, Bad.card ≤ E ∧
      (∀ t, t ∉ Bad → |diagSum (evalOpenPath F hq g) t| ≤ B) ∧
      ∀ t, |diagSum (evalOpenPath F hq g) t| ≤ Real.sqrt (Fintype.card F)

/-- One Mellin letter followed by a gap satisfying `G`, or two Mellin letters around one. -/
def MellinGapShape (G : OpenPath → Prop) (w : OpenPath) : Prop :=
  ∃ g, G g ∧ ((∃ a b : ℕ, w = .mellin a b :: g) ∨
    ∃ a b c d : ℕ, w = .mellin a b :: (g ++ [.mellin c d]))

theorem bounded_mellinGapShape {B : ℝ} {E : ℕ} {G : OpenPath → Prop}
    (h : ExceptionalDiagGap B E G) :
    Bounded64 (5 / 4 * Real.sqrt (B ^ 2 + E)) (MellinGapShape G) := by
  rintro w ⟨g, hg, ⟨a, b, rfl⟩ | ⟨a, b, c, d, rfl⟩⟩ F _ _ _ hq
  · obtain ⟨Bad, hE, hB, htriv⟩ := h g hg F hq
    have hβ : 0 ≤ ((a : ℝ) + 1) * ((b : ℝ) + 1) := by positivity
    have h1 := abs_openPathNormTrace_mellin_gap_le_of_exceptional hq a b g Bad hB htriv
    have h2 := exceptional_bound_le hq (B := B) hβ Bad hE
    have hL : ((a : ℝ) + 1) * ((b : ℝ) + 1) ≤ 64 ^ wordComplexity (.mellin a b :: g) := by
      refine (mellin_factor_le_sixtyFour a b).trans (pow_le_pow_right₀ (by norm_num) ?_)
      rw [wordComplexity_cons]
      omega
    calc _ ≤ _ := h1
      _ = Real.sqrt (B ^ 2 + (Bad.card : ℝ)) * (((a : ℝ) + 1) * ((b : ℝ) + 1)) *
            Real.sqrt (Fintype.card F) / ((Fintype.card F : ℝ) - 1) := by ring
      _ ≤ _ := h2
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL (by positivity))
          (Real.sqrt_nonneg _)
  · obtain ⟨Bad, hE, hB, htriv⟩ := h g hg F hq
    have hβ : 0 ≤ ((a : ℝ) + 1) * ((b : ℝ) + 1) * ((c : ℝ) + 1) * ((d : ℝ) + 1) := by
      positivity
    have h1 := abs_openPathNormTrace_mellin_gap_mellin_le_of_exceptional hq a b c d g Bad hB
      htriv
    have h2 := exceptional_bound_le hq (B := B) hβ Bad hE
    have hL : ((a : ℝ) + 1) * ((b : ℝ) + 1) * ((c : ℝ) + 1) * ((d : ℝ) + 1) ≤
        64 ^ wordComplexity (.mellin a b :: (g ++ [.mellin c d])) := by
      calc ((a : ℝ) + 1) * ((b : ℝ) + 1) * ((c : ℝ) + 1) * ((d : ℝ) + 1)
          = (((a : ℝ) + 1) * ((b : ℝ) + 1)) * (((c : ℝ) + 1) * ((d : ℝ) + 1)) := by ring
        _ ≤ 64 ^ (OpenLetter.mellin a b).complexity * 64 ^ (OpenLetter.mellin c d).complexity :=
            mul_le_mul (mellin_factor_le_sixtyFour a b) (mellin_factor_le_sixtyFour c d)
              (by positivity) (by positivity)
        _ = 64 ^ ((OpenLetter.mellin a b).complexity + (OpenLetter.mellin c d).complexity) := by
            rw [← pow_add]
        _ ≤ _ := by
            refine pow_le_pow_right₀ (by norm_num) ?_
            simp only [wordComplexity_cons, wordComplexity_append, wordComplexity_nil]
            omega
    calc _ ≤ _ := h1
      _ = Real.sqrt (B ^ 2 + (Bad.card : ℝ)) *
            (((a : ℝ) + 1) * ((b : ℝ) + 1) * ((c : ℝ) + 1) * ((d : ℝ) + 1)) *
            Real.sqrt (Fintype.card F) / ((Fintype.card F : ℝ) - 1) := by ring
      _ ≤ _ := h2
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL (by positivity))
          (Real.sqrt_nonneg _)

/-- **`thm:open` from exceptional-set diagonal bounds**: if the gaps `G` have diagonal sums
bounded by `B > 0` off at most `E` dilations and by `√q` everywhere, then `thm:open` holds on
every rotation of `E_{a,b} g` and `E_{a,b} g E_{c,d}` with `G g`. -/
theorem openWordCancellationOn_of_exceptional_diag {B : ℝ} {E : ℕ} {G : OpenPath → Prop}
    (hB : 0 < B) (h : ExceptionalDiagGap B E G) :
    OpenWordCancellationOn (RotClosure (MellinGapShape G)) :=
  (bounded_mellinGapShape h).rot.openWordCancellationOn
    (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by positivity)))

/-- A deterministic gap `g.map det` with `g` a non-degenerate single-`U` gap. -/
def IsNonDegenerateSingleUOpenGap (g : OpenPath) : Prop :=
  ∃ g' : List DetLetter, g = g'.map OpenLetter.det ∧ IsNonDegenerateSingleUGap g'

/-- **The non-degenerate single-`U` gaps have diagonal sums at most `12` off the four
dilations `{1, -1, 4, 1/4}`**, over every finite field with `q ≡ 1 (mod 4)`. -/
theorem exceptionalDiagGap_nonDegenerate :
    ExceptionalDiagGap 12 4 IsNonDegenerateSingleUOpenGap := by
  rintro g ⟨g', rfl, hg'⟩ F _ _ _ hq
  obtain ⟨k₁, k₂, π, hgap, hnd⟩ := id hg'
  exact ⟨badSet hq, card_badSet_le hq, abs_diagSum_le_of_nonDegenerateSingleUGap hq hg',
    abs_diagSum_maskListGap_le_sqrt hq hgap⟩

/-- **The single-`U` closed shapes**: `E_{a,b} g` or `E_{a,b} g E_{c,d}` with `g` a
non-degenerate single-`U` mask-list gap. -/
def SingleUClosedShape (w : OpenPath) : Prop :=
  MellinGapShape IsNonDegenerateSingleUOpenGap w

/-- Some cyclic rotation is a single-`U` closed shape. -/
def IsSingleUClosedShape (w : OpenPath) : Prop := RotClosure SingleUClosedShape w

/-- **`thm:open` holds on every rotation of every single-`U` closed shape, with no
hypothesis.** -/
theorem openWordCancellationOn_singleUClosedShape :
    OpenWordCancellationOn IsSingleUClosedShape :=
  openWordCancellationOn_of_exceptional_diag (by norm_num) exceptionalDiagGap_nonDegenerate

theorem good_not_degenerate : ∀ x ∈ goodTriples, x ∉ degenerateTriples := by decide

theorem isNonDegenerate_of_good {g : List DetLetter} (h : GoodMaskGap g) :
    IsNonDegenerateSingleUGap g := by
  obtain ⟨k₁, k₂, π, hgap, hmem⟩ := h
  exact ⟨k₁, k₂, π, hgap, good_not_degenerate _ hmem⟩

/-- The single-`U` closed shapes contain the mask-list shapes of the earlier module. -/
theorem singleUClosedShape_of_maskListShape {w : OpenPath} (h : MaskListShape w) :
    SingleUClosedShape w := by
  obtain ⟨g, hg, ⟨a, b, rfl⟩ | ⟨a, b, c, d, rfl⟩⟩ := h
  · exact ⟨_, ⟨g, rfl, isNonDegenerate_of_good hg⟩, .inl ⟨a, b, rfl⟩⟩
  · exact ⟨_, ⟨g, rfl, isNonDegenerate_of_good hg⟩, .inr ⟨a, b, c, d, by simp⟩⟩

theorem isSingleUClosed_of_isMaskList {w : OpenPath} (h : IsMaskListMellinOnlyPath w) :
    IsSingleUClosedShape w :=
  h.mono fun _ => singleUClosedShape_of_maskListShape

/-- **The post-single-`U` residual family**: the ultra-residual family minus every rotation of
a single-`U` closed shape. -/
def IsPostSingleUResidualMellinOnlyPath (w : OpenPath) : Prop :=
  IsUltraResidualMellinOnlyPath w ∧ ¬ IsSingleUClosedShape w

/-- `thm:open` on the post-single-`U` residual family gives it on the ultra-residual family. -/
theorem openWordCancellationOn_ultra_of_postSingleU
    (hres : OpenWordCancellationOn IsPostSingleUResidualMellinOnlyPath) :
    OpenWordCancellationOn IsUltraResidualMellinOnlyPath := by
  refine (openWordCancellationOn_or openWordCancellationOn_singleUClosedShape hres).mono
    fun w hw => ?_
  by_cases h : IsSingleUClosedShape w
  · exact .inl h
  · exact .inr ⟨hw, h⟩

end Classification

/-! ## Section 10: witnesses -/

section Witness

open MellinOnlyPathClassification Paley.FreeProb.Row5FromMellinOnlyOpenWord MellinOpenWord

/-- `[E_{1,0}, d₁, U, R_j]` is a single-`U` closed shape. -/
theorem isSingleUClosed_openSinglePath : IsSingleUClosedShape openSinglePath :=
  RotClosure.self ⟨_, ⟨_, rfl, nonDegenerate_d1_conf_Rj⟩, .inl ⟨1, 0, rfl⟩⟩

/-- `[E_{1,0}, d₁, U, R_j, E_{1,0}]` is a single-`U` closed shape. -/
theorem isSingleUClosed_openMultiPath : IsSingleUClosedShape openMultiPath :=
  RotClosure.self ⟨_, ⟨_, rfl, nonDegenerate_d1_conf_Rj⟩, .inr ⟨1, 0, 1, 0, rfl⟩⟩

/-- **The previously open witnesses leave the residual family**: both were ultra-residual, and
neither is post-single-`U` residual. -/
theorem openWitnesses_closed :
    (IsUltraResidualMellinOnlyPath openSinglePath ∧
      ¬ IsPostSingleUResidualMellinOnlyPath openSinglePath) ∧
    (IsUltraResidualMellinOnlyPath openMultiPath ∧
      ¬ IsPostSingleUResidualMellinOnlyPath openMultiPath) :=
  ⟨⟨.inl isUltraResidualSingle_openSinglePath, fun h => h.2 isSingleUClosed_openSinglePath⟩,
    ⟨.inr isUltraResidualMulti_openMultiPath, fun h => h.2 isSingleUClosed_openMultiPath⟩⟩

/-- A rotation with a Mellin letter strictly inside is not a single-`U` closed shape. -/
theorem not_singleUClosedShape_of_mem {r : OpenPath} {a b : ℕ}
    (h : OpenLetter.mellin a b ∈ r.tail.dropLast) : ¬ SingleUClosedShape r := by
  rintro ⟨g, ⟨g', rfl, -⟩, ⟨a', b', rfl⟩ | ⟨a', b', c, d, rfl⟩⟩
  · have := List.mem_of_mem_dropLast h
    simp at this
  · simp at h

/-- `[E_{1,0}, d₁, U, R_j, E_{1,0}, U]`: two conference steps. -/
abbrev postWitnessPath : OpenPath :=
  [.mellin 1 0, .det (.mask false true), .det .confStep, .det (.perm permRj), .mellin 1 0,
    .det .confStep]

/-- **`[E_{1,0}, d₁, U, R_j, E_{1,0}, U]` is strictly residual**: admissible, Mellin-only, and
no rotation is closed, marginal or a collapse shape. -/
theorem isStrictResidualMulti_postWitnessPath :
    IsStrictResidualMultiMellinPath postWitnessPath := by
  have hd1 : ¬ dilationLetter (.det (.mask false true)) := id
  have hRj : ¬ dilationLetter (.det (.perm permRj)) := id
  have r₁ := openMulti_rot_aux (r := postWitnessPath) (by simp) (by simp) (by decide) hd1
    (by simp) (by simp [collapsingGaps, witnessGap, gapPath])
    (by simp [collapsingGaps, witnessGap, gapPath])
  have r₂ := openMulti_rot_aux (r := [.det (.mask false true), .det .confStep,
    .det (.perm permRj), .mellin 1 0, .det .confStep, .mellin 1 0]) (by simp) (by simp)
    (by decide) hd1 (by simp) (by simp [collapsingGaps, witnessGap, gapPath])
    (by simp [collapsingGaps, witnessGap, gapPath])
  have r₃ := openMulti_rot_aux (r := [.det .confStep, .det (.perm permRj), .mellin 1 0,
    .det .confStep, .mellin 1 0, .det (.mask false true)]) (by simp) (by simp) (by decide) hRj
    (by simp) (by simp [collapsingGaps, witnessGap, gapPath])
    (by simp [collapsingGaps, witnessGap, gapPath])
  have r₄ := openMulti_rot_aux (r := [.det (.perm permRj), .mellin 1 0, .det .confStep,
    .mellin 1 0, .det (.mask false true), .det .confStep]) (by simp) (by simp) (by decide) hRj
    (by simp) (by simp [collapsingGaps, witnessGap, gapPath])
    (by simp [collapsingGaps, witnessGap, gapPath])
  have r₅ := openMulti_rot_aux (r := [.mellin 1 0, .det .confStep, .mellin 1 0,
    .det (.mask false true), .det .confStep, .det (.perm permRj)]) (by simp) (by simp)
    (by decide) hd1 (by simp) (by simp [collapsingGaps, witnessGap, gapPath])
    (by simp [collapsingGaps, witnessGap, gapPath])
  have r₆ := openMulti_rot_aux (r := [.det .confStep, .mellin 1 0, .det (.mask false true),
    .det .confStep, .det (.perm permRj), .mellin 1 0]) (by simp) (by simp) (by decide) hd1
    (by simp) (by simp [collapsingGaps, witnessGap, gapPath])
    (by simp [collapsingGaps, witnessGap, gapPath])
  refine ⟨⟨fun s hs d h => by subst h; simp at hs,
    ⟨⟨.mellin 1 0, List.mem_cons_self, rfl⟩, ?_⟩, fun h => ?_, fun h => ?_⟩, fun h => ?_,
    by decide⟩
  · simp only [AdmissibleFrom, isOutsidePairStabGap, inPairStabGap, List.nil_append,
      List.cons_append]
    decide
  · rcases rotClosure_six h with h | h | h | h | h | h
    exacts [r₁.1.1 h, r₂.1.1 h, r₃.1.1 h, r₄.1.1 h, r₅.1.1 h, r₆.1.1 h]
  · rcases rotClosure_six h with h | h | h | h | h | h
    exacts [r₁.1.2 h, r₂.1.2 h, r₃.1.2 h, r₄.1.2 h, r₅.1.2 h, r₆.1.2 h]
  · rcases rotClosure_six h with h | h | h | h | h | h
    exacts [r₁.2 h, r₂.2 h, r₃.2 h, r₄.2 h, r₅.2 h, r₆.2 h]

/-- No rotation of `[E_{1,0}, d₁, U, R_j, E_{1,0}, U]` is a single-`U` closed shape. -/
theorem not_isSingleUClosed_postWitnessPath : ¬ IsSingleUClosedShape postWitnessPath := by
  intro h
  rcases rotClosure_six h with h | h | h | h | h | h <;>
    exact not_singleUClosedShape_of_mem (a := 1) (b := 0) (by simp) h

/-- **An honest boundary**: `[E_{1,0}, d₁, U, R_j, E_{1,0}, U]`, with two conference steps, is
in the post-single-`U` residual family. -/
theorem isPostSingleUResidual_postWitnessPath :
    IsPostSingleUResidualMellinOnlyPath postWitnessPath :=
  ⟨.inr ⟨isStrictResidualMulti_postWitnessPath,
    fun h => not_isSingleUClosed_postWitnessPath (isSingleUClosed_of_isMaskList h)⟩,
    not_isSingleUClosed_postWitnessPath⟩

end Witness

/-! ## Section 11: the frozen Row 5 conjunction from the post-single-`U` residual family -/

section FrozenRow5

open MellinOnlyPathClassification Paley.FreeProb.Row5FromMellinOnlyOpenWord

/-- **The literal frozen Row 5 conjunction** from `lem:marginal` and `thm:open` on the
post-single-`U` residual family. -/
theorem cliqueBound_c68634297_of_marginal_and_postSingleUResidual
    (hmarg : Mellin.MellinMarginalStmt)
    (hres : OpenWordCancellationOn IsPostSingleUResidualMellinOnlyPath) :
    paleyCliqueConst ≤ ((Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) : ℝ) : EReal) ∧
      Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) < (68634297 / 100000000 : ℝ) :=
  cliqueBound_c68634297_of_marginal_and_ultraResidual hmarg
    (openWordCancellationOn_ultra_of_postSingleU hres)

/-- The same with the decimal literals `0.35330` and `0.68634297`. -/
theorem cliqueBound_c68634297_of_marginal_and_postSingleUResidual_decimal
    (hmarg : Mellin.MellinMarginalStmt)
    (hres : OpenWordCancellationOn IsPostSingleUResidualMellinOnlyPath) :
    paleyCliqueConst ≤ ((Real.sqrt (4 * (0.35330 : ℝ) / 3) : ℝ) : EReal) ∧
      Real.sqrt (4 * (0.35330 : ℝ) / 3) < 0.68634297 :=
  frozen_decimal_iff.mpr (cliqueBound_c68634297_of_marginal_and_postSingleUResidual hmarg hres)

end FrozenRow5

end Paley.Arithmetic.Row5AllSingleUClosed
