/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.Row6ModelEdgeBranchAndFiberBridge

/-!
# Color symmetry of the Row 6 fiber and integer certificates for complex forms
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.FreeProb.Row6FiberSymmetryAndEnginePush

open Paley.Tree Matrix Row6ModelEdgeBranchAndFiberBridge Row6FromOpenWordOnly.Cert68030
open Cholesky
open Row6FromOpenWordOnly

def ray (t : ℕ) : ℕ :=
  if t = 0 ∨ t % 3 = 1 then t else if t % 3 = 2 then t + 1 else t - 1

def flipIdx (i : Fin 235) : Fin 235 :=
  if i.val < 2 ∨ i.val = 234 then i else
    Fin.ofNat 235 (2 + 58 * ((i.val - 2) / 58 ^^^ 1) + ray ((i.val - 2) % 58))

/-- The two branches exchange their second and third separator rays. -/
def fiberFlip : Equiv.Perm (Fin 235) :=
  ⟨flipIdx, flipIdx, by decide +kernel, by decide +kernel⟩

private theorem twice (i : Fin 235) : fiberFlip (fiberFlip i) = i := fiberFlip.left_inv i

theorem fiberFlip_sq : fiberFlip * fiberFlip = 1 := Equiv.ext twice

private def col : Equiv.Perm (Fin 4) := Equiv.swap 2 3

set_option maxHeartbeats 4000000 in
-- Kernel reduction traverses the full separator data.
private theorem words : ∀ i : Fin 235, i.val ≠ 234 →
    cellWord (fiberFlip i).val = (cellWord i.val).map col := by decide +kernel

set_option maxHeartbeats 4000000 in
-- Kernel reduction traverses the full separator data.
private theorem stiffSwap : ∀ i j : Fin 58,
    stiffTable (ray i.val) (ray j.val) = stiffTable i.val j.val := by decide +kernel

local notation "Word" => List (Fin 4)

private theorem right_map (l : Word) (x y : FreeFourInv) (h : y.val = x.val.map col) :
    (rightMulList y (l.map col)).val = (rightMulList x l).val.map col := by
  induction l generalizing x y with
  | nil => exact h
  | cons a l ih =>
    apply ih
    by_cases ha : x.val.getLast? = some a <;> simp [rightMul, ha, h, List.map_dropLast]

private theorem strip_map (l : Word) (x y : FreeFourInv) (h : y.val = x.val.map col) :
    (treeStrip (l.map col) y).val = (treeStrip l x).val.map col := by
  induction l generalizing x y with
  | nil => exact h
  | cons a l ih =>
    apply ih
    rcases x with ⟨_ | ⟨b, t⟩, hx⟩ <;> rcases y with ⟨w, hy⟩ <;>
      simp only [List.map_nil, List.map_cons] at h <;> subst w
    · rfl
    · by_cases hb : b = a <;> simp [leftMul, hb]

private theorem colors_map (l : Word) : twoColors (l.map col) ↔ twoColors l := by
  constructor
  · rintro ⟨a, b, hab, h⟩
    refine ⟨col.symm a, col.symm b, col.symm.injective.ne hab, fun c hc => ?_⟩
    simpa only [← Equiv.eq_symm_apply] using h (col c) (List.mem_map_of_mem hc)
  · rintro ⟨a, b, hab, h⟩
    refine ⟨col a, col b, col.injective.ne hab, fun c hc => ?_⟩
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    simpa using h d hd

private theorem path_map (a b : Word) (k : ℕ) :
    pathEntry (a.map col) (b.map col) (altWordList 0 1 k) =
      pathEntry a b (altWordList 0 1 k) := by
  have ha (x y : Fin 4) (hx : col x = x) (hy : col y = y) :
      (altWordList x y k).map col = altWordList x y k := by
    induction k generalizing x y with
    | zero => rfl
    | succ k ih => simp [altWordList, hx, ih y x hy hx]
  have hr := right_map (altWordList 0 1 k ++ b) rootWord rootWord rfl
  rw [List.map_append, ha 0 1 (by decide) (by decide)] at hr
  simp only [pathEntry, strip_map a _ _ hr, List.length_map, colors_map]

private theorem layout : ∀ i : Fin 235,
    ((fiberFlip i).val = 234 ↔ i.val = 234) ∧
    ((fiberFlip i).val = 0 ↔ i.val = 0) ∧ ((fiberFlip i).val = 1 ↔ i.val = 1) ∧
    (2 ≤ (fiberFlip i).val ↔ 2 ≤ i.val) ∧
    (2 ≤ i.val → i.val ≠ 234 →
      ((fiberFlip i).val - 2) / 58 = ((i.val - 2) / 58 ^^^ 1) ∧
      ((fiberFlip i).val - 2) % 58 = ray ((i.val - 2) % 58)) := by decide +kernel

theorem fiberCoeff_flip (k : ℕ) (i j : Fin 235) :
    fiberCoeff k (fiberFlip i) (fiberFlip j) = fiberCoeff k i j := by
  obtain ⟨a, b, c, d, e⟩ := layout i
  obtain ⟨f, g, _, h, t⟩ := layout j
  have hx (x y : ℕ) : x ^^^ 1 = y ^^^ 1 ↔ x = y := by
    constructor
    · intro he
      have ht := congrArg (fun n : ℕ => n ^^^ 1) he
      rw [Nat.xor_assoc, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.xor_zero] at ht
      exact ht
    · exact fun he => he ▸ rfl
  simp only [fiberCoeff, of_apply, a, b, c, d, f, g, h, Fin.val_inj, Equiv.apply_eq_iff_eq]
  by_cases hj : j.val = 234
  · simp [hj]
  by_cases hi : i.val = 234
  · simp [hi]
  simp only [hi, hj, ↓reduceIte, words i hi, words j hj, path_map]
  by_cases di : 2 ≤ i.val
  · by_cases dj : 2 ≤ j.val
    · obtain ⟨ei, ri⟩ := e di hi
      obtain ⟨ej, rj⟩ := t dj hj
      simp only [ei, ej, hx, ri, rj, stiff, stiffSwap ⟨_, Nat.mod_lt (i.val - 2)
        (by decide)⟩ ⟨_, Nat.mod_lt (j.val - 2) (by decide)⟩]
    · simp [dj]
  · simp [di]

theorem fiberBand_flip (k : ℤ) (i j : Fin 235) :
    fiberBand k (fiberFlip i) (fiberFlip j) = fiberBand k i j := by
  unfold fiberBand
  split_ifs <;> simp [fiberCoeff_flip]

theorem nodeSymbol_flip (u : ℂ) (i j : Fin 235) :
    nodeSymbol u (fiberFlip i) (fiberFlip j) = nodeSymbol u i j := by
  simp [nodeSymbol, Matrix.sum_apply, fiberBand_flip]

local notation "Idx" => Fin 235
local notation "Mat" => Matrix Idx Idx ℂ

/-- Subtract the target margin before restricting the form. -/
def fiberForm (u : ℂ) (g m : ℝ) : Mat :=
  nodeSymbol u + diagonal (fun i : Idx => if i.val = 234 then ((sourceWeight * g : ℝ) : ℂ) else 0) -
    diagonal (fun _ => (m : ℂ))

private theorem form_flip (u : ℂ) (g m : ℝ) (i j : Idx) :
    fiberForm u g m (fiberFlip i) (fiberFlip j) = fiberForm u g m i j := by
  simp [fiberForm, diagonal_apply, nodeSymbol_flip, (layout i).1]

private theorem norm_term (x : ℂ) (r : ℝ) :
    (star x * (↑r * x)).re = r * ‖x‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [Complex.mul_re, Complex.mul_im]
  ring

theorem fiberForm_eval (u : ℂ) (g m : ℝ) (v : Idx → ℂ) :
    (star v ⬝ᵥ (fiberForm u g m *ᵥ v)).re =
      (star v ⬝ᵥ (nodeSymbol u *ᵥ v)).re + sourceWeight * g * ‖v 234‖ ^ 2 -
        m * cellNormSq v := by
  rw [fiberForm, sub_mulVec, add_mulVec, dotProduct_sub, dotProduct_add,
    Complex.sub_re, Complex.add_re]
  congr 2
  · rw [dotProduct, Finset.sum_eq_single (234 : Idx)]
    · rw [Pi.star_apply, mulVec_diagonal]
      exact norm_term _ _
    · intro i _ hi
      have h : i.val ≠ 234 := fun e => hi (Fin.ext e)
      simp [mulVec_diagonal, h]
    · simp
  · simp only [dotProduct, Complex.re_sum, Pi.star_apply, mulVec_diagonal, norm_term,
      cellNormSq, Finset.mul_sum]

/-- Number a pair by its smaller member, with the fixed points at the end. -/
def orbitIndex (i : Idx) : Fin 119 :=
  let a := min i.val (fiberFlip i).val
  Fin.ofNat 119 (if a < 2 then 116 + a else if a = 234 then 118
    else if a < 60 then a - 2 else a - 60)

def orbitRep (j : Fin 119) : Idx :=
  Fin.ofNat 235 (if j.val < 58 then j.val + 2 else if j.val < 116 then j.val + 60
    else if j.val = 118 then 234 else j.val - 116)

def pairIndex (i : Idx) : Fin 116 := Fin.ofNat 116 (orbitIndex i).val

def pairRep (j : Fin 116) : Idx := orbitRep (Fin.castLE (by decide) j)

private theorem orbit_data : ∀ i : Idx,
    orbitIndex (fiberFlip i) = orbitIndex i ∧
    (if i = fiberFlip i then orbitRep (orbitIndex i) = i
     else if i < fiberFlip i then
       orbitRep (orbitIndex i) = i ∧ pairRep (pairIndex i) = i
     else orbitRep (orbitIndex i) = fiberFlip i ∧ pairRep (pairIndex i) = fiberFlip i) :=
  by decide +kernel

def evenBasis : Matrix Idx (Fin 119) ℂ :=
  .of fun i j => if orbitIndex i = j then 1 else 0

def oddSign (i : Idx) : ℂ :=
  if i = fiberFlip i then 0 else if i < fiberFlip i then 1 else -1

def oddBasis : Matrix Idx (Fin 116) ℂ :=
  .of fun i j => if pairIndex i = j then oddSign i else 0

def evenFiberMat (u : ℂ) (g : ℝ) (m : ℝ := 0) : Matrix (Fin 119) (Fin 119) ℂ :=
  evenBasisᴴ * fiberForm u g m * evenBasis

def oddFiberMat (u : ℂ) (g : ℝ) (m : ℝ := 0) : Matrix (Fin 116) (Fin 116) ℂ :=
  oddBasisᴴ * fiberForm u g m * oddBasis

private theorem even_eval (x : Fin 119 → ℂ) (i : Idx) :
    (evenBasis *ᵥ x) i = x (orbitIndex i) := by
  simp [evenBasis, mulVec, dotProduct]

private theorem odd_eval (y : Fin 116 → ℂ) (i : Idx) :
    (oddBasis *ᵥ y) i = oddSign i * y (pairIndex i) := by
  simp [oddBasis, mulVec, dotProduct, ite_mul]

private theorem odd_flip (y : Fin 116 → ℂ) (i : Idx) :
    (oddBasis *ᵥ y) (fiberFlip i) = -(oddBasis *ᵥ y) i := by
  have ht : fiberFlip (fiberFlip i) = i := twice i
  simp only [odd_eval, oddSign, ht, pairIndex, (orbit_data i).1]
  split_ifs <;> first | ring1 | omega

theorem fiber_spanning (v : Idx → ℂ) :
    ∃ (x : Fin 119 → ℂ) (y : Fin 116 → ℂ), v = evenBasis *ᵥ x + oddBasis *ᵥ y := by
  refine ⟨fun j => (v (orbitRep j) + v (fiberFlip (orbitRep j))) / 2,
    fun j => (v (pairRep j) - v (fiberFlip (pairRep j))) / 2, ?_⟩
  funext i
  have h := (orbit_data i).2
  have ht : fiberFlip (fiberFlip i) = i := twice i
  simp only [Pi.add_apply, even_eval, odd_eval, oddSign]
  split_ifs at h ⊢ with he hl
  · rw [h, ← he]
    ring
  · rw [h.1, h.2]
    ring
  · rw [h.1, h.2, ht]
    ring

private theorem reindex (A : Mat) (h : ∀ i j, A (fiberFlip i) (fiberFlip j) = A i j)
    (v w : Idx → ℂ) :
    star v ⬝ᵥ (A *ᵥ w) = star (v ∘ fiberFlip) ⬝ᵥ (A *ᵥ (w ∘ fiberFlip)) := by
  simp only [mulVec, dotProduct, Pi.star_apply, Function.comp_apply]
  rw [← Equiv.sum_comp fiberFlip]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  rw [← Equiv.sum_comp fiberFlip]
  simp only [h]

theorem orthogonal_blocks (A : Mat) (h : ∀ i j, A (fiberFlip i) (fiberFlip j) = A i j)
    (x : Fin 119 → ℂ) (y : Fin 116 → ℂ) :
    star (evenBasis *ᵥ x) ⬝ᵥ (A *ᵥ (oddBasis *ᵥ y)) = 0 ∧
    star (oddBasis *ᵥ y) ⬝ᵥ (A *ᵥ (evenBasis *ᵥ x)) = 0 := by
  have he : (evenBasis *ᵥ x) ∘ fiberFlip = evenBasis *ᵥ x := by
    funext i
    simp only [Function.comp_apply, even_eval, (orbit_data i).1]
  have ho : (oddBasis *ᵥ y) ∘ fiberFlip = -(oddBasis *ᵥ y) := funext (odd_flip y)
  constructor
  · have ht := reindex A h (evenBasis *ᵥ x) (oddBasis *ᵥ y)
    rw [he, ho, mulVec_neg, dotProduct_neg] at ht
    exact (mul_eq_zero.mp (show (2 : ℂ) * _ = 0 by
      rw [two_mul, ← sub_neg_eq_add, sub_eq_zero]; exact ht)).resolve_left
      (by norm_num : (2 : ℂ) ≠ 0)
  · have ht := reindex A h (oddBasis *ᵥ y) (evenBasis *ᵥ x)
    rw [he, ho, star_neg, neg_dotProduct] at ht
    exact (mul_eq_zero.mp (show (2 : ℂ) * _ = 0 by
      rw [two_mul, ← sub_neg_eq_add, sub_eq_zero]; exact ht)).resolve_left
      (by norm_num : (2 : ℂ) ≠ 0)

private theorem compress {n : ℕ} (A : Mat) (B : Matrix Idx (Fin n) ℂ) (x : Fin n → ℂ) :
    star (B *ᵥ x) ⬝ᵥ (A *ᵥ (B *ᵥ x)) = star x ⬝ᵥ ((Bᴴ * A * B) *ᵥ x) := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]

/-- The fixed points contribute only to the even block. No normalization is needed. -/
theorem fiber_iff_blocks (u : ℂ) (g m : ℝ) :
    (∀ v : Idx → ℂ, m * cellNormSq v ≤
      (star v ⬝ᵥ (nodeSymbol u *ᵥ v)).re + sourceWeight * g * ‖v 234‖ ^ 2) ↔
    (∀ x, 0 ≤ (star x ⬝ᵥ (evenFiberMat u g m *ᵥ x)).re) ∧
    (∀ y, 0 ≤ (star y ⬝ᵥ (oddFiberMat u g m *ᵥ y)).re) := by
  have aux (v : Idx → ℂ) := (sub_nonneg (b := m * cellNormSq v)
    (a := (star v ⬝ᵥ (nodeSymbol u *ᵥ v)).re + sourceWeight * g * ‖v 234‖ ^ 2)).symm
  simp_rw [aux, ← fiberForm_eval]
  constructor
  · intro h
    constructor
    · intro x
      rw [evenFiberMat, ← compress]
      exact h _
    · intro y
      rw [oddFiberMat, ← compress]
      exact h _
  · rintro ⟨he, ho⟩ v
    obtain ⟨x, y, rfl⟩ := fiber_spanning v
    obtain ⟨h₁, h₂⟩ := orthogonal_blocks _ (form_flip u g m) x y
    rw [star_add, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, h₁, h₂,
      add_zero, zero_add, compress, compress, Complex.add_re]
    exact add_nonneg (he x) (ho y)

/-- Interleave the real and imaginary coordinates to keep triangular factors triangular. -/
def interleave (R I : Table) : Table := fun i j =>
  if i % 2 = j % 2 then R (i / 2) (j / 2)
  else if i % 2 = 0 then -I (i / 2) (j / 2) else I (i / 2) (j / 2)

def complexScaled (n : ℕ) (R I : Table) (d : ℤ) : Matrix (Fin n) (Fin n) ℂ :=
  .of fun i j => ⟨scaled n R d i j, scaled n I d i j⟩

variable {n : ℕ}

private def unpack (v : Fin n → ℂ) (k : Fin (n * 2)) : ℝ :=
  let p := finProdFinEquiv.symm k
  if p.2 = 0 then (v p.1).re else (v p.1).im

private theorem unpack_at (v : Fin n → ℂ) (i : Fin n) (b : Fin 2) :
    unpack v (finProdFinEquiv (i, b)) = if b = 0 then (v i).re else (v i).im := by
  simp [unpack]

private theorem component (R I : Table) (d : ℤ) (i j : Fin n) (a b : Fin 2) :
    scaled (n * 2) (interleave R I) d (finProdFinEquiv (i, a)) (finProdFinEquiv (j, b)) =
      if a = b then scaled n R d i j else if a = 0 then -scaled n I d i j
      else scaled n I d i j := by
  have hv (x : Fin n) (t : Fin 2) :
      (finProdFinEquiv (x, t)).val = t.val + 2 * x.val := rfl
  have hm (x : Fin n) (t : Fin 2) : (t.val + 2 * x.val) % 2 = t.val := by omega
  have hd (x : Fin n) (t : Fin 2) : (t.val + 2 * x.val) / 2 = x.val := by omega
  simp only [scaled, of_apply, interleave, hv, hm, hd, Fin.val_inj,
    show a.val = 0 ↔ a = 0 by omega]
  split_ifs <;> simp [neg_div]

private theorem unpack_form (R I : Table) (d : ℤ) (v : Fin n → ℂ) :
    star (unpack v) ⬝ᵥ (scaled (n * 2) (interleave R I) d *ᵥ unpack v) =
      (star v ⬝ᵥ (complexScaled n R I d *ᵥ v)).re := by
  have splitSum (f : Fin (n * 2) → ℝ) :
      ∑ k, f k = ∑ i : Fin n, (f (finProdFinEquiv (i, (0 : Fin 2))) +
        f (finProdFinEquiv (i, (1 : Fin 2)))) := by
    rw [← Equiv.sum_comp finProdFinEquiv f, Fintype.sum_prod_type]
    simp [Fin.sum_univ_two]
  simp only [mulVec, dotProduct, Pi.star_apply, star_trivial, splitSum, unpack_at, component,
    Finset.mul_sum, ← Finset.sum_add_distrib, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp [complexScaled, Complex.mul_re, Complex.mul_im]
  ring

/-- Division-free certificate for a complex matrix with a common integer denominator.
The two factors use the same scale. The defect and residual bounds are checked on
the interleaved real matrix, including both row and column bounds for the defect. -/
theorem hermitian_pos_of_int_cholesky {R I Lr Li Wr Wi : Table} {d f e r c s : ℤ}
    (h : checkCholeskyResidual (n * 2) (interleave R I) (interleave Lr Li)
      (interleave Wr Wi) d f e r c s = true) (v : Fin n → ℂ) (hv : v ≠ 0) :
    0 < (star v ⬝ᵥ (complexScaled n R I d *ᵥ v)).re := by
  rw [← unpack_form]
  apply (checkCholeskyResidual_sound h).dotProduct_mulVec_pos
  intro hz
  apply hv
  funext i
  have he (b : Fin 2) := congrFun hz (finProdFinEquiv (i, b))
  apply Complex.ext
  · simpa [unpack_at] using he 0
  · simpa [unpack_at] using he 1

/-! ## Integer evaluation at the real endpoints -/

private def letters : Word → ℕ
  | [] => 0
  | c :: l => (1 <<< c.val) ||| letters l

private lemma letters_lt (l : List (Fin 4)) : letters l < 2 ^ 4 := by
  induction l with
  | nil => decide +kernel
  | cons c l ih =>
    change (1 <<< c.val) ||| letters l < 2 ^ 4
    apply Nat.or_lt_two_pow _ ih
    fin_cases c <;> decide +kernel

private lemma letters_bit (l : List (Fin 4)) (c : Fin 4) :
    (letters l).testBit c.val = true ↔ c ∈ l := by
  induction l with
  | nil => simp [letters]
  | cons d l ih =>
    change ((1 <<< d.val) ||| letters l).testBit c.val = true ↔ _
    rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq, ih, List.mem_cons, Fin.val_inj, eq_comm (a := d)]

private def good (m : ℕ) : Bool :=
  let n := m &&& (m - 1)
  n &&& (n - 1) == 0

private lemma good_letters (l k : List (Fin 4)) :
    good (letters l ||| letters k) = true ↔ twoColors (l.reverse ++ k) := by
  have h : ∀ m : Fin 16, good m.val = true ↔ ∃ a b : Fin 4, a ≠ b ∧
      ∀ c : Fin 4, m.val.testBit c.val = true → c = a ∨ c = b := by decide +kernel
  simpa only [twoColors, List.mem_append, List.mem_reverse, Nat.testBit_or, Bool.or_eq_true,
    letters_bit] using h ⟨_, Nat.or_lt_two_pow (letters_lt l) (letters_lt k)⟩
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

private def dist : Word → Word → ℕ
  | a :: l, b :: k =>
    if a = b then dist l k else
    if good (letters (a :: l) ||| letters (b :: k)) then l.length + k.length + 2 else 21
  | [], k => if good (letters k) then k.length else 21
  | l, [] => if good (letters l) then l.length else 21

private lemma dist_eq (x y : FreeFourInv) :
    dist x.val y.val = if twoColors (treeStrip x.val y).val then
      (treeStrip x.val y).val.length else 21 := by
  have aux (u v : FreeFourInv) (hd : ∀ a, u.val.head? = some a → inBranch a v) :
      dist u.val v.val = if twoColors (treeStrip u.val v).val then
        (treeStrip u.val v).val.length else 21 := by
    simp only [strip_disjoint u v hd, ← good_letters, List.length_append, List.length_reverse]
    rcases u with ⟨_ | ⟨a, l⟩, hu⟩ <;> rcases v with ⟨_ | ⟨b, k⟩, hv⟩
    · simp [dist, letters, good]
    · simp [dist, letters]; split <;> simp_all
    · simp [dist, letters]; split <;> simp_all
    have hn : a ≠ b := fun e => hd a rfl (by rw [e]; rfl)
    simp [dist, hn, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    split <;> omega
  obtain ⟨l, hl⟩ := x
  induction l generalizing y with
  | nil => exact aux _ _ (by simp)
  | cons a l ih =>
    obtain ⟨_ | ⟨b, k⟩, hk⟩ := y
    · exact aux _ _ (by simp [inBranch])
    by_cases hab : a = b
    · subst b
      simp only [treeStrip, leftMul, ↓reduceDIte, dist, ↓reduceIte]
      exact ih ⟨k, isReduced_tail hk⟩ (isReduced_tail hl)
    · exact aux _ _ (by simp [inBranch, Ne.symm hab])

private lemma reduced_cells : ∀ i : Fin 234, isReduced (cellWord i.val) = true ∧
    (cellWord i.val).head? ≠ some 1 ∧
    (2 ≤ i.val → 2 ∈ cellWord i.val ∨ 3 ∈ cellWord i.val) ∧
    ((cellWord i.val).head? = some 0 → (cellWord i.val).tail.head? ≠ some 1) :=
  by decide +kernel

private def shiftWord (k : ℕ) := altWordList 0 1 (2 * k)

private lemma shift_succ (k : ℕ) : shiftWord (k + 1) = 0 :: 1 :: shiftWord k := by
  rw [shiftWord, Nat.mul_succ]
  rfl

private lemma shift_red (j : Fin 234) (k : ℕ) :
    isReduced (shiftWord k ++ cellWord j.val) = true := by
  induction k with
  | zero => exact (reduced_cells j).1
  | succ k ih =>
    rw [shift_succ, List.cons_append, List.cons_append]
    apply isReduced_cons_of_ne _ (by simp)
    apply isReduced_cons_of_ne ih
    intro b s e he
    subst b
    cases k with
    | zero => exact (reduced_cells j).2.1 (by rw [show cellWord j.val = 1 :: s from e]; rfl)
    | succ k => simp [shift_succ] at e

private theorem path_dist (i j : Fin 234) (k : ℕ) :
    pathEntry (cellWord i.val) (cellWord j.val) (shiftWord k) =
      (coeff (dist (cellWord i.val) (shiftWord k ++ cellWord j.val)) : ℝ) := by
  have hz (n : ℕ) (h : 20 < n) : coeff n = 0 := cert68030_coeff_signs.2.2.2 n h
  unfold pathEntry
  rw [rightMulList_root_eq (shift_red j k)]
  have e := dist_eq ⟨_, (reduced_cells i).1⟩ ⟨_, shift_red j k⟩
  simp only at e
  rw [e]
  dsimp only
  split_ifs with h h1 h2
  · rfl
  · exact (h1 h.1).elim
  · rw [hz _ (lt_of_not_ge fun hl => h ⟨h2, hl⟩), Rat.cast_zero]
  · rw [hz 21 (by decide), Rat.cast_zero]

private lemma far_dist (i j : Fin 234) (k : ℕ) (h : ¬(i.val < 2 ∧ j.val < 2)) :
    dist (cellWord i.val) (shiftWord (k + 2) ++ cellWord j.val) = 21 := by
  have bad (l : Word) (a : Word) (ha : 0 ∈ a) (hb : 1 ∈ a)
      (hc : ∀ c, c = 2 ∨ c = 3 → c ∈ cellWord i.val → c ∈ l) :
      good (letters l ||| letters (a ++ cellWord j.val)) ≠ true := by
    intro hg
    obtain ⟨x, y, _, hm⟩ := (good_letters _ _).mp hg
    have h0 := hm 0 (by simp [ha])
    have h1 := hm 1 (by simp [hb])
    have hx : 2 ∈ l ∨ 3 ∈ l ∨ 2 ∈ cellWord j.val ∨ 3 ∈ cellWord j.val := by
      by_cases hi : 2 ≤ i.val
      · rcases (reduced_cells i).2.2.1 hi with hi | hi
        · exact .inl (hc 2 (.inl rfl) hi)
        · exact .inr (.inl (hc 3 (.inr rfl) hi))
      exact .inr (.inr ((reduced_cells j).2.2.1 (by omega)))
    rcases hx with hx | hx | hx | hx
    · have := hm 2 (by simp [hx]); omega
    · have := hm 3 (by simp [hx]); omega
    · have := hm 2 (by simp [hx]); omega
    · have := hm 3 (by simp [hx]); omega
  have aux (l : Word) (a : Word) (ha : 0 ∈ a) (hb : 1 ∈ a)
      (hc : ∀ c, c = 2 ∨ c = 3 → c ∈ cellWord i.val → c ∈ l)
      (hd : l.head? ≠ a.head?) :
      dist l (a ++ cellWord j.val) = 21 := by
    have hn := bad l a ha hb hc
    cases a with
    | nil => simp at ha
    | cons b a =>
      cases l with
      | nil => simp [letters] at hn; simp [dist, letters, hn]
      | cons c l =>
        have he : c ≠ b := by simpa using hd
        simp only [List.cons_append] at hn ⊢
        simp [dist, he, hn]
  rw [shift_succ, shift_succ]
  by_cases he : (cellWord i.val).head? = some 0
  · have ht := (reduced_cells i).2.2.2 he
    obtain ⟨l, hl⟩ := List.head?_eq_some_iff.mp he
    rw [hl, List.cons_append, dist, ite_eq_left rfl]
    rw [hl] at ht
    apply aux _ _ (by simp) (by simp) _ ht
    intro c hc hm
    simp only [hl, List.mem_cons] at hm
    rcases hm with rfl | hm
    · omega
    exact hm
  exact aux _ _ (by simp) (by simp) (fun _ _ hm => hm) he

private def den : ℤ := 602112000000000000

private def kernelInt (k : ℕ) : ℤ :=
  [168530026494541824, -2602857811018752, -17369416917208832, -181268533927936,
    -262568558006272, -58526892784640, -60887204840448, -18844086919168, -15986388755456,
    -6244576457728, -4669107609600, -2149308628992, -1492359278592, -768839723008,
    -509289109504, -277916183552, -183707682816, -106794247168, -62780562432,
    -44819109888, -46026344448][k]?.getD 0

private lemma kernel_cast (k : ℕ) : (kernelInt k : ℂ) = den * (coeff k : ℂ) := by
  have he : (kernelInt k : ℚ) = den * coeff k := by
    by_cases hk : k < 21
    · exact (show ∀ i : Fin 21, (kernelInt i.val : ℚ) = den * coeff i.val
        by decide +kernel) ⟨k, hk⟩
    rw [cert68030_coeff_signs.2.2.2 k (by omega), mul_zero]
    unfold kernelInt
    rw [List.getElem?_eq_none (by simp; omega)]
    simp
  exact_mod_cast congrArg (fun a : ℚ => (a : ℂ)) he

private def entry (s : ℤ) (k i j : ℕ) : ℤ :=
  if j = 234 then
    if i = 0 ∧ k = 0 then 90316800000000000
    else if i = 1 ∧ k = 1 then s * 90316800000000000 else 0
  else if i = 234 then
    if j = 0 ∧ k = 0 then 90316800000000000 else 0
  else if k = 0 ∧ 2 ≤ i ∧ 2 ≤ j ∧ (i - 2) / 58 = (j - 2) / 58 then
    602112 * stiffTable ((i - 2) % 58) ((j - 2) % 58) +
      if i = j then 1204224000000 else 0
  else if k % 2 = 0 then
    kernelInt (dist (cellWord i) (shiftWord (k / 2) ++ cellWord j))
  else 0

private def lags (s : ℤ) (i j : ℕ) : ℤ :=
  entry s 1 i j + entry s 2 i j +
    if i < 2 ∧ j < 2 then total 20 (fun k => entry s (k + 3) i j) else 0

private def endpoint (s g : ℤ) : Table := fun i j =>
  entry s 0 i j + lags s i j + lags s j i +
    (if i = j then (if i = 234 then 1625702400 * g else 0) - 1927097344219 else 0)

/-!
At the real endpoints a diagonal rescaling and a single replacement column suffice.
For the even block, let C be the principal submatrix without the source and b its
coupling column. The weights approximate a multiple of C⁻¹ applied to the vector of ones.
The replacement column approximates a multiple of (-C⁻¹b, 1).
The kernel checks diagonal dominance after congruence, so no rounding estimate is needed.
The odd block only uses diagonal rescaling.
-/

private def imageCol (n : ℕ) (A : Table) (x : ℕ → ℤ) (i : ℕ) :=
  total n (fun j => A i j * x j)

private def shear (n : ℕ) (A : Table) (w x : ℕ → ℤ) : Table := fun i j =>
  if i = n - 1 then
    if j = n - 1 then total n (fun k => x k * imageCol n A x k) else w j * imageCol n A x j
  else if j = n - 1 then w i * imageCol n A x i else w i * A i j * w j

private def domRow (n : ℕ) (B : Table) (i : ℕ) :=
  decide (total n (fun j => ((B i j).natAbs : ℤ)) < 2 * B i i)

private def weights (i : ℕ) : ℤ :=
    [252932025221, 252932025221, 172142819262, 122820153187, 122820153187, 122612178044,
     91486871772, 91486871772, 91272803478, 81778891734, 81778891734, 81665983415,
     75998265562, 75998265562, 75907020353, 73958712999, 73958712999, 73914404170,
     72787896040, 72787896040, 72756079738, 72322660247, 72322660247, 72306673371,
     72057330552, 72057330552, 72046604293, 71936688313, 71936688313, 71931012517,
     71856905941, 71856905941, 71853239412, 71805433474, 71805433474, 71803399982,
     71725939905, 71725939905, 71724653060, 71644613787, 71644613787, 71643873500,
     71362938252, 71362938252, 71362471729, 71101129824, 71101129824, 71100853250,
     69728927119, 69728927119, 69728752282, 68816668088, 68816668088, 68816560766,
     61293875347, 61293875347, 61293808529, 58533738756, 58533738756, 58533714239,
     172142819262, 122820153187, 122612178044, 122820153187, 91486871772, 91272803478,
     91486871772, 81778891734, 81665983415, 81778891734, 75998265562, 75907020353,
     75998265562, 73958712999, 73914404170, 73958712999, 72787896040, 72756079738,
     72787896040, 72322660247, 72306673371, 72322660247, 72057330552, 72046604293,
     72057330552, 71936688313, 71931012517, 71936688313, 71856905941, 71853239412,
     71856905941, 71805433474, 71803399982, 71805433474, 71725939905, 71724653060,
     71725939905, 71644613787, 71643873500, 71644613787, 71362938252, 71362471729,
     71362938252, 71101129824, 71100853250, 71101129824, 69728927119, 69728752282,
     69728927119, 68816668088, 68816560766, 68816668088, 61293875347, 61293808529,
     61293875347, 58533738756, 58533714239, 58533738756, 172142819262, 122820153187,
     122820153187, 122612178044, 91486871772, 91486871772, 91272803478, 81778891734,
     81778891734, 81665983415, 75998265562, 75998265562, 75907020353, 73958712999,
     73958712999, 73914404170, 72787896040, 72787896040, 72756079738, 72322660247,
     72322660247, 72306673371, 72057330552, 72057330552, 72046604293, 71936688313,
     71936688313, 71931012517, 71856905941, 71856905941, 71853239412, 71805433474,
     71805433474, 71803399982, 71725939905, 71725939905, 71724653060, 71644613787,
     71644613787, 71643873500, 71362938252, 71362938252, 71362471729, 71101129824,
     71101129824, 71100853250, 69728927119, 69728927119, 69728752282, 68816668088,
     68816668088, 68816560766, 61293875347, 61293875347, 61293808529, 58533738756,
     58533738756, 58533714239, 172142819262, 122820153187, 122612178044, 122820153187,
     91486871772, 91272803478, 91486871772, 81778891734, 81665983415, 81778891734,
     75998265562, 75907020353, 75998265562, 73958712999, 73914404170, 73958712999,
     72787896040, 72756079738, 72787896040, 72322660247, 72306673371, 72322660247,
     72057330552, 72046604293, 72057330552, 71936688313, 71931012517, 71936688313,
     71856905941, 71853239412, 71856905941, 71805433474, 71803399982, 71805433474,
     71725939905, 71724653060, 71725939905, 71644613787, 71643873500, 71644613787,
     71362938252, 71362471729, 71362938252, 71101129824, 71100853250, 71101129824,
     69728927119, 69728752282, 69728927119, 68816668088, 68816560766, 68816668088,
     61293875347, 61293808529, 61293875347, 58533738756, 58533714239, 58533738756][i]?.getD 0

private def x0 (i : ℕ) : ℤ :=
    [-1077207697235, -1077207697235, -349890691818, -195808217173, -195808217173,
     -194531384070, -71001647695, -71001647695, -69329889774, -38899834196, -38899834196,
     -38163216453, -15642111024, -15642111024, -14945351383, -8524425123, -8524425123,
     -8225978078, -3764995293, -3764995293, -3526987577, -2066579794, -2066579794,
     -1956949313, -990686656, -990686656, -911880784, -552331348, -552331348, -513030993,
     -283587106, -283587106, -257046054, -161302418, -161302418, -147149524, -87502811,
     -87502811, -78290846, -50792893, -50792893, -45637101, -28746830, -28746830,
     -25438080, -17032075, -17032075, -15102843, -9958149, -9958149, -8737308, -6007253,
     -6007253, -5265193, -3673119, -3673119, -3151430, -2157698, -2157698, -1984608,
     -349890691818, -195808217173, -194531384070, -195808217173, -71001647695,
     -69329889774, -71001647695, -38899834196, -38163216453, -38899834196, -15642111024,
     -14945351383, -15642111024, -8524425123, -8225978078, -8524425123, -3764995293,
     -3526987577, -3764995293, -2066579794, -1956949313, -2066579794, -990686656,
     -911880784, -990686656, -552331348, -513030993, -552331348, -283587106, -257046054,
     -283587106, -161302418, -147149524, -161302418, -87502811, -78290846, -87502811,
     -50792893, -45637101, -50792893, -28746830, -25438080, -28746830, -17032075,
     -15102843, -17032075, -9958149, -8737308, -9958149, -6007253, -5265193, -6007253,
     -3673119, -3151430, -3673119, -2157698, -1984608, -2157698, -349890691818,
     -195808217173, -195808217173, -194531384070, -71001647695, -71001647695,
     -69329889774, -38899834196, -38899834196, -38163216453, -15642111024, -15642111024,
     -14945351383, -8524425123, -8524425123, -8225978078, -3764995293, -3764995293,
     -3526987577, -2066579794, -2066579794, -1956949313, -990686656, -990686656,
     -911880784, -552331348, -552331348, -513030993, -283587106, -283587106, -257046054,
     -161302418, -161302418, -147149524, -87502811, -87502811, -78290846, -50792893,
     -50792893, -45637101, -28746830, -28746830, -25438080, -17032075, -17032075,
     -15102843, -9958149, -9958149, -8737308, -6007253, -6007253, -5265193, -3673119,
     -3673119, -3151430, -2157698, -2157698, -1984608, -349890691818, -195808217173,
     -194531384070, -195808217173, -71001647695, -69329889774, -71001647695, -38899834196,
     -38163216453, -38899834196, -15642111024, -14945351383, -15642111024, -8524425123,
     -8225978078, -8524425123, -3764995293, -3526987577, -3764995293, -2066579794,
     -1956949313, -2066579794, -990686656, -911880784, -990686656, -552331348, -513030993,
     -552331348, -283587106, -257046054, -283587106, -161302418, -147149524, -161302418,
     -87502811, -78290846, -87502811, -50792893, -45637101, -50792893, -28746830,
     -25438080, -28746830, -17032075, -15102843, -17032075, -9958149, -8737308, -9958149,
     -6007253, -5265193, -6007253, -3673119, -3151430, -3673119, -2157698, -1984608,
     -2157698, 1000000000000][i]?.getD 0

private def x1 (i : ℕ) : ℤ :=
    [-835199936464, 835199936464, 197245542953, -124752017571, -124752017571,
     -125491988475, 26097636221, 26097636221, 24760604879, -20025741702, -20025741702,
     -20498876428, 3413632474, 3413632474, 2867871937, -3487932888, -3487932888,
     -3689287559, 405378199, 405378199, 222568866, -666254931, -666254931, -742258819,
     28884285, 28884285, -30595658, -140866253, -140866253, -168532839, -6771623,
     -6771623, -26513251, -33165764, -33165764, -43215753, -5071409, -5071409, -11849919,
     -8714642, -8714642, -12388193, -2242366, -2242366, -4654345, -2524132, -2524132,
     -3903154, -902510, -902510, -1787314, -808430, -808430, -1319197, -245609, -245609,
     -659620, -462913, -462913, -585721, 197245542953, -124752017571, -125491988475,
     -124752017571, 26097636221, 24760604879, 26097636221, -20025741702, -20498876428,
     -20025741702, 3413632474, 2867871937, 3413632474, -3487932888, -3689287559,
     -3487932888, 405378199, 222568866, 405378199, -666254931, -742258819, -666254931,
     28884285, -30595658, 28884285, -140866253, -168532839, -140866253, -6771623,
     -26513251, -6771623, -33165764, -43215753, -33165764, -5071409, -11849919, -5071409,
     -8714642, -12388193, -8714642, -2242366, -4654345, -2242366, -2524132, -3903154,
     -2524132, -902510, -1787314, -902510, -808430, -1319197, -808430, -245609, -659620,
     -245609, -462913, -585721, -462913, -197245542953, 124752017571, 124752017571,
     125491988475, -26097636221, -26097636221, -24760604879, 20025741702, 20025741702,
     20498876428, -3413632474, -3413632474, -2867871937, 3487932888, 3487932888,
     3689287559, -405378199, -405378199, -222568866, 666254931, 666254931, 742258819,
     -28884285, -28884285, 30595658, 140866253, 140866253, 168532839, 6771623, 6771623,
     26513251, 33165764, 33165764, 43215753, 5071409, 5071409, 11849919, 8714642, 8714642,
     12388193, 2242366, 2242366, 4654345, 2524132, 2524132, 3903154, 902510, 902510,
     1787314, 808430, 808430, 1319197, 245609, 245609, 659620, 462913, 462913, 585721,
     -197245542953, 124752017571, 125491988475, 124752017571, -26097636221, -24760604879,
     -26097636221, 20025741702, 20498876428, 20025741702, -3413632474, -2867871937,
     -3413632474, 3487932888, 3689287559, 3487932888, -405378199, -222568866, -405378199,
     666254931, 742258819, 666254931, -28884285, 30595658, -28884285, 140866253,
     168532839, 140866253, 6771623, 26513251, 6771623, 33165764, 43215753, 33165764,
     5071409, 11849919, 5071409, 8714642, 12388193, 8714642, 2242366, 4654345, 2242366,
     2524132, 3903154, 2524132, 902510, 1787314, 902510, 808430, 1319197, 808430, 245609,
     659620, 245609, 462913, 585721, 462913, 1000000000000][i]?.getD 0

private def rep (i : ℕ) :=
  if i < 58 then i + 2 else if i < 116 then i + 60 else if i = 118 then 234 else i - 116

private def paired (i : ℕ) :=
  if i < 58 then 60 + ray i else 176 + ray (i - 58)

private def block (a : ℤ) (A : Table) : Table := fun i j =>
  (if i < 116 then 2 else 1) * (A (rep i) (rep j) +
    if j < 116 then a * A (rep i) (paired j) else 0)

private def lastOdd (i : ℕ) : ℤ := if i = 115 then weights (rep i) else 0

private lemma entry_cast (s : ℤ) (hs : s = 1 ∨ s = -1) (k : ℕ) (i j : Idx) :
    (entry s k i.val j.val : ℂ) = den * (s : ℂ) ^ k * fiberCoeff k i j := by
  have he (hk : k % 2 = 0) : (s : ℂ) ^ k = 1 := by
    obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero hk
    rw [hm, pow_mul]
    rcases hs with rfl | rfl <;> norm_num
  simp only [fiberCoeff, of_apply, entry]
  by_cases hj : j.val = 234
  · simp only [hj, ↓reduceIte]
    by_cases h0 : i.val = 0 ∧ k = 0
    · rw [ite_eq_left h0, ite_eq_left (Or.inl h0), h0.2]
      norm_num [den, scaleSource]
    rw [ite_eq_right h0]
    by_cases h1 : i.val = 1 ∧ k = 1
    · rw [ite_eq_left h1, ite_eq_left (Or.inr h1), h1.2]
      norm_num [den, scaleSource]
      ring
    simp only [h0, h1, or_self, ↓reduceIte, mul_zero, Int.cast_zero]
  by_cases hi : i.val = 234
  · simp only [hj, hi, ↓reduceIte]
    split_ifs with h
    · rw [h.2]
      norm_num [den, scaleSource]
    · ring
  simp only [hj, hi, ↓reduceIte]
  split_ifs with h h' h''
  · rw [h.1]
    norm_num [stiff, delta, den]
    ring
  · rw [h.1]
    norm_num [stiff, den]
    ring
  · have hp := path_dist ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ (k / 2)
    have ht : shiftWord (k / 2) = altWordList 0 1 k := by
      unfold shiftWord
      rw [show 2 * (k / 2) = k by omega]
    simp only [ht] at hp
    rw [ht, hp, kernel_cast, he h'', mul_one, Complex.ofReal_ratCast]
  · ring

private lemma entry_far (s : ℤ) (i j : Idx) (h : ¬(i.val < 2 ∧ j.val < 2))
    (k : ℕ) : entry s (k + 3) i.val j.val = 0 := by
  simp only [entry, show k + 3 ≠ 0 by omega, show k + 3 ≠ 1 by omega, and_false,
    false_and, ↓reduceIte]
  split_ifs <;> try rfl
  have ht : (k + 3) / 2 = (k + 3) / 2 - 2 + 2 := by omega
  rw [ht, far_dist ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ _ h]
  decide +kernel

private lemma total_sum (n : ℕ) (f : ℕ → ℤ) :
    (total n f : ℂ) = ∑ i ∈ Finset.range n, (f i : ℂ) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    change ((total n f + f n : ℤ) : ℂ) = _
    rw [Int.cast_add, ih, Finset.sum_range_succ]

private lemma lags_cast (s : ℤ) (i j : Idx) :
    (lags s i.val j.val : ℂ) =
      ∑ k ∈ Finset.range 22, (entry s (k + 1) i.val j.val : ℂ) := by
  rw [show 22 = 2 + 20 by decide, Finset.sum_range_add, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp only [lags, Int.cast_add, Nat.add_comm 2, Nat.add_assoc]
  split
  · rw [total_sum]
  · rename_i h
    simp [entry_far s i j h]

private lemma band_sum (f : ℤ → ℂ) (n : ℕ) :
    ∑ k ∈ band n, f k = f 0 + (∑ k ∈ Finset.range n, f (k + 1 : ℤ)) +
      ∑ k ∈ Finset.range n, f (-(k + 1 : ℤ)) := by
  induction n with
  | zero => simp [band]
  | succ n ih =>
    have e : band (n + 1) = insert (-(n + 1 : ℤ)) (insert (n + 1 : ℤ) (band n)) := by
      ext
      simp only [band, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [e, Finset.sum_insert, Finset.sum_insert, ih, Finset.sum_range_succ,
      Finset.sum_range_succ]
    · ring
    · simp [band]
    · simp [band]; omega

private lemma symbol_cast (s : ℤ) (hs : s = 1 ∨ s = -1) (i j : Idx) :
    (den : ℂ) * nodeSymbol s i j =
      (entry s 0 i.val j.val : ℂ) + lags s i.val j.val + lags s j.val i.val := by
  simp only [nodeSymbol, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [band_sum, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, lags_cast, lags_cast]
  congr 1
  · congr 1
    · simp [fiberBand, entry_cast s hs]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    rw [fiberBand, ite_eq_right (by omega), ite_eq_right (by omega), entry_cast s hs]
    rw [show (k : ℤ) + 1 = ↑(k + 1 : ℕ) by omega, zpow_natCast, Int.natAbs_natCast,
      mul_assoc]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  rw [fiberBand, ite_eq_right (by omega), ite_eq_left (by omega), conjTranspose_apply,
    show (k : ℤ) + 1 = ↑(k + 1 : ℕ) by omega, Int.natAbs_neg, Int.natAbs_natCast,
    _root_.zpow_neg, zpow_natCast, ← inv_pow]
  have hi : (s : ℂ)⁻¹ = s := by rcases hs with rfl | rfl <;> norm_num
  rw [hi]
  have e := congrArg (star : ℂ → ℂ) (entry_cast s hs (k + 1) j i)
  simpa [mul_assoc] using e.symm

private def margin : ℝ :=
  1 / 10 ^ 6 + (1324985344219 / 375000000000) / (8 * 448 ^ 2)

private lemma endpoint_cast (s g : ℤ) (hs : s = 1 ∨ s = -1) (i j : Idx) :
    (endpoint s g i.val j.val : ℂ) =
      den * fiberForm s ((g : ℝ) / 10 ^ 8) margin i j := by
  simp only [fiberForm, Matrix.sub_apply, Matrix.add_apply, diagonal_apply, mul_sub,
    mul_add, symbol_cast s hs, endpoint, Int.cast_add, Fin.val_inj]
  split_ifs <;> norm_num [margin, sourceWeight, scaleSource, den] <;> ring

private lemma dist_symm (a b : Word) : dist a b = dist b a := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons c l ih =>
    cases b with
    | nil => rfl
    | cons d k =>
      by_cases he : c = d
      · subst d
        simp [dist, ih k]
      simp only [dist, he, Ne.symm he, ↓reduceIte, Nat.or_comm, Nat.add_comm l.length]

private lemma endpoint_symm (s g : ℤ) (i j : ℕ) :
    endpoint s g i j = endpoint s g j i := by
  have he : entry s 0 i j = entry s 0 j i := by
    have hd : ∀ a b, stiffTable a b = stiffTable b a := by
      intro a b
      unfold stiffTable
      split_ifs <;> first | rfl | rw [show a = b by omega]
    have ht (x y : ℕ) :
        (2 ≤ x ∧ 2 ≤ y ∧ (x - 2) / 58 = (y - 2) / 58) ↔
        (2 ≤ y ∧ 2 ≤ x ∧ (y - 2) / 58 = (x - 2) / 58) := by omega
    simp only [entry, shiftWord, Nat.zero_div, altWordList, List.nil_append,
      Nat.zero_mod, zero_ne_one, and_false, and_true, true_and, ↓reduceIte,
      ht j i, show j = i ↔ i = j from eq_comm]
    rw [hd ((j - 2) % 58), dist_symm (cellWord j)]
    split_ifs <;> first | rfl | omega
  simp only [endpoint, he, show j = i ↔ i = j from eq_comm]
  by_cases h : i = j
  · rw [h]
  simp [h, add_right_comm]

private def realMat (n : ℕ) (A : Table) : Matrix (Fin n) (Fin n) ℝ :=
  .of fun i j => A i.val j.val

private def changeBasis (n : ℕ) (w x : ℕ → ℤ) : Matrix (Fin n) (Fin n) ℝ :=
  .of fun i j => if j.val = n - 1 then x i.val else if i = j then w i.val else 0

private lemma change_entry (A : Table) (w x : ℕ → ℤ) (i j : Fin n) :
    (realMat n A * changeBasis n w x) i j =
      if j.val = n - 1 then (imageCol n A x i.val : ℝ) else A i.val j.val * (w j.val : ℝ) := by
  by_cases h : j.val = n - 1
  · simp [Matrix.mul_apply, changeBasis, realMat, h, imageCol, total_cast']
  simp [Matrix.mul_apply, changeBasis, realMat, h]

private lemma shear_eq (n : ℕ) (A : Table)
    (hs : ∀ i j : Fin n, A i.val j.val = A j.val i.val) (w x : ℕ → ℤ) :
    realMat n (shear n A w x) = (changeBasis n w x)ᵀ * (realMat n A * changeBasis n w x) := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [change_entry]
  simp only [transpose_apply, changeBasis, realMat, of_apply, shear]
  by_cases hi : i.val = n - 1 <;> by_cases hj : j.val = n - 1
  · simp [hi, hj, total_cast']
  · simp only [hi, hj, ↓reduceIte, imageCol, total_cast', Int.cast_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [hs j k]
    ring
  · simp [hi, hj]
  · simp [hi, hj, mul_assoc]

private lemma real_nonneg (n : ℕ) (A : Table)
    (hs : ∀ i j : Fin n, A i.val j.val = A j.val i.val) (w x : ℕ → ℤ)
    (h : every n (domRow n (shear n A w x)) = true) (v : Fin n → ℝ) :
    0 ≤ v ⬝ᵥ (realMat n A *ᵥ v) := by
  let T := changeBasis n w x
  have hd : (Tᵀ * (realMat n A * T)).PosDef := by
    apply Paley.Higher.posDef_of_strictDiagDom
    · have he : (realMat n A)ᵀ = realMat n A := Matrix.ext fun i j => by
        simp [realMat, hs j i]
      rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, he, Matrix.mul_assoc]
    · rw [← shear_eq n A hs]
      intro i
      have ht := of_decide_eq_true (every_spec' h i i.isLt)
      have hr : ((total n (fun j => ((shear n A w x i.val j).natAbs : ℤ)) : ℤ) : ℝ) <
          ((2 * shear n A w x i.val i.val : ℤ) : ℝ) := by exact_mod_cast ht
      rw [total_cast'] at hr
      simpa [realMat, Int.natCast_natAbs, Int.cast_abs] using hr
  have hin : Function.Injective T.mulVec := by
    intro a b he
    apply hd.mulVec_injective
    simp only [← mulVec_mulVec, he]
  obtain ⟨y, rfl⟩ := mulVec_surjective_iff_isUnit.mpr (mulVec_injective_iff_isUnit.mp hin) v
  have hp := hd.posSemidef.dotProduct_mulVec_nonneg y
  rw [star_trivial, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_mulVec] at hp
  simpa only [vecMul_transpose] using hp

private lemma complex_nonneg (A : Table)
    (hs : ∀ i j : Fin n, A i.val j.val = A j.val i.val) (w x : ℕ → ℤ)
    (h : every n (domRow n (shear n A w x)) = true)
    (B : Matrix (Fin n) (Fin n) ℂ) (hc : ∀ i j, (A i.val j.val : ℂ) = den * B i j)
    (v : Fin n → ℂ) : 0 ≤ (star v ⬝ᵥ (B *ᵥ v)).re := by
  have hp := real_nonneg n A hs w x h
  have hd : 0 < (den : ℝ) := by norm_num [den]
  apply nonneg_of_mul_nonneg_right _ hd
  refine le_of_le_of_eq (add_nonneg (hp (fun i => (v i).re)) (hp (fun i => (v i).im))) ?_
  simp only [mulVec, dotProduct, realMat, of_apply, Pi.star_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hr := congrArg Complex.re (hc i j)
  have hi := congrArg Complex.im (hc i j)
  simp only [Complex.intCast_re, Complex.intCast_im, Complex.mul_re, Complex.mul_im, zero_mul,
    add_zero, sub_zero] at hr hi
  simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re,
    Complex.conj_im, hr]
  linear_combination ((v i).re * (v j).im - (v i).im * (v j).re) * (-hi)

/-- Data for one complex integer Cholesky check. -/
structure BlockWitness where
  R : Table
  I : Table
  Lr : Table
  Li : Table
  Wr : Table
  Wi : Table
  d : ℤ
  f : ℤ
  e : ℤ
  r : ℤ
  c : ℤ
  s : ℤ

def BlockWitness.check (w : BlockWitness) (n : ℕ) : Bool :=
  checkCholeskyResidual (n * 2) (interleave w.R w.I) (interleave w.Lr w.Li)
    (interleave w.Wr w.Wi) w.d w.f w.e w.r w.c w.s

private theorem block_bound (w : BlockWitness) (h : w.check n = true) (v : Fin n → ℂ) :
    0 ≤ (star v ⬝ᵥ (complexScaled n w.R w.I w.d *ᵥ v)).re := by
  by_cases hv : v = 0
  · simp [hv]
  exact (hermitian_pos_of_int_cholesky (Lr := w.Lr) (Li := w.Li) (Wr := w.Wr)
    (Wi := w.Wi) (f := w.f) (e := w.e) (r := w.r) (c := w.c) (s := w.s) h v hv).le

/-- Once the two blocks are given in integer coordinates, each needs one Boolean check. -/
theorem fiber_of_cholesky (u : ℂ) (g m : ℝ) (a b : BlockWitness)
    (ha : evenFiberMat u g m = complexScaled 119 a.R a.I a.d)
    (hb : oddFiberMat u g m = complexScaled 116 b.R b.I b.d)
    (ca : a.check 119 = true) (cb : b.check 116 = true) (v : Idx → ℂ) :
    m * cellNormSq v ≤
      (star v ⬝ᵥ (nodeSymbol u *ᵥ v)).re + sourceWeight * g * ‖v 234‖ ^ 2 := by
  apply (fiber_iff_blocks u g m).mpr _ v
  rw [ha, hb]
  exact ⟨block_bound a ca, block_bound b cb⟩

private def idxEquiv : Fin 119 ⊕ Fin 116 ≃ Idx where
  toFun := Sum.elim orbitRep (fun j => fiberFlip (pairRep j))
  invFun i := if i ≤ fiberFlip i then Sum.inl (orbitIndex i) else Sum.inr (pairIndex i)
  left_inv := by
    rintro (i | i)
    · exact (show ∀ i : Fin 119, (if orbitRep i ≤ fiberFlip (orbitRep i) then
        Sum.inl (orbitIndex (orbitRep i)) else Sum.inr (pairIndex (orbitRep i))) =
          Sum.inl i by decide +kernel) i
    · exact (show ∀ i : Fin 116, (if fiberFlip (pairRep i) ≤ fiberFlip (fiberFlip (pairRep i))
        then Sum.inl (orbitIndex (fiberFlip (pairRep i)))
        else Sum.inr (pairIndex (fiberFlip (pairRep i)))) = Sum.inr i by decide +kernel) i
  right_inv := by
    intro i
    have h := (orbit_data i).2
    dsimp only
    split_ifs at h ⊢ with hi hl <;> try omega
    · exact h
    · exact h.1
    change fiberFlip (pairRep (pairIndex i)) = i
    rw [h.2]
    exact twice i

private def mult (a : ℤ) (i : ℕ) : ℤ := if i < 116 then a else 0

private def Sparse (a : ℤ) (B : Matrix Idx (Fin n) ℂ) (r : Fin n → Idx) : Prop :=
  ∀ (j : Fin n) (f : Idx → ℂ), ∑ i, B i j * f i =
    f (r j) + (mult a j.val : ℂ) * f (fiberFlip (r j))

private lemma sparse_even : Sparse 1 evenBasis orbitRep := by
  intro j f
  have h : ∀ i, orbitIndex (orbitRep i) = i := by decide +kernel
  have he : ∀ i, orbitIndex (fiberFlip (pairRep i)) = Fin.castLE (by decide : 116 ≤ 119) i :=
    by decide +kernel
  rw [← Equiv.sum_comp idxEquiv, Fintype.sum_sum_type]
  simp only [idxEquiv, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, evenBasis, of_apply,
    h, he, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hj : j.val < 116
  · let k : Fin 116 := ⟨j.val, hj⟩
    have e (i : Fin 116) : Fin.castLE (by decide : 116 ≤ 119) i = j ↔ i = k := by
      simp [Fin.ext_iff, k]
    simp [e, mult, hj, pairRep, k]
  · have e (i : Fin 116) : Fin.castLE (by decide : 116 ≤ 119) i ≠ j := by
      intro hij
      subst j
      exact hj i.isLt
    simp [e, mult, hj]

private lemma sparse_odd : Sparse (-1) oddBasis pairRep := by
  intro j f
  have h : ∀ i, pairIndex (pairRep i) = i ∧ pairRep i < fiberFlip (pairRep i) :=
    by decide +kernel
  have he : ∀ i, pairIndex (fiberFlip (pairRep i)) = i := by decide +kernel
  have hf (i : Fin 119) : oddBasis (orbitRep i) j =
      if i = Fin.castLE (by decide : 116 ≤ 119) j then 1 else 0 := by
    by_cases hi : i.val < 116
    · let k : Fin 116 := ⟨i.val, hi⟩
      have eq : orbitRep i = pairRep k := rfl
      have e : i = Fin.castLE (by decide : 116 ≤ 119) j ↔ k = j := by simp [Fin.ext_iff, k]
      simp [eq, oddBasis, (h k).1, oddSign, (h k).2.ne, (h k).2, e]
    have hk : orbitRep i = fiberFlip (orbitRep i) :=
      (show ∀ i : Fin 119, ¬i.val < 116 → orbitRep i = fiberFlip (orbitRep i)
        by decide +kernel) i hi
    have hn : i ≠ Fin.castLE (by decide : 116 ≤ 119) j := fun e => hi (e ▸ j.isLt)
    simp only [oddBasis, of_apply, oddSign, ← hk, ↓reduceIte, ite_self, hn]
  have hg (i : Fin 116) : oddBasis (fiberFlip (pairRep i)) j = if i = j then -1 else 0 := by
    have ht : fiberFlip (fiberFlip (pairRep i)) = pairRep i := twice _
    simp [oddBasis, he, oddSign, ht, (h i).2.ne.symm, (h i).2.not_gt]
  rw [← Equiv.sum_comp idxEquiv, Fintype.sum_sum_type]
  simp [idxEquiv, hf, hg, ite_mul, mult, j.isLt]
  rfl

private lemma block_cast (s g : ℤ) (hs : s = 1 ∨ s = -1)
    (a : ℤ) (B : Matrix Idx (Fin n) ℂ) (r : Fin n → Idx)
    (hb : Sparse a B r) (hr : ∀ i, (r i).val = rep i.val)
    (hp : ∀ i, i.val < 116 → (fiberFlip (r i)).val = paired i.val)
    (hf : ∀ i, ¬(i.val < 116) → fiberFlip (r i) = r i)
    (ha : a = 1 ∨ (a = -1 ∧ n ≤ 116)) (i j : Fin n) :
    (block a (endpoint s g) i.val j.val : ℂ) =
      den * (Bᴴ * fiberForm s (g / (10 ^ 8 : ℝ)) margin * B) i j := by
  let F := fiberForm s (g / (10 ^ 8 : ℝ)) margin
  have colPick (k : Idx) :
      (F * B) k j = F k (r j) + (mult a j.val : ℂ) * F k (fiberFlip (r j)) := by
    rw [Matrix.mul_apply]
    simpa only [mul_comm] using hb j (F k)
  have rowPick : (Bᴴ * (F * B)) i j =
      (F * B) (r i) j + (mult a i.val : ℂ) * (F * B) (fiberFlip (r i)) j := by
    have h := congrArg (star : ℂ → ℂ) (hb i (fun k => star ((F * B) k j)))
    simpa [Matrix.mul_apply, star_sum, mul_comm] using h
  have flip (x y : Idx) : F (fiberFlip x) (fiberFlip y) = F x y := form_flip ..
  have aux : F (fiberFlip (r i)) (r j) = F (r i) (fiberFlip (r j)) := by
    rw [← flip (r i) (fiberFlip (r j)), show fiberFlip (fiberFlip (r j)) = r j from twice _]
  rw [Matrix.mul_assoc, rowPick, colPick, colPick, flip, aux]
  have hc (x y : Idx) : (endpoint s g x.val y.val : ℂ) = den * F x y := endpoint_cast s g hs x y
  simp only [block, mult, ← hr]
  by_cases hj : j.val < 116
  · rw [ite_eq_left hj, ← hp j hj]
    simp only [Int.cast_mul, Int.cast_add, hc, hj, ↓reduceIte]
    by_cases hi : i.val < 116
    · rcases ha with rfl | ⟨rfl, _⟩ <;> simp [hi] <;> ring
    simp [hi]
    ring
  · have ha' : a = 1 := ha.resolve_right (by omega)
    simp only [hj, ↓reduceIte, Int.cast_mul, Int.cast_add, hc, hf j hj, ha']
    split <;> norm_num
    ring

private lemma compressed_symm (s g : ℤ) (hs : s = 1 ∨ s = -1)
    (B : Matrix Idx (Fin n) ℂ) (hb : Bᴴ = Bᵀ)
    (A : Table) (hc : ∀ i j : Fin n, (A i.val j.val : ℂ) =
      den * (Bᴴ * fiberForm s (g / (10 ^ 8 : ℝ)) margin * B) i j)
    (i j : Fin n) : A i.val j.val = A j.val i.val := by
  let F := fiberForm s (g / (10 ^ 8 : ℝ)) margin
  have ht : Fᵀ = F := by
    ext a b
    rw [transpose_apply]
    apply mul_left_cancel₀ (show (den : ℂ) ≠ 0 by norm_num [den])
    unfold F
    rw [← endpoint_cast s g hs, ← endpoint_cast s g hs, endpoint_symm s g b.val a.val]
  have ht' : (Bᴴ * F * B)ᵀ = Bᴴ * F * B := by
    rw [hb, transpose_mul, transpose_mul, transpose_transpose, ht, Matrix.mul_assoc]
  apply Int.cast_injective (α := ℂ)
  rw [hc, hc]
  exact congrArg ((den : ℂ) * ·) (congrArg (fun C => C j i) ht')

private lemma even_cast (s g : ℤ) (hs : s = 1 ∨ s = -1) (i j : Fin 119) :
    (block 1 (endpoint s g) i.val j.val : ℂ) =
      den * evenFiberMat s (g / (10 ^ 8 : ℝ)) margin i j :=
  block_cast s g hs 1 evenBasis orbitRep sparse_even (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (.inl rfl) i j

private lemma odd_cast (s g : ℤ) (hs : s = 1 ∨ s = -1) (i j : Fin 116) :
    (block (-1) (endpoint 1 119718774) i.val j.val : ℂ) =
      den * oddFiberMat s (g / (10 ^ 8 : ℝ)) margin i j := by
  rw [oddFiberMat, ← block_cast s g hs (-1) oddBasis pairRep sparse_odd (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (.inr ⟨rfl, le_rfl⟩) i j]
  have he (p q : ℕ) (hp : p ≠ 234) (hq : q ≠ 234) :
      endpoint 1 119718774 p q = endpoint s g p q := by
    simp [endpoint, lags, entry, hp, hq]
  have h : ∀ k : Fin 116, rep k.val ≠ 234 ∧ paired k.val ≠ 234 := by decide +kernel
  simp only [block, he _ _ (h i).1 (h j).1, he _ _ (h i).1 (h j).2]

private theorem endpoint_bound (s g : ℤ) (hs : s = 1 ∨ s = -1) (x : ℕ → ℤ)
    (he : every 119 (domRow 119 (shear 119 (block 1 (endpoint s g))
      (weights ∘ rep) (x ∘ rep))) = true)
    (ho : every 116 (domRow 116 (shear 116 (block (-1) (endpoint 1 119718774))
      (weights ∘ rep) lastOdd)) = true) (v : Idx → ℂ) :
    margin * cellNormSq v ≤
      (star v ⬝ᵥ (nodeSymbol (nodePhase s (0 / 448)) *ᵥ v)).re +
        sourceWeight * (g / (10 ^ 8 : ℝ)) * ‖v 234‖ ^ 2 := by
  have hz : nodePhase s (0 / 448) = (s : ℂ) := by apply Complex.ext <;> simp [nodePhase]
  rw [hz]
  apply (fiber_iff_blocks ..).mpr _ v
  have eb : evenBasisᴴ = evenBasisᵀ := by
    ext i j
    simp [evenBasis, apply_ite star]
  have ob : oddBasisᴴ = oddBasisᵀ := by
    ext i j
    simp [oddBasis, oddSign, apply_ite star]
  exact ⟨complex_nonneg _ (compressed_symm s g hs _ eb _ (even_cast s g hs)) _ _ he _
    (even_cast s g hs), complex_nonneg _ (compressed_symm s g hs _ ob _ (odd_cast s g hs))
      _ _ ho _ (odd_cast s g hs)⟩

set_option maxHeartbeats 1000000000 in
-- Evaluate the integral row inequalities for the whole block.
private theorem oddCheck : every 116 (domRow 116 (shear 116
    (block (-1) (endpoint 1 119718774)) (weights ∘ rep) lastOdd)) = true := by decide +kernel

set_option maxHeartbeats 1000000000 in
-- Evaluate the integral row inequalities for the whole block.
private theorem evenCheck₀ : every 119 (domRow 119 (shear 119
    (block 1 (endpoint 1 119718774)) (weights ∘ rep) (x0 ∘ rep))) = true := by decide +kernel

set_option maxHeartbeats 1000000000 in
-- Evaluate the integral row inequalities for the whole block.
private theorem evenCheck₁ : every 119 (domRow 119 (shear 119
    (block 1 (endpoint (-1) 92830917)) (weights ∘ rep) (x1 ∘ rep))) = true := by decide +kernel

/-- Full fiber inequality at the real endpoint of the plus chart. -/
theorem fiber_plus_zero (v : Idx → ℂ) :
    (1 / 10 ^ 6 + (1324985344219 / 375000000000) / (8 * 448 ^ 2)) * cellNormSq v ≤
      (star v ⬝ᵥ (nodeSymbol (nodePhase 1 (0 / 448)) *ᵥ v)).re +
        sourceWeight * (119718774 / 10 ^ 8) * ‖v 234‖ ^ 2 := by
  simpa only [margin, Int.cast_ofNat] using
    endpoint_bound 1 119718774 (Or.inl rfl) x0 evenCheck₀ oddCheck v

/-- Full fiber inequality at the real endpoint of the minus chart. -/
theorem fiber_minus_zero (v : Idx → ℂ) :
    (1 / 10 ^ 6 + (1324985344219 / 375000000000) / (8 * 448 ^ 2)) * cellNormSq v ≤
      (star v ⬝ᵥ (nodeSymbol (nodePhase (-1) (0 / 448)) *ᵥ v)).re +
        sourceWeight * (92830917 / 10 ^ 8) * ‖v 234‖ ^ 2 := by
  simpa only [margin, Int.cast_ofNat] using
    endpoint_bound (-1) 92830917 (Or.inr rfl) x1 evenCheck₁ oddCheck v

end Paley.FreeProb.Row6FiberSymmetryAndEnginePush
