/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.Toolkit.ProductCriterionAlgebra
public import Paley.Arithmetic.SL2SymPowerAlg
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Highest weights and exponential representations of SL₂

The standard coordinates correspond to the ordinary monomials of degree d.
Only representations exponential on both root groups enter the group classification.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.Arithmetic.ProductCriterion

open Module SL2SymPower Matrix
open scoped MonoidAlgebra

universe u v
variable {E : Type u} [Field E] {V W : Type*} [AddCommGroup V] [Module E V]
  [AddCommGroup W] [Module E W]

/-- The three bracket identities, evaluated on vectors. -/
structure SL2Triple (E V : Type*) [Field E] [AddCommGroup V] [Module E V] where
  H : End E V
  X : End E V
  Y : End E V
  hx : ∀ v, H (X v) = X (H v) + (2 : E) • X v
  hy : ∀ v, H (Y v) = Y (H v) - (2 : E) • Y v
  xy : ∀ v, X (Y v) = Y (X v) + H v

namespace SL2Triple

variable (T : SL2Triple E V) (U : SL2Triple E W)

/-- A linear intertwiner of the three operators. -/
def Intertwines (f : V →ₗ[E] W) : Prop :=
  (∀ v, f (T.H v) = U.H (f v)) ∧ (∀ v, f (T.X v) = U.X (f v)) ∧
    ∀ v, f (T.Y v) = U.Y (f v)

/-- No nonzero proper common invariant subspace. -/
def Irreducible : Prop :=
  Nontrivial V ∧ ∀ S : Submodule E V, (∀ v ∈ S, T.H v ∈ S) →
    (∀ v ∈ S, T.X v ∈ S) → (∀ v ∈ S, T.Y v ∈ S) → S = ⊥ ∨ S = ⊤

variable {T} {a : E} {x : V}

/-- A highest-weight vector of weight a. -/
structure Highest (T : SL2Triple E V) (a : E) (x : V) : Prop where
  ne : x ≠ 0
  weight : T.H x = a • x
  kill : T.X x = 0

theorem Highest.weight_pow (h : T.Highest a x) (j : ℕ) :
    T.H ((T.Y ^ j) x) = (a - 2 * j) • (T.Y ^ j) x := by
  induction j with
  | zero => simpa using h.weight
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp, T.hy, ih, map_smul, ← sub_smul]
    push_cast
    congr 1
    ring

theorem Highest.raise_pow (h : T.Highest a x) (j : ℕ) :
    T.X ((T.Y ^ (j + 1)) x) = ((j + 1 : E) * (a - j)) • (T.Y ^ j) x := by
  induction j with
  | zero => simp [T.xy, h.kill, h.weight]
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp, T.xy, ih, map_smul, h.weight_pow,
      ← mul_apply_eq_comp, ← pow_succ', ← add_smul]
    push_cast
    congr 1
    ring

variable [CharZero E]

private theorem independent (H : End E V) {b : E} (hb : b ≠ 0) {d : ℕ}
    (w : ℕ → V) (hw : ∀ j, H (w j) = (a + b * j) • w j)
    (hn : ∀ j ≤ d, w j ≠ 0) :
    LinearIndependent E (fun i : Fin (d + 1) => w i.val) := by
  apply H.eigenvectors_linearIndependent' (fun i => a + b * i.val)
  · intro i j hij
    exact Fin.ext (Nat.cast_injective (mul_left_cancel₀ hb (add_left_cancel hij)))
  · intro i
    exact ⟨End.mem_eigenspace_iff.mpr (hw _), hn _ (by omega)⟩

private theorem last_index [FiniteDimensional E V] (H A : End E V) {b : E} (hb : b ≠ 0)
    (hx : x ≠ 0) (hw : ∀ j : ℕ, H ((A ^ j) x) = (a + b * j) • (A ^ j) x) :
    ∃ d : ℕ, (∀ j ≤ d, (A ^ j) x ≠ 0) ∧ (A ^ (d + 1)) x = 0 := by
  classical
  have ex : ∃ n : ℕ, (A ^ n) x = 0 := by
    by_contra! hn
    have h := (independent H hb _ hw (d := finrank E V)
      (fun j _ => hn j)).fintype_card_le_finrank
    simp at h
  have hp : Nat.find ex ≠ 0 := by
    intro e
    have z := Nat.find_spec ex
    rw [e] at z
    exact hx z
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hp
  exact ⟨d, fun j hj => Nat.find_min ex (by omega), by
    rw [← Nat.succ_eq_add_one, ← hd]; exact Nat.find_spec ex⟩

theorem highest [FiniteDimensional E V] [IsAlgClosed E] [Nontrivial V]
    (T : SL2Triple E V) : ∃ a x, T.Highest a x := by
  obtain ⟨a, ha⟩ := T.H.exists_eigenvalue
  obtain ⟨x, hx, hn⟩ := ha.exists_hasEigenvector
  have hw : ∀ j : ℕ, T.H ((T.X ^ j) x) = (a + 2 * j) • (T.X ^ j) x := by
    intro j
    induction j with
    | zero => simpa using End.mem_eigenspace_iff.mp hx
    | succ j ih =>
      rw [pow_succ', mul_apply_eq_comp, T.hx, ih, map_smul, ← add_smul]
      push_cast
      congr 1
      ring
  obtain ⟨d, hd, hz⟩ := last_index T.H T.X (by norm_num : (2 : E) ≠ 0) hn hw
  rw [pow_succ', mul_apply_eq_comp] at hz
  exact ⟨_, _, hd d le_rfl, hw d, hz⟩

def chain (T : SL2Triple E V) (x : V) (d : ℕ) (i : Fin (d + 1)) := (T.Y ^ i.val) x

/-- A last nonzero lowering iterate determines the weight, even in infinite dimension. -/
theorem Highest.weight_of_last (h : T.Highest a x) {d : ℕ} (hd : (T.Y ^ d) x ≠ 0)
    (hz : (T.Y ^ (d + 1)) x = 0) : a = d := by
  have z := h.raise_pow d
  rw [hz, map_zero] at z
  have he := (smul_eq_zero.mp z.symm).resolve_right hd
  have hp : (d : E) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hp)

theorem Highest.terminate [FiniteDimensional E V] (h : T.Highest a x) :
    ∃ d : ℕ, a = d ∧ LinearIndependent E (T.chain x d) ∧ (T.Y ^ (d + 1)) x = 0 := by
  have hw : ∀ j : ℕ, T.H ((T.Y ^ j) x) = (a + -2 * j) • (T.Y ^ j) x := by
    simpa [sub_eq_add_neg] using h.weight_pow
  have hn : (-2 : E) ≠ 0 := by norm_num
  obtain ⟨d, hd, hz⟩ := last_index T.H T.Y hn h.ne hw
  refine ⟨d, ?_, independent T.H hn _ hw hd, hz⟩
  exact h.weight_of_last (hd d le_rfl) hz

end SL2Triple

namespace BinaryForm

variable (E) (d : ℕ)

abbrev B := Pi.basisFun E (Fin (d + 1))

def m (j : ℕ) : SymSpace E d :=
  if h : j ≤ d then B E d ⟨j, by omega⟩ else 0

def diagOp : End E (SymSpace E d) :=
  (B E d).constr E fun i => ((d : E) - 2 * i.val) • m E d i.val

def upOp : End E (SymSpace E d) :=
  (B E d).constr E fun i => (i.val : E) • m E d (i.val - 1)

def downOp : End E (SymSpace E d) :=
  (B E d).constr E fun i => ((d : E) - i.val) • m E d (i.val + 1)

variable {d}

private theorem bm (i : Fin (d + 1)) : B E d i = m E d i.val := by
  rw [m, dite_eq_left (by omega)]

private theorem dm {j : ℕ} (h : j ≤ d) :
    diagOp E d (m E d j) = ((d : E) - 2 * j) • m E d j := by
  conv => lhs; rw [m, dite_eq_left h]
  rw [diagOp, Basis.constr_basis]

private theorem um {j : ℕ} (h : j ≤ d) :
    upOp E d (m E d j) = (j : E) • m E d (j - 1) := by
  conv => lhs; rw [m, dite_eq_left h]
  rw [upOp, Basis.constr_basis]

private theorem lm {j : ℕ} (h : j ≤ d) :
    downOp E d (m E d j) = ((d : E) - j) • m E d (j + 1) := by
  conv => lhs; rw [m, dite_eq_left h]
  rw [downOp, Basis.constr_basis]

private theorem mon_ext {A C : End E (SymSpace E d)}
    (h : ∀ j ≤ d, A (m E d j) = C (m E d j)) : A = C := by
  apply (B E d).ext
  intro i
  rw [bm]
  exact h _ (by omega)

end BinaryForm

open BinaryForm

/-- Degree d binary forms in monomial coordinates. -/
def stdTriple (E : Type*) [Field E] (d : ℕ) : SL2Triple E (SymSpace E d) where
  H := diagOp E d
  X := upOp E d
  Y := downOp E d
  hx := by
    suffices diagOp E d * upOp E d = upOp E d * diagOp E d + (2 : E) • upOp E d from
      fun x => LinearMap.congr_fun this x
    apply mon_ext
    intro j hj
    simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply, um E hj,
      dm E hj, map_smul, dm E (show j - 1 ≤ d by omega)]
    cases j <;> simp; module
  hy := by
    suffices diagOp E d * downOp E d = downOp E d * diagOp E d - (2 : E) • downOp E d from
      fun x => LinearMap.congr_fun this x
    apply mon_ext
    intro j hj
    simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply, lm E hj,
      dm E hj, map_smul]
    rcases hj.eq_or_lt with rfl | h
    · simp
    rw [dm E (show j + 1 ≤ d by omega)]
    push_cast
    module
  xy := by
    suffices upOp E d * downOp E d = downOp E d * upOp E d + diagOp E d from
      fun x => LinearMap.congr_fun this x
    apply mon_ext
    intro j hj
    have l : downOp E d (upOp E d (m E d j)) =
        ((j : E) * (d - (j : E) + 1)) • m E d j := by
      rw [um E hj, map_smul, lm E (show j - 1 ≤ d by omega)]
      cases j <;> simp; module
    have r : upOp E d (downOp E d (m E d j)) =
        (((d : E) - j) * (j + 1)) • m E d j := by
      rw [lm E hj, map_smul]
      rcases hj.eq_or_lt with rfl | h
      · simp
      rw [um E (show j + 1 ≤ d by omega)]
      simp [mul_smul]
    simp only [mul_apply_eq_comp, LinearMap.add_apply, l, r, dm E hj]
    module

section Classification
variable [CharZero E]

private theorem standard_chain (E : Type*) [Field E] [CharZero E] (d : ℕ) :
    ∃ x, (stdTriple E d).Highest d x ∧
      LinearIndependent E ((stdTriple E d).chain x d) ∧
      ((stdTriple E d).Y ^ (d + 1)) x = 0 := by
  have h : (stdTriple E d).Highest d (m E d 0) := by
    constructor
    · rw [m, dite_eq_left (Nat.zero_le _)]
      exact (B E d).ne_zero _
    · simp [stdTriple, dm E (Nat.zero_le d)]
    · simp [stdTriple, um E (Nat.zero_le d)]
  obtain ⟨n, hn, hi, hz⟩ := h.terminate
  obtain rfl : d = n := Nat.cast_injective hn
  exact ⟨_, h, hi, hz⟩

namespace SL2Triple

variable {T : SL2Triple E V} {U : SL2Triple E W} {d : ℕ} {x : V} {y : W}

omit [CharZero E] in
private theorem chain_map (h : T.Highest d x) (k : U.Highest d y)
    (z : (T.Y ^ (d + 1)) x = 0) (w : (U.Y ^ (d + 1)) y = 0)
    (b : Basis (Fin (d + 1)) E V) (hb : ⇑b = T.chain x d)
    (f : V →ₗ[E] W) (hf : ∀ i, f (b i) = U.chain y d i) : T.Intertwines U f := by
  have e (j : ℕ) (hj : j ≤ d) : f ((T.Y ^ j) x) = (U.Y ^ j) y := by
    simpa only [hb, chain] using hf ⟨j, by omega⟩
  have ext (A : End E V) (C : End E W)
      (p : ∀ j ≤ d, f (A ((T.Y ^ j) x)) = C ((U.Y ^ j) y)) :
      ∀ v, f (A v) = C (f v) := by
    suffices f.comp A = C.comp f from fun v => LinearMap.congr_fun this v
    apply b.ext
    intro i
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hf, hb]
    exact p _ (by omega)
  refine ⟨ext _ _ ?_, ext _ _ ?_, ext _ _ ?_⟩
  · intro j hj
    rw [h.weight_pow, k.weight_pow, map_smul, e j hj]
  · rintro (_ | j) hj
    · simp [h.kill, k.kill]
    rw [h.raise_pow, k.raise_pow, map_smul, e j (by omega)]
  · intro j hj
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp U.Y, ← pow_succ', ← pow_succ']
    rcases hj.eq_or_lt with rfl | hl
    · rw [z, w, map_zero]
    exact e _ hl

/-- The invariant copy of the standard module spanned by the lowering chain. -/
theorem Highest.embedding [FiniteDimensional E V] {a : E} (h : T.Highest a x) :
    ∃ d : ℕ, a = d ∧ LinearIndependent E (T.chain x d) ∧
      ∃ f : SymSpace E d →ₗ[E] V, Function.Injective f ∧ (stdTriple E d).Intertwines T f ∧
        LinearMap.range f = Submodule.span E (Set.range (T.chain x d)) ∧
        finrank E (LinearMap.range f) = d + 1 := by
  obtain ⟨n, rfl, hi, hz⟩ := h.terminate
  obtain ⟨v, hv, hl, hw⟩ := standard_chain E n
  have hc : Fintype.card (Fin (n + 1)) = finrank E (SymSpace E n) := by
    simp [SymSpace]
  let b := basisOfLinearIndependentOfCardEqFinrank hl hc
  let f := b.constr E (T.chain x n)
  have hin : Function.Injective f := b.injective_constr_of_linearIndependent hi
  have hf (i) : f (b i) = T.chain x n i := b.constr_basis E _ i
  refine ⟨n, rfl, hi, f, hin, chain_map hv h hw hz b
    (coe_basisOfLinearIndependentOfCardEqFinrank hl hc) f hf, ?_, ?_⟩
  · rw [← Submodule.map_top, ← b.span_eq, Submodule.map_span, ← Set.range_comp]
    exact congrArg (fun g => Submodule.span E (Set.range g)) (funext hf)
  · rw [LinearMap.finrank_range_of_inj hin, ← hc, Fintype.card_fin]

omit [CharZero E] in
theorem Intertwines.symm {e : V ≃ₗ[E] W} (h : T.Intertwines U e.toLinearMap) :
    U.Intertwines T e.symm.toLinearMap := by
  obtain ⟨a, b, c⟩ := h
  refine ⟨?_, ?_, ?_⟩ <;> intro v <;> apply e.injective <;>
    simp only [LinearEquiv.coe_toLinearMap] at * <;> simp [a, b, c]

omit [CharZero E] in
theorem Intertwines.trans {Z : Type*} [AddCommGroup Z] [Module E Z]
    {R : SL2Triple E Z} {f : V →ₗ[E] W} {g : W →ₗ[E] Z}
    (h : T.Intertwines U f) (k : U.Intertwines R g) : T.Intertwines R (g.comp f) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro v <;> simp [h.1, h.2.1, h.2.2, k.1, k.2.1, k.2.2]

end SL2Triple

variable [IsAlgClosed E] [FiniteDimensional E V] [FiniteDimensional E W]
  {T : SL2Triple E V} {U : SL2Triple E W}

theorem sl2Triple_iso_std (h : T.Irreducible) :
    ∃ e : V ≃ₗ[E] SymSpace E (finrank E V - 1),
      T.Intertwines (stdTriple E (finrank E V - 1)) e.toLinearMap := by
  let := h.1
  obtain ⟨a, x, hx⟩ := T.highest
  obtain ⟨d, _, _, f, hi, hf, _, hd⟩ := hx.embedding
  have hr : LinearMap.range f = ⊤ := by
    apply (h.2 _ ?_ ?_ ?_).resolve_left
    · intro he
      rw [he, finrank_bot] at hd
      omega
    · rintro _ ⟨v, rfl⟩
      exact ⟨_, hf.1 v⟩
    · rintro _ ⟨v, rfl⟩
      exact ⟨_, hf.2.1 v⟩
    · rintro _ ⟨v, rfl⟩
      exact ⟨_, hf.2.2 v⟩
  rw [hr, finrank_top] at hd
  rw [show finrank E V - 1 = d by omega]
  let e := LinearEquiv.ofBijective f ⟨hi, LinearMap.range_eq_top.mp hr⟩
  exact ⟨e.symm, SL2Triple.Intertwines.symm (e := e) hf⟩

theorem sl2Triple_unique_of_finrank (h : T.Irreducible) (k : U.Irreducible)
    (he : finrank E V = finrank E W) :
    ∃ e : V ≃ₗ[E] W, T.Intertwines U e.toLinearMap := by
  have hv := sl2Triple_iso_std h
  rw [he] at hv
  obtain ⟨e, he'⟩ := hv
  obtain ⟨f, hf⟩ := sl2Triple_iso_std k
  exact ⟨e.trans f.symm, he'.trans hf.symm⟩

end Classification

abbrev RankOne (E : Type*) [Field E] := SpecialLinearGroup (Fin 2) E

def upper (t : E) : RankOne E := SpecialLinearGroup.transvection (by decide : (0 : Fin 2) ≠ 1) t

def lower (t : E) : RankOne E := SpecialLinearGroup.transvection (by decide : (1 : Fin 2) ≠ 0) t

/-- The finite exponential, truncated at the dimension. -/
def rootExp (A : End E V) (t : E) : End E V :=
  ∑ r ∈ Finset.range (finrank E V), (t ^ r / r.factorial : E) • A ^ r

/-- Exponential action on both root groups, which together generate SL₂. -/
def Compatible (ρ : Representation E (RankOne E) V) (T : SL2Triple E V) : Prop :=
  (∀ t, ρ (upper t) = rootExp T.X t) ∧ ∀ t, ρ (lower t) = rootExp T.Y t

private theorem generators (P : RankOne E → Prop)
    (up : ∀ t, P (upper t)) (lo : ∀ t, P (lower t))
    (mul : ∀ g h, P g → P h → P (g * h)) : ∀ g, P g := by
  refine SL2.transvection_induction P ?_ mul
  intro i j hij t
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact up t
  · exact lo t
  · exact (hij rfl).elim

private theorem root_apply (A : End E V) (t : E) (x : V) :
    rootExp A t x =
      ∑ r ∈ Finset.range (finrank E V), (t ^ r / r.factorial : E) • (A ^ r) x := by
  simp [rootExp, LinearMap.sum_apply]

variable {ρ : Representation E (RankOne E) V} {σ : Representation E (RankOne E) W}
  {T : SL2Triple E V} {U : SL2Triple E W}

theorem Compatible.irreducible (h : Compatible ρ T) (hi : ρ.IsIrreducible) :
    T.Irreducible := by
  refine ⟨IsSimpleModule.nontrivial E[RankOne E] ρ.asModule, ?_⟩
  intro S _ hx hy
  have closed (A : End E V) (ha : ∀ v ∈ S, A v ∈ S) (t : E) (x : V) (hv : x ∈ S) :
      rootExp A t x ∈ S := by
    rw [root_apply]
    refine S.sum_mem fun r hr => S.smul_mem _ ?_
    clear hr
    induction r with
    | zero => exact hv
    | succ r ih => rw [pow_succ', mul_apply_eq_comp]; exact ha _ ih
  have hg : ∀ g, ∀ x ∈ S, ρ g x ∈ S := by
    apply generators
    · intro t
      rw [h.1]
      exact closed _ hx _
    · intro t
      rw [h.2]
      exact closed _ hy _
    · intro g k hg hk x hv
      rw [map_mul, mul_apply_eq_comp]
      exact hg _ (hk _ hv)
  let R : Subrepresentation ρ := ⟨S, fun g _ hx => hg g _ hx⟩
  exact (eq_bot_or_eq_top R).imp (congrArg Subrepresentation.toSubmodule)
    (congrArg Subrepresentation.toSubmodule)

theorem Compatible.lift (h : Compatible ρ T) (k : Compatible σ U)
    (e : V ≃ₗ[E] W) (he : T.Intertwines U e.toLinearMap) :
    ∀ g x, e (ρ g x) = σ g (e x) := by
  have root (A : End E V) (C : End E W) (hc : ∀ x, e (A x) = C (e x)) (t : E) (x : V) :
      e (rootExp A t x) = rootExp C t (e x) := by
    rw [root_apply, root_apply, e.finrank_eq, map_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    clear hr
    rw [map_smul]
    congr 1
    induction r with
    | zero => rfl
    | succ r ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, hc, ih]
  apply generators
  · intro t
    rw [h.1, k.1]
    exact root _ _ he.2.1 _
  · intro t
    rw [h.2, k.2]
    exact root _ _ he.2.2 _
  · intro g l hg hl x
    rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hg, hl]

theorem compatible_unique_of_finrank [CharZero E] [IsAlgClosed E]
    [FiniteDimensional E V] [FiniteDimensional E W]
    (h : Compatible ρ T) (k : Compatible σ U) (hi : ρ.IsIrreducible)
    (ki : σ.IsIrreducible) (hd : finrank E V = finrank E W) :
    Nonempty (Representation.Equiv ρ σ) := by
  obtain ⟨e, he⟩ := sl2Triple_unique_of_finrank (h.irreducible hi) (k.irreducible ki) hd
  exact ⟨.mk e fun g => LinearMap.ext (h.lift k e he g)⟩

/-- Restriction of the polynomial symmetric power in monomial coordinates. -/
def symSL (E : Type*) [Field E] (d : ℕ) : Representation E (RankOne E) (SymSpace E d) where
  toFun g := symAction E d g.val
  map_one' := by
    change symAction E d 1 = 1
    ext x
    simp [symAction]
  map_mul' g h := by
    change symAction E d (g.val * h.val) = _
    ext x
    simp [symAction]

theorem symSL_match (d : ℕ) (g : RankOne E) (v : SymSpace E d) :
    symBasisEquiv E d (symSL E d g v) =
      symRep E d (SpecialLinearGroup.toGL g) (symBasisEquiv E d v) := by
  exact (symBasisEquiv E d).apply_symm_apply _

private theorem exp_path [CharZero E] (A : End E V) (t : E) (n : ℕ)
    (hn : n < finrank E V) (p : ℕ → V)
    (step : ∀ r ≤ n, A (p r) = ((n - r : ℕ) : E) • p (r + 1)) :
    rootExp A t (p 0) =
      ∑ r ∈ Finset.range (n + 1), (t ^ r * (n.choose r : E)) • p r := by
  have hp (r : ℕ) (hr : r ≤ n + 1) :
      (A ^ r) (p 0) = (n.descFactorial r : E) • p r := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', mul_apply_eq_comp, ih (by omega), map_smul, step r (by omega),
        Nat.descFactorial_succ, Nat.cast_mul, mul_comm, mul_smul]
  rw [root_apply]
  symm
  trans ∑ r ∈ Finset.range (n + 1), (t ^ r / r.factorial : E) • (A ^ r) (p 0)
  · refine Finset.sum_congr rfl fun r hr => ?_
    rw [hp r (Finset.mem_range.mp hr).le, Nat.descFactorial_eq_factorial_mul_choose,
      Nat.cast_mul, smul_smul, ← mul_assoc, div_mul_cancel₀]
    exact_mod_cast Nat.factorial_ne_zero r
  · refine Finset.sum_subset (Finset.range_mono hn) fun r _ hr => ?_
    have h : n + 1 ≤ r := Nat.le_of_not_lt (mt Finset.mem_range.mpr hr)
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [add_comm, pow_add A, mul_apply_eq_comp, hp _ le_rfl, Nat.descFactorial_succ]
    simp

private theorem mon_image {d j : ℕ} (hj : j ≤ d) :
    symBasisEquiv E d (m E d j) = symMonomial E d ⟨j, by omega⟩ := by
  rw [m, dite_eq_left hj]
  exact symBasis_apply _ _

private theorem sym_upper [CharZero E] (d : ℕ) (t : E) :
    symSL E d (upper t) = rootExp (upOp E d) t := by
  apply (B E d).ext
  intro i
  rw [bm]
  have hj : i.val ≤ d := by omega
  have hp := exp_path (upOp E d) t i.val (by simp [SymSpace]; omega)
    (fun r => m E d (i.val - r)) (by
      intro r _
      rw [um E (by omega), Nat.sub_sub])
  rw [Nat.sub_zero] at hp
  rw [hp]
  apply (symBasisEquiv E d).injective
  rw [symSL_match, mon_image hj, map_sum]
  apply Subtype.ext
  change (symEnd E d (upper t).val (symMonomial E d i)).val = _
  rw [symEnd_symMonomial, Submodule.coe_sum]
  have hm : (upper t).val = !![1, t; 0, 1] := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [upper, SpecialLinearGroup.transvection_coe]
  rw [hm, show (!![1, t; 0, 1]) 0 0 = 1 from rfl, show (!![1, t; 0, 1]) 1 0 = 0 from rfl,
    show (!![1, t; 0, 1]) 0 1 = t from rfl, show (!![1, t; 0, 1]) 1 1 = 1 from rfl,
    one_smul, zero_smul, add_zero, one_smul, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  have h := Finset.mem_range.mp hr
  rw [map_smul, mon_image (by omega), SetLike.val_smul, symMonomial_val]
  simp only [symMonomialPoly, show d - (i.val - r) = d - i.val + r by omega,
    pow_add, map_pow, MvPolynomial.smul_eq_C_mul, MvPolynomial.C_mul,
    MvPolynomial.C_eq_natCast]
  ring

private theorem sym_lower [CharZero E] (d : ℕ) (t : E) :
    symSL E d (lower t) = rootExp (downOp E d) t := by
  apply (B E d).ext
  intro i
  rw [bm]
  have hj : i.val ≤ d := by omega
  have hp := exp_path (downOp E d) t (d - i.val) (by simp [SymSpace])
    (fun r => m E d (i.val + r)) (by
      intro r hr
      rw [lm E (by omega), Nat.sub_sub, Nat.cast_sub (by omega), add_assoc])
  simp only [Nat.add_zero] at hp
  rw [hp]
  apply (symBasisEquiv E d).injective
  rw [symSL_match, mon_image hj, map_sum]
  apply Subtype.ext
  change (symEnd E d (lower t).val (symMonomial E d i)).val = _
  rw [symEnd_symMonomial, Submodule.coe_sum]
  have hm : (lower t).val = !![1, 0; t, 1] := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [lower, SpecialLinearGroup.transvection_coe]
  rw [hm, show (!![1, 0; t, 1]) 0 0 = 1 from rfl, show (!![1, 0; t, 1]) 1 0 = t from rfl,
    show (!![1, 0; t, 1]) 0 1 = 0 from rfl, show (!![1, 0; t, 1]) 1 1 = 1 from rfl,
    one_smul, zero_smul, one_smul, zero_add, add_comm _ (t • _), add_pow, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r hr => ?_
  have h := Finset.mem_range.mp hr
  rw [map_smul, mon_image (by omega), SetLike.val_smul, symMonomial_val]
  simp only [symMonomialPoly, ← Nat.sub_sub, pow_add, map_pow,
    MvPolynomial.smul_eq_C_mul, MvPolynomial.C_mul, MvPolynomial.C_eq_natCast]
  ring

theorem symRep_compatible (E : Type*) [Field E] [CharZero E] (d : ℕ) :
    Compatible (symSL E d) (stdTriple E d) :=
  ⟨sym_upper d, sym_lower d⟩

/-- The dimension criterion restricted to exponential objects. -/
def DimensionUnique (E : Type u) [Field E] : Prop :=
  ∀ (D F : Object E (RankOne E)), (∃ T, Compatible D.rep T) → (∃ U, Compatible F.rep U) →
    D.rep.IsIrreducible → F.rep.IsIrreducible → finrank E D.space = finrank E F.space →
      Nonempty (Representation.Equiv D.rep F.rep)

theorem sl2_dimensionUnique (E : Type*) [Field E] [CharZero E] [IsAlgClosed E] :
    DimensionUnique E := by
  rintro D F ⟨T, h⟩ ⟨U, k⟩
  exact compatible_unique_of_finrank h k

/-- Classification in the original polynomial model. -/
theorem compatible_iso_symRep [CharZero E] [IsAlgClosed E] [FiniteDimensional E V]
    (h : Compatible ρ T) (hi : ρ.IsIrreducible) :
    ∃ e : V ≃ₗ[E] HomogSpace E (finrank E V - 1), ∀ g x,
      e (ρ g x) = symRep E (finrank E V - 1) (SpecialLinearGroup.toGL g) (e x) := by
  obtain ⟨e, he⟩ := sl2Triple_iso_std (h.irreducible hi)
  refine ⟨e.trans (symBasisEquiv E _), fun g x => ?_⟩
  simp only [LinearEquiv.trans_apply, h.lift (symRep_compatible E _) e he, symSL_match]

section Types

variable {G : Type v} [Group G]

private theorem pullback_simple {L : Type*} [Group L] (D : Representation E G V)
    (hi : D.IsIrreducible) (q : L →* G) (hq : Function.Surjective q) :
    Representation.IsIrreducible (D.comp q) := by
  let lift (S : Subrepresentation (D.comp q)) : Subrepresentation D :=
    ⟨S.toSubmodule, fun g => by
      obtain ⟨l, rfl⟩ := hq g
      exact S.apply_mem_toSubmodule l⟩
  have hne : (⊥ : Subrepresentation (D.comp q)) ≠ ⊤ :=
    fun h => bot_ne_top (α := Subrepresentation D) (congrArg lift h)
  refine { toNontrivial := ⟨⊥, ⊤, hne⟩, eq_bot_or_eq_top := ?_ }
  intro S
  rcases eq_bot_or_eq_top (lift S) with h | h
  · exact Or.inl (Subrepresentation.toSubmodule_injective
      (congrArg (fun R : Subrepresentation D => R.toSubmodule) h))
  · exact Or.inr (Subrepresentation.toSubmodule_injective
      (congrArg (fun R : Subrepresentation D => R.toSubmodule) h))

variable [CharZero E] [IsAlgClosed E] [FiniteDimensional E V]

/-- Compatibility of the twist alone suffices once the original action is exponential. -/
theorem equiv_twist_of_compatible {U' : SL2Triple E V}
    (φ : MulAut (RankOne E)) (hi : ρ.IsIrreducible)
    (h : Compatible ρ T) (k : Compatible (ρ.comp φ.toMonoidHom) U') :
    Nonempty (Representation.Equiv ρ (ρ.comp φ.toMonoidHom)) :=
  compatible_unique_of_finrank h k hi (pullback_simple ρ hi φ.toMonoidHom φ.surjective) rfl

variable {M : Type u} [AddCommGroup M] [Module E M] [FiniteDimensional E M]
  {A : SL2Triple E M}
variable (N : Subgroup G) [N.Normal] (q : RankOne E →* N)

/-- A normal axis can also be a quotient of SL₂. Check compatibility after pullback. -/
theorem invariant_of_compatible (hq : Function.Surjective q) (D : Representation E N M)
    (hi : D.IsIrreducible) (h : Compatible (D.comp q) A)
    (hk : ∀ g : G, ∃ R, Compatible (D.comp ((MulAut.conjNormal g).toMonoidHom.comp q)) R) :
    InvariantType N D := by
  intro g
  obtain ⟨R, hr⟩ := hk g
  have hs := pullback_simple D hi q hq
  have ht := pullback_simple D hi ((MulAut.conjNormal g).toMonoidHom.comp q)
    ((MulAut.conjNormal g).surjective.comp hq)
  obtain ⟨e, he⟩ := sl2Triple_unique_of_finrank (h.irreducible hs) (hr.irreducible ht) rfl
  refine ⟨e, fun n => ?_⟩
  obtain ⟨l, rfl⟩ := hq n
  exact h.lift hr e he l

/-- Stability for restrictions whose simple constituents and conjugates are exponential. -/
theorem stableTypes_of_compatible (hq : Function.Surjective q) (D : Representation E G M)
    (hc : ∀ S : Subrepresentation (D.comp N.subtype), S.toRepresentation.IsIrreducible →
      (∃ R, Compatible (S.toRepresentation.comp q) R) ∧
      ∀ g : G, ∃ R, Compatible
        (S.toRepresentation.comp ((MulAut.conjNormal g).toMonoidHom.comp q)) R) :
    StableTypes N D := by
  intro S hi
  obtain ⟨⟨R, hr⟩, hk⟩ := hc S hi
  exact invariant_of_compatible N q hq _ hi hr hk

end Types

end Paley.Arithmetic.ProductCriterion
