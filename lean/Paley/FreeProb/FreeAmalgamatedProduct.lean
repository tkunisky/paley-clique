/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.NoncrossingCumulants
public import Paley.FreeProb.FockSemicircle
public import Paley.Tree.PhysicalResolventComparison
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Tactic

/-!
# Conditional cumulants and resolvents

A first block of size `j + 1` has `j` internal intervals and one external suffix.
Only the internal intervals take a base expectation. The base need not be central
in the deterministic algebra.

* `ncWordVal_eq_sum` identifies the first-block recursion with the partition sum.
* `AmalgamatedFock` constructs a single semicircular variable over a finite diagonal
 base. Its fourth free cumulant vanishes. `AmalgamatedFock.subordination` computes
 the compressed inverse directly on a Hilbert sum of words.
* `subordination_at_infinity` sums the recursion absolutely on both exterior rays
 for any cumulant sequence whose R-transform has positive radius of convergence.
 This includes the average `(h₀ + h₁) / 2`, whose fourth free cumulant is `1/8`.
 The proof bounds the partial sums of word norms by truncating the input sequence.
* `conditional_subordination` transfers the partition formula to an ambient realization.
 `free_subordination_small` uses a base retraction, conditional freeness of reduced
 words and the single-variable inverse Cauchy-transform relation.
* `corner_subordination_of_ambient` converts the normalized identity to the corner
 fixed point. For mass `α = 1/6`, the R-transform takes `(1/6) • gNorm` as its argument.
 Identifying the physical quartet's ambient-to-corner law with the identity from
 `free_subordination_small` remains an explicit hypothesis.
* `avg_conditional_resolvent_le` applies the physical comparison to the scaled average
 using its full cumulant series. It requires convergence and the inverse identity
 at the comparison parameter, since the series proof alone applies only near infinity.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.FreeProb

open Finset

namespace FirstBlock

open Root

variable {n : ℕ} (c : Composition n)

theorem reprPos {I : Type} {s : I → ℕ} (f : ChainDecomposition n I s)
    {x i} (h : f.tag x = i) : ∃ a, f.pos i a = x :=
  h ▸ f.cover x

abbrev sizes : Option (Fin c.length) → ℕ
  | none => c.length
  | some i => c.blocksFun i - 1

def loc : ∀ i, Fin (sizes c i) ↪o Fin n
  | none => start c
  | some i => (OrderEmbedding.ofStrictMono
      (fun a : Fin (c.blocksFun i - 1) =>
        (⟨a.val + 1, by omega⟩ : Fin (c.blocksFun i)))
      (fun a b h => Nat.succ_lt_succ h)).trans (c.embedding i)

def label (x : Fin n) : Option (Fin c.length) :=
  if x.val = c.sizeUpTo (c.index x) then none else some (c.index x)

theorem gap_iff (x : Fin n) (i : Fin c.length) :
    label c x = some i ↔ c.sizeUpTo i.val < x.val ∧ x.val < c.sizeUpTo (i.val + 1) := by
  have h := c.sizeUpTo_index_le x
  have h' : x.val < c.sizeUpTo ((c.index x).val + 1) := c.lt_sizeUpTo_index_succ x
  unfold label
  constructor
  · split
    · simp
    · intro e
      cases Option.some.inj e
      omega
  · intro hx
    have e := c.mem_range_embedding_iff'.mp (c.mem_range_embedding_iff.mpr ⟨hx.1.le, hx.2⟩)
    subst i
    rw [ite_eq_right hx.1.ne']

def frame : ChainDecomposition n _ (sizes c) where
  pos := loc c
  tag := label c
  tag_pos := by
    rintro (_ | i) a
    · change label c (c.embedding a ⟨0, _⟩) = none
      unfold label
      rw [c.index_embedding, c.coe_embedding]
      simp
    · apply (gap_iff c _ i).mpr
      change c.sizeUpTo i.val < (c.embedding i ⟨a.val + 1, _⟩).val ∧ _
      have ha : a.val < c.blocksFun i - 1 := a.isLt
      simp only [c.coe_embedding, c.sizeUpTo_succ']
      change _ ∧ c.sizeUpTo i.val + (a.val + 1) < _
      omega
  cover := by
    intro x
    by_cases e : x.val = c.sizeUpTo (c.index x)
    · rw [show label c x = none by simp [label, e]]
      exact ⟨c.index x, Fin.ext ((start_val c _).trans (by symm; assumption))⟩
    · rw [show label c x = some (c.index x) by simp [label, e]]
      have := c.sizeUpTo_index_le x
      have h : x.val < c.sizeUpTo ((c.index x).val + 1) := c.lt_sizeUpTo_index_succ x
      rw [c.sizeUpTo_succ'] at h
      refine ⟨⟨x.val - c.sizeUpTo (c.index x) - 1, ?_⟩, ?_⟩
      · change _ < c.blocksFun (c.index x) - 1
        omega
      · apply Fin.ext
        change (c.embedding (c.index x) ⟨x.val - c.sizeUpTo (c.index x) - 1 + 1, _⟩).val = _
        simp only [c.coe_embedding]
        omega

theorem label_nc : IsNoncrossing (Setoid.ker (label c)) := by
  intro a b d e hab hbd hde
  change label c a = label c d → label c b = label c e → label c a = label c b
  intro h k
  cases ha : label c a with
  | some i =>
    have u := (gap_iff c a i).mp ha
    have v := (gap_iff c d i).mp (h.symm.trans ha)
    exact ((gap_iff c b i).mpr ⟨u.1.trans hab, lt_trans hbd v.2⟩).symm
  | none =>
    cases hb : label c b with
    | none => rfl
    | some i =>
      have u := (gap_iff c b i).mp hb
      have v := (gap_iff c e i).mp (k.symm.trans hb)
      exact (ha.symm.trans h).trans ((gap_iff c d i).mpr ⟨u.1.trans hbd, lt_trans hde v.2⟩)

theorem boundary_iff (x : Fin n) :
    x.castSucc ∈ c.boundaries ↔ label c x = none := by
  simp only [Composition.boundaries, mem_map, mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    change c.boundary i = x.castSucc at hi
    induction i using Fin.lastCases with
    | last => exact (Fin.castSucc_ne_last x (hi.symm.trans c.boundary_last)).elim
    | cast j =>
      have e : start c j = x := by
        apply Fin.ext
        rw [start_val]
        exact congrArg Fin.val hi
      rw [← e]
      exact (frame c).tag_pos none j
  · intro h
    obtain ⟨a, rfl⟩ := reprPos (frame c) (show (frame c).tag x = none from h)
    refine ⟨a.castSucc, Fin.ext ?_⟩
    exact (start_val c a).symm

open Classical in
/-- Positions of the root block, with the virtual right boundary appended. -/
def shape (p : NoncrossingPartition (n + 1)) : Composition (n + 1) :=
  (compositionEquiv _).symm
    ⟨insert (Fin.last _) ((univ.filter fun x => p.val.r 0 x).map
      Fin.castSuccEmb), by
        apply mem_insert_of_mem
        exact mem_map.mpr ⟨0, mem_filter.mpr ⟨mem_univ _, p.val.refl _⟩, rfl⟩,
      mem_insert_self ..⟩

theorem shape_iff (p : NoncrossingPartition (n + 1)) (d : Composition (n + 1)) :
    shape p = d ↔ ∀ x, p.val.r 0 x ↔ label d x = none := by
  rw [shape, Equiv.symm_apply_eq]
  have h : ∀ x : Fin (n + 1), x.castSucc ≠ Fin.last _ := fun x => Fin.castSucc_ne_last x
  constructor
  · intro he x
    rw [← boundary_iff]
    change _ ↔ x.castSucc ∈ (compositionEquiv _ d).boundaries
    rw [← he]
    simp [h, Fin.castSuccEmb, show ∀ a : Fin (n + 1), Fin.castAdd 1 a = a.castSucc from
        fun _ => rfl]
  · intro he
    apply CompositionAsSet.ext
    ext y
    induction y using Fin.lastCases with
    | last => simp
    | cast x =>
      change _ ↔ x.castSucc ∈ d.boundaries
      rw [boundary_iff, ← he]
      simp [h, Fin.castSuccEmb, show ∀ a : Fin (n + 1), Fin.castAdd 1 a = a.castSucc from
        fun _ => rfl]

/-- A chord leaving a gap would cross the chord from zero to the next root vertex. -/
theorem tag_eq {d : Composition (n + 1)} {p : NoncrossingPartition (n + 1)}
    (h : shape p = d) {x y} (hxy : p.val.r x y) :
    (frame d).tag x = (frame d).tag y := by
  have hr := (shape_iff p d).mp h
  suffices ∀ a b, a ≤ b → p.val.r a b → label d a = label d b by
    rcases le_total x y with h' | h'
    · exact this _ _ h' hxy
    · exact (this _ _ h' (p.val.symm hxy)).symm
  intro a b hab he
  cases ha : label d a with
  | none => exact ((hr b).mp (p.val.trans ((hr a).mpr ha) he)).symm
  | some i =>
    have u := (gap_iff d a i).mp ha
    apply Eq.symm
    apply (gap_iff d b i).mpr
    refine ⟨u.1.trans_le hab, ?_⟩
    by_contra! hn
    have hi : i.val + 1 < d.length := by
      by_contra! hl
      rw [d.sizeUpTo_ofLength_le _ hl] at hn
      exact b.isLt.not_ge hn
    let j : Fin d.length := ⟨_, hi⟩
    have hj : p.val.r 0 (start d j) := (hr _).mpr ((frame d).tag_pos none j)
    have haj : a < start d j := by rw [Fin.lt_def, start_val]; exact u.2
    have hjb : start d j ≤ b := by rw [Fin.le_def, start_val]; exact hn
    have hz : (0 : Fin (n + 1)) < a := Nat.zero_lt_of_lt u.1
    have e : p.val.r 0 a := by
      rcases hjb.eq_or_lt with eq | lt
      · rw [eq] at hj
        exact p.val.trans hj (p.val.symm he)
      · exact p.property hz haj lt hj he
    exact False.elim (Option.some_ne_none i (ha.symm.trans ((hr a).mp e)))

theorem frame_nc : IsNoncrossing (Setoid.ker (frame c).tag) := label_nc c

section Glue

variable {I : Type} {s : I → ℕ} (f : ChainDecomposition n I s)
  (q : ∀ i, NoncrossingPartition (s i))

def linked (x y : Fin n) : Prop :=
  ∃ i a b, f.pos i a = x ∧ f.pos i b = y ∧ (q i).val.r a b

theorem linked_tag {x y} (h : linked f q x y) : f.tag x = f.tag y := by
  obtain ⟨i, a, b, rfl, rfl, _⟩ := h
  rw [f.tag_pos, f.tag_pos]

theorem linked_pos (i a b) :
    linked f q (f.pos i a) (f.pos i b) ↔ (q i).val.r a b := by
  refine ⟨?_, fun h => ⟨i, a, b, rfl, rfl, h⟩⟩
  rintro ⟨k, u, v, hu, hv, h⟩
  have e : k = i := by rw [← f.tag_pos k u, hu, f.tag_pos]
  subst k
  obtain rfl := (f.pos i).injective hu
  obtain rfl := (f.pos i).injective hv
  exact h

def glue (hf : IsNoncrossing (Setoid.ker f.tag)) : NoncrossingPartition n := by
  refine ⟨⟨linked f q, ⟨?_, ?_, ?_⟩⟩, ?_⟩
  · intro x
    obtain ⟨a, ha⟩ := f.cover x
    exact ⟨_, a, a, ha, ha, (q _).val.refl _⟩
  · rintro _ _ ⟨i, a, b, rfl, rfl, h⟩
    exact ⟨i, b, a, rfl, rfl, (q i).val.symm h⟩
  · rintro _ _ z ⟨i, a, b, rfl, rfl, h⟩ k
    obtain ⟨c, rfl⟩ := reprPos f ((linked_tag f q k).symm.trans (f.tag_pos i b))
    exact (linked_pos f q i a c).mpr ((q i).val.trans h ((linked_pos f q i b c).mp k))
  · intro x y z w h k l u v
    have e : f.tag x = f.tag y := hf h k l (linked_tag f q u) (linked_tag f q v)
    obtain ⟨i, a, b, rfl, rfl, ha⟩ := u
    obtain ⟨d, rfl⟩ := reprPos f (e.symm.trans (f.tag_pos i a))
    obtain ⟨g, rfl⟩ := reprPos f ((linked_tag f q v).symm.trans (f.tag_pos i d))
    exact (linked_pos f q i a d).mpr ((q i).property ((f.pos i).lt_iff_lt.mp h)
      ((f.pos i).lt_iff_lt.mp k) ((f.pos i).lt_iff_lt.mp l) ha
      ((linked_pos f q i d g).mp v))

end Glue

/-- Each part of the composition contains a root point and the interval following it. -/
def gaps (i : Fin c.length) := c.blocksFun i - 1

/-- Restrict to one such interval, including the external interval in the last position. -/
def restrictGap (p : NoncrossingPartition n) (i : Fin c.length) :
    NoncrossingPartition (gaps c i) :=
  let e : Fin (gaps c i) ↪o Fin n := (frame c).pos (some i)
  ⟨Setoid.comap e p.val, fun _ _ _ _ h k l =>
    p.property (e.strictMono h) (e.strictMono k) (e.strictMono l)⟩

def family (q : ∀ i, NoncrossingPartition (gaps c i)) :
    ∀ i, NoncrossingPartition (sizes c i)
  | none => ⟨⊤, fun _ _ _ _ _ _ _ _ _ => trivial⟩
  | some i => q i

variable (d : Composition (n + 1))

theorem glue_shape (q : ∀ i, NoncrossingPartition (gaps d i)) :
    shape (glue (frame d) (family d q) (frame_nc d)) = d := by
  apply (shape_iff _ _).mpr
  have h0 : (frame d).tag 0 = none := by
    apply (boundary_iff d _).mp
    exact (compositionEquiv _ d).zero_mem
  intro x
  constructor
  · intro h
    exact (linked_tag _ (family d q) h).symm.trans h0
  · intro h
    obtain ⟨a, ha⟩ := reprPos _ h0
    obtain ⟨b, hb⟩ := reprPos (frame d) (show (frame d).tag x = none from h)
    exact ⟨none, a, b, ha, hb, trivial⟩

/-- Splitting off the first block is a bijection, with completely independent gaps. -/
def splitEquiv :
    {p : NoncrossingPartition (n + 1) // shape p = d} ≃
      (∀ i, NoncrossingPartition (gaps d i)) where
  toFun p := restrictGap d p.val
  invFun q := ⟨glue (frame d) (family d q) (frame_nc d), glue_shape d q⟩
  right_inv q := by
    funext i
    exact Subtype.ext (Setoid.ext fun a b => linked_pos (frame d) (family d q) (some i) a b)
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    apply Setoid.ext
    intro x y
    let f := frame d
    let q := family d (restrictGap d p.val)
    change linked f q x y ↔ p.val.val.r x y
    by_cases h : f.tag x = f.tag y
    · obtain ⟨i, a, b, rfl, rfl⟩ : ∃ i a b, f.pos i a = x ∧ f.pos i b = y :=
        ⟨_, (f.cover x).choose, (reprPos f h.symm).choose,
          (f.cover x).choose_spec, (reprPos f h.symm).choose_spec⟩
      rw [linked_pos]
      cases i with
      | some i => exact Iff.rfl
      | none =>
        have hr := (shape_iff _ _).mp p.property
        exact ⟨fun _ => p.val.val.trans (p.val.val.symm ((hr _).mpr (f.tag_pos none a)))
          ((hr _).mpr (f.tag_pos none b)), fun _ => trivial⟩
    · exact iff_of_false (fun e => h (linked_tag _ _ e)) (fun e => h (tag_eq p.property e))

end FirstBlock

open FirstBlock

section Algebraic

variable {B R : Type*} [CommRing B] [Ring R] [Algebra ℝ B] [Algebra ℝ R]

/-- A conditional expectation onto a possibly noncentral copy of the base. -/
structure BaseExpectation (ι : B →ₐ[ℝ] R) (E : R →ₗ[ℝ] B) : Prop where
  unital : E 1 = 1
  left : ∀ b x, E (ι b * x) = b * E x
  right : ∀ x b, E (x * ι b) = E x * b

theorem BaseExpectation.retract {ι : B →ₐ[ℝ] R} {E : R →ₗ[ℝ] B}
    (h : BaseExpectation ι E) (b : B) : E (ι b) = b := by
  simpa only [mul_one, h.unital] using h.left b 1

variable (κ : ℕ → ℝ) (ι : B →ₗ[ℝ] R) (E : R →ₗ[ℝ] B) (D : R)

/-- Multiply the internal expectations in the base and leave the suffix in the head algebra. -/
def blockTerm {j : ℕ} (v : Fin (j + 1) → R) : R :=
  κ (j + 1) • (D * ι (∏ i : Fin j, E (v i.castSucc)) * v (Fin.last j))

/-- A block of size zero occurs only for the empty word. -/
def evalBlock : (m : ℕ) → (Fin m → R) → R
  | 0, _ => D
  | _ + 1, v => blockTerm κ ι E D v

/-- Evaluate a noncrossing partition from its innermost blocks outwards. -/
def partitionVal : (n : ℕ) → NoncrossingPartition n → R
  | 0, _ => D
  | _ + 1, p =>
    evalBlock κ ι E D (shape p).length fun i =>
      partitionVal (gaps (shape p) i) (restrictGap (shape p) p i)
termination_by n => n
decreasing_by
  unfold gaps
  have := (shape p).blocksFun_le i
  omega

private def partitionSum (n : ℕ) : R := ∑ p, partitionVal κ ι E D n p

private theorem partitionSum_zero : partitionSum κ ι E D 0 = D := by
  let p : NoncrossingPartition 0 := ⟨⊤, fun _ _ _ _ _ _ _ _ _ => trivial⟩
  unfold partitionSum
  rw [sum_eq_single p, partitionVal]
  · exact fun q _ h => (h (Subtype.ext (Setoid.ext fun i => Fin.elim0 i))).elim
  · simp

private theorem sum_evalBlock (m : ℕ) (hm : 0 < m) {X : Fin m → Type}
    [∀ i, Fintype (X i)] (v : ∀ i, X i → R) :
    (∑ x : ∀ i, X i, evalBlock κ ι E D m (fun i => v i (x i))) =
      evalBlock κ ι E D m (fun i => ∑ y, v i y) := by
  cases m with
  | zero => omega
  | succ j =>
    rw [← Equiv.sum_comp (Fin.snocEquiv X), Fintype.sum_prod_type]
    simp only [Fin.snocEquiv_apply, evalBlock, blockTerm, Fin.snoc_castSucc,
      Fin.snoc_last, map_sum]
    rw [Fintype.prod_sum (fun i : Fin j => fun y => E (v i.castSucc y)), map_sum,
      mul_sum, mul_sum, smul_sum]
    refine sum_congr rfl fun _ _ => ?_
    rw [sum_mul, smul_sum]

private theorem sum_by_shape (n : ℕ) :
    partitionSum κ ι E D (n + 1) =
      ∑ c : Composition (n + 1), evalBlock κ ι E D c.length
        (fun i => partitionSum κ ι E D (gaps c i)) := by
  classical
  conv_lhs => unfold partitionSum
  rw [← Equiv.sum_comp (Equiv.sigmaFiberEquiv (@shape n)),
    Fintype.sum_sigma]
  refine sum_congr rfl fun c _ => ?_
  unfold partitionSum
  rw [← sum_evalBlock κ ι E D _ (c.length_pos_iff.mpr (Nat.succ_pos n))
    (fun i => partitionVal κ ι E D (gaps c i))]
  apply Fintype.sum_equiv (splitEquiv c)
  rintro ⟨p, rfl⟩
  exact partitionVal.eq_2 ..

variable {n : ℕ}

private def ofGaps {j : ℕ} (hj : j ≤ n) (a : Fin j → ℕ)
    (ha : a ∈ Finset.Nat.antidiagonalTuple j (n - j)) : Composition n where
  blocks := List.ofFn (fun i => a i + 1)
  blocks_pos := by simp [List.mem_ofFn]
  blocks_sum := by
    rw [List.sum_ofFn, sum_add_distrib, Finset.Nat.mem_antidiagonalTuple.mp ha]
    simp [Nat.sub_add_cancel hj]

omit [Algebra ℝ R] in
private theorem gaps_eq {j : ℕ} (hj : j ≤ n)
    (F : (m : ℕ) → (Fin m → ℕ) → R) :
    (∑ c : Composition n with c.length = j, F c.length (gaps c)) =
      ∑ a ∈ Finset.Nat.antidiagonalTuple j (n - j), F j a := by
  symm
  apply sum_bij (ofGaps hj)
  · intro a ha
    simp [ofGaps, Composition.length]
  · intro a ha b hb h
    have e := List.ofFn_injective (show List.ofFn (fun i => a i + 1) =
      List.ofFn (fun i => b i + 1) from congrArg Composition.blocks h)
    exact funext fun i => Nat.succ.inj (congrFun e i)
  · intro c hc
    obtain rfl := (mem_filter.mp hc).2
    let a := fun i => c.blocksFun i - 1
    have e : (fun i => a i + 1) = c.blocksFun :=
      funext fun i => Nat.sub_add_cancel (c.one_le_blocksFun i)
    have ha : a ∈ Finset.Nat.antidiagonalTuple c.length (n - c.length) := by
      have h : ∑ i, (a i + 1) = n := by rw [e, c.sum_blocksFun]
      rw [sum_add_distrib] at h
      simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h
      rw [Finset.Nat.mem_antidiagonalTuple]
      omega
    refine ⟨a, ha, Composition.ext ?_⟩
    change List.ofFn (fun i => a i + 1) = _
    rw [e, c.ofFn_blocksFun]
  · intro a ha
    let c := ofGaps hj a ha
    have h : c.blocks = List.ofFn (fun i => a i + 1) := rfl
    have e := List.ofFn_inj'.mp (c.ofFn_blocksFun.trans h)
    have u := congrArg (fun x : Σ m, Fin m → ℕ => F x.1 (fun i => x.2 i - 1)) e
    exact u.symm

/-- The first block has size `j + 1`. The last gap is the unrestricted suffix. -/
private theorem partitionSum_succ (n : ℕ) :
    partitionSum κ ι E D (n + 1) =
      ∑ j ∈ range (n + 1), ∑ a ∈ Finset.Nat.antidiagonalTuple (j + 1) (n - j),
        blockTerm κ ι E D (fun i => partitionSum κ ι E D (a i)) := by
  classical
  rw [sum_by_shape]
  have hm : ∀ c ∈ (univ : Finset (Composition (n + 1))), c.length - 1 ∈ range (n + 1) :=
    fun c _ => mem_range.mpr (by have := c.length_le; omega)
  rw [← sum_fiberwise_of_maps_to hm]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  have h : (univ.filter fun c : Composition (n + 1) => c.length - 1 = j) =
      univ.filter fun c : Composition (n + 1) => c.length = j + 1 := by
    ext c
    have := c.length_pos_iff.mpr (Nat.succ_pos n)
    simp only [mem_filter, mem_univ, true_and]
    omega
  rw [h]
  simpa only [Nat.succ_sub_succ_eq_sub, evalBlock] using
    gaps_eq (Nat.succ_le_succ (Nat.le_of_lt_succ hj'))
      (fun m a => evalBlock κ ι E D m fun i => partitionSum κ ι E D (a i))

theorem gap_lt {j n : ℕ} {a : Fin (j + 1) → ℕ}
    (ha : a ∈ Finset.Nat.antidiagonalTuple (j + 1) (n - j)) (i : Fin (j + 1)) :
    a i < n + 1 := by
  have h : a i ≤ ∑ l, a l := single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ i)
  rw [Finset.Nat.mem_antidiagonalTuple.mp ha] at h
  omega

/-- Conditional moments of `D (Y D)^n`, recursively split at the first occurrence of `Y`. -/
def ncWordVal : ℕ → R
  | 0 => D
  | n + 1 =>
    ∑ j ∈ range (n + 1), ∑ a ∈ (Finset.Nat.antidiagonalTuple (j + 1) (n - j)).attach,
      blockTerm κ ι E D (fun i => ncWordVal (a.val i))
termination_by n => n
decreasing_by exact gap_lt a.property i

theorem ncWordVal_zero : ncWordVal κ ι E D 0 = D := by rw [ncWordVal]

theorem ncWordVal_succ (n : ℕ) :
    ncWordVal κ ι E D (n + 1) =
      ∑ j ∈ range (n + 1), ∑ a ∈ Finset.Nat.antidiagonalTuple (j + 1) (n - j),
        blockTerm κ ι E D (fun i => ncWordVal κ ι E D (a i)) := by
  rw [ncWordVal]
  refine sum_congr rfl fun j _ => ?_
  exact sum_attach (Finset.Nat.antidiagonalTuple (j + 1) (n - j)) (fun a =>
    blockTerm κ ι E D (fun i => ncWordVal κ ι E D (a i)))

/-- The recursive moments equal the sum of the inside-out evaluations of all noncrossing
set partitions of the ordered occurrences of `Y`. -/
theorem ncWordVal_eq_sum (n : ℕ) :
    ncWordVal κ ι E D n = ∑ p : NoncrossingPartition n, partitionVal κ ι E D n p := by
  change _ = partitionSum κ ι E D n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [ncWordVal_zero, partitionSum_zero]
    | succ n =>
      rw [ncWordVal_succ, partitionSum_succ]
      refine sum_congr rfl fun j _ => sum_congr rfl fun a ha => ?_
      exact congrArg (blockTerm κ ι E D (j := j)) (funext fun i => ih _ (gap_lt ha i))

end Algebraic

namespace FirstBlock

/-- All finite tuples of gap sizes of positive length. -/
abbrev Index := Σ j : ℕ, Fin (j + 1) → ℕ

def degree (x : Index) : ℕ := x.1 + ∑ i, x.2 i

def row (n : ℕ) : Finset Index :=
  (range (n + 1)).sigma fun j => Finset.Nat.antidiagonalTuple (j + 1) (n - j)

theorem mem_row (x : Index) (n : ℕ) : x ∈ row n ↔ degree x = n := by
  simp only [row, mem_sigma, mem_range, Finset.Nat.mem_antidiagonalTuple, degree]
  omega

theorem hasSum_rows {R : Type*} [NormedAddCommGroup R] {f : Index → R} {v : R}
    (h : HasSum f v) : HasSum (fun n => ∑ x ∈ row n, f x) v := by
  apply ((Equiv.sigmaFiberEquiv degree).hasSum_iff.mpr h).sigma
  intro n
  let _ : Fintype {x // degree x = n} :=
    Fintype.ofFinset (p := {x | degree x = n}) (row n) (fun x => mem_row x n)
  rw [sum_subtype _ (p := fun x => degree x = n) (fun x => mem_row x n)]
  exact hasSum_fintype _

end FirstBlock

section Analytic

variable {B R : Type*} [NormedCommRing B] [NormedRing R]
  [NormedAlgebra ℝ B] [NormedAlgebra ℝ R]

/-- The series uses cumulant number one as its constant term. -/
def baseRTransform (κ : ℕ → ℝ) (g : B) : B := ∑' j, κ (j + 1) • g ^ j

variable (κ : ℕ → ℝ) (ι : B →L[ℝ] R) (E : R →L[ℝ] B) (D : R)

/-- The deterministic resolvent series at the unperturbed inverse `D`. -/
def ncResolvent : R := ∑' n, ncWordVal κ ι.toLinearMap E.toLinearMap D n

namespace FirstBlock

def term (f : ℕ → R) (x : Index) :=
  blockTerm κ ι.toLinearMap E.toLinearMap D fun i => f (x.2 i)

theorem recursion (n : ℕ) :
    ncWordVal κ ι.toLinearMap E.toLinearMap D (n + 1) =
      ∑ x ∈ row n, term κ ι E D (ncWordVal κ ι.toLinearMap E.toLinearMap D) x := by
  rw [ncWordVal_succ, row, sum_sigma]
  rfl

omit [NormedAlgebra ℝ B] in
private theorem tuple [CompleteSpace B] {f : ℕ → B} {v : B}
    (h : HasSum f v) (ha : Summable fun n => ‖f n‖) (j : ℕ) :
    HasSum (fun a : Fin j → ℕ => ∏ i, f (a i)) (v ^ j) ∧
      Summable (fun a : Fin j → ℕ => ‖∏ i, f (a i)‖) := by
  induction j with
  | zero =>
    simp only [univ_eq_empty, prod_empty, pow_zero, hasSum_unique, true_and]
    exact (hasSum_fintype _).summable
  | succ j ih =>
    let e := Fin.consEquiv (fun _ : Fin (j + 1) => ℕ)
    rw [pow_succ', ← e.hasSum_iff, ← e.summable_iff]
    have hs := ha.mul_norm ih.2
    constructor
    · refine (h.mul ih.1 hs.of_norm).congr_fun ?_
      intro x
      simp [e, Fin.prod_univ_succ, Fin.consEquiv]
    · exact hs.congr fun x => by simp [e, Fin.prod_univ_succ, Fin.consEquiv]

private theorem sum_map {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {I : Type*} {f : I → X}
    (u : X →L[ℝ] Y) (h : Summable fun i => ‖f i‖) : Summable fun i => ‖u (f i)‖ :=
  .of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => u.le_opNorm (f i)) (h.mul_left _)

variable [CompleteSpace B] [CompleteSpace R]

private theorem column {f : ℕ → R} {K : R} (h : HasSum f K)
    (ha : Summable fun i => ‖f i‖) (j : ℕ) :
    HasSum (fun a => term κ ι E D f ⟨j, a⟩)
      (D * ι (κ (j + 1) • (E K) ^ j) * K) := by
  obtain ⟨ht, hs⟩ := tuple (h.map E E.continuous) (sum_map E ha) j
  have hp := (ht.map ι ι.continuous).mul_left D
  have hn : Summable fun a : Fin j → ℕ => ‖D * ι (∏ i, E (f (a i)))‖ :=
    .of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_mul_le _ _)
      ((sum_map ι hs).mul_left _)
  let e := Fin.snocEquiv (fun _ : Fin (j + 1) => ℕ)
  rw [map_smul, mul_smul_comm, smul_mul_assoc, ← e.hasSum_iff,
    ← (Equiv.prodComm _ _).hasSum_iff]
  refine ((hp.mul h (summable_mul_of_summable_norm hn ha)).const_smul _).congr_fun ?_
  intro x
  simp [term, blockTerm, e, Fin.snocEquiv_apply]

omit [CompleteSpace B] [CompleteSpace R] in
private theorem bound (v : ℕ → R) (x : Index) :
    ‖term κ ι E D v x‖ ≤
      ‖D‖ * (‖ι‖ * (1 + ‖(1 : B)‖)) * |κ (x.1 + 1)| * ‖E‖ ^ x.1 *
        ∏ i, ‖v (x.2 i)‖ := by
  obtain ⟨j, a⟩ := x
  let y := fun i : Fin j => E (v (a i.castSucc))
  have hy : ‖∏ i, y i‖ ≤ (1 + ‖(1 : B)‖) * ∏ i, ‖y i‖ := by
    by_cases h : (univ : Finset (Fin j)).Nonempty
    · exact (norm_prod_le' _ h _).trans
        (le_mul_of_one_le_left (by positivity) (by simp))
    · rw [not_nonempty_iff_eq_empty.mp h, prod_empty, prod_empty, mul_one]
      exact le_add_of_nonneg_left zero_le_one
  have he : (∏ i, ‖y i‖) ≤ ‖E‖ ^ j * ∏ i : Fin j, ‖v (a i.castSucc)‖ := by
    calc
      _ ≤ ∏ i : Fin j, ‖E‖ * ‖v (a i.castSucc)‖ := by
        gcongr with i
        exact E.le_opNorm _
      _ = _ := by rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  change ‖κ (j + 1) • (D * ι (∏ i, y i) * v (a (Fin.last j)))‖ ≤
    ‖D‖ * (‖ι‖ * (1 + ‖(1 : B)‖)) * |κ (j + 1)| * ‖E‖ ^ j * ∏ i, ‖v (a i)‖
  rw [norm_smul, Real.norm_eq_abs, Fin.prod_univ_castSucc (fun i => ‖v (a i)‖)]
  refine le_trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (abs_nonneg _)) ?_
  refine le_trans (b := |κ (j + 1)| * (‖D‖ * (‖ι‖ * ((1 + ‖(1 : B)‖) *
    (‖E‖ ^ j * ∏ i : Fin j, ‖v (a i.castSucc)‖))) * ‖v (a (Fin.last j))‖)) ?_
    (by exact le_of_eq (by ring))
  gcongr
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
    ((ι.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (hy.trans (mul_le_mul_of_nonneg_left he (by positivity))) (norm_nonneg _)))
    (norm_nonneg _))

variable {κ} {r m : ℝ}

omit [CompleteSpace B] [CompleteSpace R] in
private theorem absolute (hr : 0 < r)
    (hs : Summable fun j => |κ (j + 1)| * r ^ j)
    {v : ℕ → R} (hv : Summable fun i => ‖v i‖)
    (hm : (∑' i, ‖v i‖) ≤ m) (he : ‖E‖ * m ≤ r) :
    Summable (fun x => ‖term κ ι E D v x‖) ∧
      (∑' x, ‖term κ ι E D v x‖) ≤
        ‖D‖ * (‖ι‖ * (1 + ‖(1 : B)‖)) * (∑' j, |κ (j + 1)| * r ^ j) * m := by
  let M := ∑' i, ‖v i‖
  let C := ‖D‖ * (‖ι‖ * (1 + ‖(1 : B)‖))
  have hM : 0 ≤ M := tsum_nonneg fun _ => norm_nonneg _
  have hC : 0 ≤ C := by unfold C; positivity
  have hm' := hM.trans hm
  let b := fun x : Index => C * |κ (x.1 + 1)| * ‖E‖ ^ x.1 * ∏ i, ‖v (x.2 i)‖
  have col (j : ℕ) : HasSum (fun a => b ⟨j, a⟩)
      (C * |κ (j + 1)| * ‖E‖ ^ j * M ^ (j + 1)) :=
    (tuple hv.hasSum (by simpa only [norm_norm] using hv) (j + 1)).1.mul_left _
  have est (j : ℕ) : (∑' a, b ⟨j, a⟩) ≤ C * (|κ (j + 1)| * r ^ j) * m := by
    rw [(col j).tsum_eq, pow_succ, ← mul_assoc, mul_assoc (C * _), ← mul_pow,
      mul_assoc C]
    have h : ‖E‖ * M ≤ r := (mul_le_mul_of_nonneg_left hm (norm_nonneg E)).trans he
    gcongr
  have bn : ∀ x, 0 ≤ b x := by intro x; unfold b; positivity
  have major := (hs.mul_left C).mul_right m
  have sb : Summable b :=
    (summable_sigma_of_nonneg bn).mpr ⟨fun j => (col j).summable,
      .of_nonneg_of_le (fun _ => tsum_nonneg fun _ => bn _) est major⟩
  have st := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (bound κ ι E D v) sb
  refine ⟨st, (st.tsum_le_tsum (bound κ ι E D v) sb).trans ?_⟩
  rw [sb.tsum_sigma, ← hs.tsum_mul_left C, ← (hs.mul_left C).tsum_mul_right m]
  exact (summable_sigma_of_nonneg bn |>.mp sb).2.tsum_le_tsum est major

omit [CompleteSpace B] [CompleteSpace R] in
private theorem partial_bound (hr : 0 < r)
    (hs : Summable fun j => |κ (j + 1)| * r ^ j)
    (he : ‖E‖ * m ≤ r)
    (hd : ‖D‖ + ‖D‖ * (‖ι‖ * (1 + ‖(1 : B)‖)) * (∑' j, |κ (j + 1)| * r ^ j) * m ≤ m)
    (hm : 0 ≤ m) (n : ℕ) :
    (∑ i ∈ range n, ‖ncWordVal κ ι.toLinearMap E.toLinearMap D i‖) ≤ m := by
  let f := ncWordVal κ ι.toLinearMap E.toLinearMap D
  induction n with
  | zero => simpa using hm
  | succ n ih =>
    let v := fun i => if i ∈ range n then f i else 0
    have hv : HasSum (fun i => ‖v i‖) (∑ i ∈ range n, ‖f i‖) := by
      have h : HasSum (fun i => ‖v i‖) (∑ i ∈ range n, ‖v i‖) :=
        hasSum_sum_of_ne_finset_zero (f := fun i => ‖v i‖) (s := range n)
          (by intro i hi; simp only [v, ite_eq_right hi, norm_zero])
      convert h using 1
      exact sum_congr rfl fun i hi => by simp only [v, ite_eq_left hi]
    obtain ⟨ht, hb⟩ := absolute ι E D hr hs hv.summable (hv.tsum_eq.le.trans ih) he
    have hrow := (hasSum_rows ht.hasSum).summable
    rw [sum_range_succ', ncWordVal_zero, add_comm]
    refine le_trans (add_le_add le_rfl ?_) hd
    refine le_trans ?_ ((hrow.sum_le_tsum (range n)
      (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _)).trans ?_)
    · refine sum_le_sum fun k hk => ?_
      rw [recursion]
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro x hx
      have eq : (fun i => f (x.2 i)) = (fun i => v (x.2 i)) := by
        funext i
        have h : x.2 i ≤ ∑ l, x.2 l :=
          single_le_sum (f := x.2) (fun _ _ => Nat.zero_le _) (mem_univ i)
        have u := (mem_row _ _).mp hx
        unfold degree at u
        have := mem_range.mp hk
        exact (ite_eq_left (mem_range.mpr (show x.2 i < n by omega))).symm
      change ‖blockTerm κ ι.toLinearMap E.toLinearMap D (fun i => f (x.2 i))‖ ≤ _
      rw [eq]
      exact le_rfl
    · exact (hasSum_rows ht.hasSum).tsum_eq.le.trans hb

end FirstBlock

/-- An absolute majorant for the base series, allowing an unnormalized unit. -/
def rMajorant (κ : ℕ → ℝ) (r : ℝ) := ∑' j, |κ (j + 1)| * r ^ j

variable {κ ι E D} {r m : ℝ}

/-- Sufficient smallness conditions. The parameter `m` bounds the sum of word norms. -/
def SmallResolvent (κ : ℕ → ℝ) (ι : B →L[ℝ] R) (E : R →L[ℝ] B) (D : R) (r m : ℝ) :=
  0 < m ∧ ‖E‖ * m < r ∧ ‖D‖ ≤ m / 2 ∧
    ‖D‖ * (‖ι‖ * (1 + ‖(1 : B)‖)) * rMajorant κ r < 1 / 2

theorem exists_smallResolvent (κ : ℕ → ℝ) (ι : B →L[ℝ] R) (E : R →L[ℝ] B)
    (hr : 0 < r) :
    ∃ m δ : ℝ, 0 < δ ∧ ∀ D : R, ‖D‖ < δ → SmallResolvent κ ι E D r m := by
  let m := r / (‖E‖ + 1)
  let C := ‖ι‖ * (1 + ‖(1 : B)‖) * rMajorant κ r
  have hm : 0 < m := by unfold m; positivity
  have he : ‖E‖ * m < r := by
    unfold m
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith
  refine ⟨m, min (m / 2) (1 / 2 / (|C| + 1)), by positivity, fun D h => ?_⟩
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp h
  refine ⟨hm, he, h₁.le, ?_⟩
  rw [mul_assoc]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one)) (norm_nonneg D))
    ((lt_div_iff₀ (by positivity)).mp h₂)

theorem shifted_summable (hr : 0 < r) (h : Summable fun j => |κ j| * r ^ j) :
    Summable fun j => |κ (j + 1)| * r ^ j := by
  have h' := ((summable_nat_add_iff 1).mpr h).div_const r
  exact h'.congr fun j => by rw [pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hr.ne']

theorem ncWordVal_summable (hr : 0 < r) (hs : Summable fun j => |κ (j + 1)| * r ^ j)
    (hd : SmallResolvent κ ι E D r m) :
    Summable (fun n => ‖ncWordVal κ ι.toLinearMap E.toLinearMap D n‖) ∧
      (∑' n, ‖ncWordVal κ ι.toLinearMap E.toLinearMap D n‖) ≤ m := by
  obtain ⟨hm, he, h₁, h₂⟩ := hd
  have h := FirstBlock.partial_bound ι E D hr hs he.le
    (by unfold rMajorant at h₂; nlinarith only [h₁, mul_le_mul_of_nonneg_right h₂.le hm.le])
    hm.le
  have s := summable_of_sum_range_le (fun _ => norm_nonneg _) h
  exact ⟨s, s.tsum_le_of_sum_range_le h⟩

variable [CompleteSpace B] [CompleteSpace R]

omit [CompleteSpace B] in
private theorem transform_term_bound (hr : 0 < r) {g : B} (hg : ‖g‖ ≤ r)
    (j : ℕ) : ‖κ (j + 1) • g ^ j‖ ≤ (1 + ‖(1 : B)‖) * (|κ (j + 1)| * r ^ j) := by
  rw [norm_smul, Real.norm_eq_abs, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  cases j with
  | zero => simp
  | succ j =>
    exact (norm_pow_le' g (Nat.succ_pos j)).trans
      ((pow_le_pow_left₀ (norm_nonneg _) hg _).trans
        (le_mul_of_one_le_left (by positivity) (by simp)))

omit [CompleteSpace B] in
theorem baseRTransform_bound (hr : 0 < r) (hs : Summable fun j => |κ (j + 1)| * r ^ j)
    {g : B} (hg : ‖g‖ ≤ r) :
    Summable (fun j => ‖κ (j + 1) • g ^ j‖) ∧
      ‖baseRTransform κ g‖ ≤ (1 + ‖(1 : B)‖) * rMajorant κ r := by
  have h := transform_term_bound (κ := κ) hr hg
  have hm := hs.mul_left (1 + ‖(1 : B)‖)
  have ha := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) h hm
  exact ⟨ha, (norm_tsum_le_tsum_norm ha).trans
    ((ha.tsum_le_tsum h hm).trans_eq (hs.tsum_mul_left _))⟩

/-- Absolute convergence and the first-block equation at infinity. No centrality of
the embedded base in the deterministic algebra is needed. -/
theorem subordination_series_eq (hr : 0 < r) (hs : Summable fun j => |κ (j + 1)| * r ^ j)
    (hd : SmallResolvent κ ι E D r m) :
    let K := ncResolvent κ ι E D
    let g := E K
    ‖g‖ < r ∧ Summable (fun j => ‖κ (j + 1) • g ^ j‖) ∧
      ‖D * ι (baseRTransform κ g)‖ < 1 ∧ K = D + D * ι (baseRTransform κ g) * K := by
  let f := ncWordVal κ ι.toLinearMap E.toLinearMap D
  let K := ncResolvent κ ι E D
  let g := E K
  have ⟨ha, hb⟩ := ncWordVal_summable hr hs hd
  have hk : HasSum f K := ha.of_norm.hasSum
  have hg : ‖g‖ < r := (E.le_opNorm _).trans_lt
    ((mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm ha).trans hb)
      (norm_nonneg E)).trans_lt hd.2.1)
  obtain ⟨hs', hR⟩ := baseRTransform_bound hr hs hg.le
  refine ⟨hg, hs', ?_, ?_⟩
  · have h := (norm_mul_le D (ι (baseRTransform κ g))).trans
      (mul_le_mul_of_nonneg_left ((ι.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hR (norm_nonneg ι))) (norm_nonneg D))
    rw [← mul_assoc ‖ι‖, ← mul_assoc] at h
    exact h.trans_lt (hd.2.2.2.trans (by norm_num))
  · have ht := (FirstBlock.absolute ι E D hr hs ha hb hd.2.1.le).1.of_norm
    have hR' : HasSum (fun j => κ (j + 1) • g ^ j) (baseRTransform κ g) :=
      hs'.of_norm.hasSum
    have h := (((hR'.map ι ι.continuous).mul_left D).mul_right K).sigma_of_hasSum
      (FirstBlock.column κ ι E D hk ha) ht
    have htail : HasSum (fun n => f (n + 1)) (D * ι (baseRTransform κ g) * K) :=
      (hasSum_rows h).congr_fun fun n => recursion κ ι E D n
    have ht' := (hasSum_nat_add_iff 1).mp htail
    rw [sum_range_one, show f 0 = D from ncWordVal_zero .., add_comm] at ht'
    exact hk.unique ht'

/-- The right inverse obtained by multiplying the series equation is two-sided because
the perturbation of the identity has norm less than one. -/
theorem subordination_inverse (hr : 0 < r) (hs : Summable fun j => |κ (j + 1)| * r ^ j)
    (hd : SmallResolvent κ ι E D r m) {W : R} (hl : W * D = 1) (hq : D * W = 1) :
    let K := ncResolvent κ ι E D
    let g := E K
    let T := W - ι (baseRTransform κ g)
    T * K = 1 ∧ K * T = 1 ∧ K = Ring.inverse T ∧ g = E (Ring.inverse T) := by
  let K := ncResolvent κ ι E D
  let Y := ι (baseRTransform κ (E K))
  obtain ⟨_, _, hn, hk⟩ := subordination_series_eq hr hs hd
  have hu : IsUnit (W - Y) := by
    have hw : IsUnit W := isUnit_iff_exists.mpr ⟨D, hl, hq⟩
    have hy : IsUnit (1 - D * Y) := (Units.oneSub (D * Y) hn).isUnit
    simpa only [mul_sub, mul_one, ← mul_assoc, hl, one_mul] using hw.mul hy
  have h : (W - Y) * K = 1 := by
    have he : W * K = W * (D + D * Y * K) := congrArg (W * ·) hk
    rw [mul_add, hl, ← mul_assoc, ← mul_assoc, hl, one_mul] at he
    rw [sub_mul, he, add_sub_cancel_right]
  have hi : K = Ring.inverse (W - Y) := by
    calc
      K = Ring.inverse (W - Y) * ((W - Y) * K) := by
        rw [← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]
      _ = _ := by rw [h, mul_one]
  have hh : K * (W - Y) = 1 := by rw [hi, Ring.inverse_mul_cancel _ hu]
  exact ⟨h, hh, hi, congrArg E hi⟩

/-- For any deterministic letter, the series converges and gives both inverse equations
outside a bounded interval, on either real ray. -/
theorem subordination_at_infinity (ι : B →L[ℝ] R) (E : R →L[ℝ] B) (A : R)
    (hr : 0 < r) (hs : Summable fun j => |κ (j + 1)| * r ^ j) :
    ∃ w₀ : ℝ, ∀ w : ℝ, w₀ < |w| →
      let W := w • (1 : R) - A
      let D := Ring.inverse W
      let K := ncResolvent κ ι E D
      let g := E K
      let T := W - ι (baseRTransform κ g)
      Summable (fun n => ‖ncWordVal κ ι.toLinearMap E.toLinearMap D n‖) ∧
        ‖g‖ < r ∧ Summable (fun j => ‖κ (j + 1) • g ^ j‖) ∧
        K = D + D * ι (baseRTransform κ g) * K ∧
        T * K = 1 ∧ K * T = 1 ∧ K = Ring.inverse T ∧ g = E (Ring.inverse T) := by
  obtain ⟨m, δ, hδ, hsmall⟩ := exists_smallResolvent κ ι E hr
  refine ⟨‖A‖ + ‖(1 : R)‖ / δ, fun w hw => ?_⟩
  let W := w • (1 : R) - A
  let D := Ring.inverse W
  have h : ‖A‖ < |w| := lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hw
  have hu : IsUnit W := by
    unfold W
    rw [← Algebra.algebraMap_eq_smul_one]
    exact mem_resolventSet_of_norm_lt (by rwa [Real.norm_eq_abs])
  have hl : W * D = 1 := Ring.mul_inverse_cancel _ hu
  have hd : ‖D‖ < δ := by
    have he : w • D = 1 + A * D := by
      unfold W at hl
      rw [sub_mul, smul_mul_assoc, one_mul] at hl
      exact sub_eq_iff_eq_add.mp hl
    have hb := (norm_add_le (1 : R) (A * D)).trans
      (add_le_add le_rfl (norm_mul_le A D))
    rw [← he, norm_smul, Real.norm_eq_abs] at hb
    have ht := (div_lt_iff₀ hδ).mp (show ‖(1 : R)‖ / δ < |w| - ‖A‖ by linarith)
    exact lt_of_mul_lt_mul_left (a := |w| - ‖A‖) (by linarith) (sub_nonneg.mpr h.le)
  have hd' := hsmall D hd
  have hK := subordination_series_eq hr hs hd'
  exact ⟨(ncWordVal_summable hr hs hd').1, hK.1, hK.2.1, hK.2.2.2,
    subordination_inverse hr hs hd' hl (Ring.inverse_mul_cancel _ hu)⟩

end Analytic

/-- For the semicircular law only the second cumulant survives. -/
def semicircularCumulant (β : ℝ) (j : ℕ) : ℝ := if j = 2 then β ^ 2 else 0

theorem baseRTransform_semicircular {B : Type*} [NormedCommRing B] [NormedAlgebra ℝ B]
    (β : ℝ) (g : B) : baseRTransform (semicircularCumulant β) g = β ^ 2 • g := by
  unfold baseRTransform
  rw [tsum_eq_single 1]
  · simp [semicircularCumulant]
  · intro j hj
    rw [semicircularCumulant, ite_eq_right (show j + 1 ≠ 2 by omega), zero_smul]

namespace AmalgamatedFock

open Paley.Tree Paley.Tree.Realization Fock ContinuousLinearMap
open scoped RealInnerProductSpace

variable {I S : Type}

abbrev Head (I : Type) := Blocks I ℝ

/-- The fiber of a head index and a distinguished unit vector in each fiber. -/
structure Fibers (I S : Type) where
  fiber : I → S
  point : S → I
  section_eq : ∀ s, fiber (point s) = s

variable (p : Fibers I S)

def e (i : I) : Head I := standardBasis I i

theorem coord (i : I) (x : Head I) : ⟪e i, x⟫ = x i := standard_coord i x

theorem e_apply [DecidableEq I] (i j : I) : e i j = if j = i then 1 else 0 := by
  rw [← coord]
  exact orthonormal_iff_ite.mp (standardBasis I).orthonormal j i

section Diagonal

variable [Fintype S]

theorem diag_le (b : S → ℝ) (x : Head I) (i : I) :
    ‖b (p.fiber i) * x i‖ ≤ ‖(‖b‖ • x : Head I) i‖ := by
  change _ ≤ ‖‖b‖ * x i‖
  rw [norm_mul, norm_mul, norm_norm]
  exact mul_le_mul_of_nonneg_right (norm_le_pi_norm b _) (norm_nonneg _)

def diagOp (b : S → ℝ) : Head I →L[ℝ] Head I :=
  LinearMap.mkContinuous (𝕜 := ℝ)
    { toFun := fun x : Head I =>
        (⟨fun i => b (p.fiber i) * x i,
          (lp.memℓp (‖b‖ • x)).mono' (diag_le p b x)⟩ : Head I)
      map_add' := fun x y => lp.ext (funext fun i => mul_add _ _ _)
      map_smul' := fun c x => lp.ext (funext fun i => mul_left_comm _ c _) }
    ‖b‖ fun x => (lp.norm_mono (by norm_num) (y := ‖b‖ • x) (diag_le p b x)).trans_eq
      (by rw [norm_smul, norm_norm])

/-- The diagonal copy of the commutative base. -/
def embed : (S → ℝ) →ₐ[ℝ] (Head I →L[ℝ] Head I) where
  toFun := diagOp p
  map_one' := ContinuousLinearMap.ext fun x => lp.ext (funext fun i => one_mul (x i))
  map_mul' _ _ := ContinuousLinearMap.ext fun _ => lp.ext (funext fun _ => mul_assoc _ _ _)
  map_zero' := ContinuousLinearMap.ext fun x => lp.ext (funext fun i => zero_mul (x i))
  map_add' _ _ := ContinuousLinearMap.ext fun _ => lp.ext (funext fun _ => add_mul _ _ _)
  commutes' _ := ContinuousLinearMap.ext fun _ => lp.ext (funext fun _ => rfl)

theorem embed_apply (b : S → ℝ) (x : Head I) (i : I) :
    embed p b x i = b (p.fiber i) * x i := rfl

def inclusion : (S → ℝ) →L[ℝ] (Head I →L[ℝ] Head I) :=
  (embed p).toLinearMap.toContinuousLinearMap

theorem embed_e (b : S → ℝ) (i : I) : embed p b (e i) = b (p.fiber i) • e i := by
  classical
  refine lp.ext (funext fun j => ?_)
  change b (p.fiber j) * e i j = b (p.fiber i) * e i j
  by_cases h : j = i
  · rw [h]
  · rw [e_apply, ite_eq_right h, mul_zero, mul_zero]

end Diagonal

/-- One vector state at each distinguished head. -/
def expect : (Head I →L[ℝ] Head I) →L[ℝ] (S → ℝ) :=
  ContinuousLinearMap.pi fun s => (lp.evalCLM ℝ (fun _ : I => ℝ) 2 (p.point s)).comp
    (ContinuousLinearMap.apply ℝ (Head I) (e (p.point s)))

theorem expect_apply (a : Head I →L[ℝ] Head I) (s : S) :
    expect p a s = a (e (p.point s)) (p.point s) := rfl

theorem expectation [Fintype S] : BaseExpectation (embed p) (expect p).toLinearMap := by
  classical
  constructor
  · funext s
    change e (p.point s) (p.point s) = 1
    rw [e_apply, ite_eq_left rfl]
  · intro b x
    funext s
    change embed p b (x (e (p.point s))) (p.point s) = b s * expect p x s
    rw [embed_apply, p.section_eq, expect_apply]
  · intro x b
    funext s
    change x (embed p b (e (p.point s))) (p.point s) = expect p x s * b s
    rw [embed_e, p.section_eq, map_smul, mul_comm]
    rfl

/-- Creation saves the old head in the tail, preserving its fiber at the new head. -/
def insertHead : List I × I ↪ List I × I where
  toFun x := (x.2 :: x.1, p.point (p.fiber x.2))
  inj' := by
    rintro ⟨t,i⟩ ⟨u,j⟩ h
    simp only [Prod.mk.injEq, List.cons.injEq] at h
    exact Prod.ext h.1.2 h.1.1

def create := transport (blockBasis (List I) (standardBasis I)).repr (push (insertHead p))

def pop := transport (blockBasis (List I) (standardBasis I)).repr (restrict (insertHead p))

def V := create p + pop p

theorem adjoint_create : adjoint (create p) = pop p := by
  refine ContinuousLinearMap.ext fun x => ext_inner_left ℝ fun y => ?_
  rw [adjoint_inner_right]
  let U := (blockBasis (List I) (standardBasis I)).repr
  rw [← U.inner_map_map (create _ y), ← U.inner_map_map y, create, pop,
    transport_apply, transport_apply, push, adjoint_inner_left]

theorem create_nil (x : FreeFock I) : create p x [] = 0 := by
  refine lp.ext (funext fun i => ?_)
  rw [← standard_coord, ← blockBasis_coord (standardBasis I) _ ([], i), create,
    transport_apply]
  exact push_outside _ _ _ fun q h => List.cons_ne_nil _ _ (congrArg Prod.fst h)

theorem create_cons (x : FreeFock I) (i : I) (t : List I) :
    create p x (i :: t) = x t i • e (p.point (p.fiber i)) := by
  classical
  refine lp.ext (funext fun j => ?_)
  change create p x (i :: t) j = x t i * e (p.point (p.fiber i)) j
  rw [e_apply, ← standard_coord, ← blockBasis_coord (standardBasis I) _ (i :: t, j),
    create, transport_apply]
  by_cases h : j = p.point (p.fiber i)
  · subst j
    rw [ite_eq_left rfl, mul_one, ← standard_coord i (x t),
       ← blockBasis_coord (standardBasis I) x (t, i)]
    exact push_image (insertHead p) _ (t, i)
  · rw [ite_eq_right h, mul_zero]
    apply push_outside
    rintro ⟨u,k⟩ he
    simp only [insertHead, Function.Embedding.coeFn_mk, Prod.mk.injEq, List.cons.injEq] at he
    exact h (he.1.1 ▸ he.2.symm)

theorem pop_apply (x : FreeFock I) (t : List I) (i : I) :
    pop p x t i = x (i :: t) (p.point (p.fiber i)) := by
  rw [← standard_coord, ← blockBasis_coord (standardBasis I) _ (t, i), pop,
    transport_apply, ← standard_coord (p.point (p.fiber i)) (x (i :: t)),
     ← blockBasis_coord (standardBasis I) x
      (i :: t, p.point (p.fiber i))]
  rfl

theorem pop_create (x : FreeFock I) : pop p (create p x) = x := by
  classical
  refine lp.ext (funext fun t => lp.ext (funext fun i => ?_))
  change pop p (create p x) t i = _
  rw [pop_apply, create_cons]
  change x t i * e _ _ = x t i
  rw [e_apply, ite_eq_left rfl, mul_one]

theorem norm_V_le : ‖V p‖ ≤ 2 := by
  have hc : ‖create p‖ ≤ 1 := by
    refine opNorm_le_bound _ zero_le_one fun x => ?_
    rw [one_mul, ← Real.sqrt_sq (norm_nonneg (create p x)), ← real_inner_self_eq_norm_sq,
      ← adjoint_inner_right, adjoint_create, pop_create, real_inner_self_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg _)]
  refine (norm_add_le _ _).trans ?_
  rw [← adjoint_create, adjoint.norm_map]
  linarith only [hc]

theorem V_symm : SymOp (V p) := by
  intro x y
  rw [V, ← adjoint_create, add_apply, add_apply, inner_add_left, inner_add_right,
    adjoint_inner_left, adjoint_inner_right, add_comm]

section Operators
variable [Fintype S]

theorem commutes (b : S → ℝ) : Commute (V p) (lift I (embed p b)) := by
  have hu : Commute (create p) (lift I (embed p b)) := by
    refine ContinuousLinearMap.ext fun x => lp.ext (funext fun t => ?_)
    change create p (lift I (embed p b) x) t = embed p b (create p x t)
    cases t with
    | nil => rw [create_nil, create_nil, map_zero]
    | cons i t =>
      rw [create_cons, lift_apply, embed_apply, create_cons, map_smul, embed_e,
        p.section_eq, smul_smul, mul_comm]
  have hl : Commute (pop p) (lift I (embed p b)) := by
    refine ContinuousLinearMap.ext fun x => lp.ext (funext fun t =>
      lp.ext (funext fun i => ?_))
    change pop p (lift I (embed p b) x) t i = embed p b (pop p x t) i
    rw [pop_apply, lift_apply, embed_apply, p.section_eq, embed_apply, pop_apply]
  exact hu.add_left hl

/-- Exact covariance on the full deterministic operator algebra. -/
theorem covariance (a : Head I →L[ℝ] Head I) :
    adjoint (create p) * lift I a * create p = lift I (embed p (expect p a)) := by
  rw [adjoint_create]
  refine ContinuousLinearMap.ext fun x => lp.ext (funext fun t =>
    lp.ext (funext fun i => ?_))
  change pop p (lift I a (create p x)) t i = embed p (expect p a) (x t) i
  rw [pop_apply, lift_apply, create_cons, map_smul, embed_apply, expect_apply, mul_comm]
  rfl

/-- Compression to the deterministic space. -/
def compress (T : FreeFock I →L[ℝ] FreeFock I) : Head I →L[ℝ] Head I :=
  (lp.evalCLM ℝ (fun _ : List I => Head I) 2 []).comp (T.comp root)

theorem compress_apply (T : FreeFock I →L[ℝ] FreeFock I) (v : Head I) :
    compress T v = T (root v) [] := rfl

def pencil (w β : ℝ) (A : Head I →L[ℝ] Head I) :=
  w • (1 : FreeFock I →L[ℝ] FreeFock I) - (lift I A + β • V p)

def green (w β : ℝ) (A : Head I →L[ℝ] Head I) :=
  compress (Ring.inverse (pencil p w β A))

variable {w β : ℝ} {A : Head I →L[ℝ] Head I}

omit [Fintype S] in
theorem pencil_unit (hw : ‖A‖ + |β| * 2 < |w|) : IsUnit (pencil p w β A) := by
  apply outside_isUnit
  refine (norm_add_le _ _).trans_lt (lt_of_le_of_lt ?_ hw)
  rw [norm_smul, Real.norm_eq_abs]
  exact add_le_add (norm_lift _ _) (mul_le_mul_of_nonneg_left (norm_V_le p) (abs_nonneg _))

omit [Fintype S] in
private theorem branch_pop (i : I) (x : FreeFock I) :
    branch i (pop p x) = pop p (branch i x) := by
  refine lp.ext (funext fun t => lp.ext (funext fun j => ?_))
  change branch i (pop p x) t j = pop p (branch i x) t j
  rw [branch_apply, pop_apply, pop_apply, branch_apply, List.cons_append]

omit [Fintype S] in
private theorem branch_create (i : I) (x : FreeFock I) :
    branch i (create p x) = create p (branch i x) + root (create p x [i]) := by
  refine lp.ext (funext fun t => ?_)
  change create p x (t ++ [i]) = create p (branch i x) t + root (create p x [i]) t
  cases t with
  | nil => rw [create_nil, root_nil, zero_add, List.nil_append]
  | cons j t => rw [List.cons_append, create_cons, create_cons, root_cons, add_zero, branch_apply]

omit [Fintype S] in
private theorem cut (i : I) (x : FreeFock I) :
    pencil p w β A (branch i x) =
      branch i (pencil p w β A x) + root (β • create p x [i]) := by
  simp only [pencil, V, sub_apply, smul_apply, one_apply_eq_self, add_apply,
    map_sub, map_add, map_smul, branch_pop, branch_create, branch_lift, smul_add]
  abel

omit [Fintype S] in
private theorem first_level (hu : IsUnit (pencil p w β A)) (v : Head I) (i : I) :
    let x := Ring.inverse (pencil p w β A) (root v)
    x [i] = green p w β A (β • create p x [i]) := by
  let x := Ring.inverse (pencil p w β A) (root v)
  have hx : pencil p w β A x = root v := rightInv hu _
  have he := cut p (w := w) (A := A) (β := β) i x
  rw [hx, branch_root, zero_add] at he
  change branch i x [] = Ring.inverse (pencil p w β A) (root (β • create p x [i])) []
  rw [← he, leftInv hu]

theorem schur (hu : IsUnit (pencil p w β A)) (v : Head I) :
    let K := green p w β A
    (w • (1 : Head I →L[ℝ] Head I) - A - β ^ 2 • embed p (expect p K)) (K v) = v := by
  let x := Ring.inverse (pencil p w β A) (root v)
  let K := green p w β A
  have hx : pencil p w β A x = root v := rightInv hu _
  have hb : pop p x [] = β • embed p (expect p K) (x []) := by
    have hc := covariance p K
    rw [adjoint_create] at hc
    change pop p x [] = β • lift I (embed p (expect p K)) x []
    rw [← hc]
    refine lp.ext (funext fun i => ?_)
    change pop p x [] i = β * pop p (lift I K (create p x)) [] i
    rw [pop_apply, pop_apply, lift_apply]
    have he : x [i] = K (β • create p x [i]) := first_level p hu v i
    rw [he, map_smul]
    rfl
  have h := congrArg (fun y : FreeFock I => y []) hx
  change w • x [] - (A (x []) + β • (create p x [] + pop p x [])) = root (I := I) v [] at h
  rw [root_nil, create_nil, zero_add, hb, smul_smul, ← sq, ← sub_sub] at h
  exact h

theorem embed_symm (b : S → ℝ) : SymOp (embed p b) := by
  intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro i
  change ⟪b (p.fiber i) • x i, y i⟫ = ⟪x i, b (p.fiber i) • y i⟫
  rw [real_inner_smul_left, real_inner_smul_right]

omit [Fintype S] in
private theorem dual_pencil (x y : FreeFock I) :
    ⟪pencil p w β A x, y⟫ = ⟪x, pencil p w β (adjoint A) y⟫ := by
  have h : ⟪lift I A x, y⟫ = ⟪x, lift I (adjoint A) y⟫ := by
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    exact tsum_congr fun i => (adjoint_inner_right A (x i) (y i)).symm
  simp only [pencil, sub_apply, add_apply, smul_apply, one_apply_eq_self, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right, inner_add_left,
    inner_add_right, h, V_symm p x y]

omit [Fintype S] in
private theorem dual_green (hu : IsUnit (pencil p w β A))
    (hu' : IsUnit (pencil p w β (adjoint A))) (x y : Head I) :
    ⟪green p w β A x, y⟫ = ⟪x, green p w β (adjoint A) y⟫ := by
  have h := dual_pencil p (w := w) (β := β) (A := A)
    (Ring.inverse (pencil p w β A) (root x))
    (Ring.inverse (pencil p w β (adjoint A)) (root y))
  rw [rightInv hu, rightInv hu', root_inner, real_inner_comm (root y), root_inner,
    real_inner_comm _ y] at h
  exact h.symm

/-- Exact semicircular subordination on both exterior rays, including for nonsymmetric
deterministic operators. The conditional expectation is empty-tail compression. -/
theorem subordination (hw : ‖A‖ + |β| * 2 < |w|) :
    let K := compress (Ring.inverse (pencil p w β A))
    K = Ring.inverse (w • (1 : Head I →L[ℝ] Head I) - A - β ^ 2 • embed p (expect p K)) := by
  let K := green p w β A
  let J := green p w β (adjoint A)
  let T := w • (1 : Head I →L[ℝ] Head I) - A - β ^ 2 • embed p (expect p K)
  let U := w • (1 : Head I →L[ℝ] Head I) - adjoint A - β ^ 2 • embed p (expect p J)
  have hu := pencil_unit p hw
  have hu' : IsUnit (pencil p w β (adjoint A)) :=
    pencil_unit p (by rw [adjoint.norm_map]; exact hw)
  have he : expect p K = expect p J := by
    funext s
    rw [expect_apply, expect_apply, ← coord, ← coord (p.point s) (J _), real_inner_comm,
      dual_green p hu hu']
  have hT (x y : Head I) : ⟪T x, y⟫ = ⟪x, U y⟫ := by
    simp only [T, U, sub_apply, smul_apply, one_apply_eq_self, inner_sub_left,
      inner_sub_right, real_inner_smul_left, real_inner_smul_right, adjoint_inner_right,
      he, embed_symm p (expect p J) x y]
  have hr : T * K = 1 := ContinuousLinearMap.ext (schur p hu)
  have hl : K * T = 1 := by
    refine ContinuousLinearMap.ext fun x => ext_inner_right ℝ fun y => ?_
    change ⟪green p w β A (T x), y⟫ = ⟪x, y⟫
    rw [dual_green p hu hu', hT, show U (J y) = y from schur p hu' y]
  have ht : IsUnit T := isUnit_iff_exists.mpr ⟨K, hr, hl⟩
  change K = Ring.inverse T
  rw [← one_mul (Ring.inverse T), ← hl, mul_assoc, Ring.mul_inverse_cancel _ ht, mul_one]

end Operators

/-! ## Semicircular moments and amalgamated freeness -/

open Fock (vacuum)

def defect := 1 - create p * pop p

private theorem walk_zero (n : ℕ) :
    (semicircleOp ^ (n + 1)) vacuum 0 = (semicircleOp ^ n) vacuum 1 := by
  rw [pow_succ', mul_apply_eq_comp, show ∀ x, semicircleOp x 0 = x 1 from fun x => by
    change Fock.create x 0 + annihilate x 0 = _
    rw [create_zero, zero_add, annihilate_apply]]

private theorem walk_succ (n j : ℕ) :
    (semicircleOp ^ (n + 1)) vacuum (j + 1) =
      (semicircleOp ^ n) vacuum j + (semicircleOp ^ n) vacuum (j + 2) := by
  rw [pow_succ', mul_apply_eq_comp]
  change Fock.create _ (j + 1) + annihilate _ (j + 1) = _
  rw [create_succ, annihilate_apply]

@[simp] theorem defect_create (x : FreeFock I) : defect p (create p x) = 0 := by
  rw [defect, sub_apply, one_apply_eq_self, mul_apply_eq_comp, pop_create, sub_self]

theorem defect_kernel {x : FreeFock I} (hx : pop p x = 0) : defect p x = x := by
  rw [defect, sub_apply, one_apply_eq_self, mul_apply_eq_comp, hx, map_zero, sub_zero]

/-- On each wandering vector the same half-line walk computes every level. -/
theorem wandering_walk {x : FreeFock I} (hx : pop p x = 0) (n j : ℕ) :
    defect p ((pop p ^ j) ((V p ^ n) x)) =
      (semicircleOp ^ n) Fock.vacuum j • x := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => rw [pow_zero, pow_zero, pow_zero, one_apply_eq_self, one_apply_eq_self,
        one_apply_eq_self, defect_kernel p hx, Fock.vacuum, lp.single_apply_self, one_smul]
    | succ j =>
      rw [pow_zero, one_apply_eq_self, pow_succ, mul_apply_eq_comp, hx, map_zero, map_zero]
      simp [Fock.vacuum]
  | succ n ih =>
    have hv (v : FreeFock I) : V p v = create p v + pop p v := rfl
    rw [pow_succ' (V p), mul_apply_eq_comp, hv, map_add, map_add]
    cases j with
    | zero =>
      rw [pow_zero, one_apply_eq_self, one_apply_eq_self, defect_create, zero_add, walk_zero]
      simpa only [pow_one] using ih 1
    | succ j =>
      rw [← mul_apply_eq_comp (pop p ^ (j + 1)) (pop p), ← pow_succ,
        pow_succ (pop p) j, mul_apply_eq_comp, pop_create, ih, ih, walk_succ,
        add_smul]

theorem pop_root (v : Head I) : pop p (root v) = 0 := by
  refine lp.ext (funext fun t => lp.ext (funext fun i => ?_))
  change pop p (root v) t i = 0
  rw [pop_apply, root_cons]
  rfl

theorem defect_nil (x : FreeFock I) : defect p x [] = x [] := by
  change x [] - create p (pop p x) [] = x []
  rw [create_nil, sub_zero]

theorem semicircular (n : ℕ) :
    compress (V p ^ n) =
      (∫ t in (-2 : ℝ)..2, t ^ n * Quartet.semicircleDensity t) •
        (1 : Head I →L[ℝ] Head I) := by
  refine ContinuousLinearMap.ext fun v => ?_
  have h := wandering_walk p (pop_root p v) n 0
  rw [pow_zero, one_apply_eq_self, ← vacuum_inner, moment_integral] at h
  rw [compress_apply, ← defect_nil p, h, smul_apply, one_apply_eq_self]
  change (∫ t in (-2 : ℝ)..2, t ^ n * Quartet.semicircleDensity t) • root (I := I) v [] = _
  rw [root_nil]

variable [Fintype S]

/-- Finite sums of centered powers with base coefficients. Every centered polynomial in
the commuting base and the semicircle can be written in this form. -/
inductive Centered : (FreeFock I →L[ℝ] FreeFock I) → Prop
  | power (n : ℕ) (b : S → ℝ) :
      Centered ((V p ^ n - (semicircleOp ^ n) vacuum 0 • 1) * lift I (embed p b))
  | add {T U} (h : Centered T) (k : Centered U) : Centered (T + U)

theorem centered_range {T : FreeFock I →L[ℝ] FreeFock I} (h : Centered p T)
    {x : FreeFock I} (hx : pop p x = 0) : defect p (T x) = 0 := by
  induction h with
  | add _ _ ih ik => rw [add_apply, map_add, ih, ik, add_zero]
  | power n b =>
    let y := lift I (embed p b) x
    have hy : pop p y = 0 := by
      refine lp.ext (funext fun t => lp.ext (funext fun i => ?_))
      change pop p (lift I (embed p b) x) t i = 0
      rw [pop_apply, lift_apply, embed_apply, ← pop_apply, hx]
      exact mul_zero _
    have hw := wandering_walk p hy n 0
    rw [pow_zero, one_apply_eq_self] at hw
    change defect p ((V p ^ n) y - (semicircleOp ^ n) vacuum 0 • y) = 0
    rw [map_sub, hw, map_smul, defect_kernel p hy, sub_self]

/-- Nonempty alternating centered products, indexed by the leftmost algebra. -/
inductive Alternating : Bool → (FreeFock I →L[ℝ] FreeFock I) → Prop
  | head (a : Head I →L[ℝ] Head I) (ha : expect p a = 0) : Alternating false (lift I a)
  | semi {T} (h : Centered p T) : Alternating true T
  | head_mul (a : Head I →L[ℝ] Head I) (ha : expect p a = 0)
      {T} (h : Alternating true T) : Alternating false (lift I a * T)
  | semi_mul {U T} (hu : Centered p U) (h : Alternating false T) : Alternating true (U * T)

private def side (s : S) : Bool → FreeFock I → Prop
  | true, x => defect p x = 0
  | false, x => pop p x = 0 ∧ x [] (p.point s) = 0

private theorem alternating_side {k : Bool} {T : FreeFock I →L[ℝ] FreeFock I}
    (h : Alternating p k T) (s : S) : side p s k (T (root (e (p.point s)))) := by
  induction h with
  | head a ha =>
    constructor
    · refine lp.ext (funext fun t => lp.ext (funext fun i => ?_))
      rw [pop_apply, lift_apply, root_cons, map_zero]
      rfl
    · rw [lift_apply, root_nil, ← expect_apply, ha]
      rfl
  | semi h => exact centered_range p h (pop_root p _)
  | @head_mul a ha T _ ih =>
    let x := T (root (e (p.point s)))
    change defect p x = 0 at ih
    have he : x = create p (pop p x) := sub_eq_zero.mp ih
    change side p s false (lift I a x)
    rw [he]
    constructor
    · have hc := covariance p a
      rw [adjoint_create, ha, map_zero, map_zero] at hc
      exact congrArg (fun Z : FreeFock I →L[ℝ] FreeFock I => Z (pop p x)) hc
    · rw [lift_apply, create_nil, map_zero]
      rfl
  | semi_mul hu _ ih => exact centered_range p hu ih.1

/-- Freeness over the diagonal base with respect to the composed expectation. -/
theorem free_independent {k : Bool} {T : FreeFock I →L[ℝ] FreeFock I}
    (h : Alternating p k T) : expect p (compress T) = 0 := by
  funext s
  have hs := alternating_side p h s
  rw [expect_apply, compress_apply]
  cases k with
  | false => exact hs.2
  | true =>
    change defect p _ = 0 at hs
    rw [← defect_nil p, hs]
    rfl

end AmalgamatedFock

section Realization

variable {B R M : Type*} [NormedCommRing B] [NormedRing R] [NormedRing M]
  [NormedAlgebra ℝ B] [NormedAlgebra ℝ R] [NormedAlgebra ℝ M]
  [CompleteSpace B] [CompleteSpace R] [CompleteSpace M]
  {κ : ℕ → ℝ} {ι : B →L[ℝ] R} {E : R →L[ℝ] B} {D W : R} {r m : ℝ}

/-- Transfer from noncrossing moments to the actual inverse in an ambient algebra.
The moment hypothesis here is the conditional Speicher formula for the realization.
The semicircular model above proves its inverse identity directly. -/
theorem conditional_subordination (L : R →ₐ[ℝ] M) (C : M →L[ℝ] R) (Y : M)
    (hr : 0 < r) (hs : Summable fun j => |κ (j + 1)| * r ^ j)
    (hd : SmallResolvent κ ι E D r m) (hl : W * D = 1) (hq : D * W = 1)
    (hy : ‖Y * L D‖ < 1)
    (hm : ∀ n, C (L D * (Y * L D) ^ n) =
      ∑ π : NoncrossingPartition n, partitionVal κ ι.toLinearMap E.toLinearMap D n π) :
    let K := C (Ring.inverse (L W - Y))
    K = Ring.inverse (W - ι (baseRTransform κ (E K))) := by
  have h : IsUnit (L W - Y) := by
    have hw := (isUnit_iff_exists.mpr ⟨D, hl, hq⟩).map L
    have ht : IsUnit (1 - Y * L D) := (Units.oneSub _ hy).isUnit
    simpa only [sub_mul, one_mul, mul_assoc, ← map_mul, hq, map_one, mul_one] using ht.mul hw
  have hmul : (L W - Y) * (L D * ∑' n : ℕ, (Y * L D) ^ n) = 1 := by
    rw [← mul_assoc, sub_mul, ← map_mul, hl, map_one]
    exact (Units.oneSub _ hy).val_inv
  have hi : L D * (∑' n : ℕ, (Y * L D) ^ n) = Ring.inverse (L W - Y) := by
    have e := congrArg (Ring.inverse (L W - Y) * ·) hmul
    rwa [← mul_assoc, Ring.inverse_mul_cancel _ h, one_mul, mul_one] at e
  have ht := (((summable_geometric_of_norm_lt_one hy).hasSum.mul_left (L D)).map C C.continuous)
  rw [hi] at ht
  have hk : C (Ring.inverse (L W - Y)) = ncResolvent κ ι E D :=
    (ht.congr_fun (g := ncWordVal κ ι.toLinearMap E.toLinearMap D)
      (fun n => (ncWordVal_eq_sum ..).trans (hm n).symm)).tsum_eq.symm
  dsimp only
  rw [hk]
  exact (subordination_inverse hr hs hd hl hq).2.2.1

/-- Reduced words beginning and ending in the random factor. The deterministic letters
between them have zero base expectation. -/
inductive ReducedWord (L : R →ₐ[ℝ] M) (C : M →L[ℝ] R) (E : R →L[ℝ] B)
    (S : Subalgebra ℝ M) : M → Prop
  | single {x} (hx : x ∈ S) (hc : E (C x) = 0) : ReducedWord L C E S x
  | step {x y z} (hx : x ∈ S) (hc : E (C x) = 0) (hy : E y = 0) (hz : ReducedWord L C E S z) :
      ReducedWord L C E S (x * L y * z)

/-- The centered resolvent form of the single-variable R-transform relation.
For `X = Y - R(g)`, this is the random letter `(1 - X g)⁻¹ X`. -/
def centeredResolvent (X G : M) := Ring.inverse (1 - X * G) * X

omit [NormedAlgebra ℝ M] in
private theorem factor_resolvent {T k X G : M} (hk : IsUnit k) (ht : T * k = 1 - X * k)
    (hx : ‖X * G‖ < 1) (hu : ‖centeredResolvent X G * (k - G)‖ < 1) :
    Ring.inverse T = k + k * centeredResolvent (centeredResolvent X G) (k - G) * k := by
  let U := centeredResolvent X G
  let V := centeredResolvent U (k - G)
  have ha : IsUnit (1 - X * G) := (Units.oneSub _ hx).isUnit
  have hb : IsUnit (1 - U * (k - G)) := (Units.oneSub _ hu).isUnit
  have hU : (1 - X * G) * U = X := by
    unfold U centeredResolvent
    rw [← mul_assoc, Ring.mul_inverse_cancel _ ha, one_mul]
  have hV : (1 - U * (k - G)) * V = U := by
    change (1 - U * (k - G)) * (Ring.inverse (1 - U * (k - G)) * U) = U
    rw [← mul_assoc, Ring.mul_inverse_cancel _ hb, one_mul]
  have hf : T * k = (1 - X * G) * (1 - U * (k - G)) := by
    rw [ht, mul_sub, mul_one, ← mul_assoc, hU, mul_sub]
    abel
  have hT : IsUnit T := by
    have h : IsUnit (T * k) := hf.symm ▸ ha.mul hb
    simpa only [mul_assoc, Ring.mul_inverse_cancel _ hk, mul_one] using
      h.mul (show IsUnit (Ring.inverse k) from by
        exact isUnit_iff_exists.mpr
          ⟨k, Ring.inverse_mul_cancel _ hk, Ring.mul_inverse_cancel _ hk⟩)
  have h : T * (k + k * V * k) = 1 := by
    rw [mul_add, ← mul_assoc, ← mul_assoc, hf, mul_assoc _ (1 - U * _) V, hV, hU,
      ← hf, ht, sub_add_cancel]
  have e := congrArg (Ring.inverse T * ·) h
  rw [← mul_assoc, Ring.inverse_mul_cancel _ hT, one_mul, mul_one] at e
  exact e.symm

omit [CompleteSpace B] [CompleteSpace R] in
private theorem reduced_sum (L : R →ₐ[ℝ] M) (C : M →L[ℝ] R) (S : Subalgebra ℝ M)
    (hfree : ∀ z, ReducedWord L C E S z → C z = 0)
    {U : M} {Z : R} (hu : U ∈ S) (hc : E (C U) = 0) (hz : E Z = 0)
    (hn : ‖U * L Z‖ < 1) : C (centeredResolvent U (L Z)) = 0 := by
  have h (n : ℕ) : ReducedWord L C E S ((U * L Z) ^ n * U) := by
    induction n with
    | zero => rw [pow_zero, one_mul]; exact .single hu hc
    | succ n ih => rw [pow_succ', mul_assoc]; exact .step hu hc hz ih
  have ht := ((summable_geometric_of_norm_lt_one hn).hasSum.mul_right U).map C C.continuous
  rw [geom_series_eq_inverse _ hn] at ht
  have hzero : HasSum (fun _ : ℕ => (0 : R)) (C (centeredResolvent U (L Z))) :=
    ht.congr_fun fun n => (hfree _ (h n)).symm
  exact hzero.unique hasSum_zero

/-- Amalgamated subordination from freeness in its conditional reduced-word form.
Only the law of the random factor enters `hcenter`, the inverse Cauchy-transform
identity for that factor alone. The two norm tests control geometric expansions
within the random factor and along alternating words, respectively. -/
theorem free_subordination (L : R →ₐ[ℝ] M) (C : M →L[ℝ] R) (S : Subalgebra ℝ M)
    (Y : M) (hY : Y ∈ S) (hS : IsClosed (S : Set M)) (hbase : ∀ b, L (ι b) ∈ S)
    (hretract : ∀ b, E (ι b) = b)
    (hfix : ∀ a, C (L a) = a)
    (hbimod : ∀ a z b, C (L a * z * L b) = a * C z * b)
    (hfree : ∀ z, ReducedWord L C E S z → C z = 0)
    (hr : 0 < r) (hs : Summable fun j => |κ (j + 1)| * r ^ j)
    (hd : SmallResolvent κ ι E D r m) (hl : W * D = 1) (hq : D * W = 1)
    (hx : let g := E (ncResolvent κ ι E D)
          ‖(Y - L (ι (baseRTransform κ g))) * L (ι g)‖ < 1)
    (hcenter : ∀ g : B, ‖g‖ < r →
      E (C (centeredResolvent (Y - L (ι (baseRTransform κ g))) (L (ι g)))) = 0)
    (hn : let K := ncResolvent κ ι E D
          let g := E K
          ‖centeredResolvent (Y - L (ι (baseRTransform κ g))) (L (ι g)) *
            L (K - ι g)‖ < 1) :
    let H := C (Ring.inverse (L W - Y))
    H = ncResolvent κ ι E D ∧ H = Ring.inverse (W - ι (baseRTransform κ (E H))) := by
  let K := ncResolvent κ ι E D
  let g := E K
  let a := ι (baseRTransform κ g)
  let X := Y - L a
  let G := L (ι g)
  let U := centeredResolvent X G
  have hg : ‖g‖ < r := (subordination_series_eq hr hs hd).1
  have hu : U ∈ S := by
    have hX : X ∈ S := S.sub_mem hY (hbase _)
    have hG : G ∈ S := hbase _
    change Ring.inverse (1 - X * G) * X ∈ S
    rw [← geom_series_eq_inverse _ (show ‖X * G‖ < 1 from hx)]
    exact S.mul_mem (tsum_mem hS fun i => S.pow_mem (S.mul_mem hX hG) i) hX
  have hz : E (K - ι g) = 0 := by rw [map_sub, hretract]; exact sub_self _
  have hv := reduced_sum L C S hfree hu (hcenter g hg) hz hn
  obtain ⟨h₁, h₂, hi, _⟩ := subordination_inverse hr hs hd hl hq
  have hk : IsUnit (L K) := (isUnit_iff_exists.mpr ⟨W - a, h₂, h₁⟩).map L
  have ht : (L W - Y) * L K = 1 - X * L K := by
    have he : L (W - a) * L K = 1 := by rw [← map_mul, show (W - a) * K = 1 from h₁, map_one]
    rw [show L W - Y = L (W - a) - X by unfold X; rw [map_sub]; abel, sub_mul, he]
  have he : C (Ring.inverse (L W - Y)) = K := by
    have ht' : ‖U * (L K - G)‖ < 1 := by
      unfold G
      rw [← map_sub]
      exact hn
    rw [factor_resolvent hk ht hx ht']
    change C (L K + L K * centeredResolvent U (L K - L (ι g)) * L K) = K
    rw [← map_sub L K, map_add, hfix, hbimod, hv,
      mul_zero, zero_mul, add_zero]
  exact ⟨he, by rw [he]; exact hi⟩

open Filter Topology

omit [CompleteSpace R] in
private theorem continuousAt_transform (hr : 0 < r)
    (hs : Summable fun j => |κ (j + 1)| * r ^ j) :
    ContinuousAt (baseRTransform κ : B → B) 0 := by
  have h : ContinuousOn (baseRTransform κ : B → B) (Metric.ball 0 r) := by
    refine continuousOn_tsum (f := fun (j : ℕ) (g : B) => κ (j + 1) • g ^ j)
      (fun _ => by fun_prop) (hs.mul_left (1 + ‖(1 : B)‖)) ?_
    intro j g hg
    rw [Metric.mem_ball, dist_zero_right] at hg
    exact transform_term_bound hr hg.le j
  exact h.continuousAt (Metric.ball_mem_nhds _ hr)

omit [CompleteSpace R] in
private theorem geometric_tests (L : R →ₐ[ℝ] M) (hL : Continuous L) (Y : M)
    (hr : 0 < r) (hs : Summable fun j => |κ (j + 1)| * r ^ j)
    (ι : B →L[ℝ] R) (E : R →L[ℝ] B) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ K : R, ‖K‖ < ε →
      let g := E K
      let X := Y - L (ι (baseRTransform κ g))
      let G := L (ι g)
      ‖X * G‖ < 1 ∧ ‖centeredResolvent X G * L (K - ι g)‖ < 1 := by
  let X := fun K => Y - L (ι (baseRTransform κ (E K)))
  let G := fun K => L (ι (E K))
  let Z := fun K => L (K - ι (E K))
  have hR : ContinuousAt (baseRTransform κ : B → B) (E 0) := by
    rw [map_zero]
    exact continuousAt_transform hr hs
  have hY : ContinuousAt (fun K => baseRTransform κ (E K)) 0 :=
    hR.comp (f := ⇑E) E.continuous.continuousAt
  have hX : ContinuousAt X 0 := continuousAt_const.sub
    ((hL.comp ι.continuous).continuousAt.comp hY)
  have hG : Continuous G := hL.comp (ι.continuous.comp E.continuous)
  have hZ : Continuous Z := hL.comp (continuous_id.sub (ι.continuous.comp E.continuous))
  have hg : G 0 = 0 := by simp [G]
  have hz : Z 0 = 0 := by simp [Z]
  have ha := hX.mul hG.continuousAt
  have hi : ContinuousAt Ring.inverse (1 - X 0 * G 0) := by
    rw [hg, mul_zero, sub_zero]
    exact NormedRing.inverse_continuousAt (1 : Mˣ)
  have hsub : ContinuousAt (fun K => 1 - X K * G K) 0 := continuousAt_const.sub ha
  have hu : ContinuousAt (fun K => centeredResolvent (X K) (G K) * Z K) 0 :=
    ((hi.comp (f := fun K => 1 - X K * G K) hsub).mul hX).mul hZ.continuousAt
  have ha' : ∀ᶠ K in 𝓝 (0 : R), ‖X K * G K‖ < 1 :=
    ha.norm.tendsto.eventually_lt_const (by simp [hg])
  have hu' : ∀ᶠ K in 𝓝 (0 : R), ‖centeredResolvent (X K) (G K) * Z K‖ < 1 :=
    hu.norm.tendsto.eventually_lt_const (by simp [hz])
  have he := ha'.and hu'
  obtain ⟨ε, hε, he'⟩ := Metric.eventually_nhds_iff.mp he
  exact ⟨ε, hε, fun K hK => he' (by rwa [dist_zero_right])⟩

/-- Near infinity, freeness and the single-factor R-transform law suffice. No
mixed moments or additional convergence estimates on the ambient inverse are inputs. -/
theorem free_subordination_small (L : R →ₐ[ℝ] M) (hL : Continuous L)
    (C : M →L[ℝ] R) (S : Subalgebra ℝ M) (Y : M) (hY : Y ∈ S)
    (hS : IsClosed (S : Set M)) (hbase : ∀ b, L (ι b) ∈ S)
    (hretract : ∀ b, E (ι b) = b)
    (hfix : ∀ a, C (L a) = a)
    (hbimod : ∀ a z b, C (L a * z * L b) = a * C z * b)
    (hfree : ∀ z, ReducedWord L C E S z → C z = 0)
    (hr : 0 < r) (hs : Summable fun j => |κ (j + 1)| * r ^ j)
    (hcenter : ∀ g : B, ‖g‖ < r →
      E (C (centeredResolvent (Y - L (ι (baseRTransform κ g))) (L (ι g)))) = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ W D : R, ‖D‖ < δ → W * D = 1 → D * W = 1 →
      let H := C (Ring.inverse (L W - Y))
      H = ncResolvent κ ι E D ∧ H = Ring.inverse (W - ι (baseRTransform κ (E H))) := by
  obtain ⟨ε, hε, he⟩ := geometric_tests L hL Y hr hs ι E
  obtain ⟨m, δ, hδ, hd⟩ := exists_smallResolvent κ ι E hr
  refine ⟨min δ (ε / 4), by positivity, fun W D hD hl hq => ?_⟩
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hD
  obtain ⟨hm, hE, hm', hc⟩ := hd D h₁
  have hsmall : SmallResolvent κ ι E D r (min m (ε / 2)) := by
    refine ⟨by positivity, lt_of_le_of_lt ?_ hE, ?_, hc⟩
    · exact mul_le_mul_of_nonneg_left (min_le_left _ _) (norm_nonneg _)
    · rw [le_div_iff₀ (by norm_num), le_min_iff]
      constructor <;> linarith
  obtain ⟨ha, hb⟩ := ncWordVal_summable hr hs hsmall
  have hK : ‖ncResolvent κ ι E D‖ < ε :=
    (norm_tsum_le_tsum_norm ha).trans_lt
      ((hb.trans (min_le_right _ _)).trans_lt (by linarith))
  exact free_subordination L C S Y hY hS hbase hretract hfix hbimod hfree hr hs
    hsmall hl hq (he _ hK).1 hcenter (he _ hK).2

end Realization

/-! ## From the normalized expectation to the corner fixed point -/

section Corner

variable {R : Type*} [NormedRing R]

/-- Invert a corner element after adjoining the identity on the complement,
then extend the inverse by zero. -/
def cornerInverse (P T : R) : R := P * Ring.inverse (T + (1 - P)) * P

private theorem cornerInverse_spec {P T : R} (hP : P * P = P)
    (hl : P * T = T) (hr : T * P = T) (hu : IsUnit (T + (1 - P))) :
    T * cornerInverse P T = P ∧ cornerInverse P T * T = P := by
  let S := T + (1 - P)
  have h₁ : P * S = T := by
    unfold S
    rw [mul_add, hl, mul_sub, mul_one, hP, sub_self, add_zero]
  have h₂ : S * P = T := by
    unfold S
    rw [add_mul, hr, sub_mul, one_mul, hP, sub_self, add_zero]
  change T * (P * Ring.inverse S * P) = P ∧ P * Ring.inverse S * P * T = P
  constructor
  · rw [← mul_assoc, ← mul_assoc, hr, ← h₁, mul_assoc P S,
      Ring.mul_inverse_cancel _ hu, mul_one, hP]
  · rw [mul_assoc, hl, ← h₂, mul_assoc, ← mul_assoc (Ring.inverse S),
      Ring.inverse_mul_cancel _ hu, one_mul, hP]

variable {B : Type*} [NormedCommRing B] [NormedAlgebra ℝ B] [NormedAlgebra ℝ R]
  (ι : B →L[ℝ] R) (E : R →L[ℝ] B)

/-- Algebraic passage from the ambient first-block subordination identity on a
zero-extended corner resolvent `D` (`P * D = D`, `(w • P - A) * D = P`) to the
corner inverse fixed-point equation, without assuming any compressed retraction
`E (P * ι b * P) = α • b` (which is incompatible with `QuartetCorner`). -/
theorem corner_subordination_of_first_block
    {κ : ℕ → ℝ} {w : ℝ} {P A D K : R}
    (hP : P * P = P) (hlA : P * A = A) (hrA : A * P = A)
    (hPD : P * D = D) (hWD : (w • P - A) * D = P)
    (hK : K = D + D * ι (baseRTransform κ (E K)) * K)
    (hu : IsUnit (w • P - A - P * ι (baseRTransform κ (E K)) * P + (1 - P))) :
    let J := ι (baseRTransform κ (E K))
    let T := w • P - A - P * J * P
    P * K = K ∧ T * K = P ∧ K * T = P ∧ K = cornerInverse P T ∧
      E K = E (cornerInverse P T) := by
  set J := ι (baseRTransform κ (E K))
  set W := w • P - A
  set T := W - P * J * P
  set S := T + (1 - P)
  have hPK : P * K = K := by
    calc P * K = P * (D + D * J * K) := congrArg (P * ·) hK
      _ = P * D + (P * D) * J * K := by rw [mul_add, ← mul_assoc, ← mul_assoc]
      _ = D + D * J * K := by rw [hPD]
      _ = K := hK.symm
  have hTK : T * K = P := by
    have hWK : W * K = P + P * J * K := by
      calc W * K = W * (D + D * J * K) := congrArg (W * ·) hK
        _ = W * D + (W * D) * J * K := by rw [mul_add, ← mul_assoc, ← mul_assoc]
        _ = P + P * J * K := by rw [hWD]
    have hPJK : P * J * P * K = P * J * K := by rw [mul_assoc (P * J), hPK]
    rw [show T * K = W * K - P * J * P * K from sub_mul _ _ _, hWK, hPJK, add_sub_cancel_right]
  have hSK : S * K = P := by
    rw [show S * K = T * K + (1 - P) * K from add_mul _ _ _, hTK, sub_mul, one_mul, hPK,
      sub_self, add_zero]
  have hlT : P * T = T := by
    dsimp only [T, W]
    rw [mul_sub, mul_sub, mul_smul_comm, hP, hlA, ← mul_assoc, ← mul_assoc, hP]
  have hrT : T * P = T := by
    dsimp only [T, W]
    rw [sub_mul, sub_mul, smul_mul_assoc, hP, hrA, mul_assoc, hP]
  have hPS : P * S = S * P := by
    dsimp only [S]
    rw [mul_add, add_mul, hlT, hrT, mul_sub, sub_mul, mul_one, one_mul, hP]
  have hKeq : K = cornerInverse P T := by
    have h1 : Ring.inverse S * P = K := by
      calc Ring.inverse S * P = Ring.inverse S * (S * K) := congrArg _ hSK.symm
        _ = (Ring.inverse S * S) * K := (mul_assoc _ _ _).symm
        _ = K := by rw [Ring.inverse_mul_cancel _ hu, one_mul]
    have hinvP : P * Ring.inverse S = Ring.inverse S * P := by
      calc P * Ring.inverse S = (Ring.inverse S * S) * P * Ring.inverse S := by
            rw [Ring.inverse_mul_cancel _ hu, one_mul]
        _ = Ring.inverse S * (S * P) * Ring.inverse S := by rw [mul_assoc (Ring.inverse S) S P]
        _ = Ring.inverse S * (P * S) * Ring.inverse S := by rw [hPS]
        _ = Ring.inverse S * P * (S * Ring.inverse S) := by
            rw [← mul_assoc (Ring.inverse S) P S, mul_assoc (Ring.inverse S * P) S]
        _ = Ring.inverse S * P := by rw [Ring.mul_inverse_cancel _ hu, mul_one]
    rw [cornerInverse, hinvP, mul_assoc, hP, h1]
  have hspec := cornerInverse_spec hP hlT hrT hu
  exact ⟨hPK, hTK, hKeq.symm ▸ hspec.2, hKeq, congrArg E hKeq⟩

/-- Direct bridge from the ambient noncrossing resolvent series (`subordination_series_eq`)
on a zero-extended corner resolvent `D` to the exact corner inverse fixed-point equation. -/
theorem corner_subordination_of_series [CompleteSpace R] [CompleteSpace B]
    {κ : ℕ → ℝ} {r m w : ℝ} {P A D : R}
    (hr : 0 < r) (hs : Summable fun j => |κ (j + 1)| * r ^ j)
    (hd : SmallResolvent κ ι E D r m)
    (hP : P * P = P) (hlA : P * A = A) (hrA : A * P = A)
    (hPD : P * D = D) (hWD : (w • P - A) * D = P)
    (hu : IsUnit (w • P - A -
      P * ι (baseRTransform κ (E (ncResolvent κ ι E D))) * P + (1 - P))) :
    let K := ncResolvent κ ι E D
    let T := w • P - A - P * ι (baseRTransform κ (E K)) * P
    P * K = K ∧ T * K = P ∧ K * T = P ∧ K = cornerInverse P T ∧
      E K = E (cornerInverse P T) :=
  corner_subordination_of_first_block ι E hP hlA hrA hPD hWD
    (subordination_series_eq hr hs hd).2.2.2 hu

end Corner

/-! ## The scaled semicircle average and comparison of physical resolvents -/

open Paley.Tree Quartet

def avgCumulant (β : ℝ) (j : ℕ) := cumulant j * β ^ j

theorem avgCumulant_radius {β x : ℝ} (hβ : 0 < β) (hx : 2 * β < x) :
    Summable fun j => |avgCumulant β (j + 1)| * semicircleCauchy β x ^ j := by
  refine (hasSum_rTransform hβ hx).summable.congr fun j => ?_
  rw [avgCumulant, abs_of_nonneg (mul_nonneg (cumulant_nonneg _) (pow_nonneg hβ.le _))]
  rfl

theorem baseRTransform_avg_apply {S : Type} [Fintype S] (β : ℝ) {g : S → ℝ}
    (h : Summable fun j => avgCumulant β (j + 1) • g ^ j) (s : S) :
    baseRTransform (avgCumulant β) g s = semicircleAvgRTransform β (g s) := by
  have ht := h.hasSum.map (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => ℝ) s)
    (continuous_apply s)
  have he : HasSum (rTerm β (g s)) (baseRTransform (avgCumulant β) g s) := by
    refine ht.congr_fun fun j => ?_
    change _ = avgCumulant β (j + 1) * (g ^ j) s
    rw [Pi.pow_apply]
    rfl
  exact he.tsum_eq.symm

section Comparison

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {τ : (H →L[ℝ] H) →L[ℝ] ℝ} (C : DetExpectation τ)
  {B : Type*} [NormedCommRing B] [NormedAlgebra ℝ B]
  (ρ : B → (H →L[ℝ] H)) (E : (H →L[ℝ] H) → B)
  {P h : H →L[ℝ] H} {b c : ℝ} {d : B}

/-- The physical precision `P` contains the negative random term. Removing it adds
`(3/4)b h`. Summability restricts the comparison to the domain of the R-transform,
even though the operator inequality itself only uses its value. -/
theorem avg_conditional_resolvent_le
    (ha : SymOp (comparisonPrecision P b h (ρ d)))
    (hl : OpCoercive (comparisonPrecision P b h (ρ d)) c) (hc : 0 < c)
    (hsub : C.E (Ring.inverse P) = Ring.inverse
      (P + (3 / 4 * b) • h -
        ρ (baseRTransform (avgCumulant (3 / 4 * b)) (E (C.E (Ring.inverse P))))))
    (_hs : Summable fun j => avgCumulant (3 / 4 * b) (j + 1) • E (C.E (Ring.inverse P)) ^ j)
    (hmajor : OpLe (ρ (baseRTransform (avgCumulant (3 / 4 * b))
      (E (C.E (Ring.inverse P))))) (ρ d)) :
    OpLe (C.E (Ring.inverse P)) (Ring.inverse (comparisonPrecision P b h (ρ d))) := by
  apply conditional_resolvent_le_inverse (C := C) (dₘ := ρ d)
    (energy := fun K => ρ (baseRTransform (avgCumulant (3 / 4 * b)) (E K))) ha hl hc _ hmajor
  rwa [comparisonPrecision, sub_add_cancel]

/-- Pointwise comparison before compression. This also applies to a corner where
the map taking a base function to its compression need only preserve order. -/
theorem avg_conditional_resolvent_le_of_pointwise {S : Type} [Fintype S]
    (ρ : (S → ℝ) → (H →L[ℝ] H)) (E : (H →L[ℝ] H) → (S → ℝ)) {d : S → ℝ}
    (hρ : ∀ f g, f ≤ g → OpLe (ρ f) (ρ g))
    (ha : SymOp (comparisonPrecision P b h (ρ d)))
    (hl : OpCoercive (comparisonPrecision P b h (ρ d)) c) (hc : 0 < c)
    (hsub : C.E (Ring.inverse P) = Ring.inverse
      (P + (3 / 4 * b) • h -
        ρ (baseRTransform (avgCumulant (3 / 4 * b)) (E (C.E (Ring.inverse P))))))
    (hs : Summable fun j => avgCumulant (3 / 4 * b) (j + 1) • E (C.E (Ring.inverse P)) ^ j)
    (hmajor : ∀ s, semicircleAvgRTransform (3 / 4 * b) (E (C.E (Ring.inverse P)) s) ≤ d s) :
    OpLe (C.E (Ring.inverse P)) (Ring.inverse (comparisonPrecision P b h (ρ d))) := by
  refine avg_conditional_resolvent_le C ρ E ha hl hc hsub hs (hρ _ _ fun s => ?_)
  rw [baseRTransform_avg_apply _ hs]
  exact hmajor s

/-- At infinity the series identification suffices for comparison. The inverse
identity is a consequence of convergence and the first-block formula. -/
theorem avg_series_resolvent_le [CompleteSpace B]
    (ι : B →L[ℝ] (H →L[ℝ] H)) (F : (H →L[ℝ] H) →L[ℝ] B)
    {D : H →L[ℝ] H} {x m : ℝ} (hb : 0 < 3 / 4 * b) (hx : 2 * (3 / 4 * b) < x)
    (ha : SymOp (comparisonPrecision P b h (ι d)))
    (hl : OpCoercive (comparisonPrecision P b h (ι d)) c) (hc : 0 < c)
    (hu : (P + (3 / 4 * b) • h) * D = 1) (hv : D * (P + (3 / 4 * b) • h) = 1)
    (hd : SmallResolvent (avgCumulant (3 / 4 * b)) ι F D (semicircleCauchy (3 / 4 * b) x) m)
    (hk : C.E (Ring.inverse P) = ncResolvent (avgCumulant (3 / 4 * b)) ι F D)
    (hmajor : OpLe (ι (baseRTransform (avgCumulant (3 / 4 * b))
      (F (C.E (Ring.inverse P))))) (ι d)) :
    OpLe (C.E (Ring.inverse P)) (Ring.inverse (comparisonPrecision P b h (ι d))) := by
  have hr := semicircleCauchy_pos hb hx
  have hs := avgCumulant_radius hb hx
  refine avg_conditional_resolvent_le C ι F ha hl hc ?_ ?_ hmajor
  · rw [hk]
    exact (subordination_inverse hr hs hd hu hv).2.2.1
  · rw [hk]
    exact (subordination_series_eq hr hs hd).2.1.of_norm

end Comparison

end Paley.FreeProb
