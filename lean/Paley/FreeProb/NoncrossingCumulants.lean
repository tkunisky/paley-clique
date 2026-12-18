/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Quartet.ResolventEdge
public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Mathlib.Analysis.Convex.Mul
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Noncrossing coarsening and the free cumulants of a semicircle average

We work with an arbitrary palette until the counting step. A composition records the
positions of the first block of the least noncrossing coarsening. Its parts include
one root vertex apiece, so the gap sizes are the parts minus one. `Root.card_shape`
counts the fiber over that composition. `pairing_recurrence` groups the fibers by
root size, giving both the Catalan recursion and the free moment-cumulant recursion.

`hasSum_semicircleCauchy` integrates the geometric series twice. `hasSum_cumulant`
regroups the resulting nonnegative terms by root size. Together they give
`hasSum_rTransform` at every exterior Cauchy value, which yields the unconditional
quartet estimate `quartet_rTransform_lt_d`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.FreeProb

open Finset Quartet

variable {n : ℕ} {C : Type}

/-- Interlaced blocks of the equivalence relation coincide. -/
def IsNoncrossing (r : Setoid (Fin n)) : Prop :=
  ∀ ⦃a b c d⦄, a < b → b < c → c < d → r.r a c → r.r b d → r.r a b

/-- Noncrossing set partitions of a finite chain. -/
abbrev NoncrossingPartition (n : ℕ) := {r : Setoid (Fin n) // IsNoncrossing r}

instance : Fintype (NoncrossingPartition n) :=
  Fintype.ofInjective (fun p : NoncrossingPartition n => p.val.r) fun _ _ h =>
    Subtype.ext (Setoid.ext fun a b => iff_of_eq (congrFun (congrFun h a) b))

/-- A perfect matching with colors constant on edges. Interlacing requires distinct colors. -/
@[ext]
structure Pairing (C : Type) (n : ℕ) where
  mate : Fin n → Fin n
  color : Fin n → C
  inv : Function.Involutive mate
  free : ∀ a, mate a ≠ a
  same : ∀ a, color (mate a) = color a
  cross : ∀ ⦃a b⦄, a < b → b < mate a → mate a < mate b → color a ≠ color b

instance [Fintype C] : Fintype (Pairing C n) :=
  Fintype.ofInjective (fun p : Pairing C n => (p.mate, p.color)) fun _ _ h =>
    Pairing.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- With only one color all crossings are forbidden. -/
abbrev NoncrossingPairing := Pairing Unit

/-- Perfect matchings with a Boolean color on each edge. -/
abbrev TwoColoredPairing := Pairing Bool

/-- Intersection of all noncrossing equivalence relations containing the edges. -/
def coarsen (p : Pairing C n) : Setoid (Fin n) where
  r a b := ∀ r : Setoid (Fin n), IsNoncrossing r → (∀ i, r.r i (p.mate i)) → r.r a b
  iseqv := ⟨fun _ r _ _ => r.refl _, fun h r hr e => r.symm (h r hr e),
    fun h k r hr e => r.trans (h r hr e) (k r hr e)⟩

theorem coarsen_noncrossing (p : Pairing C n) : IsNoncrossing (coarsen p) :=
  fun _ _ _ _ h k l u v r hr e => hr h k l (u r hr e) (v r hr e)

theorem coarsen_mate (p : Pairing C n) (a) : (coarsen p).r a (p.mate a) :=
  fun _ _ e => e a

theorem coarsen_le (p : Pairing C n) {r : Setoid (Fin n)} (hr : IsNoncrossing r)
    (he : ∀ i, r.r i (p.mate i)) : coarsen p ≤ r :=
  fun _ _ h => h r hr he

/-- The least coarsening as a bundled noncrossing partition. -/
def Pairing.noncrossingClosure (p : Pairing C n) : NoncrossingPartition n :=
  ⟨coarsen p, coarsen_noncrossing p⟩

/-- A connected pairing has just one block after noncrossing closure. -/
def Connected (p : Pairing C n) : Prop := coarsen p = ⊤

theorem connected_iff (p : Pairing C n) :
    Connected p ↔ ∀ a b, (coarsen p).r a b := by
  constructor
  · intro h a b
    rw [show coarsen p = ⊤ from h]
    trivial
  · exact fun h => top_unique fun a b _ => h a b

/-- Positions of disjoint ordered subchains covering the ambient chain. -/
structure ChainDecomposition (n : ℕ) (I : Type) (s : I → ℕ) where
  pos : ∀ i, Fin (s i) ↪o Fin n
  tag : Fin n → I
  tag_pos : ∀ i a, tag (pos i a) = i
  cover : ∀ x, ∃ a, pos (tag x) a = x

namespace ChainDecomposition

variable {I : Type} {s : I → ℕ} (f : ChainDecomposition n I s)

/-- The ambient matching agrees with the prescribed matching on every subchain. -/
def Fits (p : Pairing C n) (q : ∀ i, Pairing C (s i)) : Prop :=
  ∀ i a, p.mate (f.pos i a) = f.pos i ((q i).mate a) ∧
    p.color (f.pos i a) = (q i).color a

private theorem repr {x i} (h : f.tag x = i) : ∃ a, f.pos i a = x :=
  h ▸ f.cover x

private theorem extend {A : Type} (v : ∀ i, Fin (s i) → A) :
    ∃ w : Fin n → A, ∀ i a, w (f.pos i a) = v i a := by
  choose t ht using f.cover
  refine ⟨fun x => v (f.tag x) (t x), ?_⟩
  suffices ∀ x i a, x = f.pos i a → v (f.tag x) (t x) = v i a from
    fun i a => this _ i a rfl
  intro x i a h
  have hi : i = f.tag x := by rw [h, f.tag_pos]
  subst i
  rw [show t x = a from (f.pos _).injective ((ht x).trans h)]

/-- Glue matchings if edges of the same color cannot cross between distinct subchains. -/
theorem assemble (q : ∀ i, Pairing C (s i))
    (hc : ∀ i j a b, f.pos i a < f.pos j b →
      f.pos j b < f.pos i ((q i).mate a) →
      f.pos i ((q i).mate a) < f.pos j ((q j).mate b) →
      (q i).color a = (q j).color b → i = j) :
    ∃ p, f.Fits p q := by
  obtain ⟨m, hm⟩ := f.extend fun i a => f.pos i ((q i).mate a)
  obtain ⟨c, hc'⟩ := f.extend fun i => (q i).color
  refine ⟨⟨m, c, ?_, ?_, ?_, ?_⟩, fun i a => ⟨hm i a, hc' i a⟩⟩
  · intro x
    obtain ⟨i, a, rfl⟩ : ∃ i a, f.pos i a = x := ⟨_, f.cover x⟩
    rw [hm, hm, (q i).inv a]
  · intro x
    obtain ⟨i, a, rfl⟩ : ∃ i a, f.pos i a = x := ⟨_, f.cover x⟩
    rw [hm]
    exact (f.pos i).injective.ne ((q i).free a)
  · intro x
    obtain ⟨i, a, rfl⟩ : ∃ i a, f.pos i a = x := ⟨_, f.cover x⟩
    rw [hm, hc', hc', (q i).same]
  · intro x y
    obtain ⟨i, a, rfl⟩ : ∃ i a, f.pos i a = x := ⟨_, f.cover x⟩
    obtain ⟨j, b, rfl⟩ : ∃ j b, f.pos j b = y := ⟨_, f.cover y⟩
    rw [hm, hm, hc', hc']
    intro h k l e
    obtain rfl := hc i j a b h k l e
    exact (q i).cross ((f.pos i).lt_iff_lt.mp h) ((f.pos i).lt_iff_lt.mp k)
      ((f.pos i).lt_iff_lt.mp l) e

/-- Restrict a matching to a family of invariant subchains. -/
theorem extract (p : Pairing C n) (h : ∀ x, f.tag (p.mate x) = f.tag x) :
    ∃ q, f.Fits p q := by
  choose m hm using fun i a => f.repr ((h (f.pos i a)).trans (f.tag_pos i a))
  refine ⟨fun i => ⟨m i, p.color ∘ f.pos i, ?_, ?_, ?_, ?_⟩,
    fun i a => ⟨(hm i a).symm, rfl⟩⟩
  · intro a
    apply (f.pos i).injective
    rw [hm, hm, p.inv]
  · intro a ha
    exact p.free _ ((hm i a).symm.trans (congrArg _ ha))
  · intro a
    simp only [Function.comp_apply, hm, p.same]
  · intro a b hab h k
    apply p.cross ((f.pos i).strictMono hab)
    · rw [← hm]
      exact (f.pos i).strictMono h
    · rw [← hm, ← hm]
      exact (f.pos i).strictMono k

private theorem left_unique {p p' : Pairing C n} {q : ∀ i, Pairing C (s i)}
    (h : f.Fits p q) (h' : f.Fits p' q) : p = p' := by
  apply Pairing.ext <;> funext x <;>
    obtain ⟨i, a, rfl⟩ : ∃ i a, f.pos i a = x := ⟨_, f.cover x⟩
  · exact (h i a).1.trans (h' i a).1.symm
  · exact (h i a).2.trans (h' i a).2.symm

private theorem right_unique {p : Pairing C n} {q q' : ∀ i, Pairing C (s i)}
    (h : f.Fits p q) (h' : f.Fits p q') : q = q' := by
  funext i
  apply Pairing.ext <;> funext a
  · exact (f.pos i).injective ((h i a).1.symm.trans (h' i a).1)
  · exact (h i a).2.symm.trans (h' i a).2

/-- Count by restriction when the allowed matchings split and glue independently. -/
theorem count [Fintype I] [Fintype C]
    (P : Pairing C n → Prop) (Q : ∀ i, Pairing C (s i) → Prop)
    [DecidablePred P] [∀ i, DecidablePred (Q i)]
    (split : ∀ p, P p → ∃ q, f.Fits p q ∧ ∀ i, Q i (q i))
    (join : ∀ q, (∀ i, Q i (q i)) → ∃ p, f.Fits p q ∧ P p) :
    Fintype.card {p // P p} = ∏ i, Fintype.card {q // Q i q} := by
  classical
  rw [← Fintype.card_pi]
  choose q hq using fun p : {p // P p} => split p p.property
  let g := fun p i => (⟨q p i, (hq p).2 i⟩ : {u // Q i u})
  apply Fintype.card_congr (Equiv.ofBijective g ?_)
  constructor
  · intro a b h
    have e : q a = q b := funext fun i => congrArg Subtype.val (congrFun h i)
    exact Subtype.ext (f.left_unique (hq a).1 (e.symm ▸ (hq b).1))
  · intro u
    obtain ⟨p, hp, h⟩ := join (fun i => (u i).val) (fun i => (u i).property)
    exact ⟨⟨p, h⟩, funext fun i =>
      Subtype.ext (congrFun (f.right_unique (hq ⟨p, h⟩).1 hp) i)⟩

end ChainDecomposition

/-! ## The root block and its gaps -/

namespace Root

variable (c : Composition n)

/-- The first point of part `i` belongs to the root block. -/
def start : Fin c.length ↪o Fin n :=
  OrderEmbedding.ofStrictMono
    (fun i => c.embedding i ⟨0, c.one_le_blocksFun i⟩) fun i j h => by
      simp only [Fin.lt_def, Composition.coe_embedding, add_zero]
      exact (c.sizeUpTo_strict_mono i.isLt).trans_le (c.monotone_sizeUpTo h)

@[simp] theorem start_val (i) : (start c i).val = c.sizeUpTo i.val := by
  change (c.embedding i _).val = _
  rw [c.coe_embedding]
  rfl

private abbrev sizes : Option (Fin c.length) → ℕ
  | none => c.length
  | some i => c.blocksFun i - 1

private def loc : ∀ i, Fin (sizes c i) ↪o Fin n
  | none => start c
  | some i => (OrderEmbedding.ofStrictMono
      (fun a : Fin (c.blocksFun i - 1) =>
        (⟨a.val + 1, by omega⟩ : Fin (c.blocksFun i)))
      (fun a b h => Nat.succ_lt_succ h)).trans (c.embedding i)

private def label (x : Fin n) : Option (Fin c.length) :=
  if x.val = c.sizeUpTo (c.index x) then none else some (c.index x)

private theorem gap_iff (x : Fin n) (i : Fin c.length) :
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

private def frame : ChainDecomposition n _ (sizes c) where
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

private theorem label_nc : IsNoncrossing (Setoid.ker (label c)) := by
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

private theorem boundary_iff (x : Fin n) :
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
    obtain ⟨a, rfl⟩ := (frame c).repr (show (frame c).tag x = none from h)
    refine ⟨a.castSucc, Fin.ext ?_⟩
    exact (start_val c a).symm

open Classical in
/-- Positions of the root block, with the virtual right boundary appended. -/
def shape (p : Pairing C (n + 1)) : Composition (n + 1) :=
  (compositionEquiv _).symm
    ⟨insert (Fin.last _) ((univ.filter fun x => (coarsen p).r 0 x).map
      Fin.castSuccEmb), by
        apply mem_insert_of_mem
        exact mem_map.mpr ⟨0, mem_filter.mpr ⟨mem_univ _, (coarsen p).refl _⟩, rfl⟩,
      mem_insert_self ..⟩

private theorem shape_iff (p : Pairing C (n + 1)) (d : Composition (n + 1)) :
    shape p = d ↔ ∀ x, (coarsen p).r 0 x ↔ label d x = none := by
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
private theorem tag_eq {d : Composition (n + 1)} {p : Pairing C (n + 1)}
    (h : shape p = d) {x y} (hxy : (coarsen p).r x y) :
    (frame d).tag x = (frame d).tag y := by
  have hr := (shape_iff p d).mp h
  suffices ∀ a b, a ≤ b → (coarsen p).r a b → label d a = label d b by
    rcases le_total x y with h' | h'
    · exact this _ _ h' hxy
    · exact (this _ _ h' ((coarsen p).symm hxy)).symm
  intro a b hab he
  cases ha : label d a with
  | none => exact ((hr b).mp ((coarsen p).trans ((hr a).mpr ha) he)).symm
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
    have hj : (coarsen p).r 0 (start d j) := (hr _).mpr ((frame d).tag_pos none j)
    have haj : a < start d j := by rw [Fin.lt_def, start_val]; exact u.2
    have hjb : start d j ≤ b := by rw [Fin.le_def, start_val]; exact hn
    have hz : (0 : Fin (n + 1)) < a := Nat.zero_lt_of_lt u.1
    have e : (coarsen p).r 0 a := by
      rcases hjb.eq_or_lt with eq | lt
      · rw [eq] at hj
        exact (coarsen p).trans hj ((coarsen p).symm he)
      · exact coarsen_noncrossing p hz haj lt hj he
    exact False.elim (Option.some_ne_none i (ha.symm.trans ((hr a).mp e)))

private theorem frame_nc : IsNoncrossing (Setoid.ker (frame c).tag) := label_nc c

/-- A noncrossing refinement on the root extends by keeping each gap in one block. -/
private theorem connected_root {d : Composition (n + 1)} {p : Pairing C (n + 1)}
    {q : ∀ i, Pairing C (sizes d i)} (h : shape p = d) (hf : (frame d).Fits p q) :
    Connected (q none) := by
  let f := frame d
  let z : Fin (sizes d none) := ⟨0, d.length_pos_iff.mpr (Nat.succ_pos _)⟩
  let v : ∀ i, Fin (sizes d i) → Fin (sizes d none)
    | none => id
    | some _ => fun _ => z
  obtain ⟨w, hw⟩ := f.extend v
  apply (connected_iff _).mpr
  intro a b r hr he
  let t := Setoid.ker f.tag ⊓ Setoid.comap w r
  have ht : IsNoncrossing t := by
    intro x y u l h₁ h₂ h₃ hxu hyl
    have e : f.tag x = f.tag y := frame_nc d h₁ h₂ h₃ hxu.1 hyl.1
    refine ⟨e, ?_⟩
    have eu : f.tag x = f.tag u := hxu.1
    have el : f.tag y = f.tag l := hyl.1
    obtain ⟨i, hx⟩ : ∃ i, f.tag x = i := ⟨_, rfl⟩
    obtain ⟨x', rfl⟩ := f.repr hx
    obtain ⟨y', rfl⟩ := f.repr (e.symm.trans hx)
    obtain ⟨u', rfl⟩ := f.repr (eu.symm.trans hx)
    obtain ⟨l', rfl⟩ := f.repr (el.symm.trans (e.symm.trans hx))
    have hu : r.r (w _) (w _) := hxu.2
    have hl : r.r (w _) (w _) := hyl.2
    change r.r (w _) (w _)
    rw [hw, hw] at hu hl ⊢
    cases i with
    | some => exact r.refl _
    | none =>
      exact hr ((f.pos none).lt_iff_lt.mp h₁) ((f.pos none).lt_iff_lt.mp h₂)
        ((f.pos none).lt_iff_lt.mp h₃) hu hl
  have hm : ∀ x, t.r x (p.mate x) := by
    intro x
    obtain ⟨i, j, rfl⟩ : ∃ i j, f.pos i j = x := ⟨_, f.cover x⟩
    refine ⟨tag_eq h (coarsen_mate p _), ?_⟩
    change r.r (w (f.pos i j)) (w (p.mate (f.pos i j)))
    rw [(hf i j).1, hw, hw]
    cases i with
    | some => exact r.refl _
    | none => exact he j
  have root (i) : (coarsen p).r 0 (f.pos none i) := (shape_iff p d |>.mp h _).mpr
    (f.tag_pos none i)
  have hab := (coarsen p).trans ((coarsen p).symm (root a)) (root b)
  have e : r.r (w (f.pos none a)) (w (f.pos none b)) := (coarsen_le p ht hm hab).2
  rw [hw, hw] at e
  exact e

private theorem recover {d : Composition (n + 1)} {p : Pairing C (n + 1)}
    {q : ∀ i, Pairing C (sizes d i)} (hf : (frame d).Fits p q)
    (hq : Connected (q none)) : shape p = d := by
  let f := frame d
  have hz : f.tag 0 = none := (boundary_iff d 0).mp d.toCompositionAsSet.zero_mem
  apply (shape_iff p d).mpr
  intro x
  constructor
  · intro h
    have hm : ∀ y, f.tag y = f.tag (p.mate y) := by
      intro y
      obtain ⟨i, j, rfl⟩ : ∃ i j, f.pos i j = y := ⟨_, f.cover y⟩
      rw [(hf i j).1, f.tag_pos, f.tag_pos]
    exact (show f.tag 0 = f.tag x from coarsen_le p (frame_nc d) hm h).symm.trans hz
  · intro hx
    obtain ⟨a, ha⟩ := f.repr hz
    obtain ⟨b, hb⟩ := f.repr (show f.tag x = none from hx)
    let r := Setoid.comap (f.pos none) (coarsen p)
    have hr : IsNoncrossing r := fun _ _ _ _ h k l =>
      coarsen_noncrossing p ((f.pos none).strictMono h) ((f.pos none).strictMono k)
        ((f.pos none).strictMono l)
    have hm : ∀ i, r.r i ((q none).mate i) := by
      intro i
      change (coarsen p).r (f.pos none i) (f.pos none _)
      rw [← (hf none i).1]
      exact coarsen_mate p _
    have e : r.r a b := (connected_iff _).mp hq a b r hr hm
    change (coarsen p).r (f.pos none a) (f.pos none b) at e
    rwa [ha, hb] at e

end Root

open Classical in
/-- Number of matchings whose noncrossing closure is the indiscrete partition. -/
def connectedCount (C : Type) [Fintype C] (n : ℕ) : ℕ :=
  Fintype.card {p : Pairing C n // Connected p}

namespace Root

open Classical in
/-- Fixing the root positions leaves a connected root and independent arbitrary gaps. -/
theorem card_shape [Fintype C] (d : Composition (n + 1)) :
    Fintype.card {p : Pairing C (n + 1) // shape p = d} =
      connectedCount C d.length *
        ∏ i, Fintype.card (Pairing C (d.blocksFun i - 1)) := by
  let f := frame d
  let Q : ∀ i, Pairing C (sizes d i) → Prop
    | none => Connected
    | some _ => fun _ => True
  have e := f.count (fun p : Pairing C (n + 1) => shape p = d) Q
  rw [e]
  · rw [Fintype.prod_option]
    congr 1
    apply prod_congr rfl
    intro i _
    refine @Fintype.card_congr _ _ ?_ ?_ (Equiv.subtypeUnivEquiv ?_)
    exact fun _ => trivial
  · intro p h
    obtain ⟨q, hq⟩ := f.extract p fun x => (tag_eq h (coarsen_mate p x)).symm
    refine ⟨q, hq, ?_⟩
    rintro (_ | i)
    · exact connected_root h hq
    · trivial
  · intro q h
    obtain ⟨p, hp⟩ := f.assemble q (by
      intro i j a b hab h k _
      have e : f.tag (f.pos i a) = f.tag (f.pos j b) :=
        frame_nc d hab h k ((f.tag_pos i a).trans (f.tag_pos i _).symm)
          ((f.tag_pos j b).trans (f.tag_pos j _).symm)
      rwa [f.tag_pos, f.tag_pos] at e)
    exact ⟨p, hp, recover hp (h none)⟩

end Root

/-- The convolution of `j` independent gaps of total length `k`. -/
def gapSum {A : Type} [CommSemiring A] (m : ℕ → A) (j k : ℕ) :=
  ∑ a ∈ Finset.Nat.antidiagonalTuple j k, ∏ i, m (a i)

private def ofGaps {j : ℕ} (hj : j ≤ n) (a : Fin j → ℕ)
    (ha : a ∈ Finset.Nat.antidiagonalTuple j (n - j)) : Composition n where
  blocks := List.ofFn (fun i => a i + 1)
  blocks_pos := by simp [List.mem_ofFn]
  blocks_sum := by
    rw [List.sum_ofFn, sum_add_distrib, Finset.Nat.mem_antidiagonalTuple.mp ha]
    simp [Nat.sub_add_cancel hj]

private theorem gaps_eq {j : ℕ} (hj : j ≤ n) (m : ℕ → ℕ) :
    (∑ c : Composition n with c.length = j, ∏ i, m (c.blocksFun i - 1)) =
      gapSum m j (n - j) := by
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
    have e := congrArg (fun l : List ℕ => (l.map (fun i => m (i - 1))).prod)
      (c.ofFn_blocksFun.trans h)
    simpa only [List.map_ofFn, List.prod_ofFn, Function.comp_apply, Nat.add_sub_cancel]
      using e.symm

/-- Root-block decomposition for any finite palette. -/
theorem pairing_recurrence (C : Type) [Fintype C] (n : ℕ) :
    Fintype.card (Pairing C (n + 1)) =
      ∑ j ∈ range (n + 1), connectedCount C (j + 1) *
        gapSum (fun k => Fintype.card (Pairing C k)) (j + 1) (n - j) := by
  classical
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv (@Root.shape n C)), Fintype.card_sigma]
  simp_rw [Root.card_shape]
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
  rw [h, ← Nat.succ_sub_succ_eq_sub n j, ← gaps_eq (Nat.succ_le_succ (Nat.le_of_lt_succ hj')),
    mul_sum]
  apply sum_congr rfl
  intro c hc
  rw [← (mem_filter.mp hc).2]

/-! ## Parity and the one-color recurrence -/

theorem Pairing.even (p : Pairing C n) : Even n := by
  let f := fun a => if a < p.mate a then 1 else 0
  let e : Equiv.Perm (Fin n) := ⟨p.mate, p.mate, p.inv, p.inv⟩
  refine ⟨∑ i, f i, ?_⟩
  calc
    n = ∑ _ : Fin n, 1 := by simp
    _ = ∑ i, (f (e i) + f i) := by
      apply sum_congr rfl
      intro i _
      change 1 = f (p.mate i) + _
      unfold f
      rw [p.inv]
      rcases lt_or_gt_of_ne (p.free i) with h | h <;> simp [h, h.not_gt]
    _ = _ := by rw [sum_add_distrib, Equiv.sum_comp e f]

theorem card_pairing_odd (C : Type) [Fintype C] (k : ℕ) :
    Fintype.card (Pairing C (2 * k + 1)) = 0 := by
  apply Fintype.card_eq_zero_iff.mpr
  exact ⟨fun p => by obtain ⟨i, hi⟩ := p.even; omega⟩

theorem connectedCount_odd (C : Type) [Fintype C] (k : ℕ) :
    connectedCount C (2 * k + 1) = 0 := by
  classical
  unfold connectedCount
  apply Fintype.card_eq_zero_iff.mpr
  exact ⟨fun p => by obtain ⟨i, hi⟩ := p.val.even; omega⟩

theorem card_pairing_zero (C : Type) [Fintype C] : Fintype.card (Pairing C 0) = 1 := by
  rw [Fintype.card_eq_one_iff]
  exact ⟨⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun {i} => i.elim0⟩, fun p => Pairing.ext (funext fun i => i.elim0)
      (funext fun i => i.elim0)⟩

/-- On two vertices there is just a choice of color. -/
theorem connectedCount_two (C : Type) [Fintype C] :
    connectedCount C 2 = Fintype.card C := by
  classical
  have edge (p : Pairing C 2) (a b : Fin 2) (h : a ≠ b) : p.mate a = b := by
    have := p.free a
    omega
  have conn (p : Pairing C 2) : Connected p := by
    apply (connected_iff p).mpr
    intro a b
    by_cases h : a = b
    · exact h ▸ (coarsen p).refl _
    · rw [← edge p a b h]
      exact coarsen_mate p _
  unfold connectedCount
  apply Fintype.card_congr (Equiv.ofBijective (fun p => p.val.color 0) ?_)
  constructor
  · intro a b hab
    apply Subtype.ext
    apply Pairing.ext <;> funext i
    · exact (edge b.val i _ (a.val.free i).symm).symm
    · have eq (p : Pairing C 2) : p.color i = p.color 0 := by
        by_cases h : i = 0
        · rw [h]
        · rw [← edge p 0 i (Ne.symm h), p.same]
      exact (eq _).trans (hab.trans (eq _).symm)
  · intro c
    let p : Pairing C 2 := ⟨Fin.rev, fun _ => c, Fin.rev_involutive,
      fun a h => by have := congrArg Fin.val h; simp [Fin.val_rev] at this; omega,
      fun _ => rfl, fun {_ _} h k l => by omega⟩
    exact ⟨⟨p, conn p⟩, rfl⟩

/-- The underlying partition into pairs, forgetting colors. -/
def Pairing.blocks (p : Pairing C n) : Setoid (Fin n) where
  r a b := a = b ∨ p.mate a = b
  iseqv := by
    refine ⟨fun a => .inl rfl, ?_, ?_⟩
    · rintro a b (rfl | rfl)
      · exact .inl rfl
      · exact .inr (p.inv _)
    · rintro a b c (rfl | rfl) h
      · exact h
      · rcases h with rfl | rfl
        · exact .inr rfl
        · exact .inl (p.inv _).symm

theorem Pairing.blocks_card (p : Pairing C n) (a : Fin n) :
    {b | p.blocks.r a b}.ncard = 2 := by
  have e : {b | p.blocks.r a b} = ({a, p.mate a} : Set (Fin n)) := by
    ext b
    change (a = b ∨ p.mate a = b) ↔ b ∈ ({a, p.mate a} : Set (Fin n))
    simp [eq_comm]
  rw [e, Set.ncard_pair (p.free a).symm]

theorem Pairing.blocks_noncrossing (p : NoncrossingPairing n) : IsNoncrossing p.blocks := by
  intro a b c d hab hbc hcd u v
  obtain rfl := u.resolve_left (hab.trans hbc).ne
  obtain rfl := v.resolve_left (hbc.trans hcd).ne
  exact (p.cross hab hbc hcd (Subsingleton.elim _ _)).elim

theorem coarsen_eq_blocks (p : NoncrossingPairing n) : coarsen p = p.blocks := by
  refine le_antisymm (coarsen_le p p.blocks_noncrossing fun _ => .inr rfl) ?_
  rintro a b (rfl | rfl)
  · exact (coarsen p).refl _
  · exact coarsen_mate p _

private theorem unit_connected_size (p : NoncrossingPairing (n + 1))
    (h : Connected p) : n + 1 = 2 := by
  have he : {i | p.blocks.r 0 i} = Set.univ := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    have h' := (connected_iff p).mp h 0 i
    rwa [coarsen_eq_blocks] at h'
  have hc := p.blocks_card 0
  rwa [he, Set.ncard_univ, Nat.card_fin] at hc

theorem gapSum_two {A : Type} [CommSemiring A] (m : ℕ → A) (k : ℕ) :
    gapSum m 2 k = ∑ i ∈ range (k + 1), m i * m (k - i) := by
  rw [gapSum, Finset.Nat.antidiagonalTuple_two, sum_map]
  simp_rw [Fin.prod_univ_two]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => m a * m b) k

private theorem sum_even (f : ℕ → ℕ) (h : ∀ i, f (2 * i + 1) = 0) (k : ℕ) :
    ∑ i ∈ range (2 * k + 1), f i = ∑ i ∈ range (k + 1), f (2 * i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, sum_range_succ, sum_range_succ, h,
      add_zero, ih, sum_range_succ _ (k + 1)]
    congr 2

/-- The two gaps of the unique root edge are independent Catalan matchings. -/
theorem card_noncrossingPairing_succ (k : ℕ) :
    Fintype.card (NoncrossingPairing (2 * (k + 1))) =
      ∑ i ∈ range (k + 1), Fintype.card (NoncrossingPairing (2 * i)) *
        Fintype.card (NoncrossingPairing (2 * (k - i))) := by
  classical
  rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, pairing_recurrence, sum_eq_single 1]
  · rw [connectedCount_two, Fintype.card_unit, one_mul, Nat.add_sub_cancel, gapSum_two,
      sum_even _ (fun i => by rw [card_pairing_odd, zero_mul])]
    simp [Nat.mul_sub]
  · intro j _ hj
    have h : connectedCount Unit (j + 1) = 0 := by
      unfold connectedCount
      exact Fintype.card_eq_zero_iff.mpr
        ⟨fun p => hj (by have := unit_connected_size p.val p.property; omega)⟩
    rw [h, zero_mul]
  · simp

/-- Catalan enumeration of noncrossing perfect matchings. -/
theorem card_noncrossingPairing (k : ℕ) :
    Fintype.card (NoncrossingPairing (2 * k)) = Quartet.catalan k := by
  have eq (j : ℕ) : Quartet.catalan j = _root_.catalan j :=
    (catalan_eq_centralBinom_div j).symm
  rw [eq]
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => rw [_root_.catalan_zero]; exact card_pairing_zero Unit
    | succ k =>
      rw [card_noncrossingPairing_succ, _root_.catalan_succ,
        Fin.sum_univ_eq_sum_range (fun i => _root_.catalan i * _root_.catalan (k - i))]
      apply sum_congr rfl
      intro i hi
      rw [ih i (mem_range.mp hi), ih (k - i) (by omega)]

/-! ## The two-color shuffle -/

private def firstColor (p : TwoColoredPairing n) : Finset (Fin n) :=
  univ.filter fun x => p.color x = true

private theorem constant_color (i : Bool) (m : ℕ) :
    Fintype.card {p : TwoColoredPairing m // ∀ x, p.color x = i} =
      Fintype.card (NoncrossingPairing m) := by
  apply Fintype.card_congr
  refine ⟨fun p => ⟨p.val.mate, fun _ => (), p.val.inv, p.val.free, fun _ => rfl,
    fun {a b} h k l => (p.val.cross h k l ((p.property a).trans (p.property b).symm)).elim⟩,
    fun p => ⟨⟨p.mate, fun _ => i, p.inv, p.free, fun _ => rfl,
      fun {_ _} h k l => (p.cross h k l rfl).elim⟩, fun _ => rfl⟩, ?_, ?_⟩
  · exact fun p => Subtype.ext (Pairing.ext rfl (funext fun x => (p.property x).symm))
  · exact fun p => Pairing.ext rfl (Subsingleton.elim _ _)

private theorem card_firstColor (s : Finset (Fin n)) :
    Fintype.card {p : TwoColoredPairing n // firstColor p = s} =
      Fintype.card (NoncrossingPairing s.card) *
        Fintype.card (NoncrossingPairing (n - s.card)) := by
  let t (i : Bool) := if i then s else sᶜ
  let g (x : Fin n) := decide (x ∈ s)
  have ht (x i) : g x = i ↔ x ∈ t i := by cases i <;> simp [g, t]
  let f : ChainDecomposition n Bool (fun i => (t i).card) :=
    { pos := fun i => (t i).orderEmbOfFin rfl
      tag := g
      tag_pos := fun i a => (ht _ _).mpr (orderEmbOfFin_mem _ _ _)
      cover := fun x => by
        change x ∈ Set.range _
        rw [range_orderEmbOfFin]
        exact (ht _ _).mp rfl }
  have hp (p : TwoColoredPairing n) : firstColor p = s ↔ ∀ x, p.color x = f.tag x := by
    rw [Finset.ext_iff]
    apply forall_congr'
    intro x
    change (x ∈ firstColor p ↔ x ∈ s) ↔ p.color x = g x
    rw [Bool.eq_iff_iff]
    simp [firstColor, g]
  rw [f.count (fun p : TwoColoredPairing n => firstColor p = s)
    (fun i q => ∀ x, q.color x = i)]
  · rw [Fintype.prod_bool, constant_color, constant_color]
    simp [t, card_compl]
  · intro p h
    have e := (hp p).mp h
    obtain ⟨q, hq⟩ := f.extract p (by intro x; rw [← e, ← e, p.same])
    exact ⟨q, hq, fun i a => (hq i a).2.symm.trans ((e _).trans (f.tag_pos i a))⟩
  · intro q h
    obtain ⟨p, hq⟩ := f.assemble q fun i j a b _ _ _ e =>
      (h i a).symm.trans (e.trans (h j b))
    refine ⟨p, hq, (hp p).mpr ?_⟩
    intro x
    obtain ⟨i, a, rfl⟩ : ∃ i a, f.pos i a = x := ⟨_, f.cover x⟩
    rw [(hq i a).2, h, f.tag_pos]

/-- Shuffle the two color classes, retaining the order in each. -/
theorem card_twoColoredPairing (k : ℕ) :
    Fintype.card (TwoColoredPairing (2 * k)) = semicircleSumEvenNum k := by
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv (@firstColor (2 * k))), Fintype.card_sigma]
  simp_rw [card_firstColor]
  have e : (univ : Finset (Finset (Fin (2 * k)))) = univ.powerset := by ext; simp
  rw [e, sum_powerset_apply_card (fun i => Fintype.card (NoncrossingPairing i) *
    Fintype.card (NoncrossingPairing (2 * k - i))), card_univ, Fintype.card_fin]
  simp only [smul_eq_mul]
  rw [sum_even _ (fun i => by rw [card_pairing_odd, zero_mul, mul_zero])]
  simp only [← Nat.mul_sub, card_noncrossingPairing, semicircleSumEvenNum, mul_assoc]

theorem card_twoColoredPairing_odd (k : ℕ) :
    Fintype.card (TwoColoredPairing (2 * k + 1)) = 0 := card_pairing_odd Bool k

/-- Connected two-color pairings on `n` vertices. -/
def cumulantNum := connectedCount Bool

/-- Moments of the semicircle average in all degrees. -/
def moment (n : ℕ) : ℝ := Fintype.card (TwoColoredPairing n) / (2 : ℝ) ^ n

/-- Free cumulants with the scaling appropriate to the average. -/
def cumulant (n : ℕ) : ℝ := cumulantNum n / (2 : ℝ) ^ n

theorem moment_even (k : ℕ) : moment (2 * k) = (semicircleSumEvenMoment k : ℝ) := by
  rw [moment, card_twoColoredPairing, semicircleSumEvenMoment, pow_mul]
  norm_num

theorem moment_odd (k : ℕ) : moment (2 * k + 1) = 0 := by
  simp [moment, card_twoColoredPairing_odd]

@[simp] theorem moment_zero : moment 0 = 1 := by simp [moment, card_pairing_zero]

theorem moment_nonneg (k : ℕ) : 0 ≤ moment k := by unfold moment; positivity

theorem cumulant_nonneg (k : ℕ) : 0 ≤ cumulant k := by unfold cumulant; positivity

theorem cumulantNum_odd (k : ℕ) : cumulantNum (2 * k + 1) = 0 := connectedCount_odd Bool k

theorem cumulant_odd (k : ℕ) : cumulant (2 * k + 1) = 0 := by
  simp [cumulant, cumulantNum_odd]

theorem cumulant_two : cumulant 2 = 1 / 2 := by
  norm_num [cumulant, cumulantNum, connectedCount_two]

theorem cumulantNum_four : cumulantNum 4 = 2 := by
  have h := pairing_recurrence Bool 3
  have e₁ : Fintype.card (TwoColoredPairing 2) = 2 := (card_twoColoredPairing 1).trans (by decide)
  have e₂ : Fintype.card (TwoColoredPairing 4) = 10 := (card_twoColoredPairing 2).trans (by decide)
  have e₃ := connectedCount_odd Bool 0
  have e₄ := connectedCount_odd Bool 1
  have e₅ := card_pairing_odd Bool 0
  norm_num at e₃ e₄ e₅
  rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ] at h
  norm_num [e₁, e₂, e₃, e₄, e₅, connectedCount_two, gapSum_two, sum_range_succ,
    card_pairing_zero, show gapSum (fun k => Fintype.card (Pairing Bool k)) 4 0 = 1 by
      simp [gapSum, Finset.Nat.antidiagonalTuple_zero_right, card_pairing_zero]] at h
  unfold cumulantNum
  omega

theorem cumulant_four : cumulant 4 = 1 / 8 := by norm_num [cumulant, cumulantNum_four]

theorem cumulant_two_pos : 0 < cumulant 2 := by rw [cumulant_two]; norm_num

theorem cumulant_four_pos : 0 < cumulant 4 := by rw [cumulant_four]; norm_num

private theorem gapSum_scale (m : ℕ → ℝ) (t : ℝ) (j k : ℕ) :
    gapSum (fun i => m i * t ^ i) j k = gapSum m j k * t ^ k := by
  rw [gapSum, gapSum, sum_mul]
  apply sum_congr rfl
  intro a ha
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, Finset.Nat.mem_antidiagonalTuple.mp ha]

/-- Free moment-cumulant recursion, with root size `j + 1` and gaps of total size `n - j`. -/
theorem moment_cumulant (n : ℕ) :
    moment (n + 1) = ∑ j ∈ range (n + 1), cumulant (j + 1) *
      gapSum moment (j + 1) (n - j) := by
  let m := fun k => (Fintype.card (Pairing Bool k) : ℝ)
  have hm : moment = fun k => m k * ((2 : ℝ)⁻¹) ^ k := by
    funext k
    simp [moment, m, div_eq_mul_inv]
  rw [moment, pairing_recurrence]
  simp only [gapSum, Nat.cast_sum, Nat.cast_mul, Nat.cast_prod, sum_div]
  apply sum_congr rfl
  intro j hj
  change (cumulantNum (j + 1) : ℝ) * gapSum m (j + 1) (n - j) / _ =
    cumulant _ * gapSum moment _ _
  rw [hm, gapSum_scale, cumulant, inv_pow, show n + 1 = j + 1 + (n - j) by
    have := mem_range.mp hj; omega, pow_add]
  ring

/-! ## Absolute convergence and inversion -/

private theorem hasSum_tuple {m : ℕ → ℝ} {M : ℝ} (hm : HasSum m M)
    (hn : ∀ i, 0 ≤ m i) (j : ℕ) :
    HasSum (fun a : Fin j → ℕ => ∏ i, m (a i)) (M ^ j) := by
  induction j with
  | zero =>
    simp
  | succ j ih =>
    rw [pow_succ', ← (Fin.consEquiv (fun _ : Fin (j + 1) => ℕ)).hasSum_iff]
    have hs : Summable (fun x : ℕ × (Fin j → ℕ) => m x.1 * ∏ i, m (x.2 i)) := by
      apply (summable_prod_of_nonneg (fun x => mul_nonneg (hn _)
        (prod_nonneg fun _ _ => hn _))).mpr
      refine ⟨fun i => (ih.mul_left (m i)).summable, ?_⟩
      convert (hm.mul_right (M ^ j)).summable using 1
      exact funext fun i => (ih.mul_left (m i)).tsum_eq
    refine (hm.mul ih hs).congr_fun ?_
    intro x
    simp [Fin.prod_univ_succ, Fin.consEquiv]

theorem hasSum_gapSum {m : ℕ → ℝ} {M : ℝ} (hm : HasSum m M)
    (hn : ∀ i, 0 ≤ m i) (j : ℕ) : HasSum (gapSum m j) (M ^ j) := by
  let s := fun a : Fin j → ℕ => ∑ i, a i
  have h := (Equiv.sigmaFiberEquiv s).hasSum_iff.mpr (hasSum_tuple hm hn j)
  apply h.sigma
  intro k
  let _ : Fintype {a // s a = k} :=
    Fintype.ofFinset (p := {a | s a = k}) (Finset.Nat.antidiagonalTuple j k)
    (fun _ => Finset.Nat.mem_antidiagonalTuple)
  rw [gapSum, sum_subtype _ (p := fun a => s a = k)
    (fun a => Finset.Nat.mem_antidiagonalTuple)]
  exact hasSum_fintype _

/-- Tonelli for the triangular array indexed by degree and root size. -/
private theorem hasSum_triangle {f : ℕ → ℕ → ℝ} (hf : ∀ i j, 0 ≤ f i j)
    {a : ℕ → ℝ} {b : ℝ} (row : HasSum (fun n => ∑ j ∈ range (n + 1), f j (n - j)) b)
    (col : ∀ j, HasSum (f j) (a j)) : HasSum a b := by
  let u := fun x : ℕ × ℕ => if x.2 ≤ x.1 then f x.2 (x.1 - x.2) else 0
  have hr (n) : HasSum (fun j => u (n, j)) (∑ j ∈ range (n + 1), f j (n - j)) := by
    have h : HasSum (fun j => u (n, j)) (∑ j ∈ range (n + 1), u (n, j)) :=
      hasSum_sum_of_ne_finset_zero (f := fun j => u (n, j)) (s := range (n + 1))
        (by intro j hj; simp [u, show ¬ j ≤ n by simp at hj; omega])
    convert h using 1
    apply sum_congr rfl
    intro i hi
    simp [u, Nat.le_of_lt_succ (mem_range.mp hi)]
  have hs : Summable u := by
    apply (summable_prod_of_nonneg ?_).mpr
    · refine ⟨fun i => (hr i).summable, ?_⟩
      convert row.summable using 1
      exact funext fun i => (hr i).tsum_eq
    · intro x
      simp only [Pi.zero_apply, u]
      split <;> simp [hf]
  have hu : HasSum u b := (row.unique (hs.hasSum.prod_fiberwise hr)).symm ▸ hs.hasSum
  apply ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hu).prod_fiberwise
  intro j
  have h0 : ∑ i ∈ range j, u (i, j) = 0 := by
    apply sum_eq_zero
    intro i hi
    simp [u, (mem_range.mp hi).not_ge]
  have h : HasSum (fun i => u (i, j)) (a j + ∑ i ∈ range j, u (i, j)) := by
    rw [← hasSum_nat_add_iff]
    simpa [u] using col j
  rw [h0, add_zero] at h
  exact h

/-- Tonelli applied to the free moment-cumulant recursion. -/
theorem hasSum_cumulant {t M : ℝ} (ht : 0 ≤ t)
    (h : HasSum (fun k => moment k * t ^ k) M) :
    HasSum (fun j => cumulant (j + 1) * t ^ (j + 1) * M ^ (j + 1)) (M - 1) := by
  let m := fun k => moment k * t ^ k
  have hn (k) : 0 ≤ m k := mul_nonneg (moment_nonneg k) (pow_nonneg ht k)
  let f := fun j k => cumulant (j + 1) * t ^ (j + 1) * gapSum m (j + 1) k
  apply hasSum_triangle (f := f)
  · intro i j
    exact mul_nonneg (mul_nonneg (cumulant_nonneg _) (pow_nonneg ht _))
      (sum_nonneg fun _ _ => prod_nonneg fun _ _ => hn _)
  · have h' : HasSum (fun n => m (n + 1)) (M - 1) := by
      rw [hasSum_nat_add_iff]
      simpa [m] using h
    apply h'.congr_fun
    intro n
    unfold m f
    rw [moment_cumulant, sum_mul]
    apply sum_congr rfl
    intro j hj
    have e : j + 1 + (n - j) = n + 1 := by have := mem_range.mp hj; omega
    rw [gapSum_scale, ← e, pow_add]
    ring
  · intro j
    exact (hasSum_gapSum h hn (j + 1)).mul_left _

open MeasureTheory

private theorem hasSum_integrals {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {b : ℕ → ℝ}
    (hc : ∀ n, Continuous (f n)) (hb : Summable b)
    (h : ∀ n u, u ∈ Set.Ioc (-2 : ℝ) 2 → ‖f n u‖ ≤ b n)
    (hs : ∀ u ∈ Set.Ioc (-2 : ℝ) 2, HasSum (fun n => f n u) (g u)) :
    HasSum (fun n => ∫ u in (-2 : ℝ)..2, f n u) (∫ u in (-2 : ℝ)..2, g u) := by
  have he := Set.uIoc_of_le (show (-2 : ℝ) ≤ 2 by norm_num)
  apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun n _ => b n)
  · exact fun n => (hc n).aestronglyMeasurable
  · exact fun n => Filter.Eventually.of_forall fun u hu => h n u (he ▸ hu)
  · exact Filter.Eventually.of_forall fun _ _ => hb
  · exact intervalIntegrable_const
  · exact Filter.Eventually.of_forall fun u hu => hs u (he ▸ hu)

private theorem integral_moment (n : ℕ) :
    (∫ u in (-2 : ℝ)..2, (∫ v in (-2 : ℝ)..2,
      ((u + v) / 2) ^ n * semicircleDensity v) * semicircleDensity u) = moment n := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← two_mul, integral_semicircleSum_even, moment_even]
  · rw [integral_semicircleSum_odd, moment_odd]

variable {β x g : ℝ}

/-- Absolute moment expansion of the double integral outside the support. -/
theorem hasSum_semicircleCauchy (hβ : 0 < β) (hx : 2 * β < x) :
    HasSum (fun n => moment n * (β / x) ^ n / x) (semicircleCauchy β x) := by
  have hx' : 0 < x := by linarith
  let t := β / x
  let r := t * 2
  have ht : 0 < t := by unfold t; positivity
  have hr : r < 1 := by
    unfold r t
    rw [div_mul_eq_mul_div, div_lt_one hx']
    linarith
  have hr' : 0 ≤ r := by unfold r; positivity
  let z := fun u v : ℝ => t * ((u + v) / 2)
  let D := Set.Ioc (-2 : ℝ) 2
  have hz (u v) (hu : u ∈ D) (hv : v ∈ D) : |z u v| ≤ r := by
    rw [show z u v = t * ((u + v) / 2) from rfl, abs_mul, abs_of_pos ht]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr
      ⟨by linarith [hu.1, hv.1], by linarith [hu.2, hv.2]⟩) ht.le
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    continuous_semicircleDensity.continuousOn
  have hb (u) (hu : u ∈ D) := hB u ⟨hu.1.le, hu.2⟩
  let b := fun n : ℕ => r ^ n / x * B
  have sb : Summable b :=
    (((hasSum_geometric_of_lt_one hr' hr).summable).div_const x).mul_right B
  let f := fun (n : ℕ) (u v : ℝ) => (z u v) ^ n / x * semicircleDensity v
  have hf (n) (u v) (hu : u ∈ D) (hv : v ∈ D) : ‖f n u v‖ ≤ b n := by
    unfold f b
    rw [norm_mul, norm_div, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hx']
    exact mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hz u v hu hv) n)
      hx'.le) (hb v hv) (norm_nonneg _) (by positivity)
  have hc (n) : Continuous (Function.uncurry (f n)) := by
    unfold f z Function.uncurry
    have := continuous_semicircleDensity
    fun_prop
  let F := fun n u => (∫ v in (-2 : ℝ)..2, f n u v) * semicircleDensity u
  have hF (n) : Continuous (F n) :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (hc n) (-2) 2).mul continuous_semicircleDensity
  have hFB (n) (u) (hu : u ∈ D) : ‖F n u‖ ≤ b n * |(2 : ℝ) - -2| * B := by
    have hi : ‖∫ v in (-2 : ℝ)..2, f n u v‖ ≤ b n * |(2 : ℝ) - -2| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      rw [Set.uIoc_of_le (by norm_num : (-2 : ℝ) ≤ 2)]
      exact fun v hv => hf n u v hu hv
    rw [show F n u = _ * semicircleDensity u from rfl, norm_mul]
    exact mul_le_mul hi (hb u hu) (norm_nonneg _) ((norm_nonneg _).trans hi)
  let K := fun u v : ℝ => (x - β * ((u + v) / 2))⁻¹ * semicircleDensity v
  have hs (u) (hu : u ∈ D) : HasSum (fun n => F n u)
      ((∫ v in (-2 : ℝ)..2, K u v) * semicircleDensity u) := by
    apply HasSum.mul_right
    apply hasSum_integrals (f := fun n => f n u)
      (fun n => (hc n).comp (continuous_const.prodMk continuous_id)) sb
      (fun n v hv => hf n u v hu hv)
    intro v hv
    have h := hasSum_geometric_of_abs_lt_one ((hz u v hu hv).trans_lt hr)
    have e : (1 - z u v)⁻¹ / x = (x - β * ((u + v) / 2))⁻¹ := by
      rw [div_eq_mul_inv, ← mul_inv]
      congr 1
      unfold z t
      field_simp
    have h' := (h.div_const x).mul_right (semicircleDensity v)
    rw [e] at h'
    exact h'
  have H := hasSum_integrals hF ((sb.mul_right |(2 : ℝ) - -2|).mul_right B) hFB hs
  apply H.congr_fun
  intro n
  have he (u v : ℝ) : f n u v =
      (t ^ n / x) * (((u + v) / 2) ^ n * semicircleDensity v) := by
    unfold f z
    rw [mul_pow]
    ring
  unfold F
  simp_rw [he, intervalIntegral.integral_const_mul, mul_assoc,
    intervalIntegral.integral_const_mul]
  rw [integral_moment]
  unfold t
  ring

/-- Coefficients are indexed by the exponent of the argument. -/
def rTerm (β g : ℝ) (j : ℕ) : ℝ := cumulant (j + 1) * β ^ (j + 1) * g ^ j

/-- The free R-transform of the scaled semicircle average, on its convergence interval. -/
def semicircleAvgRTransform (β g : ℝ) : ℝ := ∑' j, rTerm β g j

@[simp] theorem semicircleAvgRTransform_zero (β : ℝ) : semicircleAvgRTransform β 0 = 0 := by
  suffices rTerm β 0 = 0 by simp [semicircleAvgRTransform, this]
  funext j
  change rTerm β 0 j = 0
  cases j with
  | zero => rw [rTerm, show cumulant (0 + 1) = 0 from cumulant_odd 0, zero_mul, zero_mul]
  | succ j => simp [rTerm]

theorem semicircleCauchy_pos (hβ : 0 < β) (hx : 2 * β < x) :
    0 < semicircleCauchy β x :=
  lt_of_lt_of_le (one_div_pos.mpr (by linarith)) (semicircleCauchy_ge_inv hβ hx)

/-- Inversion with summability, for every exterior spectral parameter. -/
theorem hasSum_rTransform (hβ : 0 < β) (hx : 2 * β < x) :
    HasSum (rTerm β (semicircleCauchy β x)) (x - 1 / semicircleCauchy β x) := by
  have hx' : 0 < x := by linarith
  let y := semicircleCauchy β x
  have hy : 0 < y := semicircleCauchy_pos hβ hx
  have hm : HasSum (fun k => moment k * (β / x) ^ k) (x * y) := by
    apply ((hasSum_semicircleCauchy hβ hx).mul_left x).congr_fun
    intro k
    field_simp
  have hr := (hasSum_cumulant (by positivity) hm).div_const y
  rw [show (x * y - 1) / y = x - 1 / y by field_simp] at hr
  apply hr.congr_fun
  intro j
  change cumulant _ * β ^ (j + 1) * y ^ j = _
  rw [mul_assoc _ ((β / x) ^ _), ← mul_pow,
    show β / x * (x * y) = β * y by field_simp, mul_pow, pow_succ y]
  field_simp

theorem rTransform_inversion (hβ : 0 < β) (hx : 2 * β < x) :
    1 / semicircleCauchy β x + semicircleAvgRTransform β (semicircleCauchy β x) = x := by
  rw [semicircleAvgRTransform, (hasSum_rTransform hβ hx).tsum_eq]
  ring

theorem rTerm_nonneg (hβ : 0 ≤ β) (hg : 0 ≤ g) (j : ℕ) : 0 ≤ rTerm β g j :=
  mul_nonneg (mul_nonneg (cumulant_nonneg _) (pow_nonneg hβ _)) (pow_nonneg hg _)

private theorem rTerm_mono {y : ℝ} (hβ : 0 ≤ β) (hg : 0 ≤ g) (h : g ≤ y) (j : ℕ) :
    rTerm β g j ≤ rTerm β y j :=
  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg h _)
    (mul_nonneg (cumulant_nonneg _) (pow_nonneg hβ _))

theorem summable_rTerm (hβ : 0 < β) (hx : 2 * β < x)
    (hg : g ∈ Set.Icc 0 (semicircleCauchy β x)) : Summable (rTerm β g) :=
  Summable.of_nonneg_of_le (rTerm_nonneg hβ.le hg.1) (rTerm_mono hβ.le hg.1 hg.2)
    (hasSum_rTransform hβ hx).summable

/-- Strictness comes from the variance term. -/
theorem strictMonoOn_semicircleAvgRTransform (hβ : 0 < β) (hx : 2 * β < x) :
    StrictMonoOn (semicircleAvgRTransform β) (Set.Icc 0 (semicircleCauchy β x)) := by
  intro a ha b hb h
  apply Summable.tsum_lt_tsum (i := 1) (rTerm_mono hβ.le ha.1 h.le) _
    (summable_rTerm hβ hx ha) (summable_rTerm hβ hx hb)
  norm_num [rTerm, cumulant_two]
  exact mul_lt_mul_of_pos_left h (by positivity)

/-- Convexity holds up to and including each exterior Cauchy value. -/
theorem convexOn_semicircleAvgRTransform (hβ : 0 < β) (hx : 2 * β < x) :
    ConvexOn ℝ (Set.Icc 0 (semicircleCauchy β x)) (semicircleAvgRTransform β) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro a ha b hb u v hu hv huv
  have h := convex_Icc (0 : ℝ) (semicircleCauchy β x) ha hb hu hv huv
  have h₁ := (summable_rTerm hβ hx ha).mul_left u
  have h₂ := (summable_rTerm hβ hx hb).mul_left v
  simp only [semicircleAvgRTransform, smul_eq_mul, ← tsum_mul_left, ← h₁.tsum_add h₂]
  apply Summable.tsum_le_tsum _ (summable_rTerm hβ hx h) (h₁.add h₂)
  intro j
  have e := (convexOn_pow (𝕜 := ℝ) j).2 (Set.mem_Ici.mpr ha.1) (Set.mem_Ici.mpr hb.1)
    hu hv huv
  simp only [smul_eq_mul] at e
  unfold rTerm
  convert mul_le_mul_of_nonneg_left e (mul_nonneg (cumulant_nonneg (j + 1))
    (pow_nonneg hβ.le (j + 1))) using 1
  ring

/-- The whole positive interval below an exterior value is attained. -/
theorem exists_semicircleCauchy (hβ : 0 < β) (hx : 2 * β < x)
    (hg : g ∈ Set.Ioc 0 (semicircleCauchy β x)) :
    ∃ y, 2 * β < y ∧ semicircleCauchy β y = g := by
  let y := x + 1 / g
  have hg' := hg.1
  have hxy : x < y := lt_add_of_pos_right _ (one_div_pos.mpr hg')
  have hy := hx.trans hxy
  have hp := semicircleCauchy_pos hβ hx
  have hq := semicircleCauchy_pos hβ hy
  have hle := (semicircleCauchy_strictAnti hβ) (Set.mem_Ioi.mpr hx) (Set.mem_Ioi.mpr hy) hxy
  have hm := strictMonoOn_semicircleAvgRTransform hβ hx ⟨hq.le, hle.le⟩
    ⟨hp.le, le_rfl⟩ hle
  have hgy : semicircleCauchy β y ≤ g := by
    apply (one_div_le_one_div hg' hq).mp
    have he := rTransform_inversion hβ hy
    have he' := rTransform_inversion hβ hx
    unfold y at *
    linarith [one_div_pos.mpr hp]
  obtain ⟨z, hz, e⟩ := intermediate_value_Icc' hxy.le
    ((semicircleCauchy_continuousOn hβ).mono
      (show Set.Icc x y ⊆ Set.Ioi (2 * β) from fun _ h => hx.trans_le h.1))
    (show g ∈ Set.Icc _ _ from ⟨hgy, hg.2⟩)
  exact ⟨z, hx.trans_le hz.1, e⟩

theorem semicircleCauchy_rTransform (hβ : 0 < β) (hx : 2 * β < x)
    (hg : g ∈ Set.Ioc 0 (semicircleCauchy β x)) :
    2 * β < 1 / g + semicircleAvgRTransform β g ∧
      semicircleCauchy β (1 / g + semicircleAvgRTransform β g) = g := by
  obtain ⟨y, hy, rfl⟩ := exists_semicircleCauchy hβ hx hg
  rw [rTransform_inversion hβ hy]
  exact ⟨hy, rfl⟩

/-- The certificate lies strictly inside the interval of convergence. -/
theorem quartet_rTransform_summable :
    ∃ g₀ : ℝ, (qG1Hi : ℝ) < g₀ ∧
      ∀ g ∈ Set.Icc 0 g₀, Summable (rTerm (qParamBeta : ℝ) g) := by
  have hβ : 0 < (qParamBeta : ℝ) := by norm_num [qParamBeta, qParamB]
  obtain ⟨x, ⟨hx, e, _⟩, _⟩ := quartet_rTransform_lt_d_one
  obtain ⟨y, hy, hyx⟩ := exists_between hx
  refine ⟨semicircleCauchy _ y, ?_, fun _ hg => summable_rTerm hβ hy hg⟩
  rw [← e]
  exact semicircleCauchy_strictAnti hβ (Set.mem_Ioi.mpr hy) (Set.mem_Ioi.mpr hx) hyx

/-- The concrete quartet certificate with all R-transform hypotheses discharged. -/
theorem quartet_rTransform_lt_d :
    let r : ℝ := Real.sqrt (1 / 4 + (qParamW : ℝ) / (qParamA : ℝ))
    let y : ℝ := (4 * r + Real.sqrt (4 * r ^ 2 - 3)) / 3
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, -1 ≤ s → s ≤ 1 →
      semicircleAvgRTransform (3 * (3541 / 6250) / 4)
        (y / (3 * (qParamA : ℝ) * r * (y ^ 2 - s ^ 2))) + δ ≤
          (qParamU : ℝ) + (qParamV : ℝ) * (2 * s ^ 2 - 1) := by
  have he : 3 * (3541 / 6250 : ℝ) / 4 = (qParamBeta : ℝ) := by
    norm_num [qParamBeta, qParamB]
  rw [he]
  have hβ : 0 < (qParamBeta : ℝ) := by norm_num [qParamBeta, qParamB]
  obtain ⟨x₀, ⟨hx₀, e₀, _⟩, _⟩ := quartet_rTransform_lt_d_zero
  obtain ⟨x₁, ⟨hx₁, e₁, _⟩, _⟩ := quartet_rTransform_lt_d_one
  have hm := (strictMonoOn_semicircleAvgRTransform hβ hx₁).monotoneOn
  have hc := convexOn_semicircleAvgRTransform hβ hx₁
  rw [e₁] at hm hc
  have h₀ := rTransform_inversion hβ hx₀
  have h₁ := rTransform_inversion hβ hx₁
  rw [e₀, add_comm] at h₀
  rw [e₁, add_comm] at h₁
  exact quartet_rTransform_lt_d_concrete hm hc (by rwa [h₀]) (by rwa [h₀])
    (by rwa [h₁]) (by rwa [h₁])

end Paley.FreeProb

end

end
