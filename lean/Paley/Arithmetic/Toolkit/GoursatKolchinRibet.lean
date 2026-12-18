/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Projectivization.PSL.PSL2
public import Mathlib.GroupTheory.IsPerfect
public import Paley.Arithmetic.Toolkit.GoursatAndSL2Factors

/-!
# Goursat–Kolchin–Ribet for products of SL₂

We treat abstract subdirect products, allowing arbitrary projective automorphisms.
The obstruction for a pair is detected by the image of one projection kernel
under the other projection. Perfectness then lets us intersect the kernels
one at a time without losing surjectivity onto the remaining coordinate.

This is the group-theoretic step in the spirit of Katz, chapter 13.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.Arithmetic.ProductCriterion

open Function Representation
open scoped MonoidAlgebra

universe u v

/-- The rank-one special linear group. -/
abbrev SL2 (E : Type*) [Field E] := Matrix.SpecialLinearGroup (Fin 2) E

/-- The scalar subgroup. -/
abbrev Z2 (E : Type*) [Field E] := Subgroup.center (SL2 E)

/-- Projectivization of the rank-one group. -/
abbrev PSL2 (E : Type*) [Field E] := SL2 E ⧸ Z2 E

variable {E : Type u} [Field E]

/-- The two root groups generate SL₂. -/
theorem sl2_generated :
    Subgroup.closure (Set.range (Matrix.SpecialLinearGroup.transvection
      (show (0 : Fin 2) ≠ 1 from zero_ne_one) : E → SL2 E) ∪
      Set.range (Matrix.SpecialLinearGroup.transvection
        (show (1 : Fin 2) ≠ 0 from one_ne_zero) : E → SL2 E)) = ⊤ := by
  apply top_unique
  intro g _
  refine Matrix.SL2.transvection_induction _ ?_ (fun _ _ => Subgroup.mul_mem _) g
  intro i j hij t
  apply Subgroup.subset_closure
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact Or.inl ⟨t, rfl⟩
  · exact Or.inr ⟨t, rfl⟩
  · exact (hij rfl).elim

/-- The center consists precisely of the two scalar signs. -/
theorem mem_z2_iff (g : SL2 E) : g ∈ Z2 E ↔ g = 1 ∨ g = -1 := by
  rw [Z2, Matrix.SpecialLinearGroup.mem_center_iff, Fintype.card_fin]
  constructor
  · rintro ⟨r, hr, he⟩
    rcases sq_eq_one_iff.mp hr with rfl | rfl
    · exact Or.inl (Subtype.ext (by simpa using he.symm))
    · exact Or.inr (Subtype.ext (by simpa only [map_neg, map_one,
        Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one] using he.symm))
  · rintro (rfl | rfl)
    · exact ⟨1, by simp, by simp⟩
    · exact ⟨-1, by simp, by simp only [map_neg, map_one,
        Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one]⟩

variable [CharZero E]

/-- The diagonal with first entry two gives the required commutators. -/
theorem sl2_perfect : commutator (SL2 E) = ⊤ :=
  Matrix.SL2.commutator_eq_top (a := (2 : E)) (by norm_num) (by norm_num)

/-- Iwasawa simplicity for the projective quotient. -/
theorem psl2_simple : IsSimpleGroup (PSL2 E) :=
  Matrix.ProjectiveSpecialLinearGroup.rank_two_simple' ⟨2, by norm_num, by norm_num⟩

/-- The simple quotient is nonabelian. -/
theorem psl2_nonabelian : ¬ IsMulCommutative (PSL2 E) := by
  let : Group.IsPerfect (SL2 E) := ⟨sl2_perfect⟩
  let : IsSimpleGroup (PSL2 E) := psl2_simple
  exact Group.IsPerfect.not_isMulCommutative _

/-- A normal subgroup surjecting onto PSL₂ contains all commutators. -/
theorem normal_le_center_of_ne_top (N : Subgroup (SL2 E)) [N.Normal] (hn : N ≠ ⊤) :
    N ≤ Z2 E := by
  let q := QuotientGroup.mk' (Z2 E)
  let : IsSimpleGroup (PSL2 E) := psl2_simple
  let : (N.map q).Normal := Subgroup.Normal.map inferInstance q (QuotientGroup.mk'_surjective _)
  rcases Subgroup.Normal.eq_bot_or_eq_top (N.map q) with h | h
  · simpa [q, QuotientGroup.ker_mk'] using (N.map_eq_bot_iff.mp h)
  · have ht : N ⊔ Z2 E = ⊤ := by
      have he := Subgroup.comap_map_eq q N
      rw [h, Subgroup.comap_top, show q.ker = Z2 E from QuotientGroup.ker_mk' _] at he
      exact he.symm
    apply False.elim ∘ hn
    apply top_unique
    calc
      ⊤ = ⁅(⊤ : Subgroup (SL2 E)), N ⊔ Z2 E⁆ := by
        rw [ht, ← commutator_def, sl2_perfect]
      _ ≤ N := by
        rw [Subgroup.commutator_sup_left, Subgroup.commutator_center_right, sup_bot_eq]
        exact Subgroup.commutator_le_right _ _

/-- The center is the greatest proper normal subgroup. -/
theorem z2_greatest : IsGreatest {N : Subgroup (SL2 E) | N.Normal ∧ N ≠ ⊤} (Z2 E) := by
  refine ⟨⟨inferInstance, fun h => ?_⟩, fun N ⟨hN, hn⟩ => normal_le_center_of_ne_top N hn⟩
  have hm : Matrix.SpecialLinearGroup.transvection (show (0 : Fin 2) ≠ 1 from zero_ne_one)
      (1 : E) ∈ Z2 E := h.symm ▸ Subgroup.mem_top _
  rw [Z2, Matrix.SpecialLinearGroup.transvection_mem_center_iff] at hm
  exact one_ne_zero hm

section Ribet

variable {ι : Type*} {H : ι → Type v} [∀ i, Group (H i)]
variable {A : Type*} [Group A] (p : ∀ i, A →* H i)

/-- Elements that are trivial on every coordinate except possibly the given one. -/
def axisKernel (i : ι) : Subgroup A := ⨅ j, ⨅ _ : i ≠ j, (p j).ker

instance axisKernel_normal (i : ι) : (axisKernel p i).Normal := by
  unfold axisKernel
  exact Subgroup.normal_iInf_normal fun _ => Subgroup.normal_iInf_normal fun _ => inferInstance

private theorem lift_avoiding (i : ι) (hp : Surjective (p i))
    (hperf : commutator (H i) = ⊤)
    (hpair : ∀ j, i ≠ j → (p j).ker.map (p i) = ⊤)
    (s : Finset ι) (hi : i ∉ s) :
    (⨅ j ∈ s, (p j).ker).map (p i) = ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Subgroup.map_top_of_surjective (p i) hp
  | @insert j s _ ih =>
    rw [Finset.mem_insert, not_or] at hi
    rw [Finset.iInf_insert]
    let K := ⨅ k ∈ s, (p k).ker
    let : K.Normal := Subgroup.normal_iInf_normal fun _ =>
      Subgroup.normal_iInf_normal fun _ => inferInstance
    apply top_unique
    refine le_trans ?_ (Subgroup.map_mono (f := p i) (Subgroup.commutator_le_inf (p j).ker K))
    rw [Subgroup.map_commutator, hpair j hi.1, show K.map (p i) = ⊤ from ih hi.2,
      ← commutator_def, hperf]

/-- Ribet's intersection argument. Each new kernel can be imposed by taking
commutators, since the target is perfect. -/
theorem ribet_surjective [Finite ι] (hp : ∀ i, Surjective (p i))
    (hperf : ∀ i, commutator (H i) = ⊤)
    (hpair : ∀ i j, i ≠ j → (p j).ker.map (p i) = ⊤) :
    Surjective (fun g i => p i g) := by
  classical
  let := Fintype.ofFinite ι
  intro x
  suffices ∀ s : Finset ι, ∃ g : A, ∀ j ∈ s, p j g = x j by
    obtain ⟨g, hg⟩ := this Finset.univ
    exact ⟨g, funext fun j => hg j (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨g, hg⟩ := ih
    have ht := lift_avoiding p i (hp i) (hperf i) (hpair i) s hi
    obtain ⟨k, hk, he⟩ : x i * (p i g)⁻¹ ∈ (⨅ j ∈ s, (p j).ker).map (p i) :=
      ht.symm ▸ Subgroup.mem_top _
    refine ⟨k * g, fun j hj => ?_⟩
    rw [map_mul]
    rcases Finset.mem_insert.mp hj with rfl | hj
    · rw [he, inv_mul_cancel_right]
    · have h := MonoidHom.mem_ker.mp (Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hk j) hj)
      rw [h, one_mul, hg j hj]

/-- Coordinate maps on a subgroup of a direct product. -/
abbrev coord (G : Subgroup (∀ i, H i)) (i : ι) := (Pi.evalMonoidHom H i).comp G.subtype

/-- Coordinate surjectivity covers the singleton case, where there are no pairs. -/
theorem ribet_eq_top [Finite ι] (G : Subgroup (∀ i, H i))
    (hp : ∀ i, Surjective (coord G i)) (hperf : ∀ i, commutator (H i) = ⊤)
    (hpair : ∀ i j, i ≠ j → Surjective ((coord G i).prod (coord G j))) : G = ⊤ := by
  have hs : ∀ i j, i ≠ j → (coord G j).ker.map (coord G i) = ⊤ := by
    intro i j hij
    apply top_unique
    intro x _
    obtain ⟨g, hg⟩ := hpair i j hij (x, 1)
    exact ⟨g, congrArg Prod.snd hg, congrArg Prod.fst hg⟩
  apply top_unique
  intro x _
  obtain ⟨g, rfl⟩ := ribet_surjective (coord G) hp hperf hs x
  exact g.property

/-- With at least two indices, pairwise surjectivity alone suffices. -/
theorem ribet_of_pairwise [Finite ι] [Nontrivial ι] (G : Subgroup (∀ i, H i))
    (hperf : ∀ i, commutator (H i) = ⊤)
    (hpair : ∀ i j, i ≠ j → Surjective ((coord G i).prod (coord G j))) : G = ⊤ := by
  refine ribet_eq_top G (fun i x => ?_) hperf hpair
  obtain ⟨j, hj⟩ := exists_ne i
  obtain ⟨g, hg⟩ := hpair i j hj.symm (x, 1)
  exact ⟨g, congrArg Prod.fst hg⟩

end Ribet

/-- Any epimorphism to the projective group has precisely the scalar kernel. -/
private theorem ker_projective (f : SL2 E →* PSL2 E) (hf : Surjective f) :
    Z2 E = f.ker := by
  let : Group.IsPerfect (SL2 E) := ⟨sl2_perfect⟩
  let : IsSimpleGroup (PSL2 E) := psl2_simple
  apply le_antisymm
  · apply (Subgroup.map_eq_bot_iff _).mp
    apply bot_unique
    exact (Subgroup.map_center_le_center hf).trans
      (Group.IsPerfect.center_quotient_center_eq_bot (SL2 E)).le
  · apply normal_le_center_of_ne_top
    intro h
    obtain ⟨y, hy⟩ := exists_ne (1 : PSL2 E)
    obtain ⟨g, rfl⟩ := hf y
    exact hy (MonoidHom.mem_ker.mp (h.symm ▸ Subgroup.mem_top g))

/-- The Goursat obstruction. When the image of the first kernel is proper,
the second projective projection factors through the first. -/
theorem projective_graph_of_kernel {A : Type*} [Group A] (p q : A →* SL2 E)
    (hp : Surjective p) (hq : Surjective q) (h : p.ker.map q ≠ ⊤) :
    ∃ e : PSL2 E ≃* PSL2 E, ∀ g, e (QuotientGroup.mk' (Z2 E) (p g)) =
      QuotientGroup.mk' (Z2 E) (q g) := by
  let π := QuotientGroup.mk' (Z2 E)
  let : (p.ker.map q).Normal := Subgroup.Normal.map inferInstance q hq
  have hle : p.ker ≤ (π.comp q).ker := by
    intro g hg
    change (QuotientGroup.mk (q g) : PSL2 E) = 1
    rw [QuotientGroup.eq_one_iff]
    exact normal_le_center_of_ne_top _ h (Subgroup.mem_map_of_mem q hg)
  let f := p.liftOfSurjective hp ⟨π.comp q, hle⟩
  have he (g : A) : f (p g) = π (q g) :=
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨π.comp q, hle⟩ g
  have hf : Surjective f := by
    intro y
    obtain ⟨g, rfl⟩ := (QuotientGroup.mk'_surjective (Z2 E)).comp hq y
    exact ⟨p g, he g⟩
  exact ⟨(QuotientGroup.quotientMulEquivOfEq (ker_projective f hf)).trans
    (QuotientGroup.quotientKerEquivOfSurjective f hf), he⟩

variable {ι : Type*} [Finite ι] (G : Subgroup (ι → SL2 E))

/-- An abstract automorphism identifies two projective projections on all of G. -/
def ProjectivelyLinked (i j : ι) : Prop :=
  ∃ e : PSL2 E ≃* PSL2 E, ∀ g : G, e (QuotientGroup.mk' (Z2 E) (g.val i)) =
    QuotientGroup.mk' (Z2 E) (g.val j)

/-- A subdirect product is full unless two distinct projections agree projectively
up to an automorphism. -/
theorem goursat_kolchin_ribet_sl2 (hp : ∀ i, Surjective (coord G i)) :
    G = ⊤ ∨ ∃ i j, i ≠ j ∧ ProjectivelyLinked G i j := by
  classical
  refine or_iff_not_imp_right.mpr fun h => ?_
  have hpair : ∀ i j, i ≠ j → (coord G j).ker.map (coord G i) = ⊤ := by
    intro i j hij
    by_contra hn
    exact h ⟨j, i, hij.symm, projective_graph_of_kernel _ _ (hp j) (hp i) hn⟩
  apply top_unique
  intro x _
  obtain ⟨g, rfl⟩ := ribet_surjective (coord G) hp (fun _ => sl2_perfect) hpair x
  exact g.property

/-- In the absence of projective links the simultaneous kernels are normal
copies of the individual factors. -/
theorem sl2_axisLifts (hp : ∀ i, Surjective (coord G i))
    (hind : ∀ i j, i ≠ j → ¬ ProjectivelyLinked G i j) :
    AxisLifts (coord G) (axisKernel (coord G)) := by
  classical
  have ht : G = ⊤ := (goursat_kolchin_ribet_sl2 G hp).resolve_right
    (fun ⟨i, j, hij, h⟩ => hind i j hij h)
  have off : ∀ i j, i ≠ j → axisKernel (coord G) i ≤ (coord G j).ker :=
    fun i j hij => iInf_le_of_le j (iInf_le _ hij)
  refine ⟨fun i => inferInstance, fun i => ⟨?_, ?_⟩, off⟩
  · intro x y h
    apply Subtype.ext
    apply Subtype.ext
    funext j
    by_cases he : i = j
    · subst j
      exact h
    · exact (MonoidHom.mem_ker.mp (off i j he x.property)).trans
        (MonoidHom.mem_ker.mp (off i j he y.property)).symm
  · intro a
    let g : G := ⟨fun j => if i = j then a else 1, by rw [ht]; exact Subgroup.mem_top _⟩
    have hg : g ∈ axisKernel (coord G) i := by
      refine Subgroup.mem_iInf.mpr fun j => Subgroup.mem_iInf.mpr fun hij => ?_
      exact MonoidHom.mem_ker.mpr (ite_eq_right hij)
    exact ⟨⟨g, hg⟩, ite_eq_left rfl⟩

variable [IsAlgClosed E]

/-- The product criterion for a subdirect product with no projectively linked pair.
The axis groups are determined by the projections. -/
theorem goursat_kolchin_ribet_product_criterion
    (hp : ∀ i, Surjective (coord G i))
    (hind : ∀ i j, i ≠ j → ¬ ProjectivelyLinked G i j)
    (D : ι → Object E (SL2 E)) (X : Object E G) (hs : X.rep.IsIrreducible)
    (hss : ∀ i, IsSemisimpleModule E[axisKernel (coord G) i]
      (asModule (X.rep.comp (axisKernel (coord G) i).subtype)))
    (hd : ∀ i, (D i).rep.IsIrreducible) :
    let K := axisKernel (coord G)
    ((∀ i, Fixed (K i) X.rep) ∧
      ∀ l : List ι, l.Nodup → (product (axisObject (coord G) D) X l).rep.IsIrreducible) ∨
    ∃ i, ¬ Fixed (K i) X.rep ∧
      ∃ S : Subrepresentation (X.rep.comp (K i).subtype), S.toRepresentation.IsIrreducible ∧
        IsIsotypicOfType E[K i] (asModule (X.rep.comp (K i).subtype))
          S.toRepresentation.asModule ∧
        ∀ B : Object E G, Representation.Equiv (B.rep.comp (K i).subtype) S.toRepresentation →
          ¬ Fixed (K i) B.rep ∧ (multiplicity (K i) B.rep X.rep).IsIrreducible ∧
          Fixed (K i) (multiplicity (K i) B.rep X.rep) ∧
          Nonempty (X.rep.Equiv (B.rep.tprod (multiplicity (K i) B.rep X.rep))) :=
  sl2_axes_product_criterion (coord G) D _ X (sl2_axisLifts G hp hind) hs hss hd

end Paley.Arithmetic.ProductCriterion
