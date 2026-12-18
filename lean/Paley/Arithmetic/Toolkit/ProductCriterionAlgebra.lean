/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.RepresentationTheory.Semisimple
public import Mathlib.RingTheory.SimpleModule.Isotypic
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The product criterion in Appendix C

Burnside's theorem lets us extract each coefficient of a tensor by acting through
the group algebra of one axis. This proves both injectivity of evaluation and
simplicity of the product when the axis acts trivially on the incoming factor.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.Arithmetic.ProductCriterion

open Representation TensorProduct
open scoped MonoidAlgebra

universe u v
variable {E : Type u} [Field E] {G : Type v} [Group G]
variable {V W : Type u} [AddCommGroup V] [Module E V] [AddCommGroup W] [Module E W]
variable (H : Subgroup G) (B : Representation E G V) (A : Representation E G W)

/-- The multiplicity space of the restriction of B in A. -/
abbrev Mult := IntertwiningMap (B.comp H.subtype) (A.comp H.subtype)

/-- An axis acts trivially on a representation. -/
def Fixed : Prop := ∀ (h : H) (x : W), A h x = x

private theorem nontriv (D : Representation E G V) [D.IsIrreducible] : Nontrivial V :=
  IsSimpleModule.nontrivial E[G] D.asModule

private theorem whole [A.IsIrreducible] (S : Subrepresentation A)
    {x : W} (hx : x ∈ S) (hne : x ≠ 0) (y : W) : y ∈ S := by
  rcases eq_bot_or_eq_top S with h | h
  · subst S
    exact (hne hx).elim
  · subst S
    trivial

section Normal
variable [H.Normal]

private theorem slide (g : G) (h : H) (x : W) :
    A g (A h x) = A (MulAut.conjNormal g h : H) (A g x) := by
  rw [MulAut.conjNormal_apply, ← mul_apply_eq_comp, ← mul_apply_eq_comp,
    ← map_mul, ← map_mul, inv_mul_cancel_right]

/-- Conjugation on the space of axis intertwiners. -/
def multiplicity : Representation E G (Mult H B A) where
  toFun g :=
    { toFun := fun f =>
        { toLinearMap := B.linHom A g f.toLinearMap
          isIntertwining' := by
            intro h
            ext x
            change A g (f (B g⁻¹ (B h x))) = A h (A g (f (B g⁻¹ x)))
            rw [slide H B]
            change A g (f ((B.comp H.subtype) (MulAut.conjNormal g⁻¹ h) _)) = _
            rw [f.isIntertwining]
            change A g (A (MulAut.conjNormal g⁻¹ h : H) _) = _
            rw [slide H A, ← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]
            rfl }
      map_add' := fun f k => IntertwiningMap.ext (map_add (B.linHom A g) _ _)
      map_smul' := fun c f => IntertwiningMap.ext (map_smul (B.linHom A g) c _) }
  map_one' := by
    apply LinearMap.ext
    intro f
    exact IntertwiningMap.ext (show B.linHom A 1 f.toLinearMap = _ by rw [map_one]; rfl)
  map_mul' := by
    intro g k
    apply LinearMap.ext
    intro f
    exact IntertwiningMap.ext (show B.linHom A (g * k) f.toLinearMap = _ by rw [map_mul]; rfl)

/-- Formula for the action on a multiplicity vector. -/
theorem multiplicity_apply (g : G) (f : Mult H B A) (x : V) :
    multiplicity H B A g f x = A g (f (B g⁻¹ x)) := rfl

/-- The axis disappears from the multiplicity space. -/
theorem fixed_multiplicity : Fixed H (multiplicity H B A) := by
  intro h f
  apply DFunLike.ext
  intro x
  rw [multiplicity_apply]
  change A h (f ((B.comp H.subtype) h⁻¹ x)) = _
  rw [f.isIntertwining]
  exact A.self_inv_apply h _

/-- Equivariant evaluation on the tensor product. -/
def evaluation : IntertwiningMap (B.tprod (multiplicity H B A)) A where
  toLinearMap := TensorProduct.lift (IntertwiningMap.toLinearMapl _ _).flip
  isIntertwining' := by
    intro g
    apply TensorProduct.ext'
    intro x f
    change A g (f (B g⁻¹ (B g x))) = A g (f x)
    rw [B.inv_self_apply]

/-- Evaluation on pure tensors. -/
theorem evaluation_tmul (x : V) (f : Mult H B A) :
    evaluation H B A (x ⊗ₜ[E] f) = f x := rfl

end Normal

private def slice (l : V →ₗ[E] E) : V ⊗[E] W →ₗ[E] W :=
  (TensorProduct.lid E W).toLinearMap ∘ₗ l.rTensor W

private theorem slice_pure (l : V →ₗ[E] E) (x : V) (y : W) :
    slice l (x ⊗ₜ[E] y) = l x • y := by simp [slice]

private theorem slices_zero [FiniteDimensional E V] (z : V ⊗[E] W)
    (hz : ∀ l : V →ₗ[E] E, slice l z = 0) : z = 0 := by
  let b := Module.finBasis E V
  have expand (t : V ⊗[E] W) : ∑ i, b i ⊗ₜ[E] slice (b.coord i) t = t := by
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, tmul_add, Finset.sum_add_distrib, hx, hy]
    | tmul x y =>
      simp only [slice_pure, ← smul_tmul, ← sum_tmul, Module.Basis.coord_apply, b.sum_repr]
  simpa only [hz, tmul_zero, Finset.sum_const_zero] using (expand z).symm

private theorem pure_ne {x : V} {y : W} (hx : x ≠ 0) (hy : y ≠ 0) :
    x ⊗ₜ[E] y ≠ 0 := by
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one E hx
  intro h
  exact hy (by simpa [slice_pure, hl] using congrArg (slice l) h)

private theorem simple_of_whole [Nontrivial W]
    (hw : ∀ S : Subrepresentation A, ∀ x ∈ S, x ≠ (0 : W) → ∀ y : W, y ∈ S) :
    A.IsIrreducible := by
  have : Nontrivial (Subrepresentation A) := by
    obtain ⟨x, hx⟩ := exists_ne (0 : W)
    exact ⟨⊥, ⊤, fun h => hx (show x ∈ (⊥ : Subrepresentation A) by rw [h]; trivial)⟩
  refine ⟨fun S => ?_⟩
  by_cases h : S.toSubmodule = ⊥
  · exact Or.inl (Subrepresentation.toSubmodule_injective h)
  obtain ⟨x, hx, hn⟩ := S.toSubmodule.ne_bot_iff.mp h
  exact Or.inr (top_unique fun y _ => hw S x hx hn y)

section Burnside
variable [IsAlgClosed E] [FiniteDimensional E V] [IsIrreducible (B.comp H.subtype)]

private theorem extract (hA : Fixed H A) (S : Subrepresentation (B.tprod A))
    {z : V ⊗[E] W} (hz : z ∈ S) (l : V →ₗ[E] E) (b : V) :
    b ⊗ₜ[E] slice l z ∈ S := by
  let D : Representation E H V := B.comp H.subtype
  have : D.IsIrreducible := ‹IsIrreducible (B.comp H.subtype)›
  have surj := IsSimpleModule.lsmul_surjective_of_isAlgClosed
    (A := E[H]) (V := D.asModule) E
  obtain ⟨r, hr⟩ := surj (show V →ₗ[E] V from l.smulRight b)
  change D.asAlgebraHom r = l.smulRight b at hr
  have stable (a : E[H]) : (D.asAlgebraHom a).rTensor W z ∈ S := by
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp only [map_zero, LinearMap.rTensor_zero, LinearMap.zero_apply]
              exact S.toSubmodule.zero_mem
    | add a c ha hc =>
      rw [map_add, LinearMap.rTensor_add, LinearMap.add_apply]
      exact S.toSubmodule.add_mem ha hc
    | single h c =>
      have eq : A h = LinearMap.id := LinearMap.ext (hA h)
      have mem := S.apply_mem_toSubmodule (h : G) hz
      rw [tprod_apply, eq] at mem
      rw [asAlgebraHom_single, LinearMap.rTensor_smul, LinearMap.smul_apply]
      exact S.toSubmodule.smul_mem c mem
  have eq : (l.smulRight b).rTensor W z = b ⊗ₜ[E] slice l z := by
    clear stable hz
    induction z using TensorProduct.inductionOn with
    | tmul x y => simp [slice_pure, smul_tmul]
    | add x y hx hy => rw [map_add, map_add, tmul_add, hx, hy]
  rw [← eq, ← hr]
  exact stable r

/-- Tensoring a simple incoming representation with an irreducible axis type
preserves simplicity if that axis acts trivially on the incoming representation. -/
theorem simple_tensor [A.IsIrreducible] (hA : Fixed H A) :
    (B.tprod A).IsIrreducible := by
  have := nontriv (B.comp H.subtype)
  have := nontriv A
  obtain ⟨b, hb⟩ := exists_ne (0 : V)
  obtain ⟨a, ha⟩ := exists_ne (0 : W)
  have : Nontrivial (V ⊗[E] W) := ⟨_, _, pure_ne (E := E) hb ha⟩
  apply simple_of_whole
  intro S z hz hn t
  let T : Subrepresentation A :=
    { toSubmodule :=
        { carrier := {y | ∀ x : V, x ⊗ₜ[E] y ∈ S}
          zero_mem' := fun x => by rw [tmul_zero]; exact S.toSubmodule.zero_mem
          add_mem' := fun hy hw x => by rw [tmul_add]; exact S.toSubmodule.add_mem (hy x) (hw x)
          smul_mem' := fun c _ hy x => by
            rw [tmul_smul]; exact S.toSubmodule.smul_mem c (hy x) }
      apply_mem_toSubmodule := fun g _ hy x => by
        have h := S.apply_mem_toSubmodule g (hy (B g⁻¹ x))
        rw [tprod_apply, map_tmul, B.self_inv_apply] at h
        exact h }
  obtain ⟨l, hl⟩ := not_forall.mp (mt (slices_zero z) hn)
  induction t using TensorProduct.inductionOn with
  | tmul x y => exact (show ∀ x : V, x ⊗ₜ[E] y ∈ S from
      whole A T (extract H B A hA S hz l) hl y) x
  | add x y hx hy => exact S.toSubmodule.add_mem hx hy

variable [H.Normal]

/-- No simplicity assumption on the target is needed for injectivity. -/
theorem evaluation_injective : Function.Injective (evaluation H B A) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  apply slices_zero
  intro l
  apply DFunLike.ext
  intro b
  exact extract H B _ (fixed_multiplicity H B A) (evaluation H B A).ker hz l b

end Burnside

private theorem right_simple [Nontrivial V] [Nontrivial W] [(B.tprod A).IsIrreducible] :
    A.IsIrreducible := by
  apply simple_of_whole
  intro S x hx hn y
  obtain ⟨b, hb⟩ := exists_ne (0 : V)
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one E hb
  let T : Subrepresentation (B.tprod A) :=
    { toSubmodule := ⨅ k : V →ₗ[E] E, S.toSubmodule.comap (slice k)
      apply_mem_toSubmodule := by
        intro g z hz
        apply (Submodule.mem_iInf _).mpr
        intro k
        have eq (t : V ⊗[E] W) :
            slice k (B.tprod A g t) = A g (slice (k ∘ₗ B g) t) := by
          induction t using TensorProduct.inductionOn with
          | tmul v w => simp [tprod_apply, slice_pure]
          | add v w hv hw => simp only [map_add, hv, hw]
        change slice k _ ∈ S.toSubmodule
        rw [eq]
        exact S.apply_mem_toSubmodule g ((Submodule.mem_iInf _).mp hz (k ∘ₗ B g)) }
  have ht : b ⊗ₜ[E] x ∈ T := by
    apply (Submodule.mem_iInf _).mpr
    intro k
    change slice k _ ∈ S.toSubmodule
    rw [slice_pure]
    exact S.toSubmodule.smul_mem _ hx
  have mem : slice l (b ⊗ₜ[E] y) ∈ S.toSubmodule :=
    (Submodule.mem_iInf _).mp (whole _ T ht (pure_ne hb hn) (b ⊗ₜ[E] y)) l
  rwa [slice_pure, hl, one_smul] at mem

section Factor
variable [H.Normal] [IsAlgClosed E] [FiniteDimensional E V]
  [IsIrreducible (B.comp H.subtype)]

/-- Evaluation is an isomorphism as soon as the type occurs in a simple target. -/
theorem evaluation_bijective [A.IsIrreducible] (occ : ∃ f : Mult H B A, f ≠ 0) :
    Function.Bijective (evaluation H B A) := by
  refine ⟨evaluation_injective H B A, (IsIrreducible.surjective_or_eq_zero _).resolve_right ?_⟩
  obtain ⟨f, hf⟩ := occ
  intro h
  apply hf
  apply DFunLike.ext
  intro x
  rw [← evaluation_tmul H B A, h]
  rfl

/-- Canonical factorization, with evaluation as its forward map. -/
def factor [A.IsIrreducible] (occ : ∃ f : Mult H B A, f ≠ 0) :
    (B.tprod (multiplicity H B A)).Equiv A :=
  (evaluation H B A).ofBijective (evaluation_bijective H B A occ)

/-- The cofactor is simple and the chosen axis acts trivially on it. -/
theorem simple_multiplicity [A.IsIrreducible] (occ : ∃ f : Mult H B A, f ≠ 0) :
    (multiplicity H B A).IsIrreducible ∧ Fixed H (multiplicity H B A) := by
  have : (B.tprod (multiplicity H B A)).IsIrreducible := by
    rw [irreducible_iff_isSimpleModule_asModule]
    let f := IntertwiningMap.equivLinearMapAsModule _ _ (evaluation H B A)
    exact (f.isSimpleModule_iff_of_bijective (evaluation_bijective H B A occ)).mpr inferInstance
  have := nontriv (B.comp H.subtype)
  obtain ⟨f, hf⟩ := occ
  have : Nontrivial (Mult H B A) := ⟨f, 0, hf⟩
  exact ⟨right_simple B _, fixed_multiplicity H B A⟩

omit [IsAlgClosed E] [FiniteDimensional E V] [IsIrreducible (B.comp H.subtype)] in
/-- Insert a vector as the second tensor factor. -/
def insert (hA : Fixed H A) : IntertwiningMap A (multiplicity H B (B.tprod A)) where
  toLinearMap :=
    { toFun := fun y =>
        { toLinearMap := (TensorProduct.mk E V W).flip y
          isIntertwining' := by
            intro h
            ext x
            change B h x ⊗ₜ[E] y = B h x ⊗ₜ[E] A h y
            rw [hA] }
      map_add' := fun y z => IntertwiningMap.ext (map_add (TensorProduct.mk E V W).flip y z)
      map_smul' := fun c y => IntertwiningMap.ext (map_smul (TensorProduct.mk E V W).flip c y) }
  isIntertwining' := by
    intro g
    ext y x
    change x ⊗ₜ[E] A g y = B g (B g⁻¹ x) ⊗ₜ[E] A g y
    rw [B.self_inv_apply]

/-- Recover the incoming simple representation from the product. -/
theorem insert_bijective [A.IsIrreducible] (hA : Fixed H A) :
    Function.Bijective (insert H B A hA) := by
  have := simple_tensor H B A hA
  have := nontriv (B.comp H.subtype)
  have := nontriv A
  obtain ⟨b, hb⟩ := exists_ne (0 : V)
  obtain ⟨a, ha⟩ := exists_ne (0 : W)
  have hn : insert H B A hA a ≠ 0 := by
    intro h
    exact pure_ne (E := E) hb ha (DFunLike.congr_fun h b)
  have := (simple_multiplicity H B (B.tprod A) ⟨_, hn⟩).1
  exact ((IsIrreducible.bijective_or_eq_zero _).resolve_right
    fun h => hn (DFunLike.congr_fun h a))

/-- The canonical isomorphism with the multiplicity space. -/
def recover [A.IsIrreducible] (hA : Fixed H A) :
    A.Equiv (multiplicity H B (B.tprod A)) :=
  (insert H B A hA).ofBijective (insert_bijective H B A hA)

end Factor

section Types
variable [H.Normal]

/-- Every conjugation on H induced by G is inner. -/
def Inner : Prop := ∀ g : G, ∃ k : H, ∀ h : H, MulAut.conjNormal g h = k * h * k⁻¹

/-- The type of D is unchanged under conjugation by G. -/
def InvariantType (D : Representation E H V) : Prop :=
  ∀ g : G, ∃ e : V ≃ₗ[E] V, ∀ h : H, ∀ x : V,
    e (D h x) = D (MulAut.conjNormal g h) (e x)

/-- An inner action fixes every type, even before imposing simplicity. -/
theorem invariant_of_inner (hi : Inner H) (D : Representation E H V) : InvariantType H D := by
  intro g
  obtain ⟨k, hk⟩ := hi g
  refine ⟨{ D k with invFun := D k⁻¹, left_inv := D.inv_self_apply k,
                      right_inv := D.self_inv_apply k }, ?_⟩
  intro h x
  change D k (D h x) = D _ (D k x)
  rw [hk, ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul,
    inv_mul_cancel_right]

/-- The translates of any copy of an invariant simple type span the simple target.
Thus every simple submodule of the restriction is isomorphic to that type. -/
theorem isotypic_of_occurs [A.IsIrreducible] (D : Representation E H V)
    [D.IsIrreducible] (hi : InvariantType H D)
    (f : IntertwiningMap D (A.comp H.subtype)) (hf : f ≠ 0) :
    IsIsotypicOfType E[H] (asModule (A.comp H.subtype)) D.asModule := by
  let R : Representation E H W := A.comp H.subtype
  let P := isotypicComponent E[H] R.asModule D.asModule
  let Q := (Subrepresentation.ofSubmodule' (ρ := R) P).toSubmodule
  have inj := (IsIrreducible.injective_or_eq_zero f).resolve_right hf
  have mem (g : G) (x : V) : A g (f x) ∈ Q := by
    obtain ⟨e, he⟩ := hi g⁻¹
    let t : IntertwiningMap D R :=
      { toLinearMap := A g ∘ₗ f.toLinearMap ∘ₗ e.toLinearMap
        isIntertwining' := by
          intro h
          ext y
          change A g (f (e (D h y))) = A h (A g (f (e y)))
          rw [he, f.isIntertwining]
          change A g (A (MulAut.conjNormal g⁻¹ h : H) _) = _
          rw [slide H A, ← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]
          rfl }
    let u := IntertwiningMap.equivLinearMapAsModule D R t
    have hu : Function.Injective u :=
      (Function.LeftInverse.injective (A.inv_self_apply g)).comp (inj.comp e.injective)
    have le : LinearMap.range u ≤ P :=
      le_sSup (s := {m : Submodule E[H] R.asModule | Nonempty (m ≃ₗ[E[H]] D.asModule)})
        ⟨(LinearEquiv.ofInjective u hu).symm⟩
    apply le
    refine ⟨e.symm x, ?_⟩
    change A g (f (e (e.symm x))) = A g (f x)
    rw [e.apply_symm_apply]
  have := nontriv D
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  have hfx : (f x : A.asModule) ≠ 0 := fun h => hx (inj (h.trans (map_zero f).symm))
  apply IsIsotypicOfType.of_isotypicComponent_eq_top
  apply top_unique
  intro y _
  have gen := IsSimpleModule.toSpanSingleton_surjective (M := A.asModule) E[G] hfx
  obtain ⟨r, hr⟩ := gen (A.asModuleEquiv.symm y)
  change y ∈ Q
  change A.asAlgebraHom r (f x) = (y : W) at hr
  rw [← hr]
  clear hr
  change A.asAlgebraHom r (f x) ∈ Q
  induction r using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero, LinearMap.zero_apply]; exact Q.zero_mem
  | add a b ha hb => rw [map_add, LinearMap.add_apply]; exact Q.add_mem ha hb
  | single g c =>
    rw [asAlgebraHom_single, LinearMap.smul_apply]
    exact Q.smul_mem _ (mem g x)

/-- The clean hypothesis only concerns the irreducible constituents of the restriction. -/
def StableTypes : Prop :=
  ∀ S : Subrepresentation (A.comp H.subtype), S.toRepresentation.IsIrreducible →
    InvariantType H S.toRepresentation

/-- A simple constituent exists and determines the entire restricted type. -/
theorem unique_type [A.IsIrreducible] (hi : StableTypes H A)
    [IsSemisimpleModule E[H] (asModule (A.comp H.subtype))] :
    ∃ S : Subrepresentation (A.comp H.subtype), S.toRepresentation.IsIrreducible ∧
      IsIsotypicOfType E[H] (asModule (A.comp H.subtype)) S.toRepresentation.asModule := by
  let R : Representation E H W := A.comp H.subtype
  have nt := nontriv A
  have : Nontrivial R.asModule := nt
  obtain ⟨N, hN⟩ := IsAtomic.exists_atom (Submodule E[H] R.asModule)
  have := isSimpleModule_iff_isAtom.mpr hN
  let S := Subrepresentation.ofSubmodule' (ρ := R) N
  let f : IntertwiningMap S.toRepresentation R :=
    { toLinearMap := S.toSubmodule.subtype
      isIntertwining' := fun _ => rfl }
  let t := IntertwiningMap.equivLinearMapAsModule _ _ f
  let u : S.toRepresentation.asModule →ₗ[E[H]] N :=
    t.codRestrict N (fun x => x.property)
  have hs : S.toRepresentation.IsIrreducible := by
    rw [irreducible_iff_isSimpleModule_asModule]
    exact (u.isSimpleModule_iff_of_bijective
      ⟨fun _ _ h => Subtype.ext (congrArg Subtype.val h), fun y => ⟨⟨y.val, y.property⟩, rfl⟩⟩).mpr
      inferInstance
  refine ⟨S, hs, isotypic_of_occurs H A _ (hi S hs) f ?_⟩
  have := nontriv S.toRepresentation
  obtain ⟨x, hx⟩ := exists_ne (0 : S.toSubmodule)
  intro h
  exact hx (Subtype.ext (DFunLike.congr_fun h x))

end Types

/-- A finite-dimensional representation with its carrier, for products of varying length. -/
structure Object (E : Type u) (G : Type v) [Field E] [Group G] where
  /-- Underlying vector space. -/
  space : Type u
  [add : AddCommGroup space]
  [mod : Module E space]
  [finite : FiniteDimensional E space]
  /-- Group action. -/
  rep : Representation E G space

attribute [instance] Object.add Object.mod Object.finite

variable {ι : Type*} (K : ι → Subgroup G) (F : ι → Object E G) (X : Object E G)

/-- The right-associated tensor product with X at the end. -/
def product : List ι → Object E G
  | [] => X
  | i :: l => { space := (F i).space ⊗[E] (product l).space
                rep := (F i).rep.tprod (product l).rep }

private theorem fixed_product (l : List ι) (hx : Fixed H X.rep)
    (hf : ∀ i ∈ l, Fixed H (F i).rep) : Fixed H (product F X l).rep := by
  induction l with
  | nil => exact hx
  | cons i l ih =>
    have hi := hf i List.mem_cons_self
    have ht := ih (fun j hj => hf j (List.mem_cons_of_mem _ hj))
    change Fixed H ((F i).rep.tprod (product F X l).rep)
    intro h z
    induction z using TensorProduct.inductionOn with
    | tmul x y => rw [tprod_apply, map_tmul, hi, ht]
    | add x y h₁ h₂ => rw [map_add, h₁, h₂]

variable [IsAlgClosed E]

/-- Arbitrary ordered partial products are simple, including the empty and full products. -/
theorem simple_products (hs : X.rep.IsIrreducible)
    (hf : ∀ i, IsIrreducible ((F i).rep.comp (K i).subtype))
    (hoff : ∀ i j, i ≠ j → Fixed (K i) (F j).rep)
    (hx : ∀ i, Fixed (K i) X.rep) (l : List ι) (hl : l.Nodup) :
    (product F X l).rep.IsIrreducible := by
  induction l with
  | nil => exact hs
  | cons i l ih =>
    obtain ⟨hn, hd⟩ := List.nodup_cons.mp hl
    have := ih hd
    have := hf i
    exact simple_tensor (K i) (F i).rep (product F X l).rep
      (fixed_product (K i) F X l (hx i) fun j hj => hoff i j (by rintro rfl; exact hn hj))

/-- If the axis acts nontrivially, an extension of a constituent gives a
nontrivial factor. Its multiplicity space is the required simple cofactor. -/
theorem split_extension [H.Normal] [A.IsIrreducible] [FiniteDimensional E V]
    (hn : ¬ Fixed H A) (S : Subrepresentation (A.comp H.subtype))
    (hs : S.toRepresentation.IsIrreducible)
    (e : Representation.Equiv (B.comp H.subtype) S.toRepresentation) :
    ¬ Fixed H B ∧ (multiplicity H B A).IsIrreducible ∧ Fixed H (multiplicity H B A) ∧
      Nonempty (A.Equiv (B.tprod (multiplicity H B A))) := by
  have hb : IsIrreducible (B.comp H.subtype) := by
    rw [irreducible_iff_isSimpleModule_asModule]
    let t := IntertwiningMap.equivLinearMapAsModule _ _ e.toIntertwiningMap
    exact (t.isSimpleModule_iff_of_bijective e.bijective).mpr inferInstance
  let inc : IntertwiningMap S.toRepresentation (A.comp H.subtype) :=
    { toLinearMap := S.toSubmodule.subtype
      isIntertwining' := fun _ => rfl }
  have occ : ∃ f : Mult H B A, f ≠ 0 := by
    refine ⟨inc.comp e.toIntertwiningMap, ?_⟩
    have := nontriv (B.comp H.subtype)
    obtain ⟨x, hx⟩ := exists_ne (0 : V)
    intro he
    apply hx
    apply e.injective
    rw [map_zero]
    exact Subtype.ext (DFunLike.congr_fun he x)
  obtain ⟨hm, ht⟩ := simple_multiplicity H B A occ
  refine ⟨?_, hm, ht, ⟨(factor H B A occ).symm⟩⟩
  intro h
  apply hn
  intro k y
  obtain ⟨z, rfl⟩ := (evaluation_bijective H B A occ).2 y
  rw [← IntertwiningMap.isIntertwining]
  apply congrArg
  induction z using TensorProduct.inductionOn with
  | tmul x f => rw [tprod_apply, map_tmul, h, ht]
  | add x y hx hy => rw [map_add, hx, hy]

/-- Appendix C product criterion. In the second case the selected type is unique
up to isomorphism, and any extension of it splits off by evaluation. -/
theorem product_criterion [∀ i, (K i).Normal] (hs : X.rep.IsIrreducible)
    (hi : ∀ i, Inner (K i))
    (hss : ∀ i, IsSemisimpleModule E[K i] (asModule (X.rep.comp (K i).subtype)))
    (hf : ∀ i, IsIrreducible ((F i).rep.comp (K i).subtype))
    (hoff : ∀ i j, i ≠ j → Fixed (K i) (F j).rep) :
    ((∀ i, Fixed (K i) X.rep) ∧
      ∀ l : List ι, l.Nodup → (product F X l).rep.IsIrreducible) ∨
    ∃ i, ¬ Fixed (K i) X.rep ∧
      ∃ S : Subrepresentation (X.rep.comp (K i).subtype), S.toRepresentation.IsIrreducible ∧
        IsIsotypicOfType E[K i] (asModule (X.rep.comp (K i).subtype))
          S.toRepresentation.asModule ∧
        ∀ D : Object E G, Representation.Equiv (D.rep.comp (K i).subtype) S.toRepresentation →
          ¬ Fixed (K i) D.rep ∧ (multiplicity (K i) D.rep X.rep).IsIrreducible ∧
          Fixed (K i) (multiplicity (K i) D.rep X.rep) ∧
          Nonempty (X.rep.Equiv (D.rep.tprod (multiplicity (K i) D.rep X.rep))) := by
  by_cases h : ∀ i, Fixed (K i) X.rep
  · exact Or.inl ⟨h, simple_products K F X hs hf hoff h⟩
  obtain ⟨i, hn⟩ := not_forall.mp h
  have := hss i
  obtain ⟨S, hS, ht⟩ := unique_type (K i) X.rep
    (fun T _ => invariant_of_inner _ (hi i) T.toRepresentation)
  exact Or.inr ⟨i, hn, S, hS, ht, fun D e => split_extension _ D.rep X.rep hn S hS e⟩

end Paley.Arithmetic.ProductCriterion
