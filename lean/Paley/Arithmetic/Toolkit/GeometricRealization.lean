/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.Toolkit.WeilSheafMonodromyRecord
public import Paley.Arithmetic.Toolkit.ProductCriterionAlgebra
public import Paley.Arithmetic.Toolkit.UnipotentClebschGordan
public import Paley.Arithmetic.Toolkit.MiddleConvolutionAlgebra
public import Paley.Arithmetic.Toolkit.MellinConvolutionAlgebra
public import Paley.FreeProb.Rows7To12FromOpenWordCascade
import all Paley.Arithmetic.NecklaceKatzSealing
import all Paley.Arithmetic.MellinModTwoEuler
import all Paley.Arithmetic.Toolkit.ColumnObstructionAndTranslatedKernels
import all Paley.Arithmetic.Toolkit.WeilSheafMonodromyRecord
import all Paley.Arithmetic.Toolkit.MovingBettiControl

/-!
# Geometric comparisons for the open word argument

Tensor inertia, the two Mellin rules and the local middle convolution charts
give the corresponding record operations.
The product criterion leaves a geometric comparison and a test on incoming factors.
We also transfer Euler characteristics by integral congruences and construct
the initial columns for a fixed mask.

The uniform bound is conditional.
One route to the endpoint models uses a tree of realizable variations,
local comparisons along the path and bounds on the initial data and errors.
Neither the existence of these variations nor a tame Euler theorem for
arbitrary lisse sheaves is assumed by the local algebra.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.Arithmetic.AppendixAWeil

open AlgebraicGeometry CategoryTheory WeilSheaf
open scoped ProEtale
open MonodromyRecord StabilizerStripping AppendixACofactor AppendixAAdmissible
open AppendixAPermTransport AppendixAUnified AppendixASheaf AppendixAGeomChain
open AppendixAColumnL2 AppendixAL2 LegendreSheaf
open NecklaceMC NecklaceLocalFourier NecklaceSealing NecklaceTwistedOrigin
open TameCurveBound MellinModTwoEuler

local notation "E" => PadicAlgCl 2

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
  {S : Finset K} {F G : WeilSheaf K 2 (puncturedAffineLine K S)}
  {u v : MonodromyRecord}

section Jordan

open Module UnipotentCG

variable {k : ℕ}

private theorem shift_inj (f : End E (V E k)) (hc : Commute (N E k) f)
    (hh : ∀ x, N E k x = 0 → f x = 0 → x = 0) : Function.Injective f := by
  suffices ∀ n : ℕ, ∀ x, (N E k ^ n) x = 0 → f x = 0 → x = 0 by
    intro x y h
    apply sub_eq_zero.mp
    refine this k _ ?_ (by rw [map_sub, h, sub_self])
    ext i
    rw [shift_pow, dite_eq_right (by omega)]
    rfl
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro x hx hf
    rw [pow_succ, mul_apply_eq_comp] at hx
    exact hh x (ih _ hx (by rw [← mul_apply_eq_comp, ← hc.eq, mul_apply_eq_comp, hf,
      map_zero])) hf

private theorem fixed_power (x : V E k) (hx : N E k x = 0) (m : ℕ) :
    (T E k ^ m) x = x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, T, LinearMap.add_apply, hx, add_zero]
    rfl

open Classical in
private theorem block_kernel (c b : E) (hb : b ≠ 0) (m n : ℕ) (hm : 0 < m) :
    LinearMap.ker ((((c • T E k) ^ m) - b • 1) ^ n) =
      LinearMap.ker (N E k ^ (if c ^ m = b then n else 0)) := by
  have ht : Commute (N E k) (T E k) :=
    (Commute.one_right _).add_right (Commute.refl _)
  rw [smul_pow]
  split
  next he =>
    let g := ∑ i ∈ Finset.range m, T E k ^ i
    have hg : Commute (N E k) g :=
      Commute.sum_right _ _ _ fun i _ ↦ ht.pow_right i
    have hi : Function.Injective g := by
      apply shift_inj g hg
      intro x hx h
      have eq : g x = (m : E) • x := by
        ext i
        simp [g, LinearMap.sum_apply, fixed_power x hx, Pi.smul_apply]
      rw [eq] at h
      exact (smul_eq_zero.mp h).resolve_left (by exact_mod_cast hm.ne')
    have hprod : g * N E k = T E k ^ m - 1 := by
      have h := geom_sum_mul (T E k) m
      rwa [show T E k - 1 = N E k by rw [T, add_sub_cancel_left]] at h
    have ef : c ^ m • T E k ^ m - b • (1 : End E (V E k)) = b • (g * N E k) := by
      rw [he, hprod, smul_sub]
    rw [ef, smul_pow, hg.symm.mul_pow]
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.smul_apply, mul_apply_eq_comp,
      smul_eq_zero, or_iff_right (pow_ne_zero _ hb)]
    rw [pow_apply_eq_iterate]
    exact (hi.iterate n).eq_iff' (by simp)
  next he =>
    have hi : Function.Injective (c ^ m • T E k ^ m - b • (1 : End E (V E k))) := by
      apply shift_inj _ (((ht.pow_right m).smul_right _).sub_right
        ((Commute.one_right _).smul_right _))
      intro x hx h
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
        fixed_power x hx, ← sub_smul] at h
      exact (smul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr he)
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker, pow_zero, one_apply_eq_self]
    rw [pow_apply_eq_iterate]
    exact (hi.iterate n).eq_iff' (by simp)


private theorem shift_dim (k r : ℕ) :
    finrank E (LinearMap.ker (N E k ^ r)) = min r k := by
  let f : V E (min r k) →ₗ[E] V E k :=
    { toFun := fun x i ↦ if h : i.val < r then x ⟨_, lt_min h i.isLt⟩ else 0
      map_add' := by intros; ext; simp; split <;> simp
      map_smul' := by intros; ext; simp }
  have hf : Function.Injective f := by
    intro x y h
    funext i
    have hi := lt_min_iff.mp i.isLt
    simpa [f, hi.1] using congrFun h ⟨i.val, hi.2⟩
  have eq : LinearMap.ker (N E k ^ r) = LinearMap.range f := by
    ext z
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro h
      refine ⟨fun j ↦ z ⟨j.val, (lt_min_iff.mp j.isLt).2⟩, ?_⟩
      funext i
      simp only [f, LinearMap.coe_mk, AddHom.coe_mk]
      split
      · rfl
      · have g := congrFun h ⟨i.val - r, by omega⟩
        rw [shift_pow, dite_eq_left (by simp; omega)] at g
        symm
        convert g using 2
        exact Fin.ext (by simp; omega)
    · rintro ⟨x, rfl⟩
      funext i
      rw [shift_pow]
      split <;> simp [f]
  rw [eq, LinearMap.finrank_range_of_inj hf]
  simp [V]

variable {I : Type} [Fintype I] {M : Type*} [AddCommGroup M] [Module E M]

private theorem diagonal_dim (l : I → ℕ) (e : M ≃ₗ[E] ((a : I) → V E (l a)))
    (D : End E M) (f : ∀ a, End E (V E (l a)))
    (h : ∀ x a, e (D x) a = f a (e x a)) :
    finrank E (LinearMap.ker D) = ∑ a, finrank E (LinearMap.ker (f a)) := by
  let g : LinearMap.ker D →ₗ[E] ((a : I) → LinearMap.ker (f a)) :=
    { toFun := fun x a ↦ ⟨e x.val a, by
        rw [LinearMap.mem_ker, ← h, LinearMap.mem_ker.mp x.property, map_zero]
        rfl⟩
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  have hg : Function.Bijective g := by
    constructor
    · intro x y hxy
      apply Subtype.ext
      apply e.injective
      funext a
      exact congrArg Subtype.val (congrFun hxy a)
    intro y
    obtain ⟨x, hx⟩ := e.surjective (fun a ↦ (y a).val)
    have hD : D x = 0 := by
      apply e.injective
      funext a
      rw [h, hx, map_zero]
      exact (y a).property
    refine ⟨⟨x, hD⟩, ?_⟩
    funext a
    exact Subtype.ext (congrFun hx a)
  rw [(LinearEquiv.ofBijective g hg).finrank_eq, finrank_pi_fintype]

private theorem coord_pow (D : End E M) (f : End E (V E k)) (e : M →ₗ[E] V E k)
    (h : ∀ x, e (D x) = f (e x)) (n : ℕ) (x : M) : e ((D ^ n) x) = (f ^ n) (e x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', pow_succ' f, mul_apply_eq_comp, mul_apply_eq_comp, h, ih]

open Classical in
/-- Nullities at a scalar after any positive power of the tame generator.
Taking a power which kills all characters counts the pooled sector too. -/
theorem split_nullity (l : I → ℕ) (c : I → E) (A : End E M)
    (e : M ≃ₗ[E] ((a : I) → V E (l a)))
    (h : ∀ x a, e (A x) a = c a • T E _ (e x a))
    (b : E) (hb : b ≠ 0) (m n : ℕ) (hm : 0 < m) :
    finrank E (LinearMap.ker ((A ^ m - b • 1) ^ n)) =
      ∑ a, if c a ^ m = b then min n (l a) else 0 := by
  let f (a : I) := (((c a • T E (l a)) ^ m) - b • 1) ^ n
  rw [diagonal_dim l e _ f]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    unfold f
    rw [ block_kernel _ _ hb _ _ hm, shift_dim]
    split <;> simp
  intro x a
  let g := (LinearMap.proj a).comp e.toLinearMap
  have hp := coord_pow A (c a • T E (l a)) g (fun z ↦ h z a) m
  refine coord_pow _ _ g ?_ n x
  intro z
  rw [LinearMap.sub_apply, map_sub, hp, LinearMap.smul_apply, one_apply_eq_self,
    map_smul, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self]

end Jordan

section Tensor

open Module UnipotentCG TensorProduct

private theorem split_samples {I : Type} [Fintype I] (i : Fin 3) (A : LocalOperator)
    (l : I → ℕ) (c : I → E) (e : A.space ≃ₗ[E] ((a : I) → V E (l a + 1)))
    (h : ∀ x a, e (A.action x) a = c a • T E _ (e x a))
    (hm : 0 < A.exponent) (hc : ∀ a, c a ^ A.exponent = 1) (s : Fin 3) (n : ℕ) :
    (A.nullity s n : ℤ) = ∑ a, sample i s n (.block i (UnipotentCG.sector (c a)) (l a)) := by
  classical
  have hn : (-1 : E) ≠ 1 := by norm_num
  have h₀ (x : E) : UnipotentCG.sector x = 0 ↔ x = 1 := by
    unfold UnipotentCG.sector
    split_ifs <;> grind
  have h₁ (x : E) : UnipotentCG.sector x = 1 ↔ x = -1 := by
    unfold UnipotentCG.sector
    split_ifs <;> grind
  have hh (b : E) (hb : b ≠ 0) (m : ℕ) (hp : 0 < m)
      (he : A.probe s = A.action ^ m - b • 1) :
      (A.nullity s n : ℤ) = ∑ a, ((if c a ^ m = b then min n (l a + 1) else 0 : ℕ) : ℤ) := by
    rw [LocalOperator.nullity, he, split_nullity (fun a ↦ l a + 1) c A.action e h b hb m n hp,
      Nat.cast_sum]
  fin_cases s
  · rw [hh 1 one_ne_zero 1 (by decide) (by rw [pow_one, one_smul]; rfl)]
    simp [sample, truncation, h₀, apply_ite Nat.cast]
  · rw [hh (-1) (by simp) 1 (by decide) (by
      rw [pow_one, neg_smul, one_smul, sub_neg_eq_add]
      rfl)]
    simp [sample, truncation, h₁, apply_ite Nat.cast]
  · rw [hh 1 one_ne_zero _ hm (by rw [one_smul]; rfl)]
    simp [sample, truncation, hc]

section Generator

open Scheme Scheme.FiniteEtale ProEtale WeilGroup

local notation "U" => puncturedAffineLine K S
local notation "J" => puncturedAffineLineIncl K S

def TameAction {V : ModuleCat.{1} E} {H : Type*} [Group H]
    (ρ : Representation E H V) (I : Subgroup H) (p r : ℕ) (A : LocalOperator) : Prop :=
  ∃ (g : I) (m : ℕ), (0 < m ∧ Nat.Coprime p m ∧ Even m) ∧
    A = ⟨V, ρ g, m⟩ ∧ ∀ x : I,
      ρ x ∈ Algebra.adjoin E ({ρ g} : Set (Module.End E V)) ∧
        ∃ b : ℕ, (ρ x - ρ g ^ b) ^ (r + 1) = 0

/-- A choice of tame generator in the geometric representation. This has
no nullity, block count or eventual rank condition. -/
def GeneratorAt (hf : F.IsLisse) (i : Fin 3) (A : LocalOperator) : Prop := by
  let C := ProjectiveLine (Spec (.of K))
  let p := C ↘ Spec (.of K)
  let q := U ↘ Spec (.of K)
  have : GeometricallyConnected p := GeometricallyConnected.of_geometricallyIrreducible _
  have : ConnectedSpace C := GeometricallyConnected.connectedSpace_of_subsingleton p
  have : IsCurve p :=
    { krullDim_le_one := by
        exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension p 1 }
  have : IsCurve q :=
    { krullDim_le_one := by
        exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension q 1 }
  have : ConnectedSpace U := GeometricallyConnected.connectedSpace_of_subsingleton q
  have : Smooth p := SmoothOfRelativeDimension.smooth 1 _
  have : Smooth q.geometricFiberToAlgebraicClosure :=
    MorphismProperty.of_isPullback (P := @Smooth) (IsPullback.of_hasPullback _ _)
      (SmoothOfRelativeDimension.smooth 1 q)
  have := IsRegular.of_smooth q.geometricFiberToAlgebraicClosure
  have : IrreducibleSpace (U ↘ Spec (.of K)).geometricFiber :=
    (puncturedDatum S F hf).irreducibleSpace_geometricFiber
  have : ConnectedSpace (U ↘ Spec (.of K)).geometricFiber := inferInstance
  let j := J ≫ chart K
  exact ∃ (hx : mark K i ∉ Set.range j.base) (s : Spec (.of (AlgebraicClosure K)) ⟶ U)
    (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
    (_ : CompactSpace G) (_ : ∀ P, MulAction G ((fiber s).obj P))
    (_ : PreGaloisCategory.IsFundamentalGroup (fiber s) G)
    (B : BasePointData (ofFundamentalGroup q s G)),
    TameAction (fundamentalRep (universalLisseMonodromy 2 q.geometricFiber K)
      B.weilMonodromyData F hf) (boundaryInertia (p := p) (pU := q) j s G ⟨mark K i, hx⟩)
      (ringChar K) (genericRank F) A

private theorem saturated (i : Fin 3) (h : u.Nonnegative) (n : ℕ) (hn : rk u i ≤ n) :
    u.eval (sample i 2 n) = rk u i := by
  induction h with
  | zero => rfl
  | @cons x r hr ih =>
    have hpos (a : Atom) : 0 ≤ rankTest i a := by
      cases a <;> simp [rankTest]
      split <;> omega
    have hp : 0 ≤ rk r i := eval_nonneg hr hpos
    have hc := hpos x
    change rankTest i x + rk r i ≤ _ at hn
    rw [eval_add, eval_unit, ih (by omega)]
    change _ = rankTest i x + rk r i
    congr 1
    cases x with
    | defect => rfl
    | block m c k =>
      by_cases he : m = i
      · simp [rankTest, he] at hn
        simp [sample, truncation, rankTest, he, min_eq_right
          (show (k : ℤ) + 1 ≤ n by omega)]
      simp [sample, truncation, rankTest, he]

omit [DecidableEq K] in
theorem GeneratorAt.inertia {i : Fin 3} {A : LocalOperator} {hf : F.IsLisse}
    (h : GeneratorAt hf i A) (hu : u.Nonnegative) (hr : rk u i = genericRank F)
    (hs : ∀ c n, u.eval (sample i c n) = A.nullity c n) : InertiaAt F hf i u A := by
  have he (n : ℕ) (hn : genericRank F ≤ n) : A.nullity 2 n = genericRank F := by
    apply Nat.cast_injective (R := ℤ)
    rw [← hs, saturated i hu n (by omega), hr]
  obtain ⟨x, s, G, g, t, a, b, f, p, B, y, m, hm, rfl, hI⟩ := h
  exact ⟨x, s, G, g, t, a, b, f, p, B, y, m, hm, rfl, hI, hs 0, hs 1, hs 2, he⟩

end Generator

/-- An inertia comparison before identifying any multiplicities. The underlying
operator is on the fundamental representation and its fixed spaces give the stalks. -/
def BoundaryOperator (hs : punctures K ⊆ S) (hf : F.IsLisse) (i : Fin 3)
    (A : LocalOperator) : Prop :=
  GeneratorAt hf i A ∧
    ∀ m, A.nullity (evenSign m i) 1 = markedRank (twist hs F m) i

private theorem head_sample (i : Fin 3) (m : Fin 4) :
    heads i (evenSign m i) = sample i (evenSign m i) 1 := by
  have he : evenSign m i ≠ 2 := by unfold evenSign; split <;> decide
  funext x
  cases x with
  | defect => rfl
  | block j s n =>
    simp [heads, sample, he, truncation]

private theorem ordinary_nonneg (h : u.Nonnegative) (d : ℕ) : (opOrdinary u d).Nonnegative := by
  induction h with
  | zero => exact .zero
  | cons x _ ih =>
    apply AppendixAPreparation.nonnegative_add (r := ordinaryRay d x) _ ih
    cases x with
    | defect =>
      change ((d : ℤ) • unit .defect).Nonnegative
      rw [show (d : ℤ) • unit .defect = AppendixAPreparation.natMul d (unit .defect) by
        ext; simp [AppendixAPreparation.eval_natMul]]
      exact AppendixAPreparation.nonnegative_natMul (AppendixAPreparation.nonnegative_unit _) _
    | block i c n =>
      have hh (f : ℕ → Atom) (m : ℕ) : (series (fun j ↦ unit (f j)) m).Nonnegative := by
        induction m with
        | zero => exact .zero
        | succ m hm =>
          exact AppendixAPreparation.nonnegative_add hm
            (AppendixAPreparation.nonnegative_unit _)
      exact hh (fun j ↦ .block i (if i = 2 ∧ d % 2 = 0 then flipSector c else c)
        (n + 1 - d + (d - (n + 1)) + 2 * j + 0)) (min (n + 1) d)

open LegendreSymPower

omit [DecidableEq K] in
theorem ordinary_lisse (hs : punctures K ⊆ S) (hf : F.IsLisse) (k : ℕ) :
    (ordinary hs k F).IsLisse :=
  by
    unfold ordinary restrictTensor
    exact IsLisse.tensorObj _ hf

/-- The Legendre symmetric power acts by the signed regular block in the
specified basis. The product comparison is conjugacy on the geometric stalk. -/
structure TensorInertia (h : SheafRecordData F u) (k : ℕ) where
  space : ModuleCat.{1} E
  data : LocalData E space
  extra : (data.defect : ℤ) = defect F
  exponent : Fin 3 → ℕ
  source : ∀ i, InertiaAt F h.lisse i u
    ⟨space, data.inertia i, exponent i⟩
  positive : ∀ i, 0 < exponent i
  kill : ∀ i a, (data.eigen i a : E) ^ exponent i = 1
  target : Fin 3 → LocalOperator
  boundary : ∀ i, BoundaryOperator h.marks (ordinary_lisse h.marks h.lisse k) i (target i)
  common : ∀ i, (target i).exponent = exponent i
  basis : ∀ i, (target i).space ≃ₗ[E] space ⊗[E] V E (k + 1)
  action : ∀ i x, basis i ((target i).action x) =
    TensorProduct.map (data.inertia i) (sign E i (k + 1) • T E (k + 1)) (basis i x)

variable {h : SheafRecordData F u} {k : ℕ}

private theorem tensor_source (D : TensorInertia h k) : u = D.data.record := by
  apply samples_ext
  · rw [h.extra_eq, ← D.extra]
    simp [LocalData.record, extra]
  intro i s n
  let A : LocalOperator := ⟨D.space, D.data.inertia i, D.exponent i⟩
  rw [(D.source i).read.2, split_samples i A (D.data.index i)
    (fun a ↦ D.data.eigen i a) (D.data.jordan i).basis
    (D.data.jordan i).action (D.positive i) (D.kill i)]
  simp [LocalData.record, sample, truncation, ite_and]

private theorem tensor_samples (D : TensorInertia h k) (i s : Fin 3) (n : ℕ) :
    (opOrdinary u (k + 1)).eval (sample i s n) = (D.target i).nullity s n := by
  let L := D.data
  let d := k + 1
  let J (a : Fin (L.count i)) := Fin (min (L.index i a + 1) d)
  let l (a : Sigma J) := degree (L.index i a.1 + 1) d a.2
  let c (a : Sigma J) := (L.eigen i a.1 : E) * sign E i d
  let e := D.basis i ≪≫ₗ (L.jordan i).tensorBasis d ≪≫ₗ
    (LinearEquiv.piCurry E (fun a (j : J a) ↦ V E (l ⟨a, j⟩ + 1))).symm
  have he (x) (a : Sigma J) : e ((D.target i).action x) a = c a • T E _ (e x a) := by
    change (L.jordan i).tensorBasis d (D.basis i ((D.target i).action x)) a.1 a.2 = _
    rw [D.action]
    exact (L.jordan i).tensor_action i (D.basis i x) a.1 a.2
  have hc (a : Sigma J) : c a ^ (D.target i).exponent = 1 := by
    have hm : Even (D.exponent i) := (D.source i).read.1
    rw [D.common, show c a = (L.eigen i a.1 : E) * sign E i d from rfl, mul_pow, D.kill, one_mul]
    unfold sign
    split
    · rw [hm.neg_pow, one_pow]
    · rw [one_pow]
  rw [split_samples i (D.target i) l c e he ((D.common i).symm ▸ D.positive i) hc,
    Fintype.sum_sigma]
  conv_lhs => rw [tensor_source D, ← LocalData.exact_match]
  simp [LocalData.output, sample, truncation, ite_and, c, l, d, L, J]

/-- The output presentation follows from the signed tensor action.
In particular no output record, rank, defect or multiplicity law is an input. -/
theorem TensorInertia.realize (D : TensorInertia h k) :
    SheafRecordData (ordinary h.marks k F) (opOrdinary u (k + 1)) := by
  refine ⟨h.marks, ordinary_lisse h.marks h.lisse k, ordinary_nonneg h.blocks _, ?_, ?_, ?_⟩
  · intro i
    refine ⟨D.target i, (D.boundary i).1.inertia (ordinary_nonneg h.blocks _) ?_
      (tensor_samples D i)⟩
    rw [rk_ordinary, h.rank, ordinary_rank, Nat.cast_mul]
  · rw [extra_ordinary, h.extra_eq, ordinary_defect]
  intro m i
  rw [head, head_sample, tensor_samples D, (D.boundary i).2]

theorem ordinary_samples (r : MonodromyRecord) (d : ℕ) (i c : Fin 3) (n : ℕ) :
    (opOrdinary r d).eval (sample i c n) = r.eval (cgTest d (sample i c n)) := by
  have hs (f : ℕ → MonodromyRecord) (k : ℕ) (y : Test) :
      (series f k).eval y = ∑ j ∈ Finset.range k, (f j).eval y := by
    induction k with
    | zero => simp [series]
    | succ k ih => rw [series, eval_add, ih, Finset.sum_range_succ]
  apply congrArg r.eval
  funext a
  cases a with
  | defect => simp [ordinaryRay, cgTest, sample, truncation]
  | block => simp only [ordinaryRay, tensor, hs, eval_unit, add_zero, cgTest]

end Tensor

section MellinRules

open Paley.Arithmetic.Mellin

/-- Endpoint weights for the trivial character, repetition at other twists,
and the tame tensor law on vanishing cycles. -/
structure TorusRules (u v : MonodromyRecord) (d : ℕ) : Prop where
  weights : weightPoly v = weightPoly u * mellinKernelPoly d
  remaining : ∀ y, v.eval (other y) = d * u.eval (other y)
  moving : v.eval extra = d * u.eval extra
  center : vanishAtOne v = tensorVanish (vanishAtOne u) d

theorem TorusRules.comparison {d : ℕ} (p : TorusRules u v d)
    (h : SheafRecordData F u) (t : SheafRecordData G v) : MellinComparison u v d := by
  intro y hy
  rw [opMellin_eq_of_rojasLeon_rules u v d h.balanced t.balanced p.weights
    p.remaining p.moving p.center]
  have he : (tt u - head u 1 0) - head u 0 0 - head u 2 0 =
      u.eval (parabolic (evenSign 0)) := by
    rw [eval_parabolic]
    change _ = tt u - (head u 0 0 + head u 1 0 + head u 2 0)
    ring
  rw [he]
  change u.eval (fun x ↦ (mellinRay d x).eval y) = _
  simp only [mellinRay, rawMellin, eval_add, eval_scale, eval_unit, hy, mul_zero, add_zero]
  simpa only [one_mul, mul_comm ((progression d 0).eval y)] using
    u.linear (fun x ↦ (mellinLocal d x).eval y) (parabolic (evenSign 0))
      1 ((progression d 0).eval y)

theorem TorusRules.record {d : ℕ} (p : TorusRules u v d) (h : SheafRecordData F u)
    (t : SheafRecordData G v) : v = opMellin u d :=
  mellin_record h t (p.comparison h t)

end MellinRules

section Quadratic

open MiddleConvolution Module

/-- Move the chosen mark into a finite chart and put its distinguished
character first. Pass to the quotient by its fixed vectors. -/
def quotientRay : Atom → MonodromyRecord
  | .defect => 0
  | .block i c k =>
    if c = 2 then unit (.block i 2 k)
    else if c = oddSign 0 i then shorten i 0 k else unit (.block i 1 k)

def localQuotient (u : MonodromyRecord) := u.bind quotientRay

private def recoverTest (y : Test) : Test
  | .defect => 0
  | .block i c k =>
    if c = 2 then y (.block i 2 k)
    else if c = 0 then y (.block i (oddSign 0 i) (k + 1))
    else y (.block i (flipSector (oddSign 0 i)) k)

private theorem restore_quotient (y : Test) (hd : y .defect = 0)
    (hz : ∀ i, y (.block i (oddSign 0 i) 0) = 0) :
    (localQuotient v).eval (recoverTest y) = v.eval y := by
  apply congrArg v.eval
  funext x
  cases x with
  | defect => exact hd.symm
  | block i c k =>
    have hs : oddSign 0 i = 0 ∨ oddSign 0 i = 1 := by unfold oddSign; split <;> simp
    have h := hz i
    rcases hs with h' | h' <;> rw [h'] at h <;> fin_cases c <;> cases k <;>
      simp [quotientRay, h', shorten, recoverTest, flipSector, h]

private theorem moved_quotient (y : Test) (hd : y .defect = 0) :
    (opTwist (localQuotient u) 1 (fun _ ↦ true)).eval (recoverTest y) =
      u.eval (fun x ↦ (move (oddSign 0) x).eval y) := by
  apply congrArg u.eval
  funext x
  cases x with
  | defect => exact hd.symm
  | block i c k =>
    have hs : oddSign 0 i = 0 ∨ oddSign 0 i = 1 := by unfold oddSign; split <;> simp
    rcases hs with h' | h' <;> fin_cases c <;> cases k <;>
      simp [quotientRay, h', shorten, recoverTest, move, twistAtom, fl, flipSector]

/-- Nullities of the local quotient in the distinguished and opposite sectors.
The last sum is over a list of the remaining distinct eigenvalues. -/
def quotientDimensions {M : Type*} [AddCommGroup M] [Module E M]
    (A : End E M) (others : List E) (c : Fin 3) (n : ℕ) : ℤ :=
  let a := (nullity A 1 (n + 1) : ℤ) - nullity A 1 1
  let b := (nullity A (-1) n : ℤ)
  if c = 0 then a else if c = 1 then b
  else a + b + (others.map fun z ↦ (nullity A z n : ℤ)).sum

private theorem dimensions_middle {M : Type*} [AddCommGroup M] [Module E M]
    [FiniteDimensional E M] {r : ℕ} (A : Fin r → M ≃ₗ[E] M) (j : Fin r)
    (hs : MiddleConvolution.star A (-1) j) (hc : costar A (-1) j) (l : List E)
    (hl : ∀ z ∈ l, z ≠ 1 ∧ z ≠ -1) (c : Fin 3) (n : ℕ) :
    quotientDimensions (T A (-1) (by simp) j) (l.map Neg.neg) (fl true c) n =
      quotientDimensions (A j).toLinearMap l c n := by
  have hn : (-1 : E) ≠ 1 := by norm_num
  have ha := shortening A (-1) (by simp) hn j hs hc n
  have hb := lengthening A (-1) (by simp) hn j hs hc n
  have h₀ := lengthening A (-1) (by simp) hn j hs hc 0
  have hz : nullity (A j).toLinearMap (-1) 0 = 0 := by
    unfold nullity
    rw [pow_zero, show (1 : End E M) = LinearMap.id from rfl, LinearMap.ker_id, finrank_bot]
  rw [inv_neg, inv_one, hz, Nat.zero_add] at h₀
  rw [inv_neg, inv_one] at hb
  have he : nullity (A j).toLinearMap 1 1 = finrank E (LinearMap.ker (d A j)) := by
    unfold nullity d
    rw [one_smul, pow_one]
  have hm : (l.map fun z ↦ (nullity (T A (-1) (by simp) j) (-z) n : ℤ)) =
      l.map fun z ↦ (nullity (A j).toLinearMap z n : ℤ) := by
    refine List.map_congr_left fun z h ↦ ?_
    obtain ⟨hp, hq⟩ := hl z h
    rw [sign_generic A hn j hs hc _ (by simpa [neg_eq_iff_eq_neg] using hq)
      (by simpa using hp), neg_neg]
  fin_cases c <;>
    simp only [quotientDimensions, fl, flipSector, List.map_map, Function.comp_def, hm] <;>
    norm_num <;> omega

/-- Comparison of the geometric inertia at one mark with the two representations
in the algebraic construction. For infinity this needs the change of chart and
the corresponding sign twist. Neither a length shift nor a filler count is assumed. -/
def LocalChart (u v : MonodromyRecord) (i : Fin 3) : Prop :=
  ∃ (M : ModuleCat.{1} E) (_ : FiniteDimensional E M) (r : ℕ)
    (A : Fin r → M ≃ₗ[E] M) (j : Fin r) (l : List E),
    MiddleConvolution.star A (-1) j ∧ costar A (-1) j ∧ (∀ z ∈ l, z ≠ 1 ∧ z ≠ -1) ∧
    (∀ c n, (localQuotient u).eval (sample i c n) =
      quotientDimensions (A j).toLinearMap l c n) ∧
    ∀ c n, (localQuotient v).eval (sample i c n) =
      quotientDimensions (T A (-1) (by simp) j) (l.map Neg.neg) c n

theorem quotient_of_charts (p : ∀ i, LocalChart u v i) (y : Test)
    (hd : y .defect = 0) (hz : ∀ i, y (.block i (oddSign 0 i) 0) = 0) :
    v.eval y = u.eval (fun x ↦ (move (oddSign 0) x).eval y) := by
  have eq : localQuotient v = opTwist (localQuotient u) 1 (fun _ ↦ true) := by
    have he (r : MonodromyRecord) : (localQuotient r).eval extra = 0 := by
      induction r using MonodromyRecord.induction with
      | hz => rfl
      | hu x =>
        change (quotientRay x).eval extra = 0
        cases x with
        | defect => rfl
        | block i c k => cases k <;> simp [quotientRay] <;> split_ifs <;> rfl
      | ha a b ha hb => exact (congrArg₂ (· + ·) ha hb).trans (add_zero _)
      | hs z a ha => exact (congrArg (z * ·) ha).trans (mul_zero _)
    apply samples_ext (by rw [extra_opTwist, he, he])
    intro i b n
    obtain ⟨c, rfl⟩ := (Finite.surjective_of_injective
      (f := fl true) (fun x y h ↦ (fl_inj _ x y).mp h)) b
    obtain ⟨M, f, r, A, j, l, hs, hc, hl, hu, hv⟩ := p i
    rw [hv, dimensions_middle A j hs hc l hl]
    exact (hu c n).symm.trans (sample_twist (localQuotient u) 1 (fun _ ↦ true) i c n).symm
  rw [← restore_quotient y hd hz, eq, moved_quotient y hd]

/-- The Fourier comparisons are geometric input independent of the local
algebra, including the twisted origin identity. -/
structure FourierData (h : SheafRecordData F u) (t : SheafRecordData G v) : Prop where
  expansion : MovingExpansion F
  euler : TameEuler F
  fourier : ∃ (ψ : AddChar K E) (P : LisseOnDenseOpen K 2), ψ ≠ 1 ∧
    (puncturedDatum S F h.lisse).IsFourierPartner ψ P ∧
    P.kummerTwist.IsFourierPartner ψ⁻¹ (puncturedDatum S G t.lisse) ∧
    (QuadraticKummer.gmOpen K : Set _) ⊆ Set.range P.j.base ∧
    finrank E (P.kummerTwist.directImage.stalk (affineLine.origin K)).carrier =
      infinityRank (twist h.marks F 2)

theorem FourierData.katz {h : SheafRecordData F u} {t : SheafRecordData G v}
    (a : FourierData h t) (p : ∀ i, LocalChart u v i) : KatzLocal h t :=
  ⟨a.expansion, a.euler, a.fourier, quotient_of_charts p⟩

end Quadratic

section Products

open ProductCriterion Representation
open scoped MonoidAlgebra

/-- The joint group in either category. The axes can be indexed by any type.
Only the active ones are included. Extending a constituent is a separate
hypothesis from normality and the action by inner automorphisms. -/
structure Joint where
  group : Type
  [grp : Group group]
  axis : Type
  H : axis → Subgroup group
  [normal : ∀ i, (H i).Normal]
  X : Object E group
  B : axis → Object E group
  inner : ∀ i, Inner (H i)
  axisSimple : ∀ i, IsIrreducible ((B i).rep.comp (H i).subtype)
  separate : ∀ i j, i ≠ j → Fixed (H i) (B j).rep
  extend : ∀ i, ∀ T : Subrepresentation (X.rep.comp (H i).subtype),
    T.toRepresentation.IsIrreducible →
    ∃ D : Object E group, Nonempty (Representation.Equiv (D.rep.comp (H i).subtype)
      T.toRepresentation)

attribute [local instance] Joint.grp Joint.normal

/-- Clifford theory for an inner action. The sum of the simple submodules
is nonzero by finite dimensionality. Each group element acts on this sum
as the product of an axis element and an intertwiner. -/
theorem semisimple_inner {G : Type} [Group G] (H : Subgroup G) [H.Normal]
    (X : Object E G) (hs : X.rep.IsIrreducible) (hi : Inner H) :
    IsSemisimpleModule E[H] (asModule (X.rep.comp H.subtype)) := by
  let R : Representation E H X.space := X.rep.comp H.subtype
  let P := sSup {m : Submodule E[H] R.asModule | IsSimpleModule E[H] m}
  let Q := Subrepresentation.ofSubmodule' (ρ := R) P
  have stable (g : G) (x : X.space) (hx : x ∈ Q.toSubmodule) :
      X.rep g x ∈ Q.toSubmodule := by
    obtain ⟨k, hk⟩ := hi g
    let z := (k : G)⁻¹ * g
    have comm (h : H) : z * (h : G) = h * z := by
      have e : g * (h : G) * g⁻¹ = (k : G) * (h : G) * (k : G)⁻¹ := congrArg Subtype.val (hk h)
      calc
        _ = (k : G)⁻¹ * (g * (h : G) * g⁻¹) * g := by unfold z; group
        _ = _ := by rw [e]; unfold z; group
    let u : IntertwiningMap R R :=
      { toLinearMap := X.rep z
        isIntertwining' := by
          intro h
          ext v
          change X.rep z (X.rep h v) = X.rep h (X.rep z v)
          rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, comm] }
    let f := IntertwiningMap.equivLinearMapAsModule R R u
    have hf : Function.Injective f := Function.LeftInverse.injective (X.rep.inv_self_apply z)
    have hp : P ≤ P.comap f := by
      refine sSup_le fun N hn ↦ Submodule.map_le_iff_le_comap.mp ?_
      have hN : IsSimpleModule E[H] N := hn
      exact le_sSup (s := {m : Submodule E[H] R.asModule | IsSimpleModule E[H] m})
        ((Submodule.equivMapOfInjective f hf N).isSimpleModule_iff.mp hN)
    have hq : X.rep z x ∈ Q.toSubmodule := hp hx
    have he := Q.apply_mem_toSubmodule k hq
    change X.rep k (X.rep z x) ∈ Q.toSubmodule at he
    rwa [← mul_apply_eq_comp, ← map_mul, show (k : G) * z = g by unfold z; group] at he
  obtain ⟨nt, ir⟩ := isIrreducible_iff.mp hs
  have : Nontrivial R.asModule := nt
  have : IsArtinian E[H] R.asModule := isArtinian_of_tower E inferInstance
  obtain ⟨N, hN⟩ := IsAtomic.exists_atom (Submodule E[H] R.asModule)
  have hnp : N ≤ P := le_sSup (s := {m : Submodule E[H] R.asModule | IsSimpleModule E[H] m})
    (isSimpleModule_iff_isAtom.mpr hN)
  apply sSup_simples_eq_top_iff_isSemisimpleModule.mp
  rcases ir Q.toSubmodule stable with hb | ht
  · exfalso
    apply hN.1
    apply bot_unique
    intro x hx
    have hx' : (x : X.space) ∈ Q.toSubmodule := hnp hx
    rw [hb] at hx'
    exact hx'
  apply top_unique
  intro x _
  change (x : X.space) ∈ Q.toSubmodule
  rw [ht]
  trivial

/-- For actual group projections onto the axes, normality alone gives the
inner action. Pulling the constituent back along the projection gives its
extension to the joint group. -/
def Joint.ofProjections {G I : Type} [Group G] (H : I → Subgroup G) [∀ i, (H i).Normal]
    (p : ∀ i, G →* H i) (retract : ∀ i (h : H i), p i h = h)
    (X : Object E G) (B : I → Object E G)
    (simple : ∀ i, IsIrreducible ((B i).rep.comp (H i).subtype))
    (separate : ∀ i j, i ≠ j → Fixed (H i) (B j).rep) : Joint where
  group := G
  axis := I
  H := H
  X := X
  B := B
  axisSimple := simple
  separate := separate
  inner := by
    intro i g
    refine ⟨p i g, fun h ↦ ?_⟩
    calc
      _ = p i (MulAut.conjNormal g h) := (retract _ _).symm
      _ = _ := by
        change p i (g * (h : G) * g⁻¹) = _
        rw [map_mul, map_mul, map_inv, retract]
  extend := by
    intro i T _
    let D : Object E G := { space := T.toSubmodule, rep := T.toRepresentation.comp (p i) }
    have he : D.rep.comp (H i).subtype = T.toRepresentation := by
      apply MonoidHom.ext
      intro h
      change T.toRepresentation (p i h) = _
      rw [retract]
    refine ⟨D, ?_⟩
    rw [he]
    exact ⟨Representation.Equiv.refl _⟩

def Joint.SimpleProducts (J : Joint) : Prop :=
  ∀ l : List J.axis, l.Nodup → (product J.B J.X l).rep.IsIrreducible

/-- The factor carries a nontrivial axis type and the cofactor is the actual
space of intertwiners, with its conjugation action. -/
def Joint.Splits (J : Joint) : Prop :=
  ∃ (i : J.axis) (D : Object E J.group), ¬ Fixed (J.H i) D.rep ∧
    IsIrreducible (D.rep.comp (J.H i).subtype) ∧
    (multiplicity (J.H i) D.rep J.X.rep).IsIrreducible ∧
    Fixed (J.H i) (multiplicity (J.H i) D.rep J.X.rep) ∧
    Nonempty (J.X.rep.Equiv (D.rep.tprod (multiplicity (J.H i) D.rep J.X.rep)))

theorem Joint.split (J : Joint) (h : J.X.rep.IsIrreducible) (i : J.axis)
    (hn : ¬ Fixed (J.H i) J.X.rep)
    (T : Subrepresentation (J.X.rep.comp (J.H i).subtype))
    (hs : T.toRepresentation.IsIrreducible) : J.Splits := by
  obtain ⟨D, ⟨e⟩⟩ := J.extend i T hs
  obtain ⟨hd, hm⟩ := split_extension (J.H i) D.rep J.X.rep hn T hs e
  refine ⟨i, D, hd, ?_, hm⟩
  rw [irreducible_iff_isSimpleModule_asModule]
  let t := IntertwiningMap.equivLinearMapAsModule _ _ e.toIntertwiningMap
  exact (t.isSimpleModule_iff_of_bijective e.bijective).mpr inferInstance

theorem Joint.dichotomy (J : Joint) (h : J.X.rep.IsIrreducible) :
    J.SimpleProducts ∨ J.Splits := by
  rcases product_criterion J.H J.B J.X h J.inner
    (fun i ↦ semisimple_inner (J.H i) J.X h (J.inner i)) J.axisSimple J.separate with
    ⟨_, hp⟩ | ⟨i, hn, T, hs, _⟩
  · exact Or.inl hp
  exact Or.inr (J.split h i hn T hs)

open ProEtale Scheme Scheme.FiniteEtale

local notation "π" => (puncturedAffineLine K S ↘ Spec (CommRingCat.of K))
local notation "pt" => Scheme.Hom.geometricFiberPointOfFinitePoint π (basePoint S)
local notation "mono" => universalLisseMonodromy 2 (Scheme.Hom.geometricFiber π) K

local instance puncturedRegular :
    AlgebraicGeometry.IsRegular (π).geometricFiber := by
  have : Smooth (π).geometricFiberToAlgebraicClosure :=
    MorphismProperty.of_isPullback (P := @Smooth) (IsPullback.of_hasPullback _ _)
      (SmoothOfRelativeDimension.smooth 1 (π))
  exact IsRegular.of_smooth (π).geometricFiberToAlgebraicClosure

local instance puncturedConnected {k : Type} [Field k] [Finite k] [Fact (ringChar k ≠ 2)]
    {R : Finset k} :
    ConnectedSpace (puncturedAffineLine k R ↘ Spec (.of k)).geometricFiber := by
  let := Fintype.ofFinite k
  have : IrreducibleSpace (puncturedAffineLine k R ↘ Spec (.of k)).geometricFiber :=
    (puncturedDatum R _ (isLisse_adicConstant k 2 _)).irreducibleSpace_geometricFiber
  infer_instance

/-- In the ordinary category it suffices that the joint action on the product
is in the linear span of geometric monodromy. This is a condition on operators. -/
def StalkSpan {H : Type} [Group H] (X : Object E H) (hf : F.IsLisse) : Prop :=
  ∃ e : (F.stalk (basePoint S)).carrier ≃ₗ[E] X.space, ∀ g,
    e.symm.conjRingEquiv (X.rep g) ∈
      Submodule.span E (Set.range ((mono).rep pt (F.toLisse hf)))

omit [DecidableEq K] in
theorem StalkSpan.simple {H : Type} [Group H] {X : Object E H} {hf : F.IsLisse}
    (p : StalkSpan X hf) (hx : X.rep.IsIrreducible) : F.IsGeometricallyIrreducible := by
  obtain ⟨e, he⟩ := p
  have hM : (mono).IsEquivalenceAt pt := universalLisseMonodromy_isEquivalenceAt 2 _ K _
  apply (hM.isIrreducibleAdicLocalSystem_iff (F.toLisse hf)).mpr
  obtain ⟨nt, ir⟩ := isIrreducible_iff.mp hx
  refine isIrreducible_iff.mpr ⟨e.surjective.nontrivial, fun W hw ↦ ?_⟩
  have stable (g : H) (v) (hv : v ∈ W) : e.symm (X.rep g (e v)) ∈ W := by
    let Z : Submodule E (Module.End E (F.stalk (basePoint S)).carrier) :=
      { carrier := {f | f v ∈ W}
        add_mem' := fun ha hb ↦ W.add_mem ha hb
        zero_mem' := W.zero_mem
        smul_mem' := fun c _ h ↦ W.smul_mem c h }
    have hz : Submodule.span E (Set.range ((mono).rep pt (F.toLisse hf))) ≤ Z := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a, rfl⟩
      exact hw a v hv
    exact hz (he g)
  have hi := ir (W.map e.toLinearMap) (by
    rintro g _ ⟨v, hv, rfl⟩
    exact ⟨_, stable g v hv, e.apply_symm_apply _⟩)
  have hinj := Submodule.map_injective_of_injective (f := e.toLinearMap) e.injective
  rcases hi with hi | hi
  · left
    exact hinj (hi.trans (Submodule.map_bot e.toLinearMap).symm)
  right
  exact hinj (hi.trans ((Submodule.map_top e.toLinearMap).trans
    (LinearMap.range_eq_top.mpr e.surjective)).symm)

end Products

section Euler

local notation "π" => (puncturedAffineLine K S ↘ Spec (CommRingCat.of K))
local notation "O₂" => integralClosure ℤ_[2] E

/-- Bounded loss at two in the closed point power sums.
The exponent of two is uniform over all points and all powers. -/
def TraceReduction (F G : WeilSheaf K 2 (puncturedAffineLine K S)) (c : ℕ) : Prop :=
  ∀ (x : (puncturedAffineLine K S).finitePoints) (a b : ℕ), Odd b →
    ∃ z ∈ O₂, (2 : E) ^ c *
      (LinearMap.trace E _ ((F.stalk x).frobeniusEnd ^ (2 ^ a * b)) -
        LinearMap.trace E _ ((G.stalk x).frobeniusEnd ^ (2 ^ a * b))) = 2 ^ a * z

private theorem at_degree {d m b n : ℕ} (hd : d ∣ n) (hn : n ≠ 0) (he : n = 2 ^ m * b) :
    ∃ a t, Odd t ∧ n / d = 2 ^ a * t ∧ 2 ^ m ∣ d * 2 ^ a := by
  have h : d * (n / d) = n := Nat.mul_div_cancel' hd
  obtain ⟨a, t, ht, hp⟩ := Nat.exists_eq_two_pow_mul_odd
    (show n / d ≠ 0 from fun e ↦ hn (by rw [← h, e, mul_zero]))
  refine ⟨a, t, ht, hp, ((Nat.coprime_two_left.mpr ht).pow_left m).dvd_of_dvd_mul_right ?_⟩
  rw [mul_assoc, ← hp, h, he]
  exact dvd_mul_right _ _

omit [DecidableEq K] in
/-- Transfer the Euler characteristic by a comparison of local Frobenius powers.
The recurrence hypothesis is on the difference alone. -/
theorem TraceReduction.euler {c : ℕ} (p : TraceReduction F G c)
    (hi : IntegralSeries (fun n ↦ altTrace F n - altTrace G n)) :
    compactlySupportedEulerChar F = compactlySupportedEulerChar G := by
  classical
  have hs : Series integers (fun n ↦ altTrace F n - altTrace G n) := hi
  have h : (2 : ℤ) ^ c *
      (compactlySupportedEulerChar F - compactlySupportedEulerChar G) = 0 := by
    refine zero_of_integral_congruences (hs.scale ((2 : E) ^ c)) ?_ ?_
    · simp only [altTrace_zero, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_sub]
    intro m b hb
    let n := 2 ^ m * b
    have hn : n ≠ 0 := by unfold n; positivity
    let T := ((π).finite_setOf_degreeOver_le n).toFinset
    have ht (x : (puncturedAffineLine K S).finitePoints) (hx : (π).degreeOver x.val ∣ n) :
        x ∈ T := (((π).finite_setOf_degreeOver_le n).mem_toFinset).mpr
          (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hx)
    change ((2 : E) ^ m)⁻¹ * (2 ^ c * (altTrace F n - altTrace G n)) ∈ integers
    rw [altTrace_pos _ hn, altTrace_pos _ hn, sum_traceFunction_eq_sum F hn ht,
      sum_traceFunction_eq_sum G hn ht, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    apply Subring.sum_mem
    intro x hx
    obtain ⟨a, t, ho, ha, j, hj⟩ := at_degree (m := m) (b := b)
      (Finset.mem_filter.mp hx).2 hn rfl
    obtain ⟨z, hz, eq⟩ := p x a t ho
    have hd : ((π).degreeOver x.val : E) * 2 ^ a = 2 ^ m * j := by exact_mod_cast hj
    rw [ha, ← mul_sub, mul_left_comm ((2 : E) ^ c), eq, ← mul_assoc _ _ z, hd,
      mul_assoc ((2 : E) ^ m), inv_mul_cancel_left₀ (by positivity)]
    exact integers.mul_mem (natCast_mem integers j) hz
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by positivity))

omit [DecidableEq K] in
/-- A residual model may be chosen separately for each graded piece.
The filtration itself need not split or have finite monodromy. -/
theorem tameEuler_of_reductions
    (p : ObjectProperty.filtrationClosure (fun A : WeilSheaf K 2 (puncturedAffineLine K S) ↦
      ∃ (B : WeilSheaf K 2 (puncturedAffineLine K S)) (c : ℕ),
        genericRank A = genericRank B ∧ TameEuler B ∧ TraceReduction A B c ∧
        IntegralSeries (fun n ↦ altTrace A n - altTrace B n) :
      ObjectProperty _) F) : TameEuler F := by
  refine TameEulerChar.eulerChar_of_filtration (basePoint S) ?_ p
  rintro A ⟨B, c, hr, he, ht, hi⟩
  change TameEuler A
  unfold TameEuler
  rw [ht.euler hi, hr]
  exact he

/-- For regular quadratic expansions one Euler computation covers all four masks. -/
theorem tameTwists_of_expansion (h : SheafRecordData F u) (p : MovingExpansion F)
    (e : TameEuler F) : TameTwists h := by
  intro m
  unfold TameEuler
  rw [twist_rank]
  unfold twist
  split
  · exact e
  exact (RegularExpansion.masked p _).2.trans e

end Euler

section Residual

local notation "O₂" => integralClosure ℤ_[2] E

private theorem double_power {A : Type*} [CommRing A] {x y : A}
    (h : 2 ∣ x - y) (n : ℕ) : 2 ^ (n + 1) ∣ x ^ (2 ^ n) - y ^ (2 ^ n) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ (2 : A) (n + 1), pow_succ (2 : ℕ) n, pow_mul x, pow_mul y, sq_sub_sq,
      mul_comm (_ + _)]
    refine mul_dvd_mul ih ?_
    rw [show x ^ 2 ^ n + y ^ 2 ^ n = x ^ 2 ^ n - y ^ 2 ^ n + 2 * y ^ 2 ^ n by ring]
    exact dvd_add (dvd_trans h (sub_dvd_pow_sub_pow _ _ _)) (dvd_mul_right _ _)

private theorem lift_residue {A : Type*} [CommRing A] (x y : A) (a b c : ℕ)
    (h : 2 ∣ x ^ (2 ^ c) - y ^ (2 ^ c)) :
    (2 : A) ^ a ∣ 2 ^ c * (x ^ (2 ^ a * b) - y ^ (2 ^ a * b)) := by
  rcases le_total a c with ha | ha
  · exact dvd_mul_of_dvd_left (pow_dvd_pow 2 ha) _
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ha
  rw [pow_add, pow_add, pow_mul x, pow_mul y, pow_mul x, pow_mul y]
  exact mul_dvd_mul_left _ ((pow_dvd_pow 2 (Nat.le_succ n)).trans
    ((double_power h n).trans (sub_dvd_pow_sub_pow _ _ b)))

/-- Pair the eigenvalues at each closed point after reduction. The same
power of two clears the ramification in all the comparisons. -/
def ResidualMatch (F G : WeilSheaf K 2 (puncturedAffineLine K S)) (c : ℕ) : Prop :=
  ∀ x, ∃ l : List (O₂ × O₂),
    (∀ z ∈ l, 2 ∣ z.1 ^ (2 ^ c) - z.2 ^ (2 ^ c)) ∧
    ∀ n : ℕ, LinearMap.trace E _ ((F.stalk x).frobeniusEnd ^ n) -
      LinearMap.trace E _ ((G.stalk x).frobeniusEnd ^ n) =
      ((l.map fun z ↦ z.1 ^ n - z.2 ^ n).sum : O₂).val

omit [DecidableEq K] in
theorem ResidualMatch.reduction {c : ℕ} (h : ResidualMatch F G c) : TraceReduction F G c := by
  intro x a b _
  obtain ⟨l, hl, he⟩ := h x
  rw [he]
  have hd : (2 : O₂) ^ a ∣
      2 ^ c * (l.map fun z ↦ z.1 ^ (2 ^ a * b) - z.2 ^ (2 ^ a * b)).sum := by
    clear he
    induction l with
    | nil => simp
    | cons z l ih =>
      rw [List.map_cons, List.sum_cons, mul_add]
      exact dvd_add (lift_residue _ _ _ _ _ (hl z List.mem_cons_self))
        (ih (fun w hw ↦ hl w (List.mem_cons_of_mem z hw)))
  obtain ⟨z, hz⟩ := hd
  refine ⟨z, z.property, ?_⟩
  have h2 : ((2 : O₂) : E) = 2 := by
    rw [show (2 : O₂) = 1 + 1 by norm_num]
    simp
    norm_num
  simpa [h2] using congrArg (fun w : O₂ ↦ (w : E)) hz

/-- Integrality is only required for the inverse eigenvalues of compactly
supported Frobenius. No finiteness of the monodromy representation is required. -/
def IntegralInverse (F : WeilSheaf K 2 (puncturedAffineLine K S)) : Prop :=
  ∀ i : ℕ, ∀ a ∈ (F.compactlySupportedCohomology i).frobeniusEnd.charpoly.roots,
    a⁻¹ ∈ O₂

omit [DecidableEq K] in
theorem tameEuler_of_residual {c : ℕ} (h : ResidualMatch F G c)
    (hf : IntegralInverse F) (hg : IntegralInverse G) (e : TameEuler G) : TameEuler F := by
  have hr : genericRank F = genericRank G := by
    obtain ⟨l, _, ht⟩ := h (basePoint S)
    specialize ht 0
    simp only [pow_zero, LinearMap.trace_one, sub_self, List.map_const', List.sum_replicate,
      smul_zero, ZeroMemClass.coe_zero, sub_eq_zero] at ht
    exact Nat.cast_injective (R := E) ht
  have hf' := series_altTrace F (R := integers) hf
  have hg' := series_altTrace G (R := integers) hg
  rw [TameEuler, h.reduction.euler (hf'.sub hg'), hr]
  exact e

end Residual

section Seed

open Matrix QuadraticGauss

/-- The same fixed mask and the same exceptional open for every moving point. -/
def seedSheaf (S Z : Finset K) (hz : Z ⊆ S) (y : Kˣ) :
    WeilSheaf K 2 (puncturedAffineLine K (insert (y : K) S)) :=
  maskTwistOnPunctured _ Z (hz.trans (Finset.subset_insert _ _))
    (shiftKummerOnPunctured K 2 _ y (Finset.mem_insert_self _ _))

def seedSign (S Z : Finset K) (x : Kˣ) : ℝ :=
  if (x : K) ∈ S then 0 else mask Z x

def seedMatrix (S Z : Finset K) : Matrix Kˣ Kˣ ℝ :=
  Matrix.diagonal (seedSign S Z) * confTorusOp K

omit [Fact (ringChar K ≠ 2)] in
private theorem seed_abs (S Z : Finset K) (x : Kˣ) : |seedSign S Z x| ≤ 1 := by
  unfold seedSign
  split
  · norm_num
  exact abs_mask_le_one _ _

omit [Fact (ringChar K ≠ 2)] in
theorem seed_gram (hq : Fintype.card K % 4 = 1) {Z : Finset K} (hz : Z ⊆ S) :
    GramDefect (seedMatrix S Z) ((S.card : ℝ) + 2) := by
  refine GramDefect.mul ?_ (gramDefect_confTorusOp hq)
  let f := seedSign S Z
  let D := fun x ↦ 1 - f x ^ 2
  have hd (x : Kˣ) : 0 ≤ D x := by
    unfold D f
    rw [← sq_abs]
    exact sub_nonneg.mpr (by nlinarith [seed_abs S Z x, abs_nonneg (seedSign S Z x)])
  refine ⟨Quartet.matOpNormLe_diagonal zero_le_one (seed_abs S Z),
    Matrix.diagonal D, ?_, (TraceDefect.diagonal hd).mono ?_⟩
  · rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one,
      Matrix.diagonal_sub]
    congr 1
    funext x
    simp [D, f, pow_two]
  let T := Finset.univ.filter fun x : Kˣ ↦ (x : K) ∈ S
  have ht : T.card ≤ S.card :=
    Finset.card_le_card_of_injOn (fun x ↦ (x : K))
      (fun _ hx ↦ (Finset.mem_filter.mp hx).2) (fun _ _ _ _ he ↦ Units.ext he)
  have hv (x : Kˣ) (hx : (x : K) ∉ S) : D x = 0 := by
    unfold D f seedSign
    rw [ite_eq_right hx, mask, ← Finset.prod_pow]
    have hq' (z) (h : z ∈ Z) : (quadraticChar K ((x : K) - z) : ℝ) ^ 2 = 1 := by
      have hne : (x : K) ≠ z := fun e ↦ hx (e.symm ▸ hz h)
      exact_mod_cast quadraticChar_sq_one (sub_ne_zero.mpr hne)
    rw [Finset.prod_eq_one hq', sub_self]
  calc
    _ = ∑ x ∈ T, D x :=
      (Finset.sum_subset (Finset.subset_univ T)
        (fun x hx h ↦ hv x fun e ↦ h (Finset.mem_filter.mpr ⟨hx, e⟩))).symm
    _ ≤ ∑ _x ∈ T, (1 : ℝ) := Finset.sum_le_sum fun x _ ↦ sub_le_self _ (sq_nonneg _)
    _ ≤ S.card := by simpa using (Nat.cast_le.mpr ht : (T.card : ℝ) ≤ S.card)

/-- Arbitrarily many fixed extra points can be used before the conjugated masks.
This includes the pair of extra points at the start of the variation argument. -/
theorem seed_stage (ι : E →+* ℂ) (hq : Fintype.card K % 4 = 1)
    {Z : Finset K} (hz : Z ⊆ S) (y : Kˣ) :
    MovingStage ι (seedSheaf S Z hz y) 1 (prepCol (seedMatrix S Z) y)
        (1 / Fintype.card K) ∧ TameEuler (seedSheaf S Z hz y) ∧
      MovingExpansion (seedSheaf S Z hz y) := by
  let R := insert (y : K) S
  have hy : (y : K) ∈ R := Finset.mem_insert_self _ _
  have ht : Z ⊆ R := hz.trans (Finset.subset_insert _ _)
  have hr (z) : Module.finrank E ((seedSheaf S Z hz y).stalk z).carrier = 1 :=
    (finrank_stalk_maskTwistOnPunctured R Z ht _ z).trans
      (finrank_stalk_shiftKummerOnPunctured K 2 R y hy z)
  have he := (RegularExpansion.initial hy).masked ht
  refine ⟨⟨isGeometricallyIrreducible_maskTwistOnPunctured R Z ht
    (isGeometricallyIrreducible_shiftKummer K 2 R y hy),
    isPunctuallyPureOfWeight_maskTwistOnPunctured R Z ht
      (isPunctuallyPureOfWeight_shiftKummerOnPunctured K 2 R y hy ι), hr, ?_⟩, ?_, he.1⟩
  · apply torusL2_le_of_abs_le
    intro x
    have hf : movingTrace ι (seedSheaf S Z hz y) x = seedSign S Z x * transKummerVec K y x := by
      by_cases h : (x : K) ∈ S
      · simp [movingTrace, h_raw, seedSign, h]
      by_cases hy' : (x : K) = y
      · simp [movingTrace, h_raw, transKummerVec, hy']
      have hx : (x : K) ∉ insert (y : K) S := by simp [h, hy']
      rw [movingTrace, h_raw, dite_eq_left hx, one_mul, seedSheaf,
        map_traceFunction_maskTwistOnPunctured,
        traceFunction_shiftKummerOnPunctured, Complex.re_ofReal_mul, map_intCast,
        Complex.intCast_re, seedSign, ite_eq_right h]
      rfl
    have hg : prepCol (seedMatrix S Z) y x = seedSign S Z x * prepCol (confTorusOp K) y x := by
      rw [prepCol, seedMatrix, Matrix.diagonal_mul, prepCol]
      ring
    rw [Pi.sub_apply, hf, hg, ← mul_sub, abs_mul]
    apply (mul_le_of_le_one_left (abs_nonneg _) (seed_abs S Z x)).trans
    rw [prepCol_confTorusOp hq, ← one_sub_mul, abs_mul]
    exact (mul_le_mul (scale_error K) (abs_quadraticChar_le_one ((x : K) - y))
      (abs_nonneg _) (by positivity)).trans (mul_one _).le
  rw [TameEuler, genericRank, hr, Nat.cast_one, mul_one]
  exact he.2.trans ((eulerChar_quadraticKummerPullback_at_two (shiftToGm K R y hy)).trans
    (compactlySupportedEulerChar_adicConstant_puncturedAffineLine K 2 R))

end Seed

section Inserts

attribute [local instance] Joint.grp Joint.normal

variable {P : Family K} {r : MonodromyRecord} {w : OpenPath}

/-- In the Mellin category simplicity must be reflected by passage from
the Tannakian representation to the middle summand. -/
def AxisComparison (P : Family K) (J : Joint) (r : MonodromyRecord) (k : ℕ) : Prop :=
  ∃ (S : Finset K) (A B : WeilSheaf K 2 (puncturedAffineLine K S))
    (v : MonodromyRecord) (ι : E →+* ℂ), SheafRecordData A r ∧ SheafRecordData B v ∧
    GoodTwists ι A B k ∧ TorusRules r v (k + 1) ∧
    (J.SimpleProducts → B.IsGeometricallyIrreducible) ∧
    (B.IsGeometricallyIrreducible → P.mem v)

theorem axis_of_comparison {J : Joint} {k : ℕ} (h : AxisComparison P J r k)
    (p : J.SimpleProducts) : P.Axis r k := by
  obtain ⟨S, A, B, v, ι, a, b, g, t, s, m⟩ := h
  exact ⟨S, A, B, v, ι, a, b, g, t.comparison a b, m (s p)⟩

/-- Ordinary tensor products are compared directly on the geometric stalk.
For two active Mellin axes both comparisons use the same joint group. -/
def CompareInsertion (P : Family K) (J : Joint) (r : MonodromyRecord) : OpenLetter → Prop
  | .det _ => True
  | .ordinary d =>
    ∃ (k : ℕ) (S : Finset K) (A : WeilSheaf K 2 (puncturedAffineLine K S))
      (h : SheafRecordData A r) (i : J.axis), d = k + 1 ∧ Nonempty (TensorInertia h k) ∧
        StalkSpan (ProductCriterion.product J.B J.X [i]) (ordinary_lisse h.marks h.lisse k) ∧
        ((ordinary h.marks k A).IsGeometricallyIrreducible → P.mem (opOrdinary r d))
  | .mellin a b =>
    (0 < a → AxisComparison P J r a) ∧ (0 < b → AxisComparison P J (mellinIn r a b) b)

theorem insert_or_split {J : Joint} {l : OpenLetter} (h : J.X.rep.IsIrreducible)
    (p : CompareInsertion P J r l) : P.Insert r l ∨ J.Splits := by
  rcases J.dichotomy h with hp | hs
  · left
    cases l with
    | det => trivial
    | ordinary d =>
      obtain ⟨k, S, A, a, i, rfl, ⟨D⟩, hr, hm⟩ := p
      exact ⟨k, S, A, a, _, rfl, D.realize, hm (hr.simple (hp [i] (by simp))),
        ordinary_samples r _⟩
    | mellin a b =>
      rw [CompareInsertion] at p
      exact ⟨fun ha ↦ axis_of_comparison (p.1 ha) hp,
        fun hb ↦ axis_of_comparison (p.2 hb) hp⟩
  exact Or.inr hs

/-- The remaining exclusion concerns factors of the incoming object. It
can use the prefix test. It need not establish simplicity of any product. -/
def LocalLifts (P : Family K) (r : MonodromyRecord) (w : OpenPath) : Prop :=
  ∀ (x z : OpenPath) (l : OpenLetter), w = x ++ l :: z →
    P.mem (applyOpenPath r x) → l.isInsertion = true →
      ∃ J : Joint, J.X.rep.IsIrreducible ∧ CompareInsertion P J (applyOpenPath r x) l ∧
        (J.Splits → ¬ Ready r x l)

theorem LocalLifts.lifts (p : LocalLifts P r w) : Lifts P r w := by
  intro x z l e m a
  by_cases hi : l.isInsertion = true
  · obtain ⟨J, h, b, c⟩ := p x z l e m hi
    exact (insert_or_split h b).resolve_right fun f ↦ c f a
  cases l <;> simp_all only [OpenLetter.isInsertion, not_true_eq_false, Family.Insert]

theorem LocalLifts.run (p : LocalLifts P r w) (a : AdmissibleChronological w)
    (b : AppendixAPreparation.FullyPrepared r w) (m : P.mem r) : P.Run r w :=
  run_of_lifts a b m p.lifts

/-- Use the geometric presentations themselves as the family.
Euler characteristics of the other three masks are derived. -/
def RegularMember (K : Type) [Field K] [Fintype K] [DecidableEq K]
    [Fact (ringChar K ≠ 2)] (r : MonodromyRecord) : Prop :=
  ∃ (S : Finset K) (F : WeilSheaf K 2 (puncturedAffineLine K S)), SheafRecordData F r ∧
    F.IsGeometricallyIrreducible ∧ 0 < defect F ∧ MovingExpansion F ∧ TameEuler F

theorem RegularMember.present (m : RegularMember K r) : Presented K r := by
  obtain ⟨S, F, h, g, d, e, t⟩ := m
  exact ⟨S, F, h, g, d, tameTwists_of_expansion h e t⟩

set_option maxHeartbeats 600000 in
-- Comparing the two presentations of the Fourier partner unfolds the lisse open.
/-- A constructor for the conference field of a family, with no record
quotient condition or output Euler hypothesis. -/
theorem conference_member {h : SheafRecordData F u} {t : SheafRecordData G v}
    (a : FourierData h t) (p : ∀ i, LocalChart u v i) (hf : F.IsGeometricallyIrreducible)
    (hd : 0 < defect F) :
    KatzLocal h t ∧ RegularMember K v := by
  have k := a.katz p
  obtain ⟨_, hψ, partner⟩ := k.partner
  have hg : G.IsGeometricallyIrreducible :=
    (FourierGeom.isGeometricallyIrreducible_middleConvolution
      (D := puncturedDatum S F h.lisse) («E» := puncturedDatum S G t.lisse) hψ hf partner).1
  obtain ⟨_, _, _, hp, hi, ho, _⟩ := a.fourier
  have hd' := RegularExpansion.direct (F := F) a.expansion h.lisse
  have e : MovingExpansion G := RegularExpansion.of_direct (F := G) t.lisse (hd'.middle hp hi ho)
  exact ⟨k, S, G, t, hg, hd.trans_eq k.defect_eq.symm, e, k.output_euler⟩

/-- Local comparisons for deterministic operations. The pullback data are
on the common Legendre base. At a mask the output need only have a record
and matching operators. At a conference step no output simplicity, Euler
or regular expansion hypothesis is needed. -/
structure Charts (K : Type) [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)] :
    Prop where
  pull : ∀ {r}, RegularMember K r → ∀ π,
    ∃ (S T : Finset K) (F : WeilSheaf K 2 (puncturedAffineLine K S))
      (G : WeilSheaf K 2 (puncturedAffineLine K T)) (v : MonodromyRecord)
      (h : SheafRecordData F r) (t : SheafRecordData G v), RegularMember K v ∧
      Nonempty
        ((upperStar (puncturedAffineLineIncl K (punctures K))).obj
          ((directImage (puncturedAffineLineIncl K T)).obj G) ≅
        AppendixAS3.openPermSheaf π ((upperStar (puncturedAffineLineIncl K (punctures K))).obj
          ((directImage (puncturedAffineLineIncl K S)).obj F))) ∧
      TameEuler F ∧ TameEuler G ∧
      ∀ i, Matched h t i (permToLM π i) false
  mask : ∀ {S : Finset K} {F : WeilSheaf K 2 (puncturedAffineLine K S)}
    {r} (h : SheafRecordData F r), F.IsGeometricallyIrreducible → 0 < defect F →
      MovingExpansion F → TameEuler F → ∀ m, ∃ v,
        ∃ t : SheafRecordData (twist h.marks F m) v, ∀ i, Matched h t i i (kleinFlip m i)
  middle : ∀ {r}, RegularMember K r →
    ∃ (S : Finset K) (F G : WeilSheaf K 2 (puncturedAffineLine K S)) (v : MonodromyRecord)
      (h : SheafRecordData F r) (t : SheafRecordData G v),
      F.IsGeometricallyIrreducible ∧ 0 < defect F ∧ FourierData h t ∧ ∀ i, LocalChart r v i

def Charts.family (c : Charts K) : Family K where
  mem := RegularMember K
  present := RegularMember.present
  pull := c.pull
  mask := by
    intro r p m
    obtain ⟨S, F, h, hf, hd, he, ht⟩ := p
    obtain ⟨v, t, z⟩ := c.mask h hf hd he ht m
    refine ⟨S, F, h, v, t, ?_, z⟩
    refine ⟨S, _, t, twist_geom h.marks hf m, hd.trans_eq (twist_defect h.marks h.lisse m).symm,
      ?_, tameTwists_of_expansion h he ht m⟩
    unfold twist
    split
    · exact he
    exact he.mask _
  mc := by
    intro r p
    obtain ⟨S, F, G, v, h, t, hf, hd, a, b⟩ := c.middle p
    exact ⟨S, F, G, v, h, t, conference_member a b hf hd⟩

end Inserts

section Preparation

open Matrix AppendixAPreparation

/-- The masks in the variation argument start on a common open. A step may
shrink it. The losses of the matrices and the errors of the traces add. -/
inductive Prepare (ι : E →+* ℂ) (hq : Fintype.card K % 4 = 1) (y : Kˣ) :
    Matrix Kˣ Kˣ ℝ → ℝ → ℝ → (Kˣ → ℝ) → Prop
  | seed {S Z : Finset K} (hz : Z ⊆ S) :
    Prepare ι hq y (seedMatrix S Z) (S.card + 2) (1 / Fintype.card K)
      (movingTrace ι (seedSheaf S Z hz y))
  | step {Q A : Matrix Kˣ Kˣ ℝ} {d t a b : ℝ} {f : Kˣ → ℝ} {R : Finset K}
      (G : WeilSheaf K 2 (puncturedAffineLine K R))
      (past : Prepare ι hq y Q d a f) (gram : GramDefect A t)
      (err : torusL2 (movingTrace ι G - A *ᵥ f) ≤ b) :
    Prepare ι hq y (A * Q) (t + d) (b + a) (movingTrace ι G)

theorem Prepare.bounds {ι : E →+* ℂ} {hq : Fintype.card K % 4 = 1} {y : Kˣ}
    {Q : Matrix Kˣ Kˣ ℝ} {d a : ℝ} {f : Kˣ → ℝ} (p : Prepare ι hq y Q d a f) :
    GramDefect Q d ∧ torusL2 (prepCol Q y - f) ≤ a := by
  rw [torusL2_sub_comm]
  induction p with
  | seed hz => exact ⟨seed_gram hq hz, (seed_stage ι hq hz y).1.approx⟩
  | @step Q A d t a b f R G past gram err ih =>
    refine ⟨gram.mul ih.1, ?_⟩
    have he : prepCol (A * Q) y = A *ᵥ prepCol Q y := by
      funext x
      simp only [prepCol, Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
    rw [he]
    apply (torusL2_step_sub_le gram.1 f (movingTrace ι G) (prepCol Q y)).trans
    rw [one_mul]
    exact add_le_add err ih.2

/-- At one gadget, each test assigned to it rules out at most one multiplicity. -/
theorem choose_multiplicity (ys : List Test) (r d : MonodromyRecord)
    (hd : ∀ y ∈ ys, d.eval y ≠ 0) :
    ∃ t : ℕ, t ≤ ys.length ∧ ∀ y ∈ ys, (r + natMul t d).eval y ≠ 0 := by
  classical
  let bad (y : Test) := if h : ∃ t : ℕ, (r + natMul t d).eval y = 0 then h.choose else 0
  let s := (ys.map bad).toFinset
  obtain ⟨t, ht, h⟩ : ∃ t ∈ Finset.range (ys.length + 1), t ∉ s := by
    by_contra! he
    have hl := Finset.card_le_card (show Finset.range (ys.length + 1) ⊆ s from he)
    have hs : s.card ≤ ys.length := (List.toFinset_card_le _).trans_eq (List.length_map ..)
    rw [Finset.card_range] at hl
    omega
  refine ⟨t, Nat.le_of_lt_succ (Finset.mem_range.mp ht), fun y hy hz ↦ h ?_⟩
  apply List.mem_toFinset.mpr
  refine List.mem_map.mpr ⟨y, hy, ?_⟩
  have he : ∃ k : ℕ, (r + natMul k d).eval y = 0 := ⟨t, hz⟩
  rw [show bad y = he.choose from dite_eq_left he]
  have hc := he.choose_spec
  rw [eval_add, eval_natMul] at hc hz
  exact_mod_cast mul_right_cancel₀ (hd y hy) (add_left_cancel (hc.trans hz.symm))

/-- A finite collection of possible preparations. At each gadget the tests
seen for the last time have nonzero slope. Subsequent gadgets preserve their
values. The predicate at a leaf can require sheaves for every good column. -/
inductive Variation : (MonodromyRecord → Prop) → List Test → Prop
  | done {P : MonodromyRecord → Prop} {r : MonodromyRecord} (p : P r) : Variation P []
  | mask {P : MonodromyRecord → Prop} {ys zs : List Test} (r d : MonodromyRecord)
      (slope : ∀ y ∈ ys, d.eval y ≠ 0)
      (next : ∀ t : ℕ, t ≤ ys.length →
        Variation (fun v ↦ P v ∧ ∀ y ∈ ys, v.eval y = (r + natMul t d).eval y) zs) :
    Variation P (ys ++ zs)
  | reorder {P : MonodromyRecord → Prop} {ys zs : List Test}
      (perm : ys.Perm zs) (h : Variation P ys) : Variation P zs

theorem Variation.select {P : MonodromyRecord → Prop} {ys : List Test}
    (v : Variation P ys) : ∃ r, P r ∧ ∀ y ∈ ys, r.eval y ≠ 0 := by
  induction v with
  | done p => exact ⟨_, p, by simp⟩
  | @mask P ys zs r d hd _ ih =>
    obtain ⟨t, ht, hy⟩ := choose_multiplicity ys r d hd
    obtain ⟨s, ⟨hp, eq⟩, hz⟩ := ih t ht
    refine ⟨s, hp, fun y h ↦ ?_⟩
    rcases List.mem_append.mp h with h | h
    · rw [eq y h]
      exact hy y h
    exact hz y h
  | reorder perm _ ih =>
    obtain ⟨r, hr, hy⟩ := ih
    exact ⟨r, hr, fun y h ↦ hy y (perm.mem_iff.mpr h)⟩

theorem Variation.prepared {P : MonodromyRecord → Prop} {w : OpenPath}
    (v : Variation P (preparationTests w)) :
    ∃ r, P r ∧ FullyPrepared r w := by
  obtain ⟨r, hr, hv⟩ := v.select
  exact ⟨r, hr, fullyPrepared_of_forall hv⟩

/-- A conjugated mask on a pair of fresh points changes the record by
twice the current positive rank times a fixed direction. The rank can
depend on all earlier choices. -/
structure MaskDirection where
  ray : MonodromyRecord
  rankBefore : MonodromyRecord → ℕ
  positive : ∀ s, 0 < rankBefore s

def MaskDirection.change (g : MaskDirection) (s : MonodromyRecord) : MonodromyRecord :=
  natMul (2 * g.rankBefore s) g.ray

/-- The last index counts pairs of fresh points. -/
inductive Perturb :
    List MaskDirection → MonodromyRecord → MonodromyRecord → ℕ → Prop
  | nil (s : MonodromyRecord) : Perturb [] s s 0
  | cons {gs : List MaskDirection} {s v : MonodromyRecord} {n : ℕ}
      (g : MaskDirection) (t : ℕ)
      (h : Perturb gs (s + natMul t (g.change s)) v n) :
    Perturb (g :: gs) s v (t + n)

private theorem Perturb.fixed {gs : List MaskDirection} {n : ℕ} (p : Perturb gs u v n)
    (y : Test) (h : ∀ g ∈ gs, g.ray.eval y = 0) : v.eval y = u.eval y := by
  induction p with
  | nil => rfl
  | @cons gs s v n g t _ ih =>
    rw [ih (fun a ha ↦ h a (List.mem_cons_of_mem g ha)), eval_add, eval_natMul,
      MaskDirection.change, eval_natMul, h g List.mem_cons_self, mul_zero, mul_zero, add_zero]

def Detects (gs : List MaskDirection) (ys : List Test) : Prop :=
  ∀ y ∈ ys, ∃ g ∈ gs, g.ray.eval y ≠ 0

/-- Assign a test to the last direction it sees. The total cost of the
choices is at most one new pair per test, even with repeated tests. -/
theorem variation_of_directions {P : MonodromyRecord → Prop} {gs : List MaskDirection}
    {ys : List Test} (h : Detects gs ys)
    (p : ∀ s n, Perturb gs u s n → n ≤ ys.length → P s) : Variation P ys := by
  classical
  induction gs generalizing P ys u with
  | nil =>
    have he : ys = [] := by
      cases ys with
      | nil => rfl
      | cons y ys => obtain ⟨_, hm, _⟩ := h y List.mem_cons_self; cases hm
    subst ys
    exact .done (p _ _ (.nil u) (Nat.zero_le _))
  | cons g gs ih =>
    let last := fun y : Test ↦ decide (∀ a ∈ gs, a.ray.eval y = 0)
    let xs := ys.filter last
    let zs := ys.filter fun y ↦ !last y
    have e : (xs ++ zs).Perm ys := List.filter_append_perm last ys
    have hl (y : Test) (hy : y ∈ xs) : ∀ a ∈ gs, a.ray.eval y = 0 :=
      of_decide_eq_true (List.mem_filter.mp hy).2
    have hd : Detects gs zs := by
      intro y hy
      by_contra! hn
      have hw := (List.mem_filter.mp hy).2
      have he : last y = true := decide_eq_true hn
      simp [he] at hw
    refine .reorder e (.mask u (g.change u) ?_ ?_)
    · intro y hy
      obtain ⟨a, ha, ne⟩ := h y (List.mem_filter.mp hy).1
      rcases List.mem_cons.mp ha with ha | ha
      · subst a
        rw [MaskDirection.change, eval_natMul]
        have ht : 0 < 2 * g.rankBefore u := Nat.mul_pos (by decide) (g.positive u)
        exact mul_ne_zero (by exact_mod_cast ht.ne') ne
      exact (ne (hl y hy a ha)).elim
    intro t ht
    apply ih (u := u + natMul t (g.change u)) hd
    intro s n step hn
    have he := e.length_eq
    rw [List.length_append] at he
    exact ⟨p s _ (.cons g t step) (by omega), fun y hy ↦ step.fixed y (hl y hy)⟩

private theorem flat_bound (f : ℕ → List Test) (l : List ℕ) (k : ℕ)
    (h : ∀ j, (f j).length ≤ k) : (l.flatMap f).length ≤ k * l.length := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]
    exact (Nat.add_le_add (h j) ih).trans_eq (Nat.add_comm _ _)

theorem test_count (w : OpenPath) : (preparationTests w).length ≤ 6 * w.length + 2 := by
  have h (j : ℕ) : (firstGainTestsAt w j).length ≤ 4 := by
    unfold firstGainTestsAt
    split <;> simp [firstGainTests]
  have ht := flat_bound (fun j ↦ twoTwoTests (w.take j)) (List.range (w.length + 1)) 2
    (fun _ ↦ le_rfl)
  have hf := flat_bound _ (List.range w.length) 4 h
  rw [List.length_range] at ht hf
  rw [preparationTests, List.length_append]
  omega

/-- Starting with two fixed points, at most twelve times the complexity
plus six fixed extra points suffice for the simultaneous variation. -/
theorem prepared_of_directions {w : OpenPath} (hw : AdmissibleOpenPath w)
    {gs : List MaskDirection} (h : Detects gs (preparationTests w.reverse))
    (s : MonodromyRecord) :
    ∃ v n, Perturb gs s v n ∧ 2 + 2 * n ≤ 12 * wordComplexity w + 6 ∧
      FullyPrepared v w.reverse := by
  have ht := test_count w.reverse
  rw [List.length_reverse] at ht
  have hl := length_le_wordComplexity_of_admissible hw
  have hv : Variation (fun v ↦ ∃ n, Perturb gs s v n ∧
      2 + 2 * n ≤ 12 * wordComplexity w + 6) (preparationTests w.reverse) :=
    variation_of_directions (u := s) h fun _ n p hn ↦ ⟨n, p, by omega⟩
  obtain ⟨v, ⟨n, p, b⟩, prep⟩ := hv.prepared
  exact ⟨v, n, p, b, prep⟩

private theorem seed_base (n : ℕ) (h : 1 ≤ n) : 12 * n + 10 ≤ 22 ^ n := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    omega

/-- Reserve the two marks and all fixed support before choosing the moving
point. The same bound applies to the Gram defect, punctures and rank. -/
theorem seed_budget {w : OpenPath} (hw : AdmissibleOpenPath w)
    (ι : E →+* ℂ) (hq : Fintype.card K % 4 = 1)
    (hs : S.card ≤ 12 * wordComplexity w + 8) {Z : Finset K} (hz : Z ⊆ S) (y : Kˣ) :
    GramDefect (seedMatrix S Z) (22 ^ wordComplexity w) ∧
      (insert (y : K) S).card ≤ 22 ^ wordComplexity w ∧
      genericRank (seedSheaf S Z hz y) ≤ 22 ^ wordComplexity w ∧
      torusL2 (prepCol (seedMatrix S Z) y - movingTrace ι (seedSheaf S Z hz y)) ≤
        1 / Fintype.card K := by
  obtain ⟨l, hl, _⟩ := hw.1
  have hm := seed_base _ ((List.length_pos_of_mem hl).trans_le
    (length_le_wordComplexity_of_admissible hw))
  have ha : S.card + 2 ≤ 22 ^ wordComplexity w := by omega
  have t := (seed_stage ι hq hz y).1
  refine ⟨(seed_gram hq hz).mono (by exact_mod_cast ha), ?_, ?_, ?_⟩
  · exact (Finset.card_insert_le _ _).trans (by omega)
  · rw [genericRank, t.rank]
    omega
  rw [torusL2_sub_comm]
  exact t.approx

end Preparation

section Reduction

open Matrix AppendixAMellinStep Paley.FreeProb

local notation "q" => (Fintype.card K : ℝ)

/-- Only the endpoint sheaves enter the pairing. The strict inequality
concerns the actual defect of their direct images on the common open. -/
structure Endpoints (ι : E →+* ℂ) (F G : WeilSheaf K 2 (puncturedAffineLine K S)) : Prop where
  zero : (0 : K) ∈ S
  left : F.IsGeometricallyIrreducible
  right : G.IsGeometricallyIrreducible
  pureLeft : F.IsPunctuallyPureOfWeight ι 0
  pureRight : G.IsPunctuallyPureOfWeight ι 0
  different : defect F < defect G
  differentDual : defect F < defect (G.dual right.1)
  tensor : TameEuler (F.tensorObj G left.1)
  tensorDual : TameEuler (F.tensorObj (G.dual right.1) left.1)

variable {ι : E →+* ℂ} {w : OpenPath} {r : MonodromyRecord}
  {hq : Fintype.card K % 4 = 1} {R : ℝ}

theorem Endpoints.pair (t : Endpoints ι F G) :
    |npair (movingTrace ι F) (movingTrace ι G)| ≤
      ((S.card - 1 : ℕ) : ℝ) * (genericRank F * (genericRank G : ℝ)) *
        Real.sqrt q / Fintype.card Kˣ := by
  have h : ¬ Nonempty (F.obj.carrier ≅ G.obj.carrier) := by
    rintro ⟨e⟩
    exact t.different.ne (defect_congr e)
  have hd : ¬ Nonempty (F.obj.carrier ≅ (G.dual t.right.1).obj.carrier) := by
    rintro ⟨e⟩
    exact t.differentDual.ne (defect_congr e)
  have ht := abs_npair_movingTrace_le t.zero t.left t.right t.pureLeft t.pureRight h hd
  rwa [pair_betti t.zero t.left t.right h hd t.tensor t.tensorDual] at ht

theorem Column.endpoints {P : Family K} (t : Column ι r w F G)
    (a : AdmissibleChronological w) (b : AppendixAPreparation.FullyPrepared r w)
    (p : P.Run r w) : Endpoints ι F G := by
  have hd := extra_applyOpenPath_gt_of_chronological (t.positive.trans_eq t.start.extra_eq.symm) a
  rw [t.finish.extra_eq, t.start.extra_eq] at hd
  exact ⟨t.start.marks (by simp [punctures]), t.initial, t.criterion (no_switch a b p),
    t.pureF, t.pureG, hd, hd.trans_eq t.dual.symm, t.product, t.productDual⟩

/-- This condition has no family, path of records, trace recursion, product
criterion or preparation tests. The embedding may depend on the column. -/
def EndpointModels (hq : Fintype.card K % 4 = 1) (w : OpenPath) (R : ℝ) : Prop :=
  ∃ (Q : Matrix Kˣ Kˣ ℝ) (bad : Finset Kˣ), GramDefect Q R ∧ (bad.card : ℝ) ≤ R ∧
    ∀ y ∉ bad, ∃ (S : Finset K) (F G : WeilSheaf K 2 (puncturedAffineLine K S))
      (ι : E →+* ℂ), Endpoints ι F G ∧
        ((S.card - 1 : ℕ) : ℝ) * (genericRank F * (genericRank G : ℝ)) ≤ R ∧
        torusL2 (prepCol Q y - movingTrace ι F) ≤ R / Real.sqrt q ∧
        torusL2 (evalOpenPath K hq w *ᵥ prepCol Q y - movingTrace ι G) ≤ R / Real.sqrt q

theorem Columns.endpoints (c : Columns K hq w R) (hw : AdmissibleOpenPath w) :
    EndpointModels hq w R := by
  refine ⟨c.Q, c.bad, c.gram, c.few, fun y hy ↦ ?_⟩
  obtain ⟨P, r, S, F, G, b, m, l, t, f, g, hb, a, d, ha, hd, h₀, tr⟩ := c.model y hy
  have hw' := (admissibleChronological_reverse_iff w).mpr hw
  refine ⟨S, F, G, c.ι, t.endpoints hw' b (run_of_lifts hw' b m l), hb, ?_, ?_⟩
  · rw [← f]
    exact h₀.trans (by gcongr)
  rw [← g]
  exact (tr.error h₀).trans (by gcongr)

theorem EndpointModels.bound (c : EndpointModels hq w R)
    (hr : 1 ≤ R) (hR : openPathNormBound w ≤ R) :
    |openPathNormTrace K hq w| ≤ 9 * R ^ 2 / Real.sqrt q := by
  classical
  obtain ⟨Q, bad, gram, few, p⟩ := c
  have h (y : Kˣ) : ∃ f g : Kˣ → ℝ, y ∉ bad →
      torusL2 (prepCol Q y - f) ≤ R / Real.sqrt q ∧
      torusL2 (evalOpenPath K hq w *ᵥ prepCol Q y - g) ≤ R / Real.sqrt q ∧
      |npair f g| ≤ R * Real.sqrt q / (q - 1) := by
    by_cases hy : y ∈ bad
    · exact ⟨0, 0, fun hn ↦ absurd hy hn⟩
    obtain ⟨S, F, G, ι, e, b, a, d⟩ := p y hy
    refine ⟨movingTrace ι F, movingTrace ι G, fun _ ↦ ⟨a, d, ?_⟩⟩
    rw [← card_units_real hq]
    exact e.pair.trans (by gcongr)
  choose f g hf using h
  have hr0 : 0 < R := zero_lt_one.trans_le hr
  have hq1 : 0 < q - 1 := by linarith [five_le_card hq]
  refine (abs_openPathNormTrace_le_of_sheaf_columns hq w gram bad f g
    (by positivity) (by positivity) (by positivity) (fun y hy ↦ (hf y hy).1)
    (fun y hy ↦ (hf y hy).2.1) (fun y hy ↦ (hf y hy).2.2)).trans ?_
  exact budget (five_le_card hq) hr (openPathNormBound_nonneg w) hR few

/-- No sheaf construction is needed over fields smaller than the error budget. -/
def GeometricInputs : Prop :=
  ∃ B : ℝ, 2 ≤ B ∧ ∀ w : OpenPath, AdmissibleOpenPath w →
    ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
      (hq : Fintype.card K % 4 = 1), 3 < ringChar K →
        B ^ wordComplexity w < (Fintype.card K : ℝ) → EndpointModels hq w (B ^ wordComplexity w)

theorem geometricInputs_of_uniformGeometry (h : UniformGeometry) : GeometricInputs := by
  obtain ⟨B, hb, p⟩ := h
  refine ⟨B, hb, ?_⟩
  intro w hw K _ _ _ _ hq hc _
  exact (p w hw K hq hc).some.endpoints hw

theorem openWord_of_geometricInputs (h : GeometricInputs) :
    Rows6To23.OpenWordCancellationStmt := by
  obtain ⟨B, hb, p⟩ := h
  have hb' : 1 ≤ B := by linarith
  refine ⟨9, B ^ 2, by norm_num, one_le_pow₀ hb', ?_⟩
  intro w hw K _ _ _ hq hc
  have : Fact (ringChar K ≠ 2) := ⟨by omega⟩
  rw [← pow_mul, mul_comm 2, pow_mul]
  let R := B ^ wordComplexity w
  have hr : 1 ≤ R := one_le_pow₀ hb'
  have hn : openPathNormBound w ≤ R :=
    (openPathNormBound_le_two_pow_complexity w).trans (pow_le_pow_left₀ (by norm_num) hb _)
  by_cases ht : R < (Fintype.card K : ℝ)
  · exact (p w hw K hq hc ht).bound hr hn
  have hs : Real.sqrt (Fintype.card K) ≤ R :=
    Real.sqrt_le_iff.mpr ⟨by linarith, (le_of_not_gt ht).trans (by nlinarith)⟩
  refine (abs_openPathNormTrace_le hq (abs_torusVertexV_le_two hq)
    (MellinMultConv.norm_mellinSignedSum_le_two hq) w).trans (hn.trans ?_)
  apply (le_div_iff₀ (by positivity : 0 < Real.sqrt (Fintype.card K))).mpr
  change R * _ ≤ 9 * R ^ 2
  nlinarith

end Reduction

section Rows

open Paley.FreeProb

theorem row5_of_geometricInputs (h : GeometricInputs) :
    paleyCliqueConst ≤ ((Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) : ℝ) : EReal) ∧
      Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) < (68634297 / 100000000 : ℝ) :=
  Row5ExactFrozen.cliqueBound_c68634297_of_mellinOnly_openWord
    (Row5FromMellinOnlyOpenWord.mellinOnlyOpenWordCancellationStmt_of_openWord
      (openWord_of_geometricInputs h))

theorem row6_of_geometricInputs (h : GeometricInputs) :
    paleyCliqueConst < ((68030 / 100000 : ℝ) : EReal) :=
  Row6FromOpenWordOnly.paleyCliqueConst_lt_68030_of_openWord_and_modelEdge
    (openWord_of_geometricInputs h) Row6FiberUniformAndShardCertPush.row6ModelEdgeStmt_unconditional

open Rows7To12FromOpenWordCascadePush

/-- For these rows the separate model comparisons are still needed. -/
theorem rows7To12_of_geometricInputs (h : GeometricInputs) :
    (Row7Comparison → paleyCliqueConst < ((66605 / 100000 : ℝ) : EReal)) ∧
    (Row8Comparison → paleyCliqueConst < ((66195 / 100000 : ℝ) : EReal)) ∧
    (Row9Comparison → paleyCliqueConst < ((65785 / 100000 : ℝ) : EReal)) ∧
    (Row10Comparison → paleyCliqueConst < ((64180 / 100000 : ℝ) : EReal)) ∧
    (Row11Comparison → paleyCliqueConst < ((63299 / 100000 : ℝ) : EReal)) ∧
    (Row12Comparison → paleyCliqueConst < ((5 / 8 : ℝ) : EReal)) := by
  have p := openWord_of_geometricInputs h
  exact ⟨row7 p, row8 p, row9 p, row10 p, row11 p, row12 p⟩

end Rows

section UniformConstruction

open Matrix AppendixAPreparation Paley.FreeProb AppendixAMellinStep

local notation "q" => (Fintype.card K : ℝ)
variable {ι : E →+* ℂ} {w : OpenPath} {r : MonodromyRecord}
  {hq : Fintype.card K % 4 = 1} {R : ℝ}

/-- The path pays for the growth of the rank. In particular the final
rank never has to be bounded separately from the starting data. -/
theorem terminal_rank {P : Family K} (p : P.Run r w.reverse)
    (t : SheafRecordData G (applyOpenPath r w.reverse)) :
    (genericRank G : ℤ) ≤ 4 ^ wordComplexity w * tt r := by
  have ht := tt_applyOpenPath_le_four_pow p.chain
  rw [wordComplexity_reverse, tt, t.rank] at ht
  exact (le_add_of_nonneg_right (t.extra_eq.symm ▸ defect_nonneg t.lisse :
    0 ≤ (applyOpenPath r w.reverse).eval extra)).trans ht

private theorem size_bound {P : Family K} (p : P.Run r w.reverse)
    (t : Column ι r w.reverse F G) (hs : (S.card : ℝ) ≤ R) (hr : (tt r : ℝ) ≤ R) :
    ((S.card - 1 : ℕ) : ℝ) * (genericRank F * (genericRank G : ℝ)) ≤
      4 ^ wordComplexity w * R ^ 3 := by
  have ha : (genericRank F : ℤ) ≤ tt r := by
    rw [tt, t.start.rank, t.start.extra_eq]
    exact le_add_of_nonneg_right t.positive.le
  have hf : (genericRank F : ℝ) ≤ R := (show (genericRank F : ℝ) ≤ (tt r : ℝ) by
    exact_mod_cast ha).trans hr
  have hg : (genericRank G : ℝ) ≤ 4 ^ wordComplexity w * (tt r : ℝ) := by
    exact_mod_cast terminal_rank p t.finish
  have hS : ((S.card - 1 : ℕ) : ℝ) ≤ R := (Nat.cast_le.mpr (Nat.sub_le _ _)).trans hs
  have hR : 0 ≤ R := (Nat.cast_nonneg _).trans hs
  have hg' : (genericRank G : ℝ) ≤ 4 ^ wordComplexity w * R := hg.trans (by gcongr)
  calc
    _ ≤ R * (R * (4 ^ wordComplexity w * R)) := by gcongr
    _ = _ := by ring

attribute [local instance] Joint.grp Joint.normal

/-- At each step the actual sheaf used for the trace is tracked.
For ordinary letters this is the tensor product itself. For Mellin letters
one still needs reflection of simplicity on the middle summand and transport
through any final mask. -/
inductive Transition (P : Family K) (r : MonodromyRecord) (x : OpenPath)
    (A : WeilSheaf K 2 (puncturedAffineLine K S)) :
    OpenLetter → (T : Finset K) → WeilSheaf K 2 (puncturedAffineLine K T) → Prop
  | det (l : DetLetter) {T} (B : WeilSheaf K 2 (puncturedAffineLine K T))
      (data : SheafRecordData B (applyOpenLetter (applyOpenPath r x) (.det l)))
      (simple : B.IsGeometricallyIrreducible) : Transition P r x A (.det l) T B
  | tensor (k : ℕ) (h : SheafRecordData A (applyOpenPath r x)) (D : TensorInertia h k)
      (J : Joint) (i : J.axis) (simple : J.X.rep.IsIrreducible)
      (span : StalkSpan (ProductCriterion.product J.B J.X [i]) (ordinary_lisse h.marks h.lisse k))
      (member : (ordinary h.marks k A).IsGeometricallyIrreducible →
        P.mem (opOrdinary (applyOpenPath r x) (k + 1)))
      (factor : J.Splits → ¬ Ready r x (.ordinary (k + 1))) :
    Transition P r x A (.ordinary (k + 1)) S (ordinary h.marks k A)
  | mellin (a b : ℕ) {T} (B : WeilSheaf K 2 (puncturedAffineLine K T))
      (data : SheafRecordData B (applyOpenLetter (applyOpenPath r x) (.mellin a b)))
      (J : Joint) (simple : J.X.rep.IsIrreducible)
      (compare : CompareInsertion P J (applyOpenPath r x) (.mellin a b))
      (factor : J.Splits → ¬ Ready r x (.mellin a b))
      (reflect : J.SimpleProducts → B.IsGeometricallyIrreducible) :
    Transition P r x A (.mellin a b) T B

variable {P : Family K} {T : Finset K} {A : WeilSheaf K 2 (puncturedAffineLine K T)}

theorem Transition.advance {x : OpenPath} {l : OpenLetter}
    (p : Transition P r x A l S G) (h : Ready r x l) :
    P.Insert (applyOpenPath r x) l ∧ G.IsGeometricallyIrreducible ∧
      SheafRecordData G (applyOpenLetter (applyOpenPath r x) l) := by
  cases p with
  | det _ _ data simple => exact ⟨trivial, simple, data⟩
  | tensor k t D J i simple span member factor =>
    have hp := (J.dichotomy simple).resolve_right fun f ↦ factor f h
    have hg := span.simple (hp [i] (by simp))
    exact ⟨⟨k, _, A, t, _, rfl, D.realize, member hg, ordinary_samples _ _⟩, hg, D.realize⟩
  | mellin a b B data J simple cmp factor reflect =>
    have hn : ¬ J.Splits := fun f ↦ factor f h
    exact ⟨(insert_or_split simple cmp).resolve_right hn,
      reflect ((J.dichotomy simple).resolve_right hn), data⟩

/-- A path issues from one actual initial sheaf. Transition data need only
be supplied under the inductive hypotheses on the previous sheaf. -/
inductive Follow (P : Family K) (ι : E →+* ℂ) (hq : Fintype.card K % 4 = 1)
    (r : MonodromyRecord) (F : WeilSheaf K 2 (puncturedAffineLine K S)) (a : ℝ) :
    OpenPath → (T : Finset K) → WeilSheaf K 2 (puncturedAffineLine K T) → ℝ → Prop
  | start (m : P.mem r) : Follow P ι hq r F a [] S F a
  | step {T U} {A : WeilSheaf K 2 (puncturedAffineLine K T)} {v : OpenPath} {b d : ℝ}
      (l : OpenLetter) (B : WeilSheaf K 2 (puncturedAffineLine K U))
      (past : Follow P ι hq r F a v T A b)
      (next : A.IsGeometricallyIrreducible → SheafRecordData A (applyOpenPath r v.reverse) →
        Transition P r v.reverse A l U B)
      (err : torusL2 (movingTrace ι B - evalOpenLetter K hq l *ᵥ movingTrace ι A) ≤
        d / Real.sqrt q) :
    Follow P ι hq r F a (l :: v) U B (d + openLetterNormBound l * b)

/-- Simplicity, the trace comparison and the record run now follow together.
There is no hypothesis asserting the product criterion for the whole path. -/
theorem Follow.run {a b : ℝ} (p : Follow P ι hq r F a w T A b)
    (hf : F.IsGeometricallyIrreducible) (t : SheafRecordData F r) (z : OpenPath)
    (ha : AdmissibleChronological (w.reverse ++ z))
    (hp : SimultaneouslyPrepared r (w.reverse ++ z)) :
    P.Run r w.reverse ∧ A.IsGeometricallyIrreducible ∧
      SheafRecordData A (applyOpenPath r w.reverse) ∧
      TraceRun K ι hq r (movingTrace ι F) a w (movingTrace ι A) b := by
  induction p generalizing z with
  | start m => exact ⟨m, hf, t, .nil⟩
  | @step T U C v b d l B past next err ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append] at ha hp
    obtain ⟨run, simple, data, tr⟩ := ih (l :: z) ha hp
    have ready := ready_of_prefix ha
      (simultaneouslyPrepared_append (X := v.reverse) (Y := l :: z) hp) run
    obtain ⟨ins, hg, recd⟩ := (next simple data).advance ready
    have finish : SheafRecordData B (applyOpenPath r (l :: v).reverse) := by
      rw [List.reverse_cons, applyOpenPath_append]
      exact recd
    exact ⟨by rw [List.reverse_cons]; exact run.snoc ins, hg, finish, .cons l B finish tr err⟩

/-- The remaining data on the common open concern purity and the two
tensor products, independently of the product criterion. -/
structure PairData (ι : E →+* ℂ) (F G : WeilSheaf K 2 (puncturedAffineLine K S)) : Prop where
  initial : F.IsGeometricallyIrreducible
  positive : 0 < defect F
  pureF : F.IsPunctuallyPureOfWeight ι 0
  pureG : G.IsPunctuallyPureOfWeight ι 0
  dual : ∀ h : G.IsLisse, defect (G.dual h) = defect G
  product : TameEuler (F.tensorObj G initial.1)
  productDual : ∀ h : G.IsLisse, TameEuler (F.tensorObj (G.dual h) initial.1)

/-- The leaf data of a variation. The same preparation works for every good
moving point. The path starting at that leaf is only needed if it passes
the tests. Each individual budget is for one loss or one starting size. -/
def Candidate (hq : Fintype.card K % 4 = 1) (w : OpenPath) (R : ℝ)
    (r : MonodromyRecord) : Prop :=
  ∃ (Q : Matrix Kˣ Kˣ ℝ) (bad : Finset Kˣ) (ι : E →+* ℂ), (bad.card : ℝ) ≤ R ∧
    (tt r : ℝ) ≤ R ∧ ∀ y ∉ bad,
      ∃ (S : Finset K) (F : WeilSheaf K 2 (puncturedAffineLine K S)) (a d : ℝ),
        SheafRecordData F r ∧ (S.card : ℝ) ≤ R ∧ a ≤ R ∧ d ≤ R ∧
        Prepare ι hq y Q d (a / Real.sqrt q) (movingTrace ι F) ∧
        (FullyPrepared r w.reverse →
          ∃ (P : Family K) (G : WeilSheaf K 2 (puncturedAffineLine K S)) (b : ℝ),
            PairData ι F G ∧ b ≤ R ∧ Follow P ι hq r F a w S G b)

theorem models_of_variation (hw : AdmissibleOpenPath w) (hr : 1 ≤ R)
    (hq' : R < (Fintype.card Kˣ : ℝ))
    (v : Variation (Candidate hq w R) (preparationTests w.reverse)) :
    EndpointModels hq w (4 ^ wordComplexity w * R ^ 3) := by
  obtain ⟨s, ⟨Q, bad, ι, few, hsize, hy⟩, prep⟩ := v.prepared
  have hR : R ≤ 4 ^ wordComplexity w * R ^ 3 := by
    calc
      _ ≤ R ^ 3 := le_self_pow₀ hr (by decide)
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  obtain ⟨x, hx⟩ : ∃ x, x ∉ bad := by
    by_contra! h
    have e : bad = Finset.univ := Finset.eq_univ_of_forall h
    rw [e, Finset.card_univ] at few
    exact (not_le.mpr hq') few
  obtain ⟨_, _, _, _, _, _, _, hd, p, _⟩ := hy x hx
  refine ⟨Q, bad, p.bounds.1.mono (hd.trans hR), few.trans hR, fun y h ↦ ?_⟩
  obtain ⟨S, F, a, d, t, hs, ha, _, start, finish⟩ := hy y h
  obtain ⟨P, G, b, e, hb, path⟩ := finish prep
  have hw' := (admissibleChronological_reverse_iff w).mpr hw
  obtain ⟨run, simple, recd, tr⟩ :=
    path.run e.initial t [] (by simpa using hw') (by simpa using prep.1)
  have c : Column ι s w.reverse F G :=
    ⟨t, recd, e.initial, e.positive, fun _ ↦ simple, e.pureF, e.pureG, e.dual _,
      e.product, e.productDual _⟩
  refine ⟨S, F, G, ι, c.endpoints hw' prep run, size_bound run c hs hsize, ?_, ?_⟩
  · exact start.bounds.2.trans (div_le_div_of_nonneg_right (ha.trans hR) (by positivity))
  exact (tr.error start.bounds.2).trans (div_le_div_of_nonneg_right (hb.trans hR) (by positivity))

/-- A local route to the endpoint hypothesis. The increase of the base
pays for punctures, two ranks and the growth along the run. -/
theorem geometricInputs_of_variation (B : ℝ) (hB : 2 ≤ B)
    (p : ∀ w : OpenPath, AdmissibleOpenPath w →
      ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
        (hq : Fintype.card K % 4 = 1), 3 < ringChar K →
        B ^ wordComplexity w < (Fintype.card Kˣ : ℝ) →
          Variation (Candidate hq w (B ^ wordComplexity w)) (preparationTests w.reverse)) :
    GeometricInputs := by
  have hb : 1 ≤ B := by linarith
  have hc := one_le_pow₀ hb (n := 3)
  refine ⟨4 * B ^ 3, by linarith, ?_⟩
  intro w hw K _ _ _ _ hq hchar h
  have hl : 1 ≤ wordComplexity w := by
    apply le_trans _ (length_le_wordComplexity_of_admissible hw)
    obtain ⟨x, hx, _⟩ := hw.1
    exact List.length_pos_of_mem hx
  rw [mul_pow, ← pow_mul, mul_comm 3, pow_mul] at h ⊢
  have hh : B ^ wordComplexity w < (Fintype.card Kˣ : ℝ) := by
    rw [card_units_real hq]
    have hr := one_le_pow₀ hb (n := wordComplexity w)
    have h4 : (4 : ℝ) ≤ 4 ^ wordComplexity w := le_self_pow₀ (by norm_num) (by omega)
    have hr' : B ^ wordComplexity w ≤ (B ^ wordComplexity w) ^ 3 :=
      le_self_pow₀ hr (by decide)
    nlinarith
  exact models_of_variation hw (one_le_pow₀ hb) hh (p w hw K hq hchar hh)

/-- A sufficient geometric construction. Supply directions detecting the
tests, and realize each choice within the linear support budget.
The construction need not pick a preparation or prove terminal simplicity. -/
theorem geometricInputs_of_directions (B : ℝ) (hB : 2 ≤ B)
    (p : ∀ w : OpenPath, AdmissibleOpenPath w →
      ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
        (hq : Fintype.card K % 4 = 1), 3 < ringChar K →
        B ^ wordComplexity w < (Fintype.card Kˣ : ℝ) →
          ∃ (s : MonodromyRecord) (gs : List MaskDirection),
            Detects gs (preparationTests w.reverse) ∧
            ∀ v n, Perturb gs s v n → 2 + 2 * n ≤ 12 * wordComplexity w + 6 →
              Candidate hq w (B ^ wordComplexity w) v) : GeometricInputs := by
  apply geometricInputs_of_variation B hB
  intro w hw K _ _ _ _ hq hc h
  obtain ⟨s, gs, d, model⟩ := p w hw K hq hc h
  apply variation_of_directions (u := s) d
  intro v n step hn
  have ht := test_count w.reverse
  rw [List.length_reverse] at ht
  have hl := length_le_wordComplexity_of_admissible hw
  exact model v n step (by omega)

end UniformConstruction

end Paley.Arithmetic.AppendixAWeil
