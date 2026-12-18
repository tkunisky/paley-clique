/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.Toolkit.GeometricChain
public import Paley.Arithmetic.Toolkit.UnifiedCombinatorics
public import Paley.Arithmetic.Toolkit.MovingBettiControl
public import Paley.Arithmetic.NecklaceTwistedOrigin
public import Paley.Arithmetic.TameRiemannHurwitz
public import Paley.Arithmetic.Row5ExactFrozenAndMixedPerm
public import Paley.FreeProb.Row6FromOpenWordOnly
public import Paley.FreeProb.Row6FiberUniformAndShardCert
import all Paley.Arithmetic.MellinModTwoEuler
import all Paley.Arithmetic.NecklaceTwistedOrigin
import all Paley.Arithmetic.NecklaceMiddleConvStep
import all Paley.Arithmetic.NecklaceLocalFourier
import all Paley.Arithmetic.NecklaceKatzSealing
import all Paley.Arithmetic.Toolkit.DilatedLegendreChains
import all Paley.Arithmetic.Toolkit.MovingBettiControl

/-!
# Local records on punctured lines and the prepared column argument

Use ordinary direct images at the boundary, including infinity.
The tame Euler formula on the open is separate from the calculation on the completion.
All punctures in this presentation are rational. Coefficients are over the algebraic
closure of the 2-adic field.

The entry point for the word argument is `run_of_lifts`.
It uses only earlier letters to exclude a switch before the next insertion.
The hypotheses on the operators are in `Family` and `Family.Insert`.
They include the actual inertia comparisons, the twisted Fourier origin and the
Mellin vanishing-cycle comparison. The finite cover theorem supplies the tame Euler
formula in the finite-monodromy case.

The analytic reduction is conditional. `UniformGeometry` asks for prepared columns,
local approximation errors, purity, the product criterion and uniform size bounds.
From these data `openWord` gives cancellation with constants 9 and the square of
the input growth base. No preparation of an abstract record alone supplies these data.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.Arithmetic.AppendixAWeil

open AlgebraicGeometry CategoryTheory WeilSheaf
open scoped ProEtale
open MellinModTwoEuler TameCurveBound NecklaceMC NecklaceLocalFourier
open NecklaceSealing NecklaceTwistedOrigin
open MonodromyRecord StabilizerStripping AppendixACofactor AppendixAAdmissible
open AppendixAPermTransport AppendixAUnified AppendixASheaf AppendixAGeomChain
open AppendixAColumnL2 AppendixAL2

local notation "E" => PadicAlgCl 2

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
  {S : Finset K}

local notation "U" => puncturedAffineLine K S
local notation "J" => puncturedAffineLineIncl K S
local notation "baseIncl " k:max => puncturedAffineLineIncl k (LegendreSheaf.punctures k)

section Boundary

/-- A generic stalk, chosen independently of the sheaf. -/
def basePoint (S : Finset K) : (puncturedAffineLine K S).finitePoints :=
  Classical.choice (show Nonempty (puncturedAffineLine K S).finitePoints from by
    obtain ⟨x, hx⟩ := (puncturedAffineLine K S ↘ Spec (.of K)).exists_mem_finitePoints
    exact ⟨⟨x, hx⟩⟩)

def genericRank (F : WeilSheaf K 2 (puncturedAffineLine K S)) : ℕ :=
  Module.finrank E (F.stalk (basePoint S)).carrier

def fixedRank (F : WeilSheaf K 2 (puncturedAffineLine K S)) (x : K) : ℕ :=
  rationalStalkRank ((directImage J).obj F) x

def infinityRank (F : WeilSheaf K 2 (puncturedAffineLine K S)) : ℕ :=
  Module.finrank E (((directImage (J ≫ chart K)).obj F).stalk (infinity K)).carrier

/-- Extra punctures where the sheaf extends contribute zero. -/
def defect (F : WeilSheaf K 2 (puncturedAffineLine K S)) : ℤ :=
  ∑ x ∈ S \ LegendreSheaf.punctures K, ((genericRank F : ℤ) - fixedRank F x)

variable {F G : WeilSheaf K 2 (puncturedAffineLine K S)}

theorem defect_congr (e : F.obj.carrier ≅ G.obj.carrier) : defect F = defect G := by
  have hr : genericRank F = genericRank G := rank_of_geometric_iso (basePoint S) e
  let j := Scheme.Hom.geometricFiberMap J (comp_over J (Spec (.of K)))
  have hd : ((directImage J).obj F).obj.carrier ≅ ((directImage J).obj G).obj.carrier :=
    (ProEtale.adicLowerStar 2 j).mapIso e
  unfold defect
  rw [hr]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [fixedRank, fixedRank, point_rank, point_rank]
  rw [show Module.finrank E (((directImage J).obj F).stalk (linePoint x)).carrier =
    Module.finrank E (((directImage J).obj G).stalk (linePoint x)).carrier from
      rank_of_geometric_iso (linePoint x) hd]

theorem defect_nonneg (hf : F.IsLisse) : 0 ≤ defect F := by
  refine Finset.sum_nonneg fun x _ ↦ sub_nonneg.mpr ?_
  rw [fixedRank, point_rank]
  exact_mod_cast finrank_stalk_directImage_le (puncturedDatum S F hf) (basePoint S) (linePoint x)

theorem defect_mask (hf : F.IsLisse) {T : Finset K} (ht : T.Nonempty)
    (hs : T ⊆ S) (hm : T ⊆ LegendreSheaf.punctures K) :
    defect (maskTwistOnPunctured S T hs F) = defect F := by
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hr : fixedRank (maskTwistOnPunctured S T hs F) x = fixedRank F x :=
    outside_mask hs ht hf (fun h ↦ (Finset.mem_sdiff.mp hx).2 (hm h))
  rw [hr, genericRank, finrank_stalk_maskTwistOnPunctured]
  rfl

private theorem constant_defect :
    defect (adicConstant K 2 U) = 0 := by
  have : SmoothOfRelativeDimension 1 (affineLine K ↘ Spec (.of K)) := by
    simpa using AffineSpace.smoothOfRelativeDimension_over PUnit.{1} (Spec (.of K))
  let A := adicConstant K 2 (affineLine K)
  obtain ⟨e⟩ := (isLisse_adicConstant K 2 (affineLine K)).nonempty_iso_directImage_upperStar
    J (J).denseRange
  have h : A ≅ (directImage J).obj (adicConstant K 2 U) :=
    e ≪≫ (directImage J).mapIso (upperStarAdicConstantIso J)
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  rw [fixedRank, point_rank,
    ← (nonempty_equiv_stalk_of_iso h (linePoint x)).some.toLinearEquiv.finrank_eq,
    genericRank]
  have h₁ : Module.finrank E ((adicConstant K 2 U).stalk (basePoint S)).carrier = 1 :=
    ProEtale.finrank_geometricStalkFunctor_unit
      ((U ↘ Spec (.of K)).geometricFiberPointOfFinitePoint (basePoint S))
  have h₂ : Module.finrank E (A.stalk (linePoint x)).carrier = 1 :=
    ProEtale.finrank_geometricStalkFunctor_unit
      ((affineLine K ↘ Spec (.of K)).geometricFiberPointOfFinitePoint (linePoint x))
  rw [h₁, h₂, sub_self]

/-- A nonzero quotient to the unit would trivialize the geometric local system. -/
theorem coinvariants_zero (hg : F.IsGeometricallyIrreducible) (hd : 0 < defect F) :
    Subsingleton (F.geometricCoinvariants hg.1).carrier := by
  have : IrreducibleSpace (U ↘ Spec (.of K)).geometricFiber :=
    (puncturedDatum S F hg.1).irreducibleSpace_geometricFiber
  apply coinvariants_of_hom_unit_eq_zero
  intro f
  by_contra hf
  have hi : ProEtale.IsIrreducibleAdicLocalSystem F.obj.carrier := hg
  have := hi.isIso_of_ne_zero ProEtale.isIrreducibleAdicLocalSystem_unit f hf
  have e := asIso f
  rw [defect_congr (G := adicConstant K 2 U) e, constant_defect] at hd
  exact lt_irrefl _ hd

attribute [local instance] extensionFintype extensionDecidableEq

private theorem completion_formula {L : Type} [Field L] [Finite L] [Fact (ringChar L ≠ 2)]
    (D : LisseOnDenseOpen L 2)
    (hg : D.sheaf.IsGeometricallyIrreducible)
    (hc : Subsingleton (D.sheaf.geometricCoinvariants hg.1).carrier) :
    compactlySupportedEulerChar D.directImage + (Module.finrank E (atInfinity D).carrier : ℤ) =
      -(Module.finrank E ((completion D).compactlySupportedCohomology 1).carrier : ℤ) := by
  let := Fintype.ofFinite L
  classical
  have := D.irreducibleSpace_geometricFiber
  let H := (completion D).compactlySupportedCohomology 1
  have hi := Series.trace (atInfinity D) (R := ⊤) (fun _ _ ↦ trivial)
  have hs := Series.trace H (R := ⊤) (fun _ _ ↦ trivial)
  have h := (((geometric_series D.directImage).add hi).add hs).eq_zero Series.zero (by
    intro n hn
    rw [affine_sum _ hn]
    apply add_eq_zero_iff_eq_neg.mpr
    change (∑ x, D.directImage.affineLineTraceFunction n x) + tr (atInfinity D) n = -tr H n
    rw [← sum_line D hn, altTrace, finsum_eq_single _ 1]
    · simp [H, tr, completion]
    intro r hr
    have := concentrated (D.j ≫ chart L) hg hc r hr
    rw [LinearMap.trace_eq_zero_of_subsingleton, smul_zero])
  rw [altTrace_zero, pow_zero, pow_zero, LinearMap.trace_one, LinearMap.trace_one] at h
  apply eq_neg_of_add_eq_zero_left
  exact_mod_cast h

/-- Positive extra defect removes both endpoint cohomology groups, including in rank one. -/
theorem parabolic_euler (hg : F.IsGeometricallyIrreducible) (hd : 0 < defect F) :
    compactlySupportedEulerChar ((directImage J).obj F) + infinityRank F =
      -(Module.finrank E (((directImage (J ≫ chart K)).obj F).compactlySupportedCohomology
        1).carrier : ℤ) :=
  completion_formula (puncturedDatum S F hg.1) hg (coinvariants_zero hg hd)

end Boundary

section Masks

open LegendreSheaf

variable {F : WeilSheaf K 2 (puncturedAffineLine K S)} (hs : punctures K ⊆ S)

def roots (K : Type) [Field K] (m : Fin 4) : Finset K :=
  maskSet (fin4ToMask m).1 (fin4ToMask m).2

theorem roots_sub (K : Type) [Field K] (m : Fin 4) : roots K m ⊆ punctures K :=
  maskSet_subset _ _

omit [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)] in
include hs in
theorem roots_subset (m : Fin 4) : roots K m ⊆ S := (roots_sub K m).trans hs

/-- Use the identity functor for the empty mask. -/
def twist (F : WeilSheaf K 2 (puncturedAffineLine K S)) (m : Fin 4) :
    WeilSheaf K 2 (puncturedAffineLine K S) :=
  if m = 0 then F else maskTwistOnPunctured S (roots K m) (roots_subset hs m) F

omit [DecidableEq K] in
theorem twist_geom (hg : F.IsGeometricallyIrreducible) (m : Fin 4) :
    (twist hs F m).IsGeometricallyIrreducible := by
  unfold twist
  split
  · exact hg
  exact isGeometricallyIrreducible_maskTwistOnPunctured _ _ _ hg

omit [DecidableEq K] in
theorem twist_rank (F : WeilSheaf K 2 (puncturedAffineLine K S)) (m : Fin 4) :
    genericRank (twist hs F m) = genericRank F := by
  by_cases h : m = 0
  · rw [twist, ite_eq_left h]
  rw [twist, ite_eq_right h]
  exact finrank_stalk_maskTwistOnPunctured _ _ _ _ _

theorem twist_defect (hf : F.IsLisse) (m : Fin 4) :
    defect (twist hs F m) = defect F := by
  unfold twist
  split
  · rfl
  next h =>
    apply defect_mask hf _ _ (roots_sub K m)
    fin_cases m
    · exact (h rfl).elim
    · exact ⟨1, Finset.mem_singleton_self _⟩
    · exact ⟨0, Finset.mem_singleton_self _⟩
    · exact ⟨0, by simp [roots, fin4ToMask, maskSet, punctures]⟩

/-- Tame Euler formula, on the lisse open only. -/
def TameEuler (F : WeilSheaf K 2 (puncturedAffineLine K S)) : Prop :=
  compactlySupportedEulerChar F = (1 - (S.card : ℤ)) * genericRank F

section FiniteCover

open TameRH FiniteGaloisEulerChar
open scoped IsMulCommutative

attribute [local instance] CyclicQuotient.overZ CyclicQuotient.sep CyclicQuotient.ft
  CyclicQuotient.qc CyclicQuotient.overQ CyclicQuotient.etale CyclicQuotient.finite

omit [DecidableEq K] in
/-- A source of the open Euler formula when the representation comes from a finite cover.
It can be applied to each twist and to either tensor product in the terminal pairing. -/
theorem tameEuler_of_cover {G : Type} [Group G] [Fintype G] {V : Scheme}
    [V.Over (Spec (.of K))] [IsSeparated (V ↘ Spec (.of K))]
    [LocallyOfFiniteType (V ↘ Spec (.of K))] [QuasiCompact (V ↘ Spec (.of K))]
    (π : GaloisCover K G V U) (R : ∀ g, CyclicQuotient π g)
    (ρ : ∀ i : ℤ, G →* Module.End E
      ((adicConstant K 2 V).compactlySupportedCohomology i).carrier)
    (hρ : ∀ g, IsDeckAction (l := 2) ρ g (R g).torsor)
    (W : G →* Module.End E (F.stalk (basePoint S)).carrier)
    (hF : ∀ i, Nonempty ((F.compactlySupportedCohomology i).carrier ≃ₗ[E]
      invariantsSubmodule (tensorRep W (ρ i))))
    (P : ∀ g, PuncturedModel K (R g).Z) (Q : PuncturedModel K U)
    (f : ∀ g, TameCover (P g) Q) (he : ∀ g, (f g).Extends (R g).q) :
    TameEuler F :=
  (eulerChar_tame_finiteMonodromy_puncturedAffineLine S π R ρ hρ F (basePoint S)
    W hF P Q f he).trans (mul_comm _ _)

end FiniteCover

include hs in
theorem affine_euler (h : TameEuler F) :
    compactlySupportedEulerChar ((directImage J).obj F) =
      fixedRank F 0 + (fixedRank F 1 : ℤ) - (genericRank F + defect F) := by
  have he := compactlySupportedEulerChar_puncturedAffineLine F
  unfold TameEuler at h
  rw [h] at he
  have ha := Finset.sum_sdiff hs (f := fun x ↦ (fixedRank F x : ℤ))
  have hb : (∑ x ∈ punctures K, (fixedRank F x : ℤ)) = fixedRank F 0 + (fixedRank F 1 : ℤ) := by
    simp [punctures]
  rw [hb] at ha
  have hc : (punctures K).card = 2 := by simp [punctures]
  unfold defect
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.card_sdiff_of_subset hs, Nat.cast_sub (Finset.card_le_card hs), hc]
  unfold fixedRank at *
  push_cast
  linear_combination -he - ha

end Masks

section Jordan

open Scheme Scheme.FiniteEtale ProEtale WeilGroup

/-- Nullities of powers read a block of length k as min(n,k). -/
def truncation (i : Fin 3) (p : Fin 3 → Bool) (n : ℕ) : Test
  | .defect => 0
  | .block m c j => if m = i ∧ p c then min n (j + 1) else 0

/-- The inertia operator on a geometric stalk and a power killing its finite characters. -/
structure LocalOperator where
  space : ModuleCat.{1} E
  action : Module.End E space
  exponent : ℕ

/-- The power that kills the finite characters includes the pooled sector.
The two other sequences distinguish the trivial and quadratic parts. -/
def JordanProfile {V : ModuleCat.{1} E}
    {H : Type*} [Group H] (ρ : Representation E H V) (I : Subgroup H)
    (i : Fin 3) (u : MonodromyRecord) (r p : ℕ) (A : LocalOperator) : Prop :=
  ∃ (g : I) (m : ℕ), (0 < m ∧ Nat.Coprime p m ∧ Even m) ∧
    A = ⟨V, ρ g, m⟩ ∧
    (∀ x : I, ρ x ∈ Algebra.adjoin E ({ρ g} : Set (Module.End E V)) ∧
      ∃ j : ℕ, (ρ x - ρ g ^ j) ^ (r + 1) = 0) ∧
    (∀ n : ℕ, u.eval (truncation i (fun c ↦ c == 0) n) =
      Module.finrank E (LinearMap.ker ((ρ g - 1) ^ n))) ∧
    (∀ n : ℕ, u.eval (truncation i (fun c ↦ c == 1) n) =
      Module.finrank E (LinearMap.ker ((ρ g + 1) ^ n))) ∧
    (∀ n : ℕ, u.eval (truncation i (fun _ ↦ true) n) =
      Module.finrank E (LinearMap.ker ((ρ g ^ m - 1) ^ n))) ∧
    ∀ n ≥ r, Module.finrank E (LinearMap.ker ((ρ g ^ m - 1) ^ n)) = r

/-- Restriction of the Weil fundamental representation to a boundary inertia group. -/
def AtBoundary {X C : Scheme} [X.Over (Spec (.of K))] [C.Over (Spec (.of K))]
    [IsCurve (C ↘ Spec (.of K))] [GeometricallyConnected (C ↘ Spec (.of K))]
    [ConnectedSpace C] [IsIntegral C] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of K))]
    [Smooth (C ↘ Spec (.of K))] [IsCurve (X ↘ Spec (.of K))]
    [GeometricallyConnected (X ↘ Spec (.of K))] [ConnectedSpace X] [Nonempty X]
    [IsRegular (X ↘ Spec (.of K)).geometricFiber]
    [ConnectedSpace (X ↘ Spec (.of K)).geometricFiber]
    (j : X ⟶ C) [IsOpenImmersion j] [QuasiCompact j] [j.IsOver (Spec (.of K))]
    (F : WeilSheaf K 2 X) (hf : F.IsLisse) (x : C) (i : Fin 3)
    (u : MonodromyRecord) (r : ℕ) (A : LocalOperator) : Prop :=
  ∃ (hx : x ∉ Set.range j.base) (s : Spec (.of (AlgebraicClosure K)) ⟶ X)
    (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
    (_ : CompactSpace G) (_ : ∀ P, MulAction G ((fiber s).obj P))
    (_ : PreGaloisCategory.IsFundamentalGroup (fiber s) G)
    (B : BasePointData (ofFundamentalGroup (X ↘ Spec (.of K)) s G)),
    JordanProfile (fundamentalRep
      (universalLisseMonodromy 2 (X ↘ Spec (.of K)).geometricFiber K)
      B.weilMonodromyData F hf)
      (boundaryInertia (p := C ↘ Spec (.of K)) (pU := X ↘ Spec (.of K))
        j s G ⟨x, hx⟩) i u r (ringChar K) A

/-- The three marks in the projective chart. -/
def mark (K : Type) [Field K] [Fintype K] (i : Fin 3) :
    ProjectiveLine (Spec (.of K)) :=
  if i = 2 then (infinity K).val
  else chart K (linePoint (if i = 0 then (0 : K) else 1)).val

def InertiaAt (F : WeilSheaf K 2 (puncturedAffineLine K S)) (hf : F.IsLisse) (i : Fin 3)
    (u : MonodromyRecord) (A : LocalOperator) : Prop := by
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
  exact AtBoundary (J ≫ chart K) F hf (mark K i) i u (genericRank F) A

private theorem full_truncation (i : Fin 3) (u : MonodromyRecord) :
    ∃ b : ℕ, ∀ n ≥ b, u.eval (truncation i (fun _ ↦ true) n) = rk u i := by
  induction u using MonodromyRecord.induction with
  | hz => exact ⟨0, fun _ _ ↦ rfl⟩
  | hu x =>
    cases x with
    | defect => exact ⟨0, fun _ _ ↦ rfl⟩
    | block m c k =>
      refine ⟨k + 1, fun n hn ↦ ?_⟩
      simp [truncation, rk, rankTest, min_eq_right
        (show (k : ℤ) + 1 ≤ n by omega)]
  | ha a b ha hb =>
    obtain ⟨s, hs⟩ := ha
    obtain ⟨t, ht⟩ := hb
    exact ⟨max s t, fun n hn ↦ congrArg₂ (· + ·) (hs n (max_le_iff.mp hn).1)
      (ht n (max_le_iff.mp hn).2)⟩
  | hs z a ha =>
    obtain ⟨s, hs⟩ := ha
    exact ⟨s, fun n hn ↦ congrArg (z * ·) (hs n hn)⟩

omit [DecidableEq K] in
theorem InertiaAt.rank {F : WeilSheaf K 2 (puncturedAffineLine K S)} {hf : F.IsLisse}
    {i : Fin 3} {u : MonodromyRecord} {A : LocalOperator} (h : InertiaAt F hf i u A) :
    rk u i = genericRank F := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, he, hr⟩ := h
  obtain ⟨b, hb⟩ := full_truncation i u
  let n := max b (genericRank F)
  exact (hb n (le_max_left _ _)).symm.trans ((he n).trans
    (congrArg Nat.cast (hr n (le_max_right _ _))))

end Jordan

section Realization

open LegendreSheaf

/-- Measured dimensions of the three stalks of the middle extension. -/
def markedRank (F : WeilSheaf K 2 (puncturedAffineLine K S)) (i : Fin 3) : ℕ :=
  if i = 2 then infinityRank F else fixedRank F (if i = 0 then 0 else 1)

/-- A presentation by ordinary Jordan blocks.
The head comparison uses the four actual quadratic twists.
No inequality or balance condition is part of the data. -/
structure SheafRecordData (F : WeilSheaf K 2 (puncturedAffineLine K S))
    (u : MonodromyRecord) : Prop where
  marks : punctures K ⊆ S
  lisse : F.IsLisse
  blocks : u.Nonnegative
  inertia : ∀ i, ∃ A, InertiaAt F lisse i u A
  extra_eq : u.eval extra = defect F
  fixed : ∀ m i, head u i (evenSign m i) = markedRank (twist marks F m) i

abbrev RealizesRecord (F : WeilSheaf K 2 (puncturedAffineLine K S)) (u : MonodromyRecord) :=
  SheafRecordData F u

variable {F : WeilSheaf K 2 (puncturedAffineLine K S)} {u : MonodromyRecord}

theorem SheafRecordData.rank (h : SheafRecordData F u) (i : Fin 3) :
    rk u i = genericRank F := (h.inertia i).choose_spec.rank

theorem SheafRecordData.balanced (h : SheafRecordData F u) : Balanced u :=
  fun i ↦ (h.rank i).trans (h.rank 0).symm

/-- The open Euler formula for the four twists is the only Euler input. -/
def TameTwists (h : SheafRecordData F u) : Prop :=
  ∀ m, TameEuler (twist h.marks F m)

/-- Each even test is the dimension of a specific parabolic cohomology group. -/
theorem SheafRecordData.parabolic (h : SheafRecordData F u)
    (hg : F.IsGeometricallyIrreducible) (hd : 0 < defect F)
    (he : TameTwists h) (m : Fin 4) :
    u.eval (Paley.Arithmetic.parabolic (evenSign m)) =
      Module.finrank E (((directImage (J ≫ chart K)).obj
        (twist h.marks F m)).compactlySupportedCohomology 1).carrier := by
  have H := parabolic_euler (twist_geom h.marks hg m)
    (by rw [twist_defect h.marks h.lisse]; exact hd)
  rw [affine_euler h.marks (he m), twist_rank, twist_defect h.marks h.lisse] at H
  rw [eval_parabolic, tt, h.rank, h.extra_eq, h.fixed, h.fixed, h.fixed]
  simp only [markedRank, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte]
  omega

theorem SheafRecordData.physical (h : SheafRecordData F u)
    (hg : F.IsGeometricallyIrreducible) (hd : 0 < defect F) (he : TameTwists h) :
    Paley.Arithmetic.physical u := by
  intro j
  unfold physTest
  split
  · rw [h.parabolic hg hd he]
    exact Int.natCast_nonneg _
  · apply eval_nonneg h.blocks
    intro x
    split
    · split <;> decide
    · decide

theorem SheafRecordData.cofactor (h : SheafRecordData F u)
    (hg : F.IsGeometricallyIrreducible) (hd : 0 < defect F) (he : TameTwists h) :
    Cofactor u :=
  ⟨h.blocks, h.balanced, hd.trans_eq h.extra_eq.symm, h.physical hg hd he⟩

end Realization

section Reconstruction

variable {u v w : MonodromyRecord}

open scoped Classical in
private def delta (x : Atom) : Test := fun a ↦ if a = x then 1 else 0

open scoped Classical in
private theorem expansion (r : MonodromyRecord) :
    ∃ s : Finset Atom, ∀ t : Finset Atom, s ⊆ t →
      ∀ y : Test, r.eval y = ∑ x ∈ t, r.eval (delta x) * y x := by
  induction r using MonodromyRecord.induction with
  | hz => exact ⟨∅, by simp⟩
  | hu a =>
    refine ⟨{a}, fun t ht y ↦ ?_⟩
    have ha := Finset.singleton_subset_iff.mp ht
    simp [delta, ite_mul, ha]
  | ha a b ha hb =>
    obtain ⟨s, hs⟩ := ha
    obtain ⟨t, ht⟩ := hb
    refine ⟨s ∪ t, fun z hz y ↦ ?_⟩
    simp only [eval_add, add_mul, Finset.sum_add_distrib]
    rw [← hs z (Finset.union_subset_iff.mp hz).1, ← ht z (Finset.union_subset_iff.mp hz).2]
  | hs z a h =>
    obtain ⟨s, hs⟩ := h
    refine ⟨s, fun t ht y ↦ ?_⟩
    simp only [eval_scale, mul_assoc, ← Finset.mul_sum, ← hs t ht]

private theorem atom_ext (h : ∀ a, u.eval (delta a) = v.eval (delta a)) : u = v := by
  classical
  obtain ⟨s, hs⟩ := expansion u
  obtain ⟨t, ht⟩ := expansion v
  apply MonodromyRecord.ext
  funext y
  rw [hs (s ∪ t) Finset.subset_union_left, ht (s ∪ t) Finset.subset_union_right]
  exact Finset.sum_congr rfl fun x _ ↦ congrArg (· * y x) (h x)

/-- The three measurements are nullities at +1, at -1, and after killing finite signs. -/
def sample (i c : Fin 3) (n : ℕ) : Test :=
  truncation i (if c = 2 then fun _ ↦ true else fun a ↦ a == c) n

def LocalOperator.probe (A : LocalOperator) (c : Fin 3) : Module.End E A.space :=
  if c = 0 then A.action - 1 else if c = 1 then A.action + 1 else A.action ^ A.exponent - 1

def LocalOperator.nullity (A : LocalOperator) (c : Fin 3) (n : ℕ) : ℕ :=
  Module.finrank E (LinearMap.ker ((A.probe c) ^ n))

/-- Compare two choices of tame generator, using a common even power.
A mask contributes just the value of its quadratic character on the generator. -/
def LocalOperator.Matches (A B : LocalOperator) (b : Bool) : Prop :=
  A.exponent = B.exponent ∧ ∃ e : A.space ≃ₗ[E] B.space,
    B.action = if b then -(e.conjRingEquiv A.action) else e.conjRingEquiv A.action

omit [DecidableEq K] in
theorem InertiaAt.read {F : WeilSheaf K 2 (puncturedAffineLine K S)} {hf : F.IsLisse}
    {i : Fin 3} {r : MonodromyRecord} {A : LocalOperator} (h : InertiaAt F hf i r A) :
    Even A.exponent ∧ ∀ c n, r.eval (sample i c n) = A.nullity c n := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hp, rfl, _, h₀, h₁, h₂, _⟩ := h
  refine ⟨hp.2.2, fun c n ↦ ?_⟩
  fin_cases c
  · exact h₀ n
  · exact h₁ n
  · exact h₂ n

private theorem conjugate_kernel {V W : ModuleCat.{1} E} (e : V ≃ₗ[E] W)
    (T : Module.End E V) :
    Module.finrank E (LinearMap.ker (e.conjRingEquiv T)) =
      Module.finrank E (LinearMap.ker T) := by
  symm
  refine (e.ofSubmodules _ _ ?_).finrank_eq
  ext x
  obtain ⟨y, rfl⟩ := e.surjective x
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, LinearMap.mem_ker,
    LinearMap.mem_ker]
  change T y = 0 ↔ e (T (e.symm (e y))) = 0
  simp

private theorem neg_kernel {V : ModuleCat.{1} E} (T : Module.End E V) (n : ℕ) :
    LinearMap.ker ((-T) ^ n) = LinearMap.ker (T ^ n) := by
  rcases Nat.even_or_odd n with h | h
  · rw [h.neg_pow]
  rw [h.neg_pow]
  ext x
  simp

theorem LocalOperator.Matches.nullities {A B : LocalOperator} {b : Bool}
    (h : A.Matches B b) (hm : Even A.exponent) (c : Fin 3) (n : ℕ) :
    B.nullity (fl b c) n = A.nullity c n := by
  obtain ⟨he, e, ha⟩ := h
  have hp : B.probe (fl b c) = e.conjRingEquiv (A.probe c) ∨
      B.probe (fl b c) = -e.conjRingEquiv (A.probe c) := by
    cases b <;> fin_cases c <;>
      simp [LocalOperator.probe, fl, flipSector, ha, ← he, hm.neg_pow, sub_eq_add_neg,
        add_comm]
  unfold LocalOperator.nullity
  rcases hp with hp | hp
  · rw [hp, ← map_pow, conjugate_kernel]
  rw [hp, neg_kernel, ← map_pow, conjugate_kernel]

/-- This asks for conjugacy of actual boundary operators up to sign. -/
def Matched {T : Finset K} {F : WeilSheaf K 2 (puncturedAffineLine K S)}
    {G : WeilSheaf K 2 (puncturedAffineLine K T)}
    (h : SheafRecordData F u) (t : SheafRecordData G v) (i j : Fin 3) (b : Bool) : Prop :=
  ∃ A B, InertiaAt F h.lisse i u A ∧ InertiaAt G t.lisse j v B ∧ A.Matches B b

theorem Matched.samples {T : Finset K} {F : WeilSheaf K 2 (puncturedAffineLine K S)}
    {G : WeilSheaf K 2 (puncturedAffineLine K T)}
    {h : SheafRecordData F u} {t : SheafRecordData G v} {i j : Fin 3} {b : Bool}
    (p : Matched h t i j b) (c : Fin 3) (n : ℕ) :
    v.eval (sample j (fl b c) n) = u.eval (sample i c n) := by
  obtain ⟨_, _, a, d, e⟩ := p
  rw [a.read.2, d.read.2, e.nullities a.read.1]

private def layer (i c : Fin 3) (n : ℕ) : Test := fun x ↦
  2 * sample i c (n + 1) x - sample i c n x - sample i c (n + 2) x

private theorem layer_eval (i c : Fin 3) (n : ℕ) (r : MonodromyRecord) :
    r.eval (layer i c n) = 2 * r.eval (sample i c (n + 1)) - r.eval (sample i c n) -
      r.eval (sample i c (n + 2)) := by
  induction r using MonodromyRecord.induction with
  | hz => simp
  | hu x => rfl
  | ha a b ha hb => simp only [eval_add, ha, hb]; ring
  | hs z a h => simp only [eval_scale, h]; ring

private theorem layer_block (i c j b : Fin 3) (n k : ℕ) :
    layer i c n (.block j b k) = if j = i ∧ (c = 2 ∨ b = c) ∧ k = n then 1 else 0 := by
  by_cases hc : c = 2
  · simp only [layer, sample, hc, ↓reduceIte, truncation, and_true, true_or, true_and]
    split_ifs <;> omega
  simp only [layer, sample, hc, ↓reduceIte, truncation, beq_iff_eq, false_or]
  split_ifs <;> omega

private theorem singleton_eval (r : MonodromyRecord) (i c : Fin 3) (n : ℕ) :
    r.eval (delta (.block i c n)) =
      if c = 2 then r.eval (layer i 2 n) - r.eval (layer i 0 n) - r.eval (layer i 1 n)
      else r.eval (layer i c n) := by
  induction r using MonodromyRecord.induction with
  | hz => simp
  | hu x =>
    cases x with
    | defect => simp [delta, layer, sample, truncation]
    | block j b k =>
      simp only [eval_unit, delta, layer_block, Atom.block.injEq]
      by_cases h : c = 2
      · subst c
        fin_cases b <;> simp
      simp [h]
  | ha a b ha hb => simp only [eval_add, ha, hb]; split <;> ring
  | hs z a h => simp only [eval_scale, h]; split <;> ring

/-- The second differences recover exact lengths, including the pooled sector.
In particular no compatibility for arbitrary record tests is needed. -/
theorem samples_ext (he : u.eval extra = v.eval extra)
    (h : ∀ i c n, u.eval (sample i c n) = v.eval (sample i c n)) : u = v := by
  have hl (i c n) : u.eval (layer i c n) = v.eval (layer i c n) := by
    rw [layer_eval, layer_eval, h, h, h]
  apply atom_ext
  intro a
  cases a with
  | defect =>
    have hz : delta .defect = extra := by funext x; cases x <;> simp [delta, extra]
    rwa [hz]
  | block i c n => simp only [singleton_eval, hl]

/-- Restoring a single missing test value needs just one normalization. -/
private theorem restore (P : Test → Prop) (x : Atom) (z : Test) (hz : z x = 1)
    (hr : v.eval z = w.eval z)
    (hs : ∀ y, P y → P (fun a ↦ y a + -y x * z a))
    (he : ∀ y, P y → y x = 0 → v.eval y = w.eval y) (y : Test) (hy : P y) :
    v.eval y = w.eval y := by
  have h := he _ (hs y hy) (by simp [hz])
  have hlin (r : MonodromyRecord) :
      r.eval (fun a ↦ y a + -y x * z a) = r.eval y + -y x * r.eval z := by
    simpa only [one_mul] using r.linear y z 1 (-y x)
  rwa [hlin, hlin, hr, add_left_inj] at h

/-- For the local Fourier rule it suffices to identify the nonsingletons and
the singletons outside the distinguished sectors. -/
theorem conference_of_quotients (a : Fin 4)
    (hr : ∀ i, rk v i = rk u i + u.eval (parabolic (oddSign a)))
    (hq : ∀ y : Test, (∀ i, y (.block i (oddSign a i) 0) = 0) →
      v.eval y = u.eval (fun x ↦ (move (oddSign a) x).eval y)) :
    v = step u a := by
  let b (i : Fin 3) := Atom.block i (oddSign a i) 0
  have he (i : Fin 3) : v.eval (rankTest i) = (step u a).eval (rankTest i) := by
    change rk v i = rk (opConference u a).1 i
    rw [rk_conference]
    exact hr i
  apply MonodromyRecord.ext
  funext y
  refine restore (fun _ ↦ True) (b 0) _ rfl (he 0) (fun _ _ ↦ trivial) ?_ y trivial
  intro f _ hf
  refine restore (fun t ↦ t (b 0) = 0) (b 1) _ rfl (he 1)
    (by intro z hz; simpa [b, rankTest] using hz) ?_ f hf
  intro g hg h1
  refine restore (fun t ↦ t (b 0) = 0 ∧ t (b 1) = 0) (b 2) _ rfl (he 2)
    ?_ ?_ g ⟨hg, h1⟩
  · rintro z ⟨h, k⟩
    simpa [b, rankTest] using And.intro h k
  rintro z ⟨h, k⟩ l
  have hz (i : Fin 3) : z (.block i (oddSign a i) 0) = 0 := by
    fin_cases i
    · exact h
    · exact k
    · exact l
  rw [hq z hz]
  change _ = u.eval (fun x ↦ (conferenceRay a x).eval z)
  simp only [eval_conferenceRay, hz, mul_zero, Finset.sum_const_zero, add_zero]

/-- The one undetermined trivial singleton count at the centre follows from balance. -/
theorem mellin_of_vanishing_cycles (d : ℕ) (hu : Balanced u) (hv : Balanced v)
    (h : ∀ y : Test, y (.block 1 0 0) = 0 →
      v.eval y = u.eval (fun x ↦ (mellinLocal d x).eval y) +
        u.eval (parabolic (evenSign 0)) * (progression d 0).eval y) :
    v = opMellin u d := by
  have he (y : Test) (hy : y (.block 1 0 0) = 0) : v.eval y = (opMellin u d).eval y := by
    rw [h y hy]
    change _ = u.eval (fun x ↦ (mellinRay d x).eval y)
    simp only [mellinRay, rawMellin, eval_add, eval_scale, eval_unit, hy, mul_zero, add_zero]
    simpa only [one_mul, mul_comm ((progression d 0).eval y)] using
      (u.linear (fun x ↦ (mellinLocal d x).eval y) (parabolic (evenSign 0))
        1 ((progression d 0).eval y)).symm
  have hr : rk v 1 = rk (opMellin u d) 1 := by
    rw [hv, balanced_mellin u hu d 1]
    exact he (rankTest 0) rfl
  exact MonodromyRecord.ext (funext fun y ↦
    restore (fun _ ↦ True) (.block 1 0 0) (rankTest 1) rfl hr
      (fun _ _ ↦ trivial) (fun z _ ↦ he z) y trivial)

end Reconstruction

section Operations

open LegendreSheaf LegendreSymPower

variable {F G : WeilSheaf K 2 (puncturedAffineLine K S)} {u v : MonodromyRecord}

def restrictTensor {R : Finset K} (hs : R ⊆ S)
    (A : WeilSheaf K 2 (puncturedAffineLine K R)) (ha : A.IsLisse)
    (F : WeilSheaf K 2 (puncturedAffineLine K S)) :=
  ((upperStar (TameEulerChar.punctureInclusion hs)).obj A).tensorObj F
    (ha.upperStar (TameEulerChar.punctureInclusion hs))

/-- Restrict the Legendre symmetric power to the current lisse open. -/
def ordinary (hs : punctures K ⊆ S) (k : ℕ) (F : WeilSheaf K 2 (puncturedAffineLine K S)) :=
  restrictTensor hs (legendreSymPower K 2 k) (isLisse_legendreSymPower K 2 k) F

omit [DecidableEq K] in
theorem ordinary_rank (hs : punctures K ⊆ S) (k : ℕ)
    (F : WeilSheaf K 2 (puncturedAffineLine K S)) :
    genericRank (ordinary hs k F) = (k + 1) * genericRank F := by
  unfold genericRank ordinary restrictTensor
  rw [KatzMC.finrank_stalk_tensorObj, finrank_stalk_upperStar, finrank_stalk_legendreSymPower]

open TameEulerChar

private theorem project_rank_tensor {K : Type} [Field K] [Finite K] [Fact (ringChar K ≠ 2)]
    {X Y : Scheme} [X.Over (Spec (.of K))]
    [Y.Over (Spec (.of K))] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [LocallyOfFiniteType (Y ↘ Spec (.of K))] (f : X ⟶ Y) [f.IsOver (Spec (.of K))]
    [IsOpenImmersion f] [QuasiCompact f] {L : WeilSheaf K 2 Y} (hL : L.IsLisse)
    (A : WeilSheaf K 2 X) (z : Y.finitePoints) :
    Module.finrank E (((lowerStar f).obj
      (((upperStar f).obj L).tensorObj A (hL.upperStar f))).stalk z).carrier =
      Module.finrank E (L.stalk z).carrier *
        Module.finrank E (((lowerStar f).obj A).stalk z).carrier := by
  let g := Scheme.Hom.geometricFiberMap f (comp_over f (Spec (.of K)))
  let e := (WeilSheaf.carrierFunctor K 2 X).mapIso (upperStarDualIso f L hL)
  let p := ProEtale.adicLowerStarCompIhomUpperStarIso 2 g (L.dual hL).obj.carrier
  have a : (L.tensorObj ((lowerStar f).obj A) hL).obj.carrier ≅
      ((lowerStar f).obj (((upperStar f).obj L).tensorObj A (hL.upperStar f))).obj.carrier :=
    p.app A.obj.carrier ≪≫ (ProEtale.adicLowerStar 2 g).mapIso
      ((Mod.ihomMapIso e).app A.obj.carrier)
  exact (rank_of_geometric_iso z a).symm.trans (KatzMC.finrank_stalk_tensorObj hL _ z)

omit [DecidableEq K] in
/-- Away from the two finite marks the Legendre factor pulls out of the direct image. -/
theorem ordinary_fixed (hs : punctures K ⊆ S) (k : ℕ) (F : WeilSheaf K 2 U)
    {a : K} (ha : a ∉ punctures K) :
    fixedRank (ordinary hs k F) a = (k + 1) * fixedRank F a := by
  let z := finitePointOfFieldPoint (puncturedAffineLinePoint K (punctures K) a ha)
  have hz : (puncturedAffineLineIncl K (punctures K)).base z.val = (linePoint a).val := by
    rw [linePoint, ← fieldPointsEquiv_puncturedAffineLinePoint K (punctures K) a ha,
      Equiv.symm_apply_apply]
    rfl
  have he := direct_rank_factor (punctureInclusion hs) _ _ (punctureInclusion_comp hs) z
    (linePoint a) hz
  rw [fixedRank, fixedRank, point_rank, point_rank, he, he F]
  exact (project_rank_tensor (punctureInclusion hs) (isLisse_legendreSymPower K 2 k) F z).trans
    (congrArg (· * _) (finrank_stalk_legendreSymPower K 2 k z))

theorem ordinary_defect (hs : punctures K ⊆ S) (k : ℕ) (F : WeilSheaf K 2 U) :
    defect (ordinary hs k F) = ((k + 1 : ℕ) : ℤ) * defect F := by
  rw [defect, ordinary_rank, defect, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [ordinary_fixed hs k F (Finset.mem_sdiff.mp hx).2, Nat.cast_mul, Nat.cast_mul, mul_sub]

/-- The Clebsch–Gordan list is in increasing order of lengths. -/
def cgTest (d : ℕ) (y : Test) : Test
  | .defect => 0
  | .block i c n =>
    let k := n + 1
    let s := if i = 2 ∧ d % 2 = 0 then flipSector c else c
    ∑ j ∈ Finset.range (min k d), y (.block i s (k - d + (d - k) + 2 * j))

private theorem cg_atom (d : ℕ) (y : Test) (hy : y .defect = 0) (x : Atom) :
    (ordinaryRay d x).eval y = cgTest d y x := by
  cases x with
  | defect => simp [ordinaryRay, cgTest, hy]
  | block i c n =>
    have hs (f : ℕ → MonodromyRecord) (k : ℕ) :
        (series f k).eval y = ∑ j ∈ Finset.range k, (f j).eval y := by
      induction k with
      | zero => simp [series]
      | succ k ih => rw [series, eval_add, ih, Finset.sum_range_succ]
    simp only [ordinaryRay, tensor, hs, eval_unit, add_zero, cgTest]

/-- This separates the local tensor calculation at the three marks from the
projection formula at every other puncture. -/
theorem ordinary_record (h : SheafRecordData F u) (k : ℕ)
    (t : SheafRecordData (ordinary h.marks k F) v)
    (hc : ∀ i c n, v.eval (sample i c n) = u.eval (cgTest (k + 1) (sample i c n))) :
    v = opOrdinary u (k + 1) := by
  have he : v.eval extra = (opOrdinary u (k + 1)).eval extra := by
    rw [t.extra_eq, extra_ordinary, h.extra_eq, ordinary_defect]
  apply samples_ext he
  intro i c n
  rw [hc]
  exact congrArg u.eval (funext fun x ↦ (cg_atom _ (sample i c n) rfl x).symm)

/-- A sign change exchanges the nullities at +1 and -1.
The sequence after killing finite characters is unchanged. -/
theorem sample_twist (r : MonodromyRecord) (σ : Equiv.Perm (Fin 3)) (φ : Fin 3 → Bool)
    (i c : Fin 3) (n : ℕ) :
    (opTwist r σ φ).eval (sample (σ i) (fl (φ i) c) n) = r.eval (sample i c n) := by
  apply congrArg r.eval
  funext a
  cases a with
  | defect => rfl
  | block j b k =>
    by_cases h : j = i
    · subst j
      by_cases hc : c = 2 <;>
        simp [twistAtom, sample, truncation, fl_eq_two, hc, fl_inj]
    simp [twistAtom, sample, truncation, h]

theorem transport_of_samples (σ : Equiv.Perm (Fin 3)) (φ : Fin 3 → Bool)
    (he : v.eval extra = u.eval extra)
    (hl : ∀ i c n, v.eval (sample (σ i) (fl (φ i) c) n) = u.eval (sample i c n)) :
    v = opTwist u σ φ := by
  apply samples_ext (he.trans (extra_opTwist _ _ _).symm)
  intro j b n
  obtain ⟨i, rfl⟩ := σ.surjective j
  obtain ⟨c, rfl⟩ := (Finite.surjective_of_injective
    (f := fl (φ i)) (fun x y h ↦ (fl_inj _ x y).mp h)) b
  exact (hl i c n).trans (sample_twist u σ φ i c n).symm

/-- Conjugacy up to the value of the local Kummer character suffices for a mask.
Invariance of the extra defect follows on the original open. -/
theorem mask_record (h : SheafRecordData F u) (m : Fin 4)
    (t : SheafRecordData (twist h.marks F m) v)
    (hl : ∀ i, Matched h t i i (kleinFlip m i)) :
    v = opMaskF u m :=
  transport_of_samples 1 (kleinFlip m)
    (by rw [t.extra_eq, twist_defect h.marks h.lisse, h.extra_eq]) (fun i ↦ (hl i).samples)

/-- On the Legendre base the extra sum is empty on both sides. -/
theorem perm_record {A : WeilSheaf K 2 (legendreBase K)}
    (h : SheafRecordData A u) (π : Equiv.Perm (Fin 3))
    (t : SheafRecordData (AppendixAS3.openPermSheaf π A) v)
    (hl : ∀ i, Matched h t i (permToLM π i) false) :
    v = opPerm u π := by
  rw [opPerm_eq_opTwist]
  exact transport_of_samples _ _ (by rw [t.extra_eq, h.extra_eq]; simp [defect])
    (fun i ↦ (hl i).samples)

-- Restrict the direct image to the complement of the three fixed marks.
private theorem remove_marks {K : Type} [Field K] [Finite K] [Fact (ringChar K ≠ 2)]
    (A : WeilSheaf K 2 (affineLine K)) {b : ℤ}
    (ha : compactlySupportedEulerChar A =
      rationalStalkRank A 0 + (rationalStalkRank A 1 : ℤ) - b) :
    compactlySupportedEulerChar ((upperStar (baseIncl K)).obj A) = -b := by
  have h := compactlySupportedEulerChar_affineLine (punctures K) A
  have hs : (∑ x ∈ punctures K, (rationalStalkRank A x : ℤ)) =
      rationalStalkRank A 0 + (rationalStalkRank A 1 : ℤ) := by simp [punctures]
  rw [hs, ha] at h
  exact (eq_sub_of_add_eq h.symm).trans (by rw [sub_right_comm, sub_self, zero_sub])

theorem onBase_euler (hs : punctures K ⊆ S) (he : TameEuler F) :
    compactlySupportedEulerChar ((upperStar (baseIncl K)).obj ((directImage J).obj F)) =
      -((genericRank F : ℤ) + defect F) := by
  have h := affine_euler hs he
  unfold fixedRank at h
  exact remove_marks _ h

/-- Permuting the marks preserves extra defect on a moving open.
The rank comes from the long truncations, the Euler characteristic from the actual pullback. -/
theorem moving_perm_record {T : Finset K} {A : WeilSheaf K 2 (puncturedAffineLine K T)}
    (h : SheafRecordData F u) (π : Equiv.Perm (Fin 3)) (t : SheafRecordData A v)
    (e : (upperStar (baseIncl K)).obj ((directImage (puncturedAffineLineIncl K T)).obj A) ≅
      AppendixAS3.openPermSheaf π ((upperStar (baseIncl K)).obj ((directImage J).obj F)))
    (hf : TameEuler F) (ha : TameEuler A)
    (hl : ∀ i, Matched h t i (permToLM π i) false) :
    v = opPerm u π := by
  have hr : (genericRank A : ℤ) = genericRank F := by
    obtain ⟨a, fa⟩ := full_truncation (permToLM π 0) v
    obtain ⟨b, fb⟩ := full_truncation 0 u
    rw [← t.rank (permToLM π 0), ← h.rank 0, ← fa (max a b) (le_max_left _ _),
      ← fb (max a b) (le_max_right _ _)]
    exact (hl 0).samples 2 _
  have hc := compactlySupportedEulerChar_congr e
  rw [AppendixAS3.openPermSheaf,
    compactlySupportedEulerChar_upperStar_of_isIso (AppendixAS3.mobiusPerm K π⁻¹).asIso.hom,
    onBase_euler t.marks ha, onBase_euler h.marks hf, hr] at hc
  rw [opPerm_eq_opTwist]
  exact transport_of_samples _ _ (by rw [t.extra_eq, h.extra_eq]; omega)
    (fun i ↦ (hl i).samples)

/-- Local data still needed for the two Fourier transforms in a Katz partner.
No distinguished singleton multiplicity is prescribed. -/
structure KatzLocal (h : SheafRecordData F u) (t : SheafRecordData G v) : Prop where
  expansion : MovingExpansion F
  euler : TameEuler F
  fourier : ∃ (ψ : AddChar K E) (P : LisseOnDenseOpen K 2), ψ ≠ 1 ∧
    (puncturedDatum S F h.lisse).IsFourierPartner ψ P ∧
    P.kummerTwist.IsFourierPartner ψ⁻¹ (puncturedDatum S G t.lisse) ∧
    (QuadraticKummer.gmOpen K : Set _) ⊆ Set.range P.j.base ∧
    Module.finrank E (P.kummerTwist.directImage.stalk (affineLine.origin K)).carrier =
      infinityRank (twist h.marks F 2)
  quotient : ∀ y : Test, y .defect = 0 → (∀ i, y (.block i (oddSign 0 i) 0) = 0) →
    v.eval y = u.eval (fun x ↦ (move (oddSign 0) x).eval y)

theorem KatzLocal.partner {h : SheafRecordData F u} {t : SheafRecordData G v}
    (p : KatzLocal h t) :
    ∃ ψ : AddChar K E, ψ ≠ 1 ∧ KatzMC.IsMiddleConvolutionPartner ψ
      (puncturedDatum S F h.lisse) (puncturedDatum S G t.lisse) := by
  obtain ⟨ψ, P, hψ, hp, hi, -⟩ := p.fourier
  exact ⟨ψ, hψ, P, hp, hi⟩

private theorem katz_arithmetic {r s a b c j m : ℕ} {d : ℤ}
    (hb : s + j = r + m) (hz : j = c)
    (he : a + (b : ℤ) - (r + d) = -(m : ℤ)) :
    (s : ℤ) = 2 * r + d - (a + (b : ℤ) + c) := by omega

/-- Compute the rank from the first Fourier Euler formula and the twisted origin. -/
theorem KatzLocal.rank {h : SheafRecordData F u} {t : SheafRecordData G v}
    (p : KatzLocal h t) :
    (genericRank G : ℤ) = 2 * genericRank F + defect F -
      (fixedRank F 0 + (fixedRank F 1 : ℤ) + infinityRank (twist h.marks F 2)) := by
  obtain ⟨ψ, P, hψ, hp, hi, ho, hz⟩ := p.fourier
  have hb : genericRank G + originRank P.kummerTwist = genericRank F + originRank P :=
    NecklaceSealing.rank_open p.expansion hψ hp hi ho (basePoint S)
  have e : (directImage J).obj F = (puncturedDatum S F h.lisse).directImage := rfl
  have he := (congrArg compactlySupportedEulerChar e).trans
    (FourierGeom.eulerChar_directImage_fourierPartner hp)
  have ht : originRank P.kummerTwist = infinityRank (twist h.marks F 2) := hz
  exact katz_arithmetic hb ht ((affine_euler h.marks p.euler).symm.trans he)

/-- The shift of the stalk rank is constant, so every finite drop is unchanged. -/
theorem KatzLocal.defect_eq {h : SheafRecordData F u} {t : SheafRecordData G v}
    (p : KatzLocal h t) : defect G = defect F := by
  obtain ⟨ψ, P, hψ, hp, hi, ho, -⟩ := p.fourier
  have hb : genericRank G + originRank P.kummerTwist = genericRank F + originRank P :=
    NecklaceSealing.rank_open p.expansion hψ hp hi ho (basePoint S)
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have ha : fixedRank G x + originRank P.kummerTwist = fixedRank F x + originRank P := by
    rw [fixedRank, fixedRank, point_rank, point_rank]
    exact NecklaceSealing.rank_balance hψ (RegularExpansion.direct p.expansion h.lisse)
      hp hi ho (linePoint x)
  omega

theorem KatzLocal.output_euler {h : SheafRecordData F u} {t : SheafRecordData G v}
    (p : KatzLocal h t) : TameEuler G := by
  obtain ⟨ψ, P, hψ, hp, hi, ho, -⟩ := p.fourier
  exact NecklaceSealing.propagate_euler p.expansion hψ hp hi ho (basePoint S) p.euler

theorem KatzLocal.record {h : SheafRecordData F u} {t : SheafRecordData G v}
    (p : KatzLocal h t) : v = step u 0 := by
  have he : v.eval extra = (step u 0).eval extra := by
    rw [extra_step, h.extra_eq, t.extra_eq, p.defect_eq]
  refine conference_of_quotients _ ?_ ?_
  case refine_2 =>
    intro y hy
    have hs (z : Test) (hz : ∀ i, z (.block i (oddSign 0 i) 0) = 0) :
        (step u 0).eval z = u.eval (fun x ↦ (move (oddSign 0) x).eval z) := by
      change u.eval (fun x ↦ (conferenceRay 0 x).eval z) = _
      simp only [eval_conferenceRay, hz, mul_zero, Finset.sum_const_zero, add_zero]
    rw [← hs y hy]
    exact restore (fun z ↦ ∀ i, z (.block i (oddSign 0 i) 0) = 0) .defect extra rfl he
      (by intro z hz i; simp [extra, hz]) (fun z hz hd ↦
        (p.quotient z hd hz).trans (hs z hz).symm) y hy
  intro i
  rw [t.rank, h.rank, eval_parabolic, tt, h.rank, h.extra_eq, p.rank]
  have hz : twist h.marks F 0 = F := by rw [twist, ite_eq_left rfl]
  rw [show oddSign 0 0 = evenSign 0 0 by decide, show oddSign 0 1 = evenSign 0 1 by decide,
    show oddSign 0 2 = evenSign 2 2 by decide, h.fixed, h.fixed, h.fixed, hz]
  simp only [markedRank, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte]
  ring

/-- The weight list at twist zero has exactly this many zero weights to insert. -/
private theorem mellin_padding (u : MonodromyRecord) :
    u.eval (parabolic (evenSign 0)) = (tt u - head u 1 0) - head u 0 0 - head u 2 0 := by
  rw [eval_parabolic]
  change tt u - (head u 0 0 + head u 1 0 + head u 2 0) = _
  ring

/-- One local comparison on the output of a Mellin convolution.
Tests ignore the trivial singleton at the centre. -/
def MellinComparison (u v : MonodromyRecord) (d : ℕ) : Prop :=
  ∀ y : Test, y (.block 1 0 0) = 0 →
    v.eval y = u.eval (fun x ↦ (mellinLocal d x).eval y) +
      ((tt u - head u 1 0) - head u 0 0 - head u 2 0) * (progression d 0).eval y

theorem mellin_record (h : SheafRecordData F u) (t : SheafRecordData G v)
    {d : ℕ} (hm : MellinComparison u v d) : v = opMellin u d := by
  refine mellin_of_vanishing_cycles d h.balanced t.balanced fun y hy ↦ ?_
  rw [mellin_padding]
  exact hm y hy

end Operations

section Mellin

open QuadraticKummer MellinMultConv LegendreSymPower

/-- Use the middle extension at every finite nonzero point, including omitted points. -/
def torusMiddle (F : WeilSheaf K 2 U) : WeilComplex K 2 (gmScheme K) :=
  WeilSheaf.toComplex.obj ((upperStar (gmOpen K).ι).obj ((directImage J).obj F))

/-- Compactly supported convolution with the symmetric type of highest weight k.
The Chebyshev recurrence here acts on virtual sums of Weil complexes. -/
def axisComplexes (ι : E →+* ℂ) (F : WeilSheaf K 2 U) (k : ℕ) : Combination K 2 :=
  chebyshev (legendreKernel K 2 ι) [(1, torusMiddle F)] k

theorem axis_transform (ι : E →+* ℂ) (F : WeilSheaf K 2 U) (k : ℕ) (η : MulChar K ℂ) :
    mellinTransform (sumTrace ι (axisComplexes ι F k)) η =
      (Polynomial.Chebyshev.U ℂ k).eval
        (mellinTransform (MellinMultConv.trace ι (legendreKernel K 2 ι).extend) η / 2) *
          mellinTransform (MellinMultConv.trace ι (torusMiddle F)) η := by
  rw [axisComplexes, mellinTransform_chebyshev]
  rw [mellinTransform_sumTrace]
  simp

/-- The trace comparison is only on good twists. It does not identify local blocks. -/
def GoodTwists (ι : E →+* ℂ) (F G : WeilSheaf K 2 U) (k : ℕ) : Prop :=
  ∃ bad : Finset (MulChar K ℂ), bad.card ≤ 2 + 2 * genericRank F ∧
    ∀ η ∉ bad, mellinTransform (MellinMultConv.trace ι (torusMiddle G)) η =
      mellinTransform (sumTrace ι (axisComplexes ι F k)) η

end Mellin

section Families

/-- These are presentations on possibly different opens over the same field. -/
def Presented (K : Type) [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
    (r : MonodromyRecord) : Prop :=
  ∃ (S : Finset K) (F : WeilSheaf K 2 (puncturedAffineLine K S)) (h : SheafRecordData F r),
    F.IsGeometricallyIrreducible ∧ 0 < defect F ∧ TameTwists h

theorem Presented.cofactor {r : MonodromyRecord} (p : Presented K r) : Cofactor r := by
  obtain ⟨_, _, h, hg, hd, he⟩ := p
  exact h.cofactor hg hd he

/-- Only deterministic operations are required to preserve the family globally.
Insertions will be required just where they occur in a word. -/
structure Family (K : Type) [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)] where
  mem : MonodromyRecord → Prop
  present : ∀ {r}, mem r → Presented K r
  pull : ∀ {r}, mem r → ∀ π,
    ∃ (S T : Finset K) (F : WeilSheaf K 2 (puncturedAffineLine K S))
      (G : WeilSheaf K 2 (puncturedAffineLine K T)) (v : MonodromyRecord)
      (h : SheafRecordData F r) (t : SheafRecordData G v), mem v ∧
      Nonempty
        ((upperStar (baseIncl K)).obj ((directImage (puncturedAffineLineIncl K T)).obj G) ≅
        AppendixAS3.openPermSheaf π
          ((upperStar (baseIncl K)).obj ((directImage (puncturedAffineLineIncl K S)).obj F))) ∧
      TameEuler F ∧ TameEuler G ∧
      ∀ i, Matched h t i (permToLM π i) false
  mask : ∀ {r}, mem r → ∀ m,
    ∃ (S : Finset K) (F : WeilSheaf K 2 (puncturedAffineLine K S))
      (h : SheafRecordData F r) (v : MonodromyRecord)
      (t : SheafRecordData (twist h.marks F m) v), mem v ∧
        ∀ i, Matched h t i i (kleinFlip m i)
  mc : ∀ {r}, mem r →
    ∃ (S : Finset K) (F G : WeilSheaf K 2 (puncturedAffineLine K S)) (v : MonodromyRecord)
      (h : SheafRecordData F r) (t : SheafRecordData G v), KatzLocal h t ∧ mem v

namespace Family

variable (P : Family K) {r : MonodromyRecord}

theorem perm (hr : P.mem r) (σ : Equiv.Perm (Fin 3)) :
    P.mem (opTwist r σ (fun _ ↦ false)) := by
  let π := lmToRef.symm.trans (σ.trans lmToRef)
  obtain ⟨_, _, _, _, _, h, t, hv, ⟨e⟩, hf, ha, hl⟩ := P.pull hr π
  have he : permToLM π = σ := by ext; simp [π, permToLM]
  rwa [moving_perm_record h π t e hf ha hl, opPerm_eq_opTwist, he] at hv

theorem masked (hr : P.mem r) (m : Fin 4) : P.mem (opMaskF r m) := by
  obtain ⟨_, _, h, _, t, hv, hl⟩ := P.mask hr m
  rwa [← mask_record h m t hl]

theorem conference (hr : P.mem r) (a : Fin 4) : P.mem (step r a) := by
  obtain ⟨_, _, _, _, _, _, h, hv⟩ := P.mc (P.masked hr a)
  rw [h.record, step_opMaskF, xorFin4_zero_right] at hv
  simpa only [opMaskF_involutive] using P.masked hv a

theorem deterministic (hr : P.mem r) (l : DetLetter) : P.mem (applyDetLetter r l) := by
  cases l with
  | mask b c => rw [applyDetLetter, opMask_eq_opMaskF]; exact P.masked hr _
  | perm π => rw [applyDetLetter, opPerm_eq_opTwist]; exact P.perm hr _
  | confStep => exact P.conference hr 0

theorem stabilizing (hr : P.mem r) (i : Fin 3) (c f : Bool) (p : List (Fin 4)) :
    P.mem (stabTransport i c r f p).1 := by
  induction p generalizing r f with
  | nil => exact hr
  | cons a p ih =>
    rw [stabTransport]
    exact ih (P.masked (P.conference hr _) 2) _

/-- The intermediate cofactor of an insertion with two active axes matters here. -/
theorem stabilizer_cofactor (hr : P.mem r) (a b : ℕ) (g : List DetLetter)
    (hm : 0 < a → 0 < b → P.mem (opMellin r (a + 1))) : StabCofactor r a b g := by
  have hi : P.mem (mellinIn r a b) := by
    unfold mellinIn
    split
    next hb =>
      apply P.masked
      split
      · exact hm ‹_› hb
      · exact hr
    exact hr
  exact (P.present (P.stabilizing (P.perm hi (gapRho g)) (gapPerm g 1) (gapFlip g 1)
    (mellinFlip b g) (gapStabPrefix g))).cofactor

/-- A run keeps the intermediate record when a letter acts on both axes. -/
def Run (r : MonodromyRecord) : OpenPath → Prop
  | [] => P.mem r
  | l :: w =>
    P.mem r ∧
    (∀ a b, l = .mellin a b → 0 < a → 0 < b → P.mem (opMellin r (a + 1))) ∧
    Run (applyOpenLetter r l) w

/-- A moving middle summand and its local vanishing-cycle comparison.
The comparison and the good-twist statement concern the same two sheaves. -/
def Axis (r : MonodromyRecord) (k : ℕ) : Prop :=
  ∃ (S : Finset K) (F G : WeilSheaf K 2 (puncturedAffineLine K S))
    (v : MonodromyRecord) (ι : E →+* ℂ),
    SheafRecordData F r ∧ SheafRecordData G v ∧ GoodTwists ι F G k ∧
      MellinComparison r v (k + 1) ∧ P.mem v

/-- Local input for one insertion. The second axis acts in the conjugate chart. -/
def Insert (r : MonodromyRecord) : OpenLetter → Prop
  | .det _ => True
  | .ordinary d =>
    ∃ (k : ℕ) (S : Finset K) (F : WeilSheaf K 2 (puncturedAffineLine K S))
      (h : SheafRecordData F r) (v : MonodromyRecord), d = k + 1 ∧
      SheafRecordData (ordinary h.marks k F) v ∧ P.mem v ∧
      ∀ i c n, v.eval (sample i c n) = r.eval (cgTest d (sample i c n))
  | .mellin a b => (0 < a → P.Axis r a) ∧ (0 < b → P.Axis (mellinIn r a b) b)

theorem axis_mem {k : ℕ} (h : P.Axis r k) : P.mem (opMellin r (k + 1)) := by
  obtain ⟨_, _, _, _, _, f, g, _, hm, hv⟩ := h
  rwa [← mellin_record f g hm]

theorem advance {l : OpenLetter} (hr : P.mem r) (h : P.Insert r l) :
    P.mem (applyOpenLetter r l) ∧
      (∀ a b, l = .mellin a b → 0 < a → 0 < b → P.mem (opMellin r (a + 1))) := by
  cases l with
  | det l => exact ⟨P.deterministic hr l, by simp⟩
  | ordinary d =>
    obtain ⟨k, _, _, f, v, rfl, t, hv, hc⟩ := h
    rw [ordinary_record f k t hc] at hv
    exact ⟨hv, by simp⟩
  | mellin a b =>
    rw [Insert] at h
    constructor
    · rw [applyOpenLetter]
      dsimp only
      split
      next hb =>
        rw [opMask_eq_opMaskF, opMask_eq_opMaskF]
        have hm := P.axis_mem (h.2 hb)
        rw [mellinIn, ite_eq_left hb] at hm
        exact P.masked hm 2
      split
      · exact P.axis_mem (h.1 ‹_›)
      · exact hr
    rintro _ _ e ha _
    cases e
    exact P.axis_mem (h.1 ha)

variable {P} {w : OpenPath}

theorem Run.chain (h : P.Run r w) : OpenCofactorChain r w := by
  induction w generalizing r with
  | nil => exact (P.present h).cofactor
  | cons l w ih =>
    rw [Run] at h
    exact ⟨(P.present h.1).cofactor,
      fun a b e ha hb ↦ (P.present (h.2.1 a b e ha hb)).cofactor, ih h.2.2⟩

theorem Run.drop (pre : OpenPath) (h : P.Run r (pre ++ w)) :
    P.Run (applyOpenPath r pre) w := by
  induction pre generalizing r with
  | nil => exact h
  | cons l pre ih => exact ih h.2.2

theorem Run.last (h : P.Run r w) : P.mem (applyOpenPath r w) := by
  induction w generalizing r with
  | nil => exact h
  | cons l w ih => exact ih h.2.2

theorem Run.snoc {l : OpenLetter} (h : P.Run r w) (hl : P.Insert (applyOpenPath r w) l) :
    P.Run r (w ++ [l]) := by
  induction w generalizing r with
  | nil =>
    obtain ⟨t, m⟩ := P.advance h.last hl
    exact ⟨h, m, t⟩
  | cons a w ih => exact ⟨h.1, h.2.1, ih h.2.2 hl⟩

end Family

/-- No mixed switch at the next letter. This depends only on the past. -/
def Ready (r : MonodromyRecord) (x : OpenPath) (l : OpenLetter) : Prop :=
  ∀ v s d e, Cofactor v → Cofactor s → 2 ≤ d → 2 ≤ e → opOrdinary v d = opMellin s e →
    ∀ (p : OpenPath) (g : List DetLetter),
      (∀ k, x = p ++ .ordinary k :: g.map .det →
        ((v = applyOpenPath r x ∧ ∃ j, l = .ordinary j) ∨ s = applyOpenPath r x) → False) ∧
      (∀ a b, x = p ++ .mellin a b :: g.map .det →
        (v = applyOpenPath r x ∨ s = applyOpenPath r x) → False)

/-- The local descent argument stops before the letter under consideration.
In particular the output of that letter need not yet be known to be simple. -/
theorem ready_of_prefix {P : Family K} {r : MonodromyRecord} {x z : OpenPath}
    {l : OpenLetter} (ha : AdmissibleChronological (x ++ l :: z))
    (hp : AppendixAPreparation.SimultaneouslyPrepared r x) (h : P.Run r x) :
    Ready r x l := by
  intro v s d e hv hs hd he eq p g
  constructor
  · rintro k rfl side
    rw [List.append_assoc, List.cons_append] at ha
    have hk := two_le_of_chronological ha
    have hc : OpenCofactorChain (applyOpenPath r p) (.ordinary k :: (g.map .det ++ [])) := by
      simpa using (h.drop p).chain
    have h22 := h22_of_simultaneouslyPrepared (d := d) (e := e) hp
      (side.imp (fun a ↦ a.1) id)
    refine mixed_switch_impossible_of_prior_or_two_two hv hs hd he eq h22 fun _ _ ↦ ?_
    rcases side with ⟨hvx, j, rfl⟩ | hsx
    · refine Or.inl (Or.inl ?_)
      rw [hvx, applyOpenPath_append]
      exact precededByOrdinary_of_chain_full hc hk true
        (fun _ ↦ confWord_ne_nil_of_chronological_full ha)
    refine Or.inr (Or.inl ?_)
    rw [hsx, applyOpenPath_append]
    exact precededByOrdinary_of_chain_full hc hk false (by simp)
  rintro a b rfl side
  rw [List.append_assoc, List.cons_append] at ha
  have ht := h.drop p
  have hc : OpenCofactorChain (applyOpenPath r p) (.mellin a b :: (g.map .det ++ [])) := by
    simpa using ht.chain
  have hm := precededByMellin_of_chain_stab hc (pos_of_chronological_mellin ha)
    (P.stabilizer_cofactor ht.1 a b g (ht.2.1 a b rfl))
  rw [← applyOpenPath_append] at hm
  refine mixed_switch_impossible_of_prior_or_two_two hv hs hd he eq
    (h22_of_simultaneouslyPrepared hp side) fun _ _ ↦ ?_
  rcases side with hvx | hsx
  · exact Or.inl (Or.inr (hvx ▸ hm))
  · exact Or.inr (Or.inr (hsx ▸ hm))

/-- Stepwise geometric input. The first occurrence and the product criterion
remain geometric issues. All mixed exclusions come from the prefix theorem. -/
def Lifts (P : Family K) (r : MonodromyRecord) (w : OpenPath) : Prop :=
  ∀ (x z : OpenPath) (l : OpenLetter), w = x ++ l :: z →
    P.mem (applyOpenPath r x) → Ready r x l → P.Insert (applyOpenPath r x) l

theorem run_of_lifts {P : Family K} {r : MonodromyRecord} {w : OpenPath}
    (ha : AdmissibleChronological w) (hp : AppendixAPreparation.FullyPrepared r w)
    (hr : P.mem r) (h : Lifts P r w) : P.Run r w := by
  suffices ∀ x z : OpenPath, w = x ++ z → P.Run r x from this w [] (by simp)
  intro x
  induction x using List.reverseRecOn with
  | nil => exact fun _ _ ↦ hr
  | append_singleton x l ih =>
    intro z hz
    rw [List.append_assoc, List.singleton_append] at hz
    have hx := ih (l :: z) hz
    have hs := simultaneouslyPrepared_append (X := x) (Y := l :: z) (hz ▸ hp.1)
    exact hx.snoc (h x z l hz hx.last (ready_of_prefix (hz ▸ ha) hs hx))

/-- The two possible locations of a mixed coincidence. -/
inductive MixedSwitch (r : MonodromyRecord) (w : OpenPath) : Prop
  | ordinary (pre post : OpenPath) (k : ℕ) (g : List DetLetter) (l : OpenLetter)
      (split : w = pre ++ .ordinary k :: (g.map .det ++ l :: post))
      (v s : MonodromyRecord) (d e : ℕ) (hv : Cofactor v) (hs : Cofactor s)
      (hd : 2 ≤ d) (he : 2 ≤ e) (eq : opOrdinary v d = opMellin s e)
      (side : (v = applyOpenPath r (pre ++ .ordinary k :: g.map .det) ∧
        ∃ j, l = .ordinary j) ∨ s = applyOpenPath r (pre ++ .ordinary k :: g.map .det))
  | mellin (pre post : OpenPath) (a b : ℕ) (g : List DetLetter)
      (split : w = pre ++ .mellin a b :: (g.map .det ++ post))
      (v s : MonodromyRecord) (d e : ℕ) (hv : Cofactor v) (hs : Cofactor s)
      (hd : 2 ≤ d) (he : 2 ≤ e) (eq : opOrdinary v d = opMellin s e)
      (side : v = applyOpenPath r (pre ++ .mellin a b :: g.map .det) ∨
        s = applyOpenPath r (pre ++ .mellin a b :: g.map .det))

/-- There is no restriction on the degrees, word length or deterministic gaps. -/
theorem no_switch {P : Family K} {r : MonodromyRecord} {w : OpenPath}
    (ha : AdmissibleChronological w) (hp : AppendixAPreparation.FullyPrepared r w)
    (h : P.Run r w) : ¬ MixedSwitch r w := by
  obtain ⟨ho, hm⟩ := mixed_switch_exclusion_along_word ha h.chain hp
  intro sw
  cases sw with
  | ordinary p q k g l hw v s d e hv hs hd he eq side =>
    exact ho p q k g l hw v s d e hv hs hd he eq side
  | mellin p q a b g hw v s d e hv hs hd he eq side =>
    rw [hw] at h
    have ht := h.drop p
    rw [Family.Run] at ht
    exact hm p q a b g hw (P.stabilizer_cofactor ht.1 a b g (ht.2.1 a b rfl))
      v s d e hv hs hd he eq side

end Families

section Pair

open LegendreSheaf

variable {F G : WeilSheaf K 2 (puncturedAffineLine K S)} {r : MonodromyRecord} {w : OpenPath}

/-- The extra defect, unlike the chosen Jordan presentation, is invariant under
geometric isomorphisms. -/
theorem terminal_distinct (hw : AdmissibleChronological w)
    (h : SheafRecordData F r) (hd : 0 < defect F)
    (t : SheafRecordData G (applyOpenPath r w)) :
    ¬ Nonempty (F.obj.carrier ≅ G.obj.carrier) := by
  rintro ⟨e⟩
  have hlt := extra_applyOpenPath_gt_of_chronological (hd.trans_eq h.extra_eq.symm) hw
  rw [t.extra_eq, h.extra_eq, defect_congr e] at hlt
  exact lt_irrefl _ hlt

omit [DecidableEq K] in
private theorem product_rank (hl : F.IsLisse) (A : WeilSheaf K 2 (puncturedAffineLine K S)) :
    genericRank (F.tensorObj A hl) = genericRank F * genericRank A :=
  KatzMC.finrank_stalk_tensorObj hl A (basePoint S)

omit [DecidableEq K] in
/-- The two tame tensor products have the same first Betti number. -/
theorem pair_betti (h0 : (0 : K) ∈ S)
    (hf : F.IsGeometricallyIrreducible) (hg : G.IsGeometricallyIrreducible)
    (hne : ¬ Nonempty (F.obj.carrier ≅ G.obj.carrier))
    (hdual : ¬ Nonempty (F.obj.carrier ≅ (G.dual hg.1).obj.carrier))
    (he : TameEuler (F.tensorObj G hf.1))
    (he' : TameEuler (F.tensorObj (G.dual hg.1) hf.1)) :
    movingBetti F G hf.1 hg.1 = ((S.card - 1 : ℕ) : ℝ) * (genericRank F * (genericRank G : ℝ)) := by
  have hl : F.IsLisse := hf.1
  have hk : G.IsLisse := hg.1
  have hS : S.Nonempty := ⟨0, h0⟩
  have hd : genericRank (G.dual hk) = genericRank G := finrankStalk_dual hk (basePoint S)
  unfold TameEuler at he he'
  rw [product_rank hl G] at he
  rw [product_rank hl (G.dual hk), hd] at he'
  have a := TameEulerChar.finrank_h1_eq_of_tame_eulerChar hS (hl.tensorObj hk)
    (moving_coinvariants hf hg hdual) he
  have b := TameEulerChar.finrank_h1_eq_of_tame_eulerChar hS (hl.tensorObj hk.dual)
    (moving_coinvariants_dual hf hg hne) he'
  unfold movingBetti
  rw [a, b, add_self_div_two, Nat.cast_mul, Nat.cast_mul]

/-- Input on the common open for one prepared column.
The product criterion is used only to infer simplicity of the terminal sheaf. -/
structure Column (ι : E →+* ℂ) (r : MonodromyRecord) (w : OpenPath)
    (F G : WeilSheaf K 2 (puncturedAffineLine K S)) : Prop where
  start : SheafRecordData F r
  finish : SheafRecordData G (applyOpenPath r w)
  initial : F.IsGeometricallyIrreducible
  positive : 0 < defect F
  criterion : (¬ MixedSwitch r w) → G.IsGeometricallyIrreducible
  pureF : F.IsPunctuallyPureOfWeight ι 0
  pureG : G.IsPunctuallyPureOfWeight ι 0
  dual : defect (G.dual finish.lisse) = defect G
  product : TameEuler (F.tensorObj G start.lisse)
  productDual : TameEuler (F.tensorObj (G.dual finish.lisse) start.lisse)

theorem Column.pair {ι : E →+* ℂ} (c : Column ι r w F G) (hw : AdmissibleChronological w)
    (hn : ¬ MixedSwitch r w) :
    |npair (movingTrace ι F) (movingTrace ι G)| ≤
      ((S.card - 1 : ℕ) : ℝ) * (genericRank F * (genericRank G : ℝ)) *
        Real.sqrt (Fintype.card K) / Fintype.card Kˣ := by
  have hg := c.criterion hn
  have h0 : (0 : K) ∈ S := c.start.marks (by simp [punctures])
  have hne := terminal_distinct hw c.start c.positive c.finish
  have hd : ¬ Nonempty (F.obj.carrier ≅ (G.dual hg.1).obj.carrier) := by
    rintro ⟨e⟩
    have hlt := extra_applyOpenPath_gt_of_chronological
      (c.positive.trans_eq c.start.extra_eq.symm) hw
    rw [c.finish.extra_eq, c.start.extra_eq, defect_congr e, c.dual] at hlt
    exact lt_irrefl _ hlt
  have hb := abs_npair_movingTrace_le h0 c.initial hg c.pureF c.pureG hne hd
  rwa [pair_betti h0 c.initial hg hne hd c.product c.productDual] at hb

end Pair

section Uniform

open Matrix AppendixAMellinStep Paley.FreeProb

/-- Read the written word from right to left. At each step record just the new
error, measured in units of the inverse square root of the field size. -/
inductive TraceRun (K : Type) [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
    (ι : E →+* ℂ) (hq : Fintype.card K % 4 = 1) (r : MonodromyRecord)
    (f : Kˣ → ℝ) (initial : ℝ) : OpenPath → (Kˣ → ℝ) → ℝ → Prop
  | nil : TraceRun K ι hq r f initial [] f initial
  | cons {w : OpenPath} {v : Kˣ → ℝ} {b d : ℝ} (l : OpenLetter)
      {S : Finset K} (F : WeilSheaf K 2 (puncturedAffineLine K S))
      (realized : SheafRecordData F (applyOpenPath r (l :: w).reverse))
      (past : TraceRun K ι hq r f initial w v b)
      (localError : torusL2 (movingTrace ι F - evalOpenLetter K hq l *ᵥ v) ≤
        d / Real.sqrt (Fintype.card K)) :
      TraceRun K ι hq r f initial (l :: w) (movingTrace ι F) (d + openLetterNormBound l * b)

theorem TraceRun.error {ι : E →+* ℂ} {hq : Fintype.card K % 4 = 1}
    {r : MonodromyRecord} {f g v : Kˣ → ℝ} {a b : ℝ} {w : OpenPath}
    (h : TraceRun K ι hq r f a w g b) (h₀ : torusL2 (v - f) ≤ a / Real.sqrt (Fintype.card K)) :
    torusL2 (evalOpenPath K hq w *ᵥ v - g) ≤ b / Real.sqrt (Fintype.card K) := by
  induction h with
  | nil => simpa
  | @cons w u b d l S F _ _ hs ih =>
    have hl := matOpNormLe_evalOpenPath_uncond hq [l]
    simp only [evalOpenPath, Matrix.mul_one, openPathNormBound, List.map_singleton,
      List.prod_singleton] at hl
    rw [evalOpenPath, ← mulVec_mulVec, torusL2_sub_comm, add_div, mul_div_assoc]
    rw [torusL2_sub_comm] at ih
    exact (torusL2_step_sub_le hl u (movingTrace ι F) (evalOpenPath K hq w *ᵥ v)).trans
      (add_le_add hs (mul_le_mul_of_nonneg_left ih (openLetterNormBound_nonneg l)))

/-- All losses are bounded separately. No bound on a trace or pairing is an input. -/
structure Columns (K : Type) [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
    (hq : Fintype.card K % 4 = 1) (w : OpenPath) (R : ℝ) where
  Q : Matrix Kˣ Kˣ ℝ
  gram : GramDefect Q R
  bad : Finset Kˣ
  few : (bad.card : ℝ) ≤ R
  ι : E →+* ℂ
  f : Kˣ → Kˣ → ℝ
  g : Kˣ → Kˣ → ℝ
  model : ∀ y ∉ bad, ∃ (P : Family K) (r : MonodromyRecord)
    (S : Finset K) (F G : WeilSheaf K 2 (puncturedAffineLine K S)),
    AppendixAPreparation.FullyPrepared r w.reverse ∧ P.mem r ∧ Lifts P r w.reverse ∧
      Column ι r w.reverse F G ∧ f y = movingTrace ι F ∧ g y = movingTrace ι G ∧
      ((S.card - 1 : ℕ) : ℝ) * (genericRank F * (genericRank G : ℝ)) ≤ R ∧
      ∃ a b : ℝ, a ≤ R ∧ b ≤ R ∧ torusL2 (prepCol Q y - f y) ≤ a / Real.sqrt (Fintype.card K) ∧
        TraceRun K ι hq r (f y) a w (g y) b

private theorem budget {q R D A : ℝ} (hq : 5 ≤ q) (hr : 1 ≤ R)
    (hd : 0 ≤ D) (hD : D ≤ R) (ha : A ≤ R) :
    A * D / (q - 1) + (D * (R / Real.sqrt q) +
      (1 + R / Real.sqrt q) * (R / Real.sqrt q) + R * Real.sqrt q / (q - 1)) +
      D * R / (q - 1) ≤ 9 * R ^ 2 / Real.sqrt q := by
  have hq0 : 0 < q := by linarith
  have hp : 0 < q - 1 := by linarith
  have hs := Real.one_le_sqrt.mpr (show 1 ≤ q by linarith)
  have hr0 : 0 < R := by linarith
  have hs0 : 0 < Real.sqrt q := by positivity
  have h₁ : Real.sqrt q / (q - 1) ≤ 2 / Real.sqrt q := by
    rw [div_le_div_iff₀ hp hs0, Real.mul_self_sqrt hq0.le]
    linarith
  have h₂ : 1 / (q - 1) ≤ 2 / Real.sqrt q :=
    (div_le_div_of_nonneg_right hs hp.le).trans h₁
  have h₃ : R / Real.sqrt q ≤ R := div_le_self hr0.le hs
  rw [div_eq_mul_one_div (A * D), div_eq_mul_one_div (D * R), mul_div_assoc]
  calc
    _ ≤ R * R * (2 / Real.sqrt q) + (R * (R / Real.sqrt q) +
        (R + R) * (R / Real.sqrt q) + (R * R) * (2 / Real.sqrt q)) +
        R * R * (2 / Real.sqrt q) := by
      have hrr := le_mul_of_one_le_right hr0.le hr
      gcongr
    _ = _ := by ring

theorem Columns.bound {hq : Fintype.card K % 4 = 1} {w : OpenPath} {R : ℝ}
    (c : Columns K hq w R) (hw : AdmissibleOpenPath w) (hr : 1 ≤ R)
    (hR : openPathNormBound w ≤ R) :
    |openPathNormTrace K hq w| ≤ 9 * R ^ 2 / Real.sqrt (Fintype.card K) := by
  have ha := (admissibleChronological_reverse_iff w).mpr hw
  have hr0 : 0 < R := zero_lt_one.trans_le hr
  have hp (y) (hy : y ∉ c.bad) :
      torusL2 (prepCol c.Q y - c.f y) ≤ R / Real.sqrt (Fintype.card K) ∧
      torusL2 (evalOpenPath K hq w *ᵥ prepCol c.Q y - c.g y) ≤ R / Real.sqrt (Fintype.card K) ∧
      |npair (c.f y) (c.g y)| ≤
        R * Real.sqrt (Fintype.card K) / ((Fintype.card K : ℝ) - 1) := by
    obtain ⟨_, _, _, _, _, prep, start, lifts, m, hf, hg, hb, _, _, ha₀, ha₁, h₀, tr⟩ :=
      c.model y hy
    refine ⟨h₀.trans (by gcongr), (tr.error h₀).trans (by gcongr), ?_⟩
    have hn := no_switch ha prep (run_of_lifts ha prep start lifts)
    rw [hf, hg, ← card_units_real hq]
    exact (m.pair ha hn).trans (by gcongr)
  refine (abs_openPathNormTrace_le_of_sheaf_columns hq w c.gram c.bad c.f c.g
    ?_ ?_ ?_ (fun y hy ↦ (hp y hy).1) (fun y hy ↦ (hp y hy).2.1)
    (fun y hy ↦ (hp y hy).2.2)).trans
    (budget (five_le_card hq) hr (openPathNormBound_nonneg w) hR c.few)
  · positivity
  · positivity
  · have := five_le_card hq
    have : 0 < (Fintype.card K : ℝ) - 1 := by linarith
    positivity

/-- The uniform geometric input, including preparation and quantitative column tracking. -/
def UniformGeometry : Prop :=
  ∃ B : ℝ, 2 ≤ B ∧ ∀ w : OpenPath, AdmissibleOpenPath w →
    ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
      (hq : Fintype.card K % 4 = 1), 3 < ringChar K →
        Nonempty (Columns K hq w (B ^ wordComplexity w))

theorem openWord (h : UniformGeometry) : Rows6To23.OpenWordCancellationStmt := by
  obtain ⟨B, hB, h⟩ := h
  have h1 : 1 ≤ B := by linarith
  refine ⟨9, B ^ 2, by norm_num, one_le_pow₀ h1, ?_⟩
  intro w hw K _ _ _ hq hc
  have : Fact (ringChar K ≠ 2) := ⟨by omega⟩
  obtain ⟨c⟩ := h w hw K hq hc
  rw [← pow_mul, mul_comm 2, pow_mul]
  exact c.bound hw (one_le_pow₀ h1)
    ((openPathNormBound_le_two_pow_complexity w).trans (by gcongr))

theorem row5 (h : UniformGeometry) :
    paleyCliqueConst ≤ ((Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) : ℝ) : EReal) ∧
      Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) < (68634297 / 100000000 : ℝ) :=
  Row5ExactFrozen.cliqueBound_c68634297_of_mellinOnly_openWord
    (Row5FromMellinOnlyOpenWord.mellinOnlyOpenWordCancellationStmt_of_openWord (openWord h))

theorem row6 (h : UniformGeometry) :
    paleyCliqueConst < ((68030 / 100000 : ℝ) : EReal) :=
  Row6FromOpenWordOnly.paleyCliqueConst_lt_68030_of_openWord_and_modelEdge (openWord h)
    Row6FiberUniformAndShardCertPush.row6ModelEdgeStmt_unconditional

end Uniform

end Paley.Arithmetic.AppendixAWeil
