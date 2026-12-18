/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.OrdinaryGaloisContinuity
public import WeilConjectures.EtaleCohomology.Purity.RealSheaves.BoundaryStalkInvariantsUnconditional
import Mathlib.Tactic

/-!
# Quadratic characters on geometric boundary inertia

The description of the surjection on inertia uses the argument in
`WeilConjectures/EtaleCohomology/Purity/RealSheaves/BoundaryStalkInvariants.lean`.
Upstream: https://github.com/formal-arithmetic-geometry/weil-conjectures
Revision: 3b6ea4cfeef56283975f17e5f86c245fa04bd2a6 (Apache-2.0)
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.Ordinary

noncomputable section

open AlgebraicGeometry CategoryTheory PreGaloisCategory Scheme Scheme.FiniteEtale
open Filter Topology

open WeilGroup ProEtale WeilSheaf

variable {K : Type} [Field K] [Finite K] [Fact (ringChar K ≠ 2)]
  {U C : Scheme} [U.Over (Spec (.of K))] [C.Over (Spec (.of K))]
local notation "pt" => Spec (CommRingCat.of K)
variable [IsCurve (C ↘ Spec (.of K))] [GeometricallyConnected (C ↘ Spec (.of K))]
  [ConnectedSpace C] [IsIntegral C] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of K))]
  [Smooth (C ↘ Spec (.of K))] [IsCurve (U ↘ Spec (.of K))]
  [GeometricallyConnected (U ↘ Spec (.of K))]
  [ConnectedSpace U] [Nonempty U] (j : U ⟶ C) [IsOpenImmersion j] [QuasiCompact j]
  [j.IsOver (Spec (.of K))]

variable (s : Spec (.of (AlgebraicClosure K)) ⟶ U)
  (GU : Type) [Group GU] [TopologicalSpace GU] [IsTopologicalGroup GU] [CompactSpace GU]
  [∀ P, MulAction GU ((fiber s).obj P)] [IsFundamentalGroup (fiber s) GU]
  {sC : Spec (.of (AlgebraicClosure K)) ⟶ C} (τ : fiber (s ≫ j) ≅ fiber sC)
  (GC : Type) [Group GC] [TopologicalSpace GC] [IsTopologicalGroup GC] [CompactSpace GC]
  [∀ P, MulAction GC ((fiber sC).obj P)] [IsFundamentalGroup (fiber sC) GC]

local notation "Ω" => SeparableClosure (Scheme.functionField C)
local notation "E" => PadicAlgCl 2

omit [QuasiCompact j] [IsCurve (U ↘ Spec (.of K))] in
include τ GC in
theorem boundary_compact (z : ↥((Set.range j.base)ᶜ)) :
    let I := boundaryInertia (p := C ↘ pt) (pU := U ↘ pt) j s GU z
    CompactSpace I ∧ ZeroDimensionalSpace I ∧ SmallInertia I := by
  intro I
  let c := boundaryChart (p := C ↘ pt) j z
  let Q := c.point
  let J := Q.inertia Gal(Ω/C.functionField)
  have : CompactSpace J := isCompact_iff_compactSpace.mp
    (Ideal.isClosed_inertia_integralClosure Q (K := C.functionField)).isCompact
  let f : J →* I :=
    { toFun := fun g ↦ ⟨⟨_, genericGaloisMap_mem_weilGroup_of_mem_inertia
        j s GU τ GC z g.property⟩, mk_mem_boundaryInertia j s GU z g.property _⟩
      map_one' := Subtype.ext (Subtype.ext (Prod.ext (map_one (genericGaloisMap j s GU)) rfl))
      map_mul' := fun g h ↦ Subtype.ext (Subtype.ext
        (Prod.ext (map_mul (genericGaloisMap j s GU) _ _) rfl)) }
  have hs : Function.Surjective f := by
    rintro ⟨g, hg⟩
    obtain ⟨⟨σ, hσ, hσg⟩, hdeg⟩ := hg
    exact ⟨⟨σ, hσ⟩, Subtype.ext (Subtype.ext (Prod.ext hσg (MonoidHom.mem_ker.mp hdeg).symm))⟩
  have hf : Continuous f := by
    have h : Continuous (genericGaloisMap j s GU) :=
      continuous_galois _ _ _
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact (h.comp continuous_subtypeVal).prodMk continuous_const
  have : CompactSpace I := hs.compactSpace hf
  have : T2Space GU := (toAutHomeo (fiber s) GU).symm.t2Space
  have : TotallyDisconnectedSpace GU :=
    (toAutHomeo (fiber s) GU).symm.totallyDisconnectedSpace
  refine ⟨inferInstance, inferInstance, SmallInertia.quotient ?_ hf hs⟩
  have : IsFractionRing Γ(C, c.W) C.functionField :=
    functionField_isFractionRing_of_isAffineOpen C c.W c.isAffineOpen
  have := isDedekindDomain_of_isAffineOpen (C ↘ pt) c.isAffineOpen
  apply smallInertia (F := C.functionField) (P := Q)
  · refine ⟨c.ϖ, c.ϖ_ne_zero z.property, ?_⟩
    have h : c.ideal = Q.under Γ(C, c.W) := Ideal.LiesOver.over
    have hu := c.ϖ_mem
    rw [h] at hu
    exact hu
  have h₂ : (2 : K) ≠ 0 := by
    intro h
    exact (Fact.out : ringChar K ≠ 2) (ringChar.eq_iff.mpr
      ((CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by simpa using h)))
  let r : K →+* Γ(C, c.W) := ((Scheme.ΓSpecIso (.of K)).inv ≫ (C ↘ pt).appTop ≫
    C.presheaf.map (homOfLE le_top).op).hom
  have h := ((isUnit_iff_ne_zero.mpr h₂).map r).map
    (algebraMap Γ(C, c.W) (integralClosure Γ(C, c.W) Ω))
  exact Q.notMem_of_isUnit (by simpa only [map_ofNat] using h)

end

end Paley.Arithmetic.Ordinary
