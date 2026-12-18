/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.OrdinarySheafRule
public import Paley.Arithmetic.OrdinaryFactors
import WeilConjectures.WeilSheaf.StalkTensorTrace
import all Paley.Arithmetic.NecklaceTwistedOrigin
import Mathlib.Tactic

/-!
The two tensor formulas in terms of Frobenius multisets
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
  [j.IsOver (Spec (.of K))] [IsDominant j]

local notation "E" => PadicAlgCl 2

open MellinByConference.Curve NecklaceTwistedOrigin Module

open MellinByConference.Curve.Convolution

variable {ι : E →+* ℂ}
local notation "P" => lowerStar (k₀ := K) (l := 2) j

structure TensorAt (ι : E →+* ℂ) (s a t : Multiset E) : Prop where
  regular : s.card = 2 → ∀ n, psum t n = psum s n * psum a n
  singular {β : E} : s = {β} → ‖ι β‖ < 1 →
    t = a.map (β * ·) + (lower ι a).map (β⁻¹ * ·)

theorem size_roots (M : FrobeniusModule.{1} E) : (rootsOf M).card = finrank E M.carrier :=
  roots_card M

omit [GeometricallyConnected (C ↘ Spec (.of K))]
  [ConnectedSpace C] [IsIntegral C] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of K))]
  [Smooth (C ↘ Spec (.of K))] [IsCurve (U ↘ Spec (.of K))]
  [GeometricallyConnected (U ↘ Spec (.of K))] [ConnectedSpace U] [Nonempty U] [IsDominant j] in
theorem roots_inside (F : WeilSheaf K 2 U) (x : U.finitePoints) :
    rootsOf (((P).obj F).stalk (j.mapFinitePoints x)) = rootsOf (F.stalk x) := by
  rw [← pull_roots, iso_roots (upperStarDirectImageIso j F)]

theorem tensor_at (x : C.finitePoints) (a : U.finitePoints)
    {L F : WeilSheaf K 2 U} (hl : L.IsLisse) (hf : F.IsLisse)
    (hr : ∀ z, finrank E (L.stalk z).carrier = 2)
    (he : rootsOf (((P).obj (L.dual hl)).stalk x) = rootsOf (((P).obj L).stalk x))
    (wt : ((L.dual hl).tensorObj F hl.dual).IsPunctuallyPureOfWeight ι 0)
    (wd : (F.dual hf).IsPunctuallyPureOfWeight ι 0) :
    TensorAt ι (rootsOf (((P).obj L).stalk x)) (rootsOf (((P).obj F).stalk x))
      (rootsOf (((P).obj ((L.dual hl).tensorObj F hl.dual)).stalk x)) := by
  by_cases h : x.val ∈ Set.range j.base
  · obtain ⟨y, hy⟩ := h
    have hy' : y ∈ U.finitePoints :=
      Scheme.Hom.mem_finitePoints_of_isOpenImmersion j (hy ▸ x.property)
    have ey : j.mapFinitePoints ⟨y, hy'⟩ = x := Subtype.ext hy
    rw [← ey, roots_inside, roots_inside] at he
    rw [← ey, roots_inside, roots_inside, roots_inside]
    constructor
    · intro _ n
      rw [← he, psum_roots, psum_roots, psum_roots, mul_comm]
      exact trace_stalk_tensorObj_frobeniusEnd_pow _ _ _ _ _
    · intro β hb
      have ht := congrArg Multiset.card hb
      rw [size_roots, hr, Multiset.card_singleton] at ht
      contradiction
  have hs := boundary_rule j x h a hl hf (hr a)
  have bound {G : WeilSheaf K 2 U} (hg : G.IsLisse) (wg : G.IsPunctuallyPureOfWeight ι 0) :
      Bounded ι (((P).obj G).stalk x) := by
    intro z hz
    have hv := (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr
      ((Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero).mp hz)
    simpa using IsLisse.hasWeightsAtMost_directImage j j.denseRange hg wg.hasWeightsAtMost x z hv
  constructor
  · intro hu n
    have hv := (congrArg Multiset.card he).trans hu
    rw [size_roots] at hu hv
    rw [← he, psum_roots, psum_roots, psum_roots]
    exact hs.regular hu hv n
  intro β hb hw
  exact hs.singular hb (he.trans hb) hw (bound (hl.dual.tensorObj hf) wt) (bound hf.dual wd)

end

end Paley.Arithmetic.Ordinary
