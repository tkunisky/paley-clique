/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.OrdinaryLegendreDual
import all Paley.Arithmetic.MellinPhaseAndMixed
import all Paley.Arithmetic.NecklaceLocalFourier
import all Paley.Arithmetic.NecklaceTwistedOrigin
import all Paley.Arithmetic.NecklaceKatzSealing
import all Paley.Arithmetic.MellinModTwoEuler
import all Paley.Arithmetic.FourierGeometricIrred
import WeilConjectures.WeilSheaf.ExtensionByZeroAdjunction
import WeilConjectures.WeilSheaf.StalkExtensionByZero
import all Paley.Arithmetic.MellinConferenceFourier
import all Paley.Arithmetic.MellinParityAndKatzMonodromy
import WeilConjectures.EtaleCohomology.Purity.RealSheaves.BoundaryStalkInvariantsUnconditional
import WeilConjectures.RepresentationTheory.WeilGroupBoundedExtension
import WeilConjectures.WeilSheaf.RealPurity
import WeilConjectures.WeilSheaf.BaseChangeField.Stalk
import WeilConjectures.WeilSheaf.BaseChangeField.Comparison
import WeilConjectures.WeilSheaf.FrobeniusTwistSubobject
import WeilConjectures.WeilSheaf.GeometricConstituentMono
import WeilConjectures.WeilSheaf.LisseFiltration
import WeilConjectures.WeilSheaf.CondensedModelWeil
import all Paley.Arithmetic.MellinConferenceGerms
import all Paley.Arithmetic.MellinConferenceSplitting
import all Paley.Arithmetic.MellinMixedMiddle
import all Paley.Arithmetic.MellinUniformRankBounds
import all Paley.Arithmetic.MellinRawCurvePerversity
import all Paley.Arithmetic.MellinMultConv
import all Paley.Arithmetic.LegendreIrreducibility
import WeilConjectures.DeligneLaumon.Reduction.QuasiFiniteMixed
import WeilConjectures.DeligneLaumon.AffineLine.CurvePunctualPart
import WeilConjectures.DeligneLaumon.Reduction.MixedLisseOpen
import Mathlib.Tactic
public import Paley.Arithmetic.OrdinaryTensorStalk
import WeilConjectures.WeilSheaf.StalkTensorTrace

/-!
The exact simple factors of one ordinary step, with local Frobenius data
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinByConference.Curve.Convolution

open AlgebraicGeometry CategoryTheory WeilSheaf FiniteField
open QuadraticKummer NecklaceMC NecklaceSealing FourierGeom MellinMultConv
open NecklaceTwistedOrigin MellinModTwoEuler

noncomputable section

variable {K : Type} [Field K] [Fintype K] [Fact (ringChar K ≠ 2)]
attribute [local instance] extensionFintype extensionDecidableEq

local notation "E" => PadicAlgCl 2
local notation "L" n:max => galoisExtension K n
local notation "W" => LisseOnDenseOpen K 2
local notation "pt" => Spec (CommRingCat.of K)
local notation "Y" => affineLine K
local notation "i∞" => ProjectiveLine.infinityChart pt

open Limits LegendreSymPower MellinSheaf
local notation "T" => gmScheme K
local notation "π₀" => T ↘ pt
attribute [local instance 1100] CategoryTheory.instOverClass

variable {ι : E →+* ℂ}

open Splitting

local notation "q" => Fintype.card K
variable {D : LisseOnDenseOpen K 2}

open Recurrence Filter Topology Scheme.Hom Extension TameCurveBound

variable {u : Eˣ}

local notation "Q" => (Nat.card K : ℝ)
local notation "ρ" => (Q ^ ((1 : ℝ) / 2))
open scoped ComplexConjugate

variable {G : LisseOnDenseOpen K 2}

namespace Vertex

local notation "V" => Vertex K ι
local notation "b" => (halfTwist K 2 ι : E)
variable (hq : Fintype.card K % 4 = 1)

open Ordinary

def spectrumAt (D : W) (z : (Y).finitePoints) := rootsOf (D.directImage.stalk z)

structure OrdinaryExpansion (ι : E →+* ℂ) (D : W) where
  kernel : W
  leg : Leg ι kernel
  terms : List W
  simple : ∀ F ∈ terms, SimplePure ι F
  rank : (terms.map rk).sum = 2 * rk D
  law : ∀ z : (Y).finitePoints, TensorAt ι (spectrumAt kernel z) (spectrumAt D z)
    (pool terms fun F ↦ spectrumAt F z)

omit [Fintype K] in
theorem tensor_rank [Finite K] {X : Scheme} [X.Over (Spec (.of K))]
    {A B : WeilSheaf K 2 X} (ha : A.IsLisse) (x : X.finitePoints) :
    Module.finrank E (((A.dual ha).tensorObj B ha.dual).stalk x).carrier =
      Module.finrank E (A.stalk x).carrier * Module.finrank E (B.stalk x).carrier := by
  have he := trace_stalk_tensorObj_frobeniusEnd_pow (A.dual ha) B ha.dual x 0
  rw [pow_zero, pow_zero, pow_zero, LinearMap.trace_one, LinearMap.trace_one,
    LinearMap.trace_one, (nonempty_equiv_stalk_dual ha x).some.toLinearEquiv.finrank_eq,
    show Module.finrank E (A.stalk x).dual.carrier = Module.finrank E (A.stalk x).carrier from
      Subspace.dual_finrank_eq, mul_comm, ← Nat.cast_mul] at he
  exact Nat.cast_injective (R := E) he

include hq in
theorem ordinary_expansion (hd : SimplePure ι D) : Nonempty (OrdinaryExpansion ι D) := by
  obtain ⟨G, hg⟩ := exists_leg (K := K) hq ι
  let U := D.j.opensRange ⊓ G.j.opensRange
  have hdU : Dense (U : Set Y) :=
    D.j.denseRange.inter_of_isOpen_left G.j.denseRange D.j.isOpenMap.isOpen_range
  have h : (U : Set Y) ⊆ Set.range D.j := Set.inter_subset_left
  have h' : (U : Set Y) ⊆ Set.range G.j := Set.inter_subset_right
  have : Nonempty U.toScheme := hdU.nonempty.to_subtype
  have : IsDominant U.ι := ⟨by rwa [DenseRange, Scheme.Opens.range_ι]⟩
  have : IsNoetherian Y := isNoetherian_of_locallyOfFiniteType (Y ↘ pt)
  have : IsDominant (inc D h) :=
    ⟨(inc D h).isOpenMap.isOpen_range.dense (Set.range_nonempty _)⟩
  have : IsDominant (inc G h') :=
    ⟨(inc G h').isOpenMap.isOpen_range.dense (Set.range_nonempty _)⟩
  let V₀ : W := ⟨U, U.ι, _, isLisse_adicConstant K 2 _⟩
  have : IsAffine U.toScheme := V₀.isAffine
  have : SmoothOfRelativeDimension 1 (U.toScheme ↘ pt) := V₀.smoothOfRelativeDimension
  have : GeometricallyConnected (U.toScheme ↘ pt) := V₀.geometricallyConnected
  have : SmoothOfRelativeDimension 1 (Y ↘ pt) := by
    simpa using AffineSpace.smoothOfRelativeDimension_over PUnit.{1} (Spec (.of K))
  have := SmoothOfRelativeDimension.smooth 1 (Y ↘ pt)
  have : GeometricallyConnected (Y ↘ pt) := GeometricallyConnected.of_geometricallyIrreducible _
  have : IsCurve (Y ↘ pt) :=
    { krullDim_le_one := by
        exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension (Y ↘ pt) 1 }
  have : IsCurve (U.toScheme ↘ pt) :=
    { krullDim_le_one := by
        exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension (U.toScheme ↘ pt) 1 }
  have : ConnectedSpace U.toScheme :=
    GeometricallyConnected.connectedSpace_of_subsingleton (U.toScheme ↘ pt)
  let t : U.toScheme.finitePoints := basePoint V₀
  let F := onOpen D h
  let J := onOpen G h'
  have hf : F.IsLisse := D.lisse.upperStar (inc D h)
  have hj : J.IsLisse := G.lisse.upperStar (inc G h')
  have wf : F.IsPunctuallyPureOfWeight ι 0 := hd.pure.upperStar (inc D h)
  have wj : J.IsPunctuallyPureOfWeight ι 0 := hg.pure.pure.upperStar (inc G h')
  have hr (x) : Module.finrank E (J.stalk x).carrier = 2 :=
    (finrank_stalk_upperStar (inc G h') G.sheaf x).trans
      ((rk_eq G _).symm.trans hg.rank)
  let R := (J.dual hj).tensorObj F hj.dual
  have wr : R.IsPunctuallyPureOfWeight ι 0 := by
    simpa only [zero_add] using IsPunctuallyPureOfWeight.tensorObj hj.dual (pure_dual hj wj) wf
  obtain ⟨l, hl, he, ha⟩ := split_pure U.ι (hj.dual.tensorObj hf) wr t
  refine ⟨G, hg, l, hl, ?_, fun z ↦ ?_⟩
  · rw [he, tensor_rank hj, hr]
    exact congrArg (2 * ·) ((finrank_stalk_upperStar (inc D h) D.sheaf t).trans
      (rk_eq D _).symm)
  have ej := iso_roots (open_iso h').some z
  have ef := iso_roots (open_iso h).some z
  have ed := iso_roots (hg.dual_on h' hj).some z
  unfold spectrumAt
  rw [← ej, ← ef, ← ha]
  exact tensor_at U.ι z t hj hf hr (ed.trans ej.symm) wr (pure_dual hf wf)

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
