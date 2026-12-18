/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.OrdinaryLegendreStalks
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
import WeilConjectures.WeilSheaf.DualIrreducible

/-!
Canonical trace comparisons for the dual of the ordinary factor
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

omit [Fact (ringChar K ≠ 2)] in
theorem legTrace_real (ι : E →+* ℂ) (n : ℕ) (t : L n) :
    conj (ι (legTrace ι n t)) = ι (legTrace ι n t) := by
  simp only [legTrace, cubicSum, chi, map_mul, map_neg, map_sum, map_intCast, map_pow,
    map_halfTwist, map_inv₀, Complex.conj_ofReal]

variable {U : (affineLine K).Opens} [IsDominant U.ι] [QuasiCompact U.ι]
  {h : (U : Set (affineLine K)) ⊆ Set.range D.j}

omit [Fintype K] in
theorem pure_dual [Finite K] {X : Scheme} [X.Over (Spec (.of K))] {F : WeilSheaf K 2 X}
    (hf : F.IsLisse) (hw : F.IsPunctuallyPureOfWeight ι 0) :
    (F.dual hf).IsPunctuallyPureOfWeight ι 0 := fun z ↦ by
  simpa only [neg_zero] using (hw z).dual.of_equiv (nonempty_equiv_stalk_dual hf z).some

omit [Fintype K] [IsDominant U.ι] in
theorem open_iso [Finite K] {D : LisseOnDenseOpen K 2}
    (h : (U : Set (affineLine K)) ⊆ Set.range D.j)
    [IsDominant (inc D h)] : Nonempty ((lowerStar U.ι).obj (onOpen D h) ≅ D.directImage) := by
  have := inc_qc D h
  obtain ⟨e⟩ := NecklaceLocalFourier.recover U.ι D.j (inc D h) (inc D h).denseRange
    (inc_eq D h) D.lisse (Iso.refl _)
  exact ⟨e.symm⟩

theorem Leg.dual_on (hd : Leg ι D) (h : (U : Set (affineLine K)) ⊆ Set.range D.j)
    [IsDominant (inc D h)] (hl : (onOpen D h).IsLisse) :
    Nonempty ((lowerStar U.ι).obj ((onOpen D h).dual hl) ≅ D.directImage) := by
  let A : W := ⟨U, U.ι, _, hl.dual⟩
  have : IrreducibleSpace (U.toScheme ↘ pt).geometricFiber := A.irreducibleSpace_geometricFiber
  have hs : SimplePure ι A :=
    ⟨(hd.pure.simple.upperStar_of_isDominant (inc D h)).dual,
      pure_dual hl (hd.pure.pure.upperStar (inc D h))⟩
  suffices Sparse (K := K) (fun n x ↦ values A n x - values D n x) from
    (iso_of_sparse hs.simple hd.pure.simple hs.pure hd.pure.pure this).1
  obtain ⟨d, hS⟩ := off_open U (by simpa [DenseRange, Scheme.Opens.range_ι] using U.ι.denseRange)
  refine ⟨d, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain ⟨S, hc, he⟩ := hS n
  refine ⟨S, hc, fun x hx ↦ sub_eq_zero.mpr ?_⟩
  obtain ⟨y, rfl⟩ := (he x).mp hx
  have ea : values A n (coord U n y) = ((onOpen D h).dual hl).traceFunction n y := by
    rw [values, coord, affineLineTraceFunction, Equiv.symm_apply_apply]
    exact traceFunction_directImage_mapFieldPoints U.ι _ n y
  apply ι.injective
  rw [ea, map_traceFunction_dual hl (hd.pure.pure.upperStar (inc D h)),
    onOpen_values, coord, hd.val _ hn.ne', legTrace_real]

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
