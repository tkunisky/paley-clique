/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.QuartetSquareDecay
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
import all Paley.Arithmetic.LegendreSymPower
import all Paley.Arithmetic.MellinConferenceSpectrum

/-!
Commutation modulo the constant and quadratic functions.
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

namespace QuartetSquare

section Functions
variable [DecidableEq K] {R : Type*} [Field R]
omit [Fact (ringChar K ≠ 2)]

theorem J_squareAct (v₀ : R) (F : K → R) {t : K} (ht : t ≠ 0) :
    J v₀ (squareAct v₀ F) t = squareAct v₀ (J v₀ F) t :=
  convolve_comm (A := J v₀) (B := squareAct v₀)
    (a := fun y : Kˣ ↦ -v₀ * chi R (y.val - 1))
    («b» := (fun x : Kˣ ↦ -v₀ * signal v₀ x.val)) (J_units v₀)
    (squareAct_units v₀) F (Units.mk0 t ht)

theorem squareAct_shift (v₀ : R) (F G : K → R) {a d : R}
    (he : ∀ x, x ≠ 0 → F x = G x + a + chi R x * d) :
    ∃ a' d' : R, ∀ x, x ≠ 0 → squareAct v₀ F x = squareAct v₀ G x + a' + chi R x * d' := by
  let g : Kˣ → R := (fun x : Kˣ ↦ -v₀ * signal v₀ x.val)
  refine ⟨(∑ y, g y) * a, (∑ y, chi R y.val * g y) * d, fun x hx ↦ ?_⟩
  exact (squareAct_units v₀ F (Units.mk0 x hx)).trans
    ((convolve_shift g F G he (Units.mk0 x hx)).trans (by
      rw [show squareAct v₀ G x = convolve g G (Units.mk0 x hx) from
        squareAct_units v₀ G (Units.mk0 x hx)]
      rfl))
end Functions

open QuadraticGauss
variable {P : LisseOnDenseOpen K 2}

theorem J_signed_diff {n : ℕ} (hn : n ≠ 0) (hp : Pair ι (twistAt 0 D) P)
    (x y : L n) (hx : x ≠ 0) (hy : y ≠ 0) (he : chi E x = chi E y) :
    jacobi ι (signedSquare ι D) n x - jacobi ι (signedSquare ι D) n y =
      signedSquare ι P n x - signedSquare ι P n y := by
  have h := hp.forward n hn
  rw [values_mask _ _ hn, map_zero] at h
  obtain ⟨u, v, hv⟩ := squareAct_shift (b ^ n) _ _ (fun t _ ↦ J_of_H _ _ _ _ _ h t)
  have eq : signedSquare ι D n = squareAct (b ^ n) (values D n) + fun _ ↦ -cubeEnds ι D n := by
    funext z
    rw [signedSquare, Pi.add_apply, sub_eq_add_neg]
  have hq := extension_card hp.mod4 hn
  rw [jacobi, eq, J_shift hq _ _ _ hx, J_shift hq _ _ _ hy, J_squareAct _ _ hx, J_squareAct _ _ hy,
    hv x hx, hv y hy, he, signedSquare, signedSquare]
  ring

end QuartetSquare

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
