/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.JacobiCubeAdjustment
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
import Mathlib.Tactic

/-!
# Change of field for the raw cubic transform
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinByConference.Curve.Splitting

open AlgebraicGeometry CategoryTheory WeilSheaf FiniteField
open QuadraticKummer NecklaceMC NecklaceSealing FourierGeom MellinMultConv
open NecklaceTwistedOrigin MellinModTwoEuler
open Scheme.Hom

noncomputable section

local notation "E" => PadicAlgCl 2
local notation:max "pt" k:max => Spec (CommRingCat.of k)
local notation:max "pr" k:max L:max => Spec.map (CommRingCat.ofHom (algebraMap k L))

variable {k L : Type} [Field k] [Field L] [Algebra k L] [Fintype k] [Fintype L]
  [Fact (ringChar k ≠ 2)] [Fact (ringChar L ≠ 2)]

attribute [local instance] extensionFintype extensionDecidableEq

open Limits
local notation:max "proj" k:max L:max => AffineSpace.map PUnit (pr k L)
local notation:max "Y" k:max => affineLine k
local notation:max "W" k:max => LisseOnDenseOpen k 2
local notation:max "A" k:max n:max => galoisExtension k n

variable {D : LisseOnDenseOpen k 2} {ι : E →+* ℂ}

open Extension TameCurveBound

local notation "d" => Module.finrank k L
local notation "b" => (halfTwist k 2 ι : E)
local notation "b'" => (halfTwist L 2 ι : E)

open LegendreSecondMoment

theorem cubeKernel_change {k L : Type} [Field k] [Field L] [Finite k] [Finite L] {m n : ℕ}
    (e : A k m ≃+* A L n) (x : A k m) :
    cubeSign E (e x) = cubeSign E x := by
  rw [cubeSign, cubeSign, ← map_one e, ← map_sub]
  have he (y : A k m) : chi E (e y) = chi E y := sign_equiv e y
  rw [he, cubeSum, cubeSum]
  congr 1
  symm
  refine Fintype.sum_equiv e.toEquiv _ _ fun y ↦ ?_
  change chi E (x - y) * chi E y * _ = chi E (e x - e y) * chi E (e y) * _
  rw [← map_sub, he, he, legendreTraceSum, legendreTraceSum, Int.cast_sum, Int.cast_sum]
  congr 1
  refine Fintype.sum_equiv e.toEquiv _ _ fun z ↦ ?_
  change chi E (z * (z - 1) * (z - y)) = chi E (e z * (e z - 1) * (e z - e y))
  rw [← he, map_mul, map_mul, map_sub, map_sub, map_one]

omit [Fact (ringChar k ≠ 2)] [Fact (ringChar L ≠ 2)] in
theorem raw_change {m n : ℕ} (w : Levels k L m n) (ι : E →+* ℂ)
    (F : A k m → E) (G : A L n → E) (he : ∀ x, F x = G (w.e x)) (x : A k m) :
    cubeRaw ((halfTwist k 2 ι : E) ^ m) F x = cubeRaw ((halfTwist L 2 ι : E) ^ n) G (w.e x) := by
  have hb : (halfTwist k 2 ι : E) ^ m = (halfTwist L 2 ι : E) ^ n := by
    rw [extension_half k L ι, ← pow_mul, w.size]
  rw [cubeRaw, cubeRaw, hb, Finset.sum_erase_eq_sub (Finset.mem_univ _),
    Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  have hi (y : A k m) : cubeSign E (x / y) * F y =
      cubeSign E (w.e x / w.e y) * G (w.e y) := by
    rw [← map_div₀, cubeKernel_change, he]
  congr 2
  · exact Fintype.sum_equiv w.e.toEquiv _ _ hi
  simpa only [map_zero] using hi 0

omit [Fact (ringChar k ≠ 2)] in
theorem raw_sum {I : Type*} (l : List I) (f : I → k → E) [DecidableEq k] (v : E) (x : k) :
    cubeRaw v (fun y ↦ (l.map fun i ↦ f i y).sum) x =
      (l.map fun i ↦ cubeRaw v (f i) x).sum := by
  simp only [cubeRaw, sum_scale, sum_exchange]

end

end Paley.Arithmetic.MellinByConference.Curve.Splitting
