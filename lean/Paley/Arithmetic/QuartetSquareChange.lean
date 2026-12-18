/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.QuartetSquareLocal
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
Compatibility of the centered square with extension of the base field.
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

open LegendreSecondMoment Convolution.Vertex.QuartetSquare

theorem square_change {k L : Type} [Field k] [Field L] [Finite k] [Finite L] {m n : ℕ}
    (e : A k m ≃+* A L n) (x : A k m) (v : E) :
    signal v (e x) = signal v x := by
  have he : (legendreTraceSum (A L n) (e x) : E) = (legendreTraceSum (A k m) x : E) := by
    rw [legendreTraceSum, legendreTraceSum, Int.cast_sum, Int.cast_sum]
    symm
    refine Fintype.sum_equiv e.toEquiv _ _ fun z ↦ ?_
    change chi E (z * (z - 1) * (z - x)) = chi E (e z * (e z - 1) * (e z - e x))
    have h (y : A k m) : chi E (e y) = chi E y := sign_equiv e y
    rw [← h, map_mul, map_mul, map_sub, map_sub, map_one]
  simp only [signal, he, map_eq_one_iff _ e.injective]

omit [Fact (ringChar k ≠ 2)] [Fact (ringChar L ≠ 2)] in
theorem square_action_change {m n : ℕ} (w : Levels k L m n) (ι : E →+* ℂ)
    (F : A k m → E) (G : A L n → E) (he : ∀ x, F x = G (w.e x)) (x : A k m) :
    squareAct ((halfTwist k 2 ι : E) ^ m) F x =
      squareAct ((halfTwist L 2 ι : E) ^ n) G (w.e x) := by
  have hb : (halfTwist k 2 ι : E) ^ m = (halfTwist L 2 ι : E) ^ n := by
    rw [extension_half k L ι, ← pow_mul, w.size]
  rw [squareAct, squareAct, hb]
  congr 1
  refine Fintype.sum_equiv (Units.mapEquiv w.e.toMulEquiv).toEquiv _ _ fun y ↦ ?_
  change signal _ y.val * F (x * y.val) = signal _ (w.e y.val) * G (w.e x * w.e y.val)
  rw [square_change, he, map_mul]

omit [Fact (ringChar k ≠ 2)] in
theorem square_sum {I : Type*} (l : List I) (f : I → k → E) [DecidableEq k] (v : E) (x : k) :
    squareAct v (fun y ↦ (l.map fun i ↦ f i y).sum) x =
      (l.map fun i ↦ squareAct v (f i) x).sum := by
  simp only [squareAct, sum_scale, sum_exchange]

theorem Expansion.square_action (e : Expansion ι L D) (hd : SimplePure ι D)
    {a : k} (hx : Drop D a) {m n : ℕ} (w : Levels k L m n) (x : A k m) :
    signedSquare ι D m x = (e.terms.map fun G ↦ signedSquare ι G n (w.e x)).sum := by
  have hm := square_action_change w ι (values D m) (fun y ↦ (e.terms.map fun G ↦ values G n y).sum)
    (e.trace w) x
  rw [signedSquare, hm, e.cubic_ends hd hx w, square_sum]
  have hn (f : W L → E) : (e.terms.map fun G ↦ -f G).sum = -(e.terms.map f).sum := by
    simpa only [neg_one_mul] using (sum_scale e.terms (-1) f)
  simp only [signedSquare, sub_eq_add_neg, sum_add, hn]

end

end Paley.Arithmetic.MellinByConference.Curve.Splitting
