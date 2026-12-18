/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.QuartetSquareShifts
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
The transformed discrepancy vanishes on pairs of regular points of the same sign.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinByConference.Curve.Convolution

open AlgebraicGeometry CategoryTheory WeilSheaf FiniteField
open QuadraticKummer NecklaceMC NecklaceSealing FourierGeom MellinMultConv
open NecklaceTwistedOrigin MellinModTwoEuler

noncomputable section

local notation "E" => PadicAlgCl 2
open Scheme.Hom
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

open Recurrence Splitting

variable {a c : L}

namespace Vertex.QuartetSquare

variable [DecidableEq L]

omit [DecidableEq L] in
theorem pure_signed (hq : Fintype.card k % 4 = 1) (hd : SimplePure ι D) (hm : Marked D)
    (ha : fullAt D (under k a)) (hc : fullAt D (under k c)) (ha' : a ≠ 0) (hc' : c ≠ 0) :
    PureDifference ι a c (signedSquare ι D) := by
  obtain ⟨e⟩ := any_field L hd
  obtain ⟨_, s, hs, es⟩ := e.square_here hq hd hm ha'
  obtain ⟨_, t, ht, et⟩ := e.square_here hq hd hm hc'
  refine ⟨_, (Killed.powers hs).sub (Killed.powers ht), fun w hn x y hx hy ↦ ?_⟩
  have hf (t : L) (h : fullAt D (under k t)) :
      slight L ι (pool e.terms fun G ↦ rootsOf (stalkAt G t)) = 0 := by
    refine slight_of_full (larger_mod_four L hq) _ e.simple (fun _ hG ↦ e.marked hm hG) _ ?_
    rw [← e.rank, ← e.rank_here]
    exact h
  rw [es w hn x hx, et w hn y hy, hf a ha, hf c hc,
    add_sub_add_right_eq_sub, Pi.sub_apply]

variable {P : LisseOnDenseOpen k 2}

theorem pure_J_signed (hd : Marked D) (hp : Pair ι (twistAt 0 D) P)
    (ha : fullAt P (under k a)) (hc : fullAt P (under k c)) (ha' : a ≠ 0) (hc' : c ≠ 0)
    (he : chi E a = chi E c) : PureDifference ι a c (jacobi ι (signedSquare ι D)) := by
  have ht : Marked (twistAt 0 D) :=
    hd.move (RingHom.id k) fun _ h hx ↦ hx.mask h
  refine (pure_signed hp.mod4 hp.right (ht.forward hp) ha hc ha' hc').congr ?_
  intro m n w hn x y hx hy
  have hm : m ≠ 0 := w.size.symm ▸ mul_ne_zero Module.finrank_pos.ne' hn
  exact J_signed_diff hm hp x y (ne_lift w hx ha') (ne_lift w hy hc')
    (by rw [sign_lift w hn hx, sign_lift w hn hy, he])

theorem Output.jacobi_equal (o : Output ι D) (hd : SimplePure ι D) (hm : Marked D)
    (hp : Pair ι (twistAt 0 D) P) (ha : fullAt P (under k a)) (hc : fullAt P (under k c))
    (ha' : a ≠ 0) (hc' : c ≠ 0) (he : chi E a = chi E c)
    (ra : RegularList o.terms (under k a)) (rc : RegularList o.terms (under k c))
    {m n : ℕ} (w : Levels k L m n) (hn : n ≠ 0) {x y : A k m}
    (hx : w.e x = algebraMap L _ a) (hy : w.e y = algebraMap L _ c) :
    jacobi ι o.residual m x = jacobi ι o.residual m y := by
  have h₁ := pure_J_signed hm hp ha hc ha' hc' he
  have h₂ := pure_J_list hp.mod4 o.terms o.simple ra rc he
  have h : PureDifference ι a c (jacobi ι o.residual) := by
    refine (h₁.sub h₂).congr ?_
    intro i j u _ r s _ _
    simp only [jacobi, residual, J_sub, Pi.sub_apply]
  exact h.eq_of_decay (o.decay hp.mod4 hd hm) ha' hc' w hn hx hy

theorem Output.jacobi_regular (o : Output ι D) (hd : SimplePure ι D) (hm : Marked D)
    (hp : Pair ι (twistAt 0 D) P) {m : ℕ} (hn : m ≠ 0) (x y : A k m)
    (hx : x ≠ 0) (hy : y ≠ 0) (he : chi E x = chi E y)
    (ha : fullAt P (locus x)) (hc : fullAt P (locus y))
    (ra : RegularList o.terms (locus x)) (rc : RegularList o.terms (locus y)) :
    jacobi ι o.residual m x = jacobi ι o.residual m y := by
  let M := A k m
  have hr : Module.finrank k M = m := finrank_galoisExtension k m hn
  have : Fact (ringChar M ≠ 2) := ⟨by rw [← Algebra.ringChar_eq k]; exact Fact.out⟩
  obtain ⟨w⟩ := levels k M one_ne_zero (show m = _ from by rw [hr, mul_one])
  have h (x : A k m) (hx : x ≠ 0) : ∃ t : M, t ≠ 0 ∧ w.e x = algebraMap M _ t := by
    obtain ⟨t, ht⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp
      (finrank_galoisExtension M 1 one_ne_zero)).2 (w.e x)
    refine ⟨t, fun h ↦ hx ?_, ht.symm⟩
    rw [h, map_zero] at ht
    exact w.e.injective (ht.symm.trans (map_zero _).symm)
  obtain ⟨s, hs, es⟩ := h x hx
  obtain ⟨t, ht, et⟩ := h y hy
  have hu : locus x = under k s := point_under w x s es
  have hv : locus y = under k t := point_under w y t et
  rw [hu] at ha ra
  rw [hv] at hc rc
  rw [sign_lift w one_ne_zero es, sign_lift w one_ne_zero et, pow_one, pow_one] at he
  exact o.jacobi_equal hd hm hp ha hc hs ht he ra rc w one_ne_zero es et

end Vertex.QuartetSquare

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
