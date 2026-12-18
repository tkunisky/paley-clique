/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceMixedFactors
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

/-!
No reversal across gaps with one or two ordinary endpoints.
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
variable (hq : Fintype.card K % 4 = 1)

open MellinBlocks
open AppendixAAdmissible AppendixACofactor AppendixAPermTransport StabilizerStripping

local notation "S" => StableVertex K ι
variable {x y z : Vertex K ι} {v : StableVertex K ι} {n m a b : ℕ} {w : OpenPath}

theorem ord_ord (h : v.val.Good) (hv : otip hq v) (hn : 0 < n)
    (hp : PreparedAll v.val.data (.ordinary (n + 1) :: w))
    {g : List DetLetter} (hg : (recordNF g).confWord ≠ []) :
    oready hq (run hq (oray hq v n).val g) := by
  by_contra hy
  have hi := (good_oray hq hv n).mpr h
  obtain ⟨s, m, hs, -, hm, he, -⟩ := (hi.run hq g).good.ord_factor hq hy
  have seg := hi.segment hq g
  have hb := (hi.cofactor hq).2.1
  rw [data_oray hq hv n] at seg hb
  rw [he] at seg
  exact seg.oo (h.cofactor hq) (by omega) (hs.cofactor hq) (by omega) hb
    hp.gain (Frame.letters_ne hg)

theorem ord_mel (h : v.val.Good) (hv : otip hq v) (hn : 0 < n)
    (ho : v.val.Origin true) (hp : PreparedAll v.val.data (.ordinary (n + 1) :: w))
    (g : List DetLetter) : ready hq (run hq (oray hq v n).val g) := by
  by_contra hy
  have hi := (good_oray hq hv n).mpr h
  have hj := hi.run hq g
  obtain ⟨s, m, c, hs, hm, he, hd⟩ := hj.good.mel_factor hq hy
  have seg := (hi.segment hq g).reverse
  rw [data_oray hq hv n, he] at seg
  obtain ⟨u, F, hu, -, heq⟩ :=
    hs.bare_length hq hm (h.cofactor hq) (by omega : 2 ≤ n + 1) seg
  refine mixed_switch_impossible_of_prior_or_two_two (F.cof (h.cofactor hq)) (hu.cof hq)
    (by omega : 2 ≤ n + 1) (by omega : 2 ≤ m + 1) heq ?_ ?_
  · intro _ _
    left
    rw [Frame.singleton]
    exact hp.head _ _
  intro h3 h2
  rcases ho with ⟨P,hP,t,ht,he'⟩|ht
  · have hv' : (oray hq v n).val.Has P 3 :=
      ⟨t, ht, by rw [defect_oray hq hv _ ⟨hP.nz ht, hP.ne ht⟩, he']; omega⟩
    obtain ⟨a, ha, ha'⟩ := (hj.moves hP 3).mpr hv'
    have hdiv := hd a ⟨hP.nz ha, hP.ne ha⟩
    rw [ha', show m = 1 by omega] at hdiv
    norm_num at hdiv
  exact .inl (ht.frame F)

theorem mel_ord (h : x.Good) (hx : ready hq x) (hab : 0 < a + b)
    (ho : x.Origin false) {g : List DetLetter}
    (hp : PreparedAll x.data (.mellin a b :: (g.map .det ++ w))) :
    oready hq (run hq (insertBoth hq x a b) g) := by
  by_contra hy
  have hi := h.insertBoth hq hx a b
  have hj := hi.run hq g
  obtain ⟨s, n, hs, -, hn, he, hd⟩ := hj.good.ord_factor hq hy
  have seg := hi.segment hq g
  rw [last_eq hq h hx, ← Frame.put_then, he] at seg
  have ht := start_last hq h hx a b
  have he' : opOrdinary s.val.data (n + 1) =
      (Frame.axis false).put (opOrdinary s.val.data (n + 1)) := by simp [Frame.axis_put]
  rw [he'] at seg
  obtain ⟨u, F, hu, hr, heq⟩ :=
    ht.bare_length hq (last_pos hab) (hs.cofactor hq) (by omega : 2 ≤ n + 1) seg
  refine mixed_switch_impossible_of_prior_or_two_two (F.cof (hs.cofactor hq)) (hu.cof hq)
    (by omega : 2 ≤ n + 1) (Nat.succ_le_succ (last_pos hab)) heq ?_ ?_
  · intro _ _
    exact .inr (mixed_last hq h hx hp (reach_mono hq hr (by
      rw [span_det]; exact (Frame.letters_bound _).trans (Nat.le_add_right _ _))))
  intro h3 h2
  rcases origin_last hq h hx ho a b with ⟨P,hP,t,ht',he''⟩|hpast
  · have hv' : (insertBoth hq x a b).Has P 2 := by
      refine ⟨t, ht', ?_⟩
      rw [defect_insertBoth hq hx a b (hP.nz ht')]
      cases b with
      | zero =>
        change x.defect t = 1 at he''
        rw [he'', show a = 1 from Nat.succ.inj h2]
        norm_num
      | succ b =>
        change (ray hq x a).twist.defect t = 1 at he''
        rw [defect_twist _ (hP.nz ht'), defect_ray hq hx.1 a (hP.nz ht')] at he''
        rw [he'', show b = 0 from Nat.succ.inj (Nat.succ.inj h2)]
        norm_num
    obtain ⟨c, hc, hc'⟩ := (hj.moves hP 2).mpr hv'
    have hdiv := hd c ⟨hP.nz hc, hP.ne hc⟩
    rw [hc', show n = 2 by omega] at hdiv
    norm_num at hdiv
  exact .inr (hpast.reached hq ht.good hr)

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
