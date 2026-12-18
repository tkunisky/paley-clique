/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferencePersistence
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
Every simple summand of the signed transform has 2-adic radius at most that of the input.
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
local notation "b" => (halfTwist K 2 ι : E)

variable {u : Eˣ}

open IsUltrametricDist

theorem norm_signed {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (x : F) : ‖MellinByConference.signed E x‖ ≤ 1 := by
  rw [MellinByConference.signed, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_chi _)).trans (norm_intCast_le_one E _)

theorem norm_C {r : ℝ} (hr : 0 ≤ r) (hd : Normal D r)
    (ι : E →+* ℂ) (n : ℕ) (x : L n) :
    ‖C ((halfTwist K 2 ι : E) ^ n) (values D n) x‖ ≤ r ^ n := by
  rw [C, norm_mul, norm_pow, norm_pow, norm_half, one_pow, one_pow, one_mul]
  refine norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hr _) fun y _ ↦ ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_signed _)).trans (hd.trace_bound hr n y)

theorem Output.norm {r : ℝ} (o : Output ι D) (hq : q % 4 = 1) (hd : SimplePure ι D)
    (hm : Marked D) (hr : 0 < r) (hn : Normal D r)
    {m : ℕ} (hdm : m ≠ 0) (x : (L m)ˣ) (a : E) (ha : a ∈ listRoots o.terms x) :
    ‖a‖ ≤ r ^ m := by
  obtain ⟨f⟩ := fiber hq hd hm hdm x.ne_zero
  rw [o.roots hq hd hm hdm x f] at ha
  refine norm_of_psum (s := f.top + f.rest + (endRoots ι D).map (· ^ m)) (pow_pos hr _) ?_
    (Multiset.mem_add.mpr (.inl ha))
  intro n hn'
  obtain ⟨y, -, -, he⟩ := f.powers n hn'
  rw [psum_add, psum_add, ← he, psum_dilate, endRoots_trace, signed, sub_add_cancel, ← pow_mul]
  exact norm_C hr.le hn ι _ y

theorem Output.norm_le {r s : ℝ} (o : Output ι D) (hq : q % 4 = 1) (hd : SimplePure ι D)
    (hm : Marked D) (hr : 0 < r) (hn : Normal D r) {G : W} (hg : G ∈ o.terms)
    (hs : 0 ≤ s) (hv : Normal G s) : s ≤ r := by
  by_contra! hlt
  obtain ⟨m, hdm, x, -, hx⟩ := regular_point D [G] Set.finite_empty
  have hz : countHigh (s ^ m) (spectrum (input G) x) = 0 := by
    refine countHigh_zero _ fun a ha ↦ not_le.mpr ?_
    have ha' : a ∈ listRoots o.terms x := (mem_pool _ _ a).mpr ⟨G, hg, ha⟩
    exact (o.norm hq hd hm hr hn hdm x a ha').trans_lt (pow_lt_pow_left₀ hlt hr.le hdm)
  rw [mass_power _ hs _ hdm, mass_input hv.line hs hs, ite_eq_left le_rfl] at hz
  have hx' : fullAt G ((torusIn K).mapFinitePoints (place x)) := by
    rw [place_locus]
    exact hx G (by simp)
  rw [hx'] at hz
  exact (rank_positive G (o.simple G hg).simple).ne' hz

section Isomorphisms

omit [Fintype K]
variable [Finite K] {A B : LisseOnDenseOpen K 2}

theorem iso_rank (e : A.directImage ≅ B.directImage) : rk A = rk B := by
  obtain ⟨x, -, hx⟩ := exists_full A ∅
  obtain ⟨y, -, hy⟩ := exists_full B ∅
  refine le_antisymm ?_ ?_
  · rw [← hx, (nonempty_equiv_stalk_of_iso e x).some.toLinearEquiv.finrank_eq]
    exact rk_le B x
  rw [← hy, (nonempty_equiv_stalk_of_iso e.symm y).some.toLinearEquiv.finrank_eq]
  exact rk_le A y

theorem values_iso (ha : SimplePure ι A) (hb : SimplePure ι B) (he : values A = values B) :
    Nonempty (A.directImage ≅ B.directImage) :=
  (iso_of_sparse ha.simple hb.simple ha.pure hb.pure
    ⟨0, Eventually.of_forall fun _ ↦ ⟨∅, le_rfl, fun _ _ ↦ by simp only [he, sub_self]⟩⟩).1

end Isomorphisms

theorem iso_drop {A B : W} (e : A.directImage ≅ B.directImage) {a : K}
    (h : Drop A a) : Drop B a := by
  unfold Drop lineRank at h ⊢
  rw [← iso_rank e, ← (nonempty_equiv_stalk_of_iso e (linePoint a)).some.toLinearEquiv.finrank_eq]
  exact h

theorem Output.reverse_drop (o : Output ι D) (hq : q % 4 = 1) (hd : SimplePure ι D)
    (hm : Marked D) {G : W} (hg : G ∈ o.terms) (f : Factors ι (part ι G 1))
    {A : W} (he : A ∈ f.terms) (e : D.directImage ≅ A.directImage)
    {a : K} (ha : a ≠ 0) (hx : Drop D a) : Drop G a := by
  obtain ⟨u, hu⟩ := exists_normal hd.simple
  obtain ⟨v, hv⟩ := exists_normal (o.simple G hg).simple
  have hl := o.norm_le hq hd hm (norm_pos_iff.mpr u.ne_zero) hu hg (norm_nonneg _) hv
  exact f.drop hq (o.simple G hg) hv.line A he hl (hu.line.of_iso e) ha (iso_drop e hx)

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
