/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceCounts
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
Exact rank and defect changes under deterministic operations.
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

theorem mask_rank (hd : SimplePure ι D) (hp : Protected D)
    {t : K} (h : Pair ι (twistAt t D) G) :
    rk G + lineRank (twistAt t D) t = rk D + middleRank D + lineRank D t := by
  obtain ⟨u, hu, d⟩ := hp.two.other t
  have hm := d.euler hu hd.simple
  have he := h.rank
  have ha : infRank G.kummerTwist =
      middleRank (twistAt t D) + infRank (twistAt t D) := h.infinity.rank
  have hi : infRank (twistAt t D).kummerTwist = infRank D := by
    have ei := hd.twice_infty t 0
    simp only [zero_tr, Nat.cast_inj] at ei
    exact ei
  rw [hi, ha, rk_twistAt] at he
  omega

theorem defect_pair (h : Pair ι D G) (t : K) :
    lineRank G t + rk D = lineRank D t + rk G := by
  have ht := h.forward.rank_change h.reverse h.mod4 h.left h.points.two t
  have hr := h.rank
  omega

theorem size_make (hd : SimplePure ι D) (hm : Marked D) :
    (make hd hm).size = rk D :=
  congrArg Nat.cast (iso_rank (rep_iso hd hm).some)

theorem fixedAt_make (hd : SimplePure ι D) (hm : Marked D) (t : K) :
    (make hd hm).fixedAt t = lineRank D t :=
  congrArg Nat.cast
    (nonempty_equiv_stalk_of_iso (rep_iso hd hm).some (linePoint t)).some.toLinearEquiv.finrank_eq

theorem size_twist (x : V) : x.twist.size = x.size := by rw [twist, size_make, rk_twist]; rfl

theorem size_rev (x : V) : x.rev.size = x.size := by rw [rev, size_make, rk_invert]; rfl

theorem fixedAt_twist (x : V) {t : K} (ht : t ≠ 0) : x.twist.fixedAt t = x.fixedAt t := by
  rw [twist, fixedAt_make, lineRank_twist ht]
  rfl

theorem fixedAt_rev (x : V) {t : K} (ht : t ≠ 0) : x.rev.fixedAt t = x.fixedAt t⁻¹ := by
  rw [rev, fixedAt_make, lineRank_invert ht]
  rfl

theorem i_twist (x : V) : x.twist.i = infRank x.rep.kummerTwist := by
  apply Int.cast_injective (α := E)
  rw [cast_far, far_twist, zero_tr, Int.cast_natCast]
  rfl

theorem i_rev (x : V) : x.rev.i = x.z := by
  apply Int.cast_injective (α := E)
  rw [cast_far, cast_near, far_rev]

theorem z_rev (x : V) : x.rev.z = x.i := by
  apply Int.cast_injective (α := E)
  rw [cast_near, cast_far, near_rev]

include hq in
theorem p_rev (x : V) : x.rev.p = x.p := by
  have h := i_ji hq x.rev
  rw [ji_rev, i_rev, i_rev, z_j, add_left_inj] at h
  exact h.symm

theorem mass_twist (x : V) : x.twist.mass = x.mass := by
  obtain ⟨t, _, ht, _, _, dt, _⟩ := x.marked.protected
  have he := dt.euler ht x.pure.simple
  have hz : x.twist.z = lineRank (twistAt 0 x.rep) 0 := by
    apply Int.cast_injective (α := E)
    rw [cast_near, near_twist, zero_tr, Int.cast_natCast]
    rfl
  have hp : x.twist.p = middleRank (twistAt 0 x.rep) := by
    have h {n : ℕ} (hn : n ≠ 0) := eq_mid x.twist.pure (x.pure.atRoot 0)
      (x.twist_value.trans x.pure.at_zero.1.symm)
      x.twist.marked.protected (x.marked.mask 0) hn
    have hh := power_pool [x.twist.rep] (middle (twistAt 0 x.rep)) middle
      (d := 1) (by intro n hn; simpa using (h hn).symm)
    have e := congrArg Multiset.card hh
    simp only [card_pool, List.map_singleton, List.sum_singleton, Multiset.card_map,
      NecklaceTwistedOrigin.roots_card] at e
    exact congrArg Nat.cast e.symm
  rw [infRank_eq x.pure] at he
  rw [mass, mass, i_twist, hz, hp]
  unfold i z p fixedAt
  omega

theorem size_conf (x : V) : (conf hq x).size = x.size + x.p + x.i - x.twist.i := by
  have he := (pair hq x).rank
  have h : infRank (conf hq x).rep.kummerTwist = middleRank x.rep + infRank x.rep :=
    (pair hq x).infinity.rank
  rw [i_twist]
  unfold size p i
  omega

theorem size_j (x : V) : (j hq x).size = x.size + x.p + x.z - x.twist.z := by
  have he := mass_twist x
  unfold mass at he
  rw [j, size_conf, twist_twist, size_twist]
  omega

theorem size_ji (x : V) : (ji hq x).size = x.size + x.p + x.i - x.twist.i := by
  rw [ji, size_twist, size_conf]

theorem defect_conf (x : V) (t : K) : (conf hq x).defect t = x.defect t := by
  have he := defect_pair (pair hq x) t
  unfold defect fixedAt size
  omega

theorem defect_twist (x : V) {t : K} (ht : t ≠ 0) : x.twist.defect t = x.defect t := by
  rw [defect, defect, size_twist, fixedAt_twist _ ht]

theorem defect_step (x : V) {t : K} (ht : t ≠ 0) :
    ((step hq x).map fun y ↦ y.defect t).sum = 2 * x.defect t := by
  have he (D : W) : (deficit D t : ℤ) = (rk D : ℤ) - lineRank D t :=
    Nat.cast_sub (rk_le D (linePoint t))
  rw [step_map hq x _ (fun G ↦ (deficit G t : ℤ)) (fun _ _ ↦ by
    rw [asVertex, defect, size_make, fixedAt_make, he])]
  have h := congrArg (Nat.cast : ℕ → ℤ) ((out hq x).deficit hq x.pure x.marked ht)
  rw [Nat.cast_list_sum, List.map_map, Nat.cast_mul, Nat.cast_ofNat, he] at h
  exact h

theorem sum_sub {I : Type*} (l : List I) (f g : I → ℤ) :
    (l.map fun x ↦ f x - g x).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem off_step (x : V) : ((step hq x).map off).sum = 2 * x.off := by
  change ((step hq x).map fun y ↦ y.mass - y.defect 1).sum = _
  rw [sum_sub, mass_step, defect_step _ _ one_ne_zero, off, mul_sub]

theorem off_twist (x : V) : x.twist.off = x.off := by
  rw [off, off, mass_twist, defect_twist _ one_ne_zero]

theorem off_conf (x : V) : (conf hq x).off = x.off := by
  have h : (conf hq x).mass = x.mass := (mass_twist _).symm.trans (mass_ji hq x)
  rw [off, off, h, defect_conf]

include hq in
theorem off_rev (x : V) : x.rev.off = x.off := by
  rw [off, off, defect, defect, size_rev, fixedAt_rev _ one_ne_zero, inv_one, mass, mass,
    i_rev, z_rev, p_rev hq, add_comm x.i x.z]

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
