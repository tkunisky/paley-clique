/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.QuartetSquareFormula
public import Paley.Arithmetic.MellinConferenceCorrelationPhase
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
The trace formula at every rational point of the torus.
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

local notation "A" n:max => algebraMap K (L n)

theorem scale_roots (D : W) (u : Kˣ) (x : K) :
    rootsOf (stalkAt (scale u D) x) = rootsOf (stalkAt D (u.val * x)) := by
  apply psum_ext (roots_nonzero _) (roots_nonzero _)
  intro n _
  rw [psum_roots, psum_roots, ← rational, ← rational D, values_scale, map_mul]

omit [Fintype K] in
theorem scale_infty [Finite K] {D : LisseOnDenseOpen K 2} (hd : SimplePure ι D) (u : Kˣ) :
    rootsOf (atInfinity (scale u D)) = rootsOf (atInfinity D) := by
  let := Fintype.ofFinite K
  have hs : SimplePure ι (scale u D) := ⟨simple_scale hd.simple u, pure_scale hd.pure u⟩
  have ht : SimplePure ι (scale u⁻¹ (invert D)) :=
    ⟨simple_scale hd.inv.simple u⁻¹, pure_scale hd.inv.pure u⁻¹⟩
  have he : values (invert (scale u D)) = values (scale u⁻¹ (invert D)) := by
    refine (hs.inv.same ht ⟨1, ?_⟩).1
    filter_upwards with n
    refine ⟨{0}, by simp, fun t h ↦ ?_⟩
    have ht : t ≠ 0 := by simpa using h
    have hu : (A n) u.val ≠ 0 := (map_ne_zero_iff _ (A n).injective).mpr u.ne_zero
    rw [values_inv _ _ ht, values_scale, values_scale, Units.val_inv_eq_inv_val,
      map_inv₀, values_inv _ _ (mul_ne_zero (inv_ne_zero hu) ht), mul_inv_rev, inv_inv,
      mul_comm, sub_self]
  apply psum_ext (roots_nonzero _) (roots_nonzero _)
  intro n _
  rw [psum_roots, psum_roots, ← invert_zero, he, values_scale, mul_zero, invert_zero]

theorem dilate (hd : SimplePure ι D) (u : Kˣ) (n : ℕ) :
    signedSquare ι D n ((A n) u.val) = signedSquare ι (scale u D) n 1 := by
  rw [signedSquare, signedSquare, cubeEnds, cubeEnds, scale_roots, mul_zero,
    scale_infty hd, scaled]
  simp only [squareAct, values_scale]

include hq in
theorem at_point (hd : SimplePure ι D) (hm : Marked D) {t : K} (ht : t ≠ 0) :
    ∃ s, UnitRoots ι s ∧ ∀ n : ℕ, n ≠ 0 →
      signedSquare ι D n ((A n) t) = psum s n +
        psum (slight K ι (rootsOf (stalkAt D t))) n := by
  let u := Units.mk0 t ht
  obtain ⟨x,_,hx,_,_,hxt,_,dx,_⟩ := hm t
  have ha : away (x / t) := ⟨div_ne_zero hx ht, fun h ↦ hxt ((div_eq_one_iff_eq ht).mp h)⟩
  have hs : SimplePure ι (scale u D) := ⟨simple_scale hd.simple u, pure_scale hd.pure u⟩
  have he : Drop (scale u D) (x / t) := by
    rw [Drop, Correlation.line_scale, rk_scale, show u.val = t from rfl, mul_div_cancel₀ _ ht]
    exact dx
  obtain ⟨r⟩ := reduce hq ha hs he
  refine ⟨r.central, r.pure, fun n hn ↦ ?_⟩
  change signedSquare ι D n ((A n) u.val) = _
  rw [dilate hd u, r.formula hq ha hs he hn, scale_roots, mul_one]
  rfl

include hq in
theorem no_low (hd : SimplePure ι D) (hm : Protected D) (t : K)
    (hr : lineRank D t = rk D) : lower ι (rootsOf (stalkAt D t)) = 0 := by
  obtain ⟨P,hp⟩ := hm.pair hq hd
  have h : lineRank P t = rk P := by
    refine (rk_le P (linePoint t)).eq_or_lt.resolve_right fun hl ↦ ?_
    have h' := hp.flip.drops (show Drop P t from hl)
    exact h'.ne hr
  rw [(hp.flip.finite t).smaller, ← oppositeRoots, full_opposite P t h, Multiset.map_zero]

end QuartetSquare

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
