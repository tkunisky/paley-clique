/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.JacobiCubeExactConjugation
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
Recover the complete spectrum and its lower part by interpolating the tail of the traces.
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

open MellinConstituents

namespace Third

theorem powers_tail {s t : Multiset ℂ} (hs : 0 ∉ s) (ht : 0 ∉ t)
    (h : ∀ᶠ n : ℕ in atTop, (s.map (· ^ n)).sum = (t.map (· ^ n)).sum) : s = t := by
  classical
  obtain ⟨d, hd⟩ := eventually_atTop.mp h
  have hp (p : Polynomial ℂ) :
      (s.map (fun x ↦ p.eval x * x ^ d)).sum = (t.map (fun x ↦ p.eval x * x ^ d)).sum := by
    induction p using Polynomial.induction_on' with
    | add p r hp hr => simp only [Polynomial.eval_add, add_mul, Multiset.sum_map_add, hp, hr]
    | monomial n a =>
      simp only [Polynomial.eval_monomial, mul_assoc, ← pow_add, Multiset.sum_map_mul_left,
        hd (n + d) (by omega)]
  apply Multiset.ext.mpr
  intro a
  by_cases ha : a = 0
  · simp [ha, hs, ht]
  let S := (s + t).toFinset.erase a
  let p := ∏ z ∈ S, (Polynomial.X - Polynomial.C z)
  have hz (x : ℂ) (hx : x ≠ a) (hm : x ∈ s + t) : p.eval x * x ^ d = 0 := by
    unfold p
    rw [Polynomial.eval_prod, Finset.prod_eq_zero
      (Finset.mem_erase.mpr ⟨hx, Multiset.mem_toFinset.mpr hm⟩) (by simp), zero_mul]
  have hn : p.eval a ≠ 0 := by
    unfold p
    rw [Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun z hu ↦ by
      simpa using sub_ne_zero.mpr (Finset.mem_erase.mp hu).1.symm
  have he := hp p
  rw [Multiset.sum_map_eq_nsmul_single a
        (fun x hx hm ↦ hz x hx (Multiset.mem_add.mpr (.inl hm))),
      Multiset.sum_map_eq_nsmul_single (m := t) a
        (fun x hx hm ↦ hz x hx (Multiset.mem_add.mpr (.inr hm))),
      nsmul_eq_mul, nsmul_eq_mul] at he
  exact Nat.cast_injective (R := ℂ) (mul_right_cancel₀ (mul_ne_zero hn (pow_ne_zero d ha)) he)

variable {x y : Vertex K ι}

include hq in
theorem conjugate_roots (hm : Matches ι x.rep y.rep) (t : K) :
    (stalkRoots x t).map ι = (stalkRoots y t).map (fun a ↦ conj (ι a)) := by
  apply powers_tail
  · simpa only [Multiset.mem_map, map_eq_zero, exists_eq_right, stalkRoots] using
      (roots_nonzero (stalkAt x.rep t))
  · simpa only [Multiset.mem_map, map_eq_zero, exists_eq_right, stalkRoots] using
      (roots_nonzero (stalkAt y.rep t))
  filter_upwards [exact_conjugate hq hm] with n hn
  have he := hn (algebraMap K (L n) t)
  rw [rational, rational, ← psum_roots, ← psum_roots] at he
  simpa only [stalkRoots, stalkAt, Multiset.map_map, Function.comp_def, psum, map_multiset_sum,
    map_pow] using he

include hq in
theorem conjugate_size (hm : Matches ι x.rep y.rep) (t : K) : x.fixedAt t = y.fixedAt t := by
  have he := congrArg Multiset.card (conjugate_roots hq hm t)
  rw [Multiset.card_map, Multiset.card_map] at he
  simpa only [stalkRoots, NecklaceTwistedOrigin.roots_card, fixedAt, lineRank, stalkAt,
    Int.ofNat_inj] using he

include hq in
theorem conjugate_lower (hm : Matches ι x.rep y.rep) (t : K) :
    (lower ι (stalkRoots x t)).map ι =
      (lower ι (stalkRoots y t)).map (fun a ↦ conj (ι a)) := by
  have he := congrArg (Multiset.filter (fun z ↦ ‖z‖ < 1)) (conjugate_roots hq hm t)
  simpa only [Multiset.filter_map, Function.comp_def, Complex.norm_conj, lower] using he

end Third

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
