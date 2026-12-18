/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceGrowth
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
public import Paley.Arithmetic.MellinBlocksOperators

/-!
Signed convolution at degree one and its error in Euclidean norm.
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

local notation "δ" => Real.sqrt (q : ℝ)
local notation "A₁" => algebraMap K (L 1)

open AppendixAAdmissible AppendixAMellinStep AppendixAL2 AppendixAColumnL2
open Paley.FreeProb.Row5PunctureAndRuleCombinatorics
  (vecNorm vecNorm_nonneg vecNorm_neg vecNorm_mulVec_le)
open scoped Matrix

variable [DecidableEq K]
local notation "β" => (halfTwist K 2 ι : E)
local notation "M" => Matrix Kˣ Kˣ ℝ
variable {x y : Vertex K ι}

theorem map_base_chi (ι : E →+* ℂ) (t : K) :
    ι (chi E (A₁ t)) = (chi ℝ t : ℂ) := by
  rw [chi_base one_ne_zero Fact.out, pow_one]
  simp [chi]

theorem map_signed (ι : E →+* ℂ) (t : K) :
    ι (MellinByConference.signed E (A₁ t)) = (MellinByConference.signed ℝ t : ℂ) := by
  have e : ι (LegendreSecondMoment.legendreTraceSum (L 1) (A₁ t) : E) =
      ((LegendreSecondMoment.legendreTraceSum K t : ℝ) : ℂ) := by
    simp only [LegendreSecondMoment.legendreTraceSum, Int.cast_sum, map_sum, Complex.ofReal_sum]
    symm
    refine Fintype.sum_equiv (degreeOneEquiv K).toEquiv _ _ fun s ↦ ?_
    change (chi ℝ (s * (s - 1) * (s - t)) : ℂ) =
      ι (chi E (A₁ s * (A₁ s - 1) * (A₁ s - A₁ t)))
    rw [← map_base_chi ι, map_mul, map_mul, map_sub, map_sub, map_one]
  rw [MellinByConference.signed, MellinByConference.signed, map_mul ι, e,
    Complex.ofReal_mul, ← map_base_chi ι, map_sub, map_one]

omit [Fact (ringChar K ≠ 2)] in
theorem base_nonzero (f : L 1 → E) :
    ∑ x ∈ Finset.univ.erase (0 : L 1), f x = ∑ t : Kˣ, f (A₁ t.val) := by
  rw [units_sum (fun t ↦ f (A₁ t))]
  symm
  refine Finset.sum_bij (fun x _ ↦ A₁ x) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro x hx
    exact Finset.mem_erase.mpr ⟨(map_ne_zero _).mpr (Finset.mem_erase.mp hx).1,
      Finset.mem_univ _⟩
  · exact fun _ _ _ _ he ↦ (A₁).injective he
  intro y hy
  obtain ⟨x, hx⟩ := (degreeOneEquiv K).surjective y
  change A₁ x = y at hx
  refine ⟨x, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, hx⟩
  exact fun h ↦ (Finset.mem_erase.mp hy).1 (by rw [← hx, h, map_zero])

theorem map_axis (x : V) (t : Kˣ) :
    (ι (C β (values x.rep 1) (A₁ t.val))).re =
      (mellinOp K hq 1 0 *ᵥ x.vector) t := by
  have hb : ι (β ^ 2) = (((q : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [map_pow, map_halfTwist, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity),
      Complex.ofReal_inv]
  rw [C, base_nonzero (fun u ↦ MellinByConference.signed E (A₁ t.val / u) * values x.rep 1 u),
    map_mul, hb, map_sum, Finset.mul_sum, Complex.re_sum, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [AppendixASheaf.mellinOp_apply, mellinKernel_one_zero, map_mul, ← map_div₀, map_signed,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  simp only [legendreKer, Units.val_mul, Units.val_inv_eq_inv_val, div_eq_mul_inv,
    MellinByConference.signed, vector, sample, chi]
  ring

theorem axis_formula (x : V) (t : Kˣ) :
    (mellinOp K hq 1 0 *ᵥ x.vector) t =
      ((step hq x).map vector).sum t + (ι (ends ι x.rep 1)).re := by
  have he := step_trace hq x one_ne_zero ((map_ne_zero (A₁)).mpr t.ne_zero)
  rw [Curve.signed, pow_one] at he
  rw [← map_axis, (sub_eq_iff_eq_add.mp he.symm), map_add, Complex.add_re]
  congr 1
  generalize step hq x = l
  induction l with
  | nil => simp
  | cons y l ih =>
    rw [List.map_cons, List.sum_cons, map_add, Complex.add_re, ih, List.map_cons, List.sum_cons]
    rfl

theorem axis_error (x : V) :
    vecNorm (mellinOp K hq 1 0 *ᵥ x.vector - ((step hq x).map vector).sum) ≤ 8 * x.weight := by
  refine uniform_error (mul_nonneg (by norm_num) x.weight_pos.le) fun t ↦ ?_
  rw [Pi.sub_apply, axis_formula, add_sub_cancel_left]
  exact (Complex.abs_re_le_norm _).trans (ends_bound hq x)

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
