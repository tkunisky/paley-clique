/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceNormalization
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
import Mathlib.Tactic

/-!
Detecting a 2-adic upper bound by traces

Interpolate at one eigenvalue. A fixed polynomial separates it from the
others, even when eigenvalues repeat. This gives an upper bound on each
eigenvalue of the first compactly supported cohomology of a lisse sheaf.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinByConference.Curve

open AlgebraicGeometry CategoryTheory WeilSheaf FiniteField
open QuadraticKummer NecklaceMC NecklaceSealing FourierGeom MellinMultConv
open NecklaceTwistedOrigin MellinModTwoEuler

noncomputable section

variable {K : Type} [Field K] [Finite K] [Fact (ringChar K ≠ 2)]
attribute [local instance] extensionFintype extensionDecidableEq

local notation "E" => PadicAlgCl 2
local notation "L" n:max => galoisExtension K n
local notation "W" => LisseOnDenseOpen K 2
local notation "pt" => Spec (CommRingCat.of K)
local notation "Y" => affineLine K
local notation "i∞" => ProjectiveLine.infinityChart pt

open IsUltrametricDist

universe v

variable {r : ℝ}

theorem Radius.trace_bound {M : FrobeniusModule.{v} E} (h : Radius M r) (hr : 0 ≤ r)
    (n : ℕ) : ‖tr M n‖ ≤ r ^ n := by
  rw [← psum_roots, psum]
  by_cases he : rootsOf M = 0
  · simpa [he] using pow_nonneg hr n
  obtain ⟨x, hx, h'⟩ := exists_norm_multiset_sum_le (rootsOf M) (f := (· ^ n))
  apply h'.trans
  rw [norm_pow, h _ (NecklaceTwistedOrigin.eigen (hx he))]

theorem Slope.trace_bound {X : Scheme} [X.Over pt] {F : WeilSheaf K 2 X}
    (h : Slope F r) (hr : 0 ≤ r) (n : ℕ) (y : (X ↘ pt).fieldPoints (L n)) :
    ‖F.traceFunction n y‖ ≤ r ^ n := by
  rw [traceFunction_eq_trace]
  refine ((h _).trace_bound (pow_nonneg hr _) _).trans_eq ?_
  rw [← pow_mul, Nat.mul_div_cancel' (degreeOver_finitePointOfFieldPoint_dvd y)]

private theorem polynomial_bound (s : Multiset E) (hr : 0 < r)
    (h : ∀ n : ℕ, n ≠ 0 → ‖psum s n‖ ≤ r ^ n) (p : Polynomial E) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, n ≠ 0 →
      ‖(s.map fun x ↦ p.eval x * x ^ n).sum‖ ≤ C * r ^ n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨A, ha, h₁⟩ := hp
    obtain ⟨B, hb, h₂⟩ := hq
    refine ⟨A + B, by positivity, fun n hn ↦ ?_⟩
    simp only [Polynomial.eval_add, add_mul, Multiset.sum_map_add]
    exact (norm_add_le _ _).trans (add_le_add (h₁ n hn) (h₂ n hn))
  | monomial k a =>
    refine ⟨‖a‖ * r ^ k + 1, by positivity, fun n hn ↦ ?_⟩
    simp only [Polynomial.eval_monomial, mul_assoc, ← pow_add, Multiset.sum_map_mul_left,
      norm_mul]
    refine (mul_le_mul_of_nonneg_left (h (k + n) (by omega)) (norm_nonneg a)).trans ?_
    rw [pow_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

theorem norm_of_psum {s : Multiset E} (hr : 0 < r)
    (h : ∀ n : ℕ, n ≠ 0 → ‖psum s n‖ ≤ r ^ n) {x : E} (hx : x ∈ s) : ‖x‖ ≤ r := by
  classical
  let S := s.toFinset.erase x
  let p := ∏ y ∈ S, (Polynomial.X - Polynomial.C y)
  have hp : p.eval x ≠ 0 := by
    unfold p
    rw [Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun y hy ↦ by
      simpa using sub_ne_zero.mpr (Finset.mem_erase.mp hy).1.symm
  have hz (y : E) (hy : y ≠ x) (hm : y ∈ s) : p.eval y = 0 := by
    unfold p
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hy, Multiset.mem_toFinset.mpr hm⟩)
      (by simp)
  obtain ⟨C, hc, hb⟩ := polynomial_bound s hr h p
  have hs : ‖(s.count x : E) * p.eval x‖ > 0 := norm_pos_iff.mpr
    (mul_ne_zero (Nat.cast_ne_zero.mpr (Multiset.count_pos.mpr hx).ne') hp)
  by_contra! hlt
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hs hc)
    ((div_lt_one (hr.trans hlt)).mpr hlt)
  have hn' : (r / ‖x‖) ^ (n + 1) < ‖(s.count x : E) * p.eval x‖ / C :=
    lt_of_le_of_lt (pow_le_pow_of_le_one (by positivity)
      ((div_lt_one (hr.trans hlt)).mpr hlt).le (Nat.le_succ n)) hn
  rw [div_pow, div_lt_div_iff₀ (pow_pos (hr.trans hlt) _) hc, mul_comm _ C] at hn'
  have he := hb (n + 1) (Nat.succ_ne_zero _)
  rw [Multiset.sum_map_eq_nsmul_single x (by
    intro y hy hm
    rw [hz y hy hm, zero_mul]), nsmul_eq_mul, ← mul_assoc, norm_mul, norm_pow] at he
  exact hn'.not_ge he

theorem norm_of_trace {M : FrobeniusModule.{v} E} (hr : 0 < r)
    (h : ∀ n : ℕ, n ≠ 0 → ‖tr M n‖ ≤ r ^ n) :
    ∀ x, M.frobeniusEnd.HasEigenvalue x → ‖x‖ ≤ r := by
  intro x hx
  apply norm_of_psum (s := rootsOf M) hr
  · simpa only [psum_roots] using h
  exact (Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero).mpr
    ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mp hx)

theorem Slope.compact_bound {U : Scheme} [U.Over pt]
    [LocallyOfFiniteType (U ↘ pt)] [IsSeparated (U ↘ pt)] [QuasiCompact (U ↘ pt)]
    [SmoothOfRelativeDimension 1 (U ↘ pt)] [IsAffine U] [GeometricallyConnected (U ↘ pt)]
    {F : WeilSheaf K 2 U} (h : Slope F r) (hr : 0 < r)
    (hf : F.IsLisse) (hc : Subsingleton (F.geometricCoinvariants hf).carrier) :
    ∀ x, (F.compactlySupportedCohomology 1).frobeniusEnd.HasEigenvalue x → ‖x‖ ≤ r := by
  apply norm_of_trace hr
  intro n hn
  let := Fintype.ofFinite ((U ↘ pt).fieldPoints (L n))
  rw [← norm_neg, tr, ← TameCurveBound.sum_traceFunction_eq_neg_trace_h1 hf hc hn,
    finsum_eq_sum_of_fintype]
  exact norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hr.le _) fun y _ ↦ h.trace_bound hr.le n y

theorem Drop.dual_noCoinvariants {F : Type} [Field F] [Fintype F] [Fact (ringChar F ≠ 2)]
    {D : LisseOnDenseOpen F 2} {a : F} (h : Drop D a)
    (hd : D.sheaf.IsIrreducibleLisse) :
    Subsingleton ((D.sheaf.dual D.lisse).geometricCoinvariants D.lisse.dual).carrier := by
  have := h.noSections hd
  obtain ⟨e⟩ := nonempty_iso_dual_dual D.sheaf D.lisse
  let Z := ((D.sheaf.dual D.lisse).dual D.lisse.dual).globalSections
  have : Subsingleton Z.carrier :=
    (globalSectionsEquivOfIso e).toLinearEquiv.symm.injective.subsingleton
  change Subsingleton (Module.Dual E Z.carrier)
  exact Module.finrank_zero_iff.mp (by rw [Subspace.dual_finrank_eq]
                                       exact Module.finrank_zero_of_subsingleton)

theorem norm_card (K : Type) [Field K] [Finite K] [Fact (ringChar K ≠ 2)] :
    ‖(Nat.card K : E)‖ = 1 := by
  let := Fintype.ofFinite K
  rw [← map_natCast (algebraMap (Padic 2) E), norm_algebraMap',
    Padic.norm_natCast_eq_one_iff, Nat.coprime_two_left, Nat.card_eq_fintype_card]
  exact Nat.odd_iff.mpr (odd_card_of_char_ne_two Fact.out)

theorem Slope.ordinary_bound {U : Scheme} [U.Over pt]
    [LocallyOfFiniteType (U ↘ pt)] [IsSeparated (U ↘ pt)] [QuasiCompact (U ↘ pt)]
    [SmoothOfRelativeDimension 1 (U ↘ pt)] [IsAffine U] [GeometricallyConnected (U ↘ pt)]
    {F : WeilSheaf K 2 U} (h : Slope F r) (hr : 0 < r) (hf : F.IsLisse)
    (hc : Subsingleton ((F.dual hf).geometricCoinvariants hf.dual).carrier) {α : E}
    (hα : (F.cohomology 1).frobeniusEnd.HasEigenvalue α) : r ≤ ‖α‖ := by
  obtain ⟨v⟩ := nonempty_iso_dual_dual F hf
  let e := WeilComplex.cohomologyEquivOfIso
    ((WeilComplex.derivedLowerStar (U ↘ pt)).mapIso (toComplex.mapIso v)) 1
  obtain ⟨P, _, he⟩ := exists_isPerfPair_compactlySupportedCohomology_dual_mul 1
    (F.dual hf) hf.dual 1 1 (by decide)
  have ha := e.hasEigenvalue hα
  change (((F.dual hf).dual hf.dual).cohomology 1).frobeniusEnd.HasEigenvalue α at ha
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, ← Polynomial.mem_roots
    (Polynomial.Monic.ne_zero (LinearMap.charpoly_monic _)),
    LinearMap.charpoly_roots_of_similitude (p := P)
      (F := ((F.dual hf).compactlySupportedCohomology 1).frobeniusEnd)
      (G := (((F.dual hf).dual hf.dual).cohomology 1).frobeniusEnd)
      (pow_ne_zero _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')) he] at ha
  obtain ⟨β, hb, rfl⟩ := Multiset.mem_map.mp ha
  have hb' := (h.dual hf).compact_bound (inv_pos.mpr hr) hf.dual hc β
    (NecklaceTwistedOrigin.eigen hb)
  rw [pow_one, norm_div, norm_card, one_div]
  exact le_inv_of_le_inv₀ (norm_pos_iff.mpr
    (FrobeniusModule.ne_zero_of_hasEigenvalue (NecklaceTwistedOrigin.eigen hb))) hb'

attribute [local instance] NecklaceTwistedOrigin.chart_dom

theorem Drop.radius_middle {F : Type} [Field F] [Fintype F] [Fact (ringChar F ≠ 2)]
    {D : LisseOnDenseOpen F 2} {a : F} (h : Drop D a)
    (hd : D.sheaf.IsIrreducibleLisse) (hr : 0 < r) (hs : Slope D.sheaf r) :
    Radius (middle D) r := by
  let j := D.j ≫ chart F
  obtain ⟨Z, _, i, _, _, _, _, hi⟩ :=
    exists_isReduced_isClosedImmersion_range_eq_compl_of_curve (k₀ := F) j
  obtain ⟨⟨_, g, _, hg, _, he⟩, -⟩ :=
    exists_exact_compactlySupportedCohomology_boundary j i hi D.sheaf D.lisse
  intro x hx
  apply le_antisymm
  · exact hs.compact_bound hr D.lisse (h.noCoinvariants hd) x
      (FrobeniusModule.hasEigenvalue_of_surjective g he hg hx)
  obtain ⟨e⟩ := WeilSheaf.nonempty_equiv_compactlySupportedCohomology_cohomology F 2 _
    (completion D) 1
  exact hs.ordinary_bound hr D.lisse (h.dual_noCoinvariants hd)
    (NecklaceTwistedOrigin.leray j D.sheaf (e.hasEigenvalue hx))

end

end Paley.Arithmetic.MellinByConference.Curve
