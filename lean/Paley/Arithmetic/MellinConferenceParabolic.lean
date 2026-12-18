/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceProtected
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
import Mathlib.Tactic

/-!
Local traces of quadratic convolution

A drop at one rational point kills the constant part of an arithmetic
simple input. Its full sum is therefore a trace on parabolic cohomology.
A second drop lets us repeat this after twisting at any prescribed point.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinByConference.Curve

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

local notation "q" => Fintype.card K
variable {ι : E →+* ℂ}
open Filter Topology

open QuadraticGauss TameCurveBound

variable {D P : LisseOnDenseOpen K 2}

local notation "A" n:max => algebraMap K (galoisExtension K n)
local notation "b" => (halfTwist K 2 ι : E)

attribute [local instance] NecklaceTwistedOrigin.chart_dom

abbrev middle (D : W) : FrobeniusModule.{1} E :=
  (completion D).compactlySupportedCohomology 1

theorem SimplePure.pure_middle (h : SimplePure ι D) :
    (middle D).IsPureOfWeight ι (Nat.card K) 1 :=
  pure_middle_h1 (D.j ≫ chart K) D.lisse h.pure

theorem Drop.noSections {a : K} (h : Drop D a) (hd : D.sheaf.IsIrreducibleLisse) :
    Subsingleton D.sheaf.globalSections.carrier := by
  have := D.irreducibleSpace_geometricFiber
  by_cases hs : Subsingleton D.sheaf.globalSections.carrier
  · exact hs
  have := not_subsingleton_iff_nontrivial.mp hs
  obtain ⟨α, hv⟩ := Module.End.exists_eigenvalue D.sheaf.globalSections.frobeniusEnd
  let u := Units.mk0 α (FrobeniusModule.ne_zero_of_hasEigenvalue hv)
  obtain ⟨x, hx⟩ := hv.exists_hasEigenvector
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff] at hx
  let g := homOfGlobalSection D.sheaf u x hx.1
  have hg : g ≠ 0 := homOfGlobalSection_ne_zero D.sheaf u x hx.1 hx.2
  let Z := (adicConstant K 2 D.U).constantTwist u
  have hz : Z.IsGeometricallyIrreducible := ProEtale.isIrreducibleAdicLocalSystem_unit
  obtain ⟨e⟩ := schur_iso (isIrreducibleLisse_of_geometricallyIrreducible hz) hd g hg
  have hi : D.sheaf.IsGeometricallyIrreducible :=
    (show ProEtale.IsIrreducibleAdicLocalSystem Z.obj.carrier from hz).of_iso
      ((WeilSheaf.carrierFunctor K 2 _).mapIso e)
  exact sections_zero hi (h.noCoinvariants hd)

theorem Drop.concentrated {a : K} (h : Drop D a) (hd : D.sheaf.IsIrreducibleLisse)
    (r : ℤ) (hr : r ≠ 1) :
    Subsingleton ((completion D).compactlySupportedCohomology r).carrier := by
  let j := D.j ≫ chart K
  by_cases hz : r = 0
  · subst r
    have := h.noSections hd
    obtain ⟨e⟩ := WeilSheaf.nonempty_equiv_compactlySupportedCohomology_cohomology
      K 2 _ (completion D) 0
    let t : (completion D).globalSections.Equiv D.sheaf.globalSections :=
      globalSectionsLowerStarEquiv j D.sheaf
    exact ((e.trans (cohomologyZeroEquiv _)).trans t).toLinearEquiv.injective.subsingleton
  rcases lt_or_ge r 0 with hn | hn
  · exact (completion D).subsingleton_compactlySupportedCohomology_of_neg hn
  have hu : Subsingleton (D.sheaf.compactlySupportedCohomology r).carrier := by
    by_cases ht : r = 2
    · subst r
      exact subsingleton_compactlySupportedCohomology_two_of_subsingleton_coinvariants
        D.lisse (h.noCoinvariants hd)
    exact subsingleton_compactlySupportedCohomology_of_isLisse D.lisse (by omega)
  apply open_closed j (completion D) r hz
  have hA : completion D = (lowerStar j).obj D.sheaf := rfl
  rw [hA]
  obtain ⟨e⟩ := nonempty_equiv_compactlySupportedCohomology_of_iso
    (upperStarDirectImageIso j D.sheaf) r
  exact ⟨fun x y ↦ e.toLinearEquiv.injective (hu.elim _ _)⟩

theorem Drop.sum {a : K} (h : Drop D a) (hd : D.sheaf.IsIrreducibleLisse)
    {n : ℕ} (hn : n ≠ 0) :
    (∑ x, values D n x) + tr (atInfinity D) n = -tr (middle D) n := by
  unfold values
  rw [← sum_line D hn, altTrace, finsum_eq_single _ 1]
  · simp [tr, middle, completion]
  intro r hr
  have := h.concentrated hd r hr
  rw [LinearMap.trace_eq_zero_of_subsingleton, smul_zero]

omit [Fintype K] in
theorem values_mask [Finite K] (D : W) (a : K) {n : ℕ} (hn : n ≠ 0) :
    values (twistAt a D) n = mask ((A n) a) (values D n)
      (values (twistAt a D) n ((A n) a)) := by
  classical
  funext x
  by_cases hx : x = (A n) a
  · rw [hx, mask_self]
  simp only [values_twistAt a D hn hx, mask, spike, ite_eq_right hx, add_zero]

theorem Two.other (h : Two D) (a : K) : ∃ z : K, z ≠ a ∧ Drop D z := by
  obtain ⟨x, y, hxy, hx, hy⟩ := h
  by_cases hxa : x = a
  · exact ⟨y, hxa ▸ hxy.symm, hy⟩
  exact ⟨x, hxa, hx⟩

theorem Exact.finite (h : Exact ι D P) (hq : q % 4 = 1) (hd : SimplePure ι D)
    (ht : Two D) (a : K) {n : ℕ} (hn : n ≠ 0) :
    values P n ((A n) a) = b ^ n * (tr (middle (twistAt a D)) n +
      values (twistAt a D) n ((A n) a)) := by
  classical
  obtain ⟨z, hz, hx⟩ := ht.other a
  have hs := (hx.mask hz).sum (hd.atRoot a).simple hn
  have hm : (∑ x, values (twistAt a D) n x) =
      (∑ x, chi E ((A n) a - x) * values D n x) + values (twistAt a D) n ((A n) a) := by
    conv_lhs => rw [values_mask _ _ hn]
    simp only [mask, spike, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    simp_rw [chi_sub (extension_card hq hn) ((A n) a)]
  rw [hm, hd.infinity] at hs
  have he := congrFun (h n hn) ((A n) a)
  rw [H, Pi.add_apply] at he
  linear_combination -he - b ^ n * hs

theorem Exact.infinity_sum (h : Exact ι D P) (h' : Exact ι P D)
    (hq : q % 4 = 1) {n : ℕ} (hn : n ≠ 0) :
    tr (atInfinity P.kummerTwist) n = -(b ^ n) * ∑ x, values D n x := by
  have e := H_reverse (extension_card hq hn) (half_pow_sq ι hn) _ _ _ (h n hn)
  rw [h' n hn] at e
  have he := congrFun e 0
  simp only [Pi.add_apply, add_right_inj] at he
  apply mul_left_cancel₀ (pow_ne_zero n (Units.ne_zero (halfTwist K 2 ι)))
  rw [he]
  ring

theorem Exact.infinity (h : Exact ι D P) (h' : Exact ι P D)
    (hq : q % 4 = 1) (hd : SimplePure ι D) {a : K} (hx : Drop D a)
    {n : ℕ} (hn : n ≠ 0) :
    tr (atInfinity P.kummerTwist) n = b ^ n * (tr (middle D) n + tr (atInfinity D) n) := by
  rw [h.infinity_sum h' hq hn]
  linear_combination -b ^ n * hx.sum hd.simple hn

end

end Paley.Arithmetic.MellinByConference.Curve
