/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceSlope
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
A common 2-adic normalization

Even powers remove the quadratic sign on every stalk of the open.
The normalization then extends over missing points by simplicity.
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

theorem psum_dilate (s : Multiset E) (d n : ℕ) :
    psum (s.map (· ^ d)) n = psum s (d * n) := by
  simp [psum, pow_mul]

theorem roots_dilate (X : FrobeniusModule.{1} E) (d : ℕ) :
    0 ∉ (rootsOf X).map (· ^ d) := by
  intro h
  obtain ⟨x, hx, he⟩ := Multiset.mem_map.mp h
  exact pow_ne_zero d (fun h ↦ roots_nonzero X (h ▸ hx)) he

theorem Radius.of_powers {X Z : FrobeniusModule.{1} E} {r : ℝ} (hr : 0 ≤ r)
    (h : Radius X r) {d : ℕ} (hd : d ≠ 0)
    (he : ∀ n, n ≠ 0 → tr X (d * n) = tr Z (d * n)) :
    Radius Z r := by
  have hs : (rootsOf X).map (· ^ d) = (rootsOf Z).map (· ^ d) := by
    apply psum_ext (roots_dilate _ _) (roots_dilate _ _)
    intro n hn
    rw [psum_dilate, psum_dilate, psum_roots, psum_roots, he n hn]
  intro x hx
  have hx' : x ∈ rootsOf Z :=
    (Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero).mpr
      ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mp hx)
  have hm : x ^ d ∈ (rootsOf Z).map (· ^ d) := Multiset.mem_map.mpr ⟨x, hx', rfl⟩
  rw [← hs] at hm
  obtain ⟨y, hy, hxy⟩ := Multiset.mem_map.mp hm
  apply pow_left_inj₀ (norm_nonneg _) hr hd |>.mp
  rw [← norm_pow, ← hxy, norm_pow, h y (NecklaceTwistedOrigin.eigen hy)]

theorem Slope.unique {U : Scheme} [U.Over pt] [LocallyOfFiniteType (U ↘ pt)]
    {F : WeilSheaf K 2 U} {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hf : F.IsIrreducibleLisse) (h : Slope F r) (h' : Slope F t) : r = t := by
  obtain ⟨x, hx⟩ := F.exists_nontrivial_stalk_of_not_isZero hf.2.1
  obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue (F.stalk x).frobeniusEnd
  exact (pow_left_inj₀ hr ht ((U ↘ pt).degreeOver_ne_zero x.property)).mp
    ((h x a ha).symm.trans (h' x a ha))

theorem Slope.kummer {U : Scheme} [U.Over pt] (f : U ⟶ gmScheme K) [f.IsOver pt]
    {F : WeilSheaf K 2 U} {r : ℝ} (hr : 0 ≤ r) (h : Slope F r) :
    Slope (KatzMC.kummerTwist f F) r := by
  intro x
  let d := (U ↘ pt).degreeOver x.val
  have hd : d ≠ 0 := (U ↘ pt).degreeOver_ne_zero x.property
  apply (h x).of_powers (pow_nonneg hr _) two_ne_zero
  intro n hn
  have hn' := mul_ne_zero hd (mul_ne_zero two_ne_zero hn)
  obtain ⟨y, hy⟩ := (U ↘ pt).exists_fieldPoints_base_eq_of_degreeOver_dvd
    hn' x.property (dvd_mul_right _ _)
  have he : Even (d * (2 * n) / d) := by
    rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd)]
    exact even_two_mul _
  have hm := KatzMC.traceFunction_kummerTwist f F _ y
  rw [NecklaceSealing.kummer_even f y x hy he, one_mul,
    traceFunction_eq_trace_frobeniusEnd_stalk_pow _ _ _ x hy,
    traceFunction_eq_trace_frobeniusEnd_stalk_pow _ _ _ x hy,
    Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd)] at hm
  exact hm.symm

variable {D : LisseOnDenseOpen K 2} {r : ℝ}

theorem normal_of_lisse (hr : 0 ≤ r) (hd : D.sheaf.IsIrreducibleLisse)
    (h : Slope D.sheaf r) : Normal D r := by
  obtain ⟨u, hu⟩ := exists_normal hd
  rw [h.unique hr (norm_nonneg _) hd hu.lisse]
  exact hu

theorem Slope.along (h : Slope D.sheaf r) {V : Scheme} [V.Over pt] (i : V ⟶ D.U)
    [IsOpenImmersion i] [QuasiCompact i] [IsDominant i] [i.IsOver pt] :
    Slope (KatzMC.restrictAlong D i).sheaf r :=
  h.pull i

theorem Slope.restrict (h : Slope D.sheaf r) : Slope D.restrictToGm.sheaf r :=
  have := KatzMC.isDominant_puncturedOpen D
  Slope.along (D := D) h (KatzMC.puncturedOpen D).ι

theorem Slope.twist (h : Slope D.sheaf r) (hr : 0 ≤ r) : Slope D.kummerTwist.sheaf r :=
  Slope.kummer (KatzMC.puncturedCoordinate D) hr (Slope.restrict (D := D) h)

theorem Slope.atRoot (h : Slope D.sheaf r) (hr : 0 ≤ r) (a : K) :
    Slope (twistAt a D).sheaf r :=
  Slope.twist (D := shift a D) h hr

theorem Normal.atRoot (h : Normal D r) (hr : 0 ≤ r) (hd : D.sheaf.IsIrreducibleLisse)
    (a : K) : Normal (twistAt a D) r :=
  normal_of_lisse hr (simple_twistAt hd a) (h.lisse.atRoot hr a)

theorem Slope.dual {U : Scheme} [U.Over pt] {F : WeilSheaf K 2 U}
    (h : Slope F r) (hf : F.IsLisse) : Slope (F.dual hf) r⁻¹ := by
  intro x α hα
  obtain ⟨e⟩ := nonempty_equiv_stalk_dual hf x
  have hu := h x α⁻¹
    (FrobeniusModule.hasEigenvalue_inv_of_hasEigenvalue_dual (e.hasEigenvalue hα))
  rw [inv_pow, ← hu, norm_inv, inv_inv]

end

end Paley.Arithmetic.MellinByConference.Curve
