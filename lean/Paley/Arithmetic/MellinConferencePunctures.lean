/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceIsometry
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
import Mathlib.Tactic

/-!
Congruences on the punctured line without a simplicity assumption.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinByConference.Curve

open AlgebraicGeometry CategoryTheory WeilSheaf FiniteField
open QuadraticKummer NecklaceMC NecklaceSealing FourierGeom MellinMultConv
open NecklaceTwistedOrigin MellinModTwoEuler

noncomputable section

attribute [local instance] extensionFintype extensionDecidableEq

local notation "E" => PadicAlgCl 2

theorem Radius.power {X Z : FrobeniusModule.{1} E} {r : ℝ}
    (h : Radius X r) (d : ℕ) (he : ∀ n, tr Z n = tr X (d * n)) :
    Radius Z (r ^ d) := by
  have hs : (rootsOf X).map (· ^ d) = rootsOf Z := by
    apply psum_ext (roots_dilate _ _) (roots_nonzero _)
    intro n _
    rw [psum_dilate, psum_roots, psum_roots, he]
  intro x hx
  have hx' : x ∈ rootsOf Z :=
    (Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero).mpr
      ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mp hx)
  rw [← hs] at hx'
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx'
  rw [norm_pow, h y (NecklaceTwistedOrigin.eigen hy)]

namespace Extension

open Scheme.Hom
local notation:max "pt" k:max => Spec (CommRingCat.of k)
local notation:max "pr" k:max L:max => Spec.map (CommRingCat.ofHom (algebraMap k L))

variable {k L : Type} [Field k] [Field L] [Algebra k L] [Finite k] [Finite L]
  [Fact (ringChar k ≠ 2)] [Fact (ringChar L ≠ 2)]
variable {X X' : Scheme} [X.Over (Spec (.of k))] [X'.Over (Spec (.of L))]
  {g : X' ⟶ X}

theorem slope (s : IsPullback g (X' ↘ pt L) (X ↘ pt k) (pr k L))
    {F : WeilSheaf k 2 X} {r : ℝ} (h : Slope F r) :
    Slope ((change s).obj F) (r ^ Module.finrank k L) := by
  intro y
  let x : X.finitePoints := ⟨_, Scheme.Hom.map_mem_finitePoints g y.property⟩
  have hd := degree s (x := x) (y := y) rfl
  have ht := (h x).power _ (trace_power s F (x := x) (y := y) rfl)
  rw [← pow_mul, Nat.mul_div_cancel' hd, pow_mul] at ht
  exact ht

theorem Chart.line {D : LisseOnDenseOpen k 2} (c : Chart L D) {r : ℝ}
    (h : Slope D.directImage r) :
    Slope c.datum.directImage (r ^ Module.finrank k L) :=
  (slope (line_square k L) h).of_iso c.image_iso.some.symm

end Extension

variable {K : Type} [Field K] [Finite K] [Fact (ringChar K ≠ 2)]
local notation "L" n:max => galoisExtension K n
local notation "W" => LisseOnDenseOpen K 2
local notation "pt" => Spec (CommRingCat.of K)
local notation "Y" => affineLine K
local notation "i∞" => ProjectiveLine.infinityChart pt

variable {D : LisseOnDenseOpen K 2} {r : ℝ}
open TameCurveBound

theorem Slope.translated (h : Slope D.directImage r) (a : K) :
    Slope (shift a D).directImage r := by
  let j := D.j ≫ affineLine.translation K (-a)
  let u := affineLine.translation K a
  have : IsIso (affineLine.translation K (-a)) := (affineLine.translationIso K (-a)).isIso_hom
  have : IsIso u := (affineLine.translationIso K a).isIso_hom
  have hu : j ≫ u = D.j := by
    rw [show j = _ from rfl, Category.assoc,
      show affineLine.translation K (-a) ≫ u = 𝟙 _ from
        (affineLine.translationIso K a).inv_hom_id, Category.comp_id]
  have he : Slope ((lowerStar (j ≫ u)).obj D.sheaf) r := by
    simp only [hu]
    exact h
  exact (he.pull u).of_iso (NecklaceTwistedOrigin.restrict j u D.sheaf).some

theorem Slope.on_torus (h : Slope D.directImage r) (a : K) :
    Slope (puncture D a) r := (h.translated a).pull (torusIn K)

theorem Slope.masked (h : Slope D.directImage r) (hr : 0 ≤ r) (a : K) :
    Slope (puncture (twistAt a D) a) r := by
  intro x
  let d := (gmScheme K ↘ pt).degreeOver x.val
  have hd : d ≠ 0 := (gmScheme K ↘ pt).degreeOver_ne_zero x.property
  apply (h.on_torus a x).of_powers (pow_nonneg hr _) two_ne_zero
  intro n hn
  have hn' := mul_ne_zero hd (mul_ne_zero two_ne_zero hn)
  obtain ⟨y, hy⟩ := (gmScheme K ↘ pt).exists_fieldPoints_base_eq_of_degreeOver_dvd
    hn' x.property (dvd_mul_right _ _)
  have he : Even (d * (2 * n) / d) := by
    rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd)]
    exact even_two_mul _
  have hm := puncture_parity D a _ hn' y x hy he
  rw [traceFunction_eq_trace_frobeniusEnd_stalk_pow _ _ _ x hy,
    traceFunction_eq_trace_frobeniusEnd_stalk_pow _ _ _ x hy,
    Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd)] at hm
  exact hm.symm

theorem Slope.congruent {u : Eˣ} (h : Slope D.directImage ‖(u : E)‖) (a : K)
    (m k : ℕ) (hk : k ≠ 0) :
    ((2 : E) ^ m)⁻¹ * ((u : E)⁻¹ ^ (2 ^ m * k) *
      (altTrace (puncture (twistAt a D) a) (2 ^ m * k) -
        altTrace (puncture D a) (2 ^ m * k))) ∈ ball :=
  trace_congruent (h.masked (norm_nonneg _) a) (h.on_torus a) (puncture_parity D a) m k hk

theorem masked_sum
    (D : W) (a : K) {n : ℕ} (hn : n ≠ 0) :
    altTrace (puncture (twistAt a D) a) n =
      ∑ x, chi E (x - algebraMap K (galoisExtension K n) a) * values D n x := by
  let := Fintype.ofFinite K
  let t := algebraMap K (galoisExtension K n) a
  have hp := puncture_sum (twistAt a D) a hn
  have he := rational (twistAt a D) a n
  change values _ n t = tr (stalkAt _ a) n at he
  rw [← he, ← Finset.add_sum_erase _ _ (Finset.mem_univ t),
    add_comm (values _ _ t)] at hp
  rw [add_right_cancel hp, ← Finset.add_sum_erase _ _ (Finset.mem_univ t),
    show t - algebraMap K (galoisExtension K n) a = 0 from sub_self t,
    chi_zero, zero_mul, zero_add]
  exact Finset.sum_congr rfl fun x hx ↦ values_twistAt a D hn (Finset.mem_erase.mp hx).1

end

end Paley.Arithmetic.MellinByConference.Curve
