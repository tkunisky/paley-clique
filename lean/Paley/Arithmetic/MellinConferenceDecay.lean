/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceRecurrence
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
import Mathlib.Tactic

/-!
Uniform control on the finite exceptional set of a signed convolution.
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

open Recurrence Filter Topology
local notation "b" => (halfTwist K 2 ι : E)

theorem norm_first {s : Multiset E} (h : ∀ x ∈ s, ‖ι x‖ ≤ 1) :
    ‖ι (psum s 1)‖ ≤ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp [psum]
  | @cons a s ih =>
    rw [show psum (a ::ₘ s) 1 = a + psum s 1 by simp [psum], map_add, Multiset.card_cons,
      Nat.cast_add, Nat.cast_one, add_comm (s.card : ℝ)]
    exact (norm_add_le _ _).trans (add_le_add (h _ (Multiset.mem_cons_self _ _))
      (ih (fun _ hx ↦ h _ (Multiset.mem_cons_of_mem hx))))

/-- Even on the support in degree two, the weight bound for the signed sum
comes from a positive submultiset of the roots in degree one. -/
theorem signed_bound (hd : SimplePure ι D) {m : ℕ} (hm : m ≠ 0) (x : (L m)ˣ)
    (f : Fiber ι D x.val) : ‖ι (signed ι D m x.val)‖ ≤
      (Module.finrank E ((part ι D 1).stalk (place x)).carrier : ℝ) := by
  have he : spectrum (part ι D 1) x =
      (f.top + f.rest) + ((endRoots ι D).map (· ^ m) + spectrum (part ι D 0) x) +
        spectrum (part ι D 2) x := by
    refine psum_ext (roots_dilate _ _) ?_ ?_
    · simp only [Multiset.mem_add, spectrum, roots_dilate, f.pure.nonzero, f.small.1,
        (small_power (endRoots_small hd) hm).1, or_self, not_false_eq_true]
    intro n hn
    obtain ⟨u, hu, hu', hv⟩ := f.powers n hn
    let y := Units.mk0 u hu
    simp only [psum_add, spectrum_power _ x y hu', part_trace _ _ (mul_ne_zero hm hn),
      psum_dilate, endRoots_trace]
    rw [signed] at hv
    change C _ _ u + _ + _ = _
    rw [sub_eq_iff_eq_add.mp hv]
    abel
  have hh : (f.top + f.rest).card ≤ (spectrum (part ι D 1) x).card := by
    simp only [he, Multiset.card_add]
    omega
  rw [spectrum, Multiset.card_map, NecklaceTwistedOrigin.roots_card] at hh
  rw [f.first, ← psum_add]
  refine (norm_first (ι := ι) ?_).trans (Nat.cast_le.mpr hh)
  exact fun z hz ↦ (Multiset.mem_add.mp hz).elim (fun ht ↦ (f.pure z ht).le)
    (fun ht ↦ (f.small.2 z ht).le)

theorem list_bound (l : List W) (hs : ∀ G ∈ l, SimplePure ι G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n x, ‖ι (traceList l n x)‖ ≤ C := by
  induction l with
  | nil => exact ⟨0, le_rfl, by simp [traceList]⟩
  | cons G l ih =>
    obtain ⟨B, hb⟩ := uniform_values (hs G List.mem_cons_self).pure
    obtain ⟨C, hc, he⟩ := ih (fun _ hx ↦ hs _ (List.mem_cons_of_mem _ hx))
    refine ⟨B + C, add_nonneg ((norm_nonneg _).trans (hb 0 0)) hc, fun n x ↦ ?_⟩
    rw [traceList, List.map_cons, List.sum_cons, map_add]
    exact (norm_add_le _ _).trans (add_le_add (hb n x) (he n x))

namespace Output

variable (o : Output ι D)

def residual (n : ℕ) := signed ι D n - traceList o.terms n

def exceptions := (torusIn K).mapFinitePoints '' o.bad

theorem exceptions_finite : o.exceptions.Finite := o.finite.image _

theorem residual_eq {n : ℕ} (hn : n ≠ 0) {x : L n} (hx : x ≠ 0)
    (he : locus x ∉ o.exceptions) : o.residual n x = 0 := by
  let u := Units.mk0 x hx
  rw [residual, Pi.sub_apply, sub_eq_zero]
  exact o.eqn hn u (fun h ↦ he ⟨place u, h, place_locus _⟩)

theorem residual_bound (hq : q % 4 = 1) (hd : SimplePure ι D) (hm : Marked D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), n ≠ 0 → ∀ x : L n, x ≠ 0 → ‖ι (o.residual n x)‖ ≤ C := by
  classical
  obtain ⟨B, hb, he⟩ := list_bound o.terms o.simple
  let r (z : (T).finitePoints) := Module.finrank E ((part ι D 1).stalk z).carrier
  let N := o.finite.toFinset.sup r
  refine ⟨(N : ℝ) + B, by positivity, fun n hn x hx ↦ ?_⟩
  let u := Units.mk0 x hx
  by_cases hy : place u ∈ o.bad
  · have hu : r (place u) ≤ N := Finset.le_sup (f := r) (o.finite.mem_toFinset.mpr hy)
    obtain ⟨f⟩ := fiber hq hd hm hn u.ne_zero
    rw [residual, Pi.sub_apply, map_sub]
    exact (norm_sub_le _ _).trans (add_le_add
      ((signed_bound hd hn u f).trans (Nat.cast_le.mpr hu)) (he n x))
  have hu : signed ι D n x = traceList o.terms n x := o.eqn hn u hy
  rw [residual, Pi.sub_apply, hu, sub_self, map_zero, norm_zero]
  positivity

end Output

/-- A uniform bound for the number of coordinates over a finite exceptional set. -/
theorem points_above {K : Type} [Field K] [Finite K] {B : Set (affineLine K).finitePoints}
    (hb : B.Finite) : ∃ N : ℕ, ∀ n, ∃ S : Finset (galoisExtension K n),
      S.card ≤ N ∧ ∀ x ∉ S, locus x ∉ B := by
  classical
  refine ⟨_, fun n ↦ ⟨_, card_above (n := n) hb.toFinset, fun x hx h ↦ hx ?_⟩⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb.mem_toFinset.mpr h⟩

omit [Fact (ringChar K ≠ 2)] in
theorem jacobi_bound {F : K → E} {S : Finset K} [DecidableEq K]
    (hs : ∀ x ∉ S, x ≠ 0 → F x = 0) {M : ℝ}
    (hm : 0 ≤ M) (hf : ∀ x, x ≠ 0 → ‖ι (F x)‖ ≤ M) (c : E) (x : K) :
    ‖ι (J c F x)‖ ≤ ‖ι c‖ * (S.card * M) := by
  rw [J, map_H]
  apply H_bound
  · intro y hy
    by_cases he : y = 0
    · simp [he]
    simp [hs y hy he]
  intro y
  by_cases he : y = 0
  · simpa [he] using hm
  have hc : ι (chi E y) = chi ℂ y := by simp [chi]
  rw [Function.comp_apply, mask_zero, sub_zero, map_mul, hc, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (chi_norm_le _)).trans (hf _ he)

def jacobi (ι : E →+* ℂ) (F : ∀ n : ℕ, L n → E) (n : ℕ) :=
  J ((halfTwist K 2 ι : E) ^ n) (F n)

theorem Output.decay (o : Output ι D) (hq : q % 4 = 1) (hd : SimplePure ι D) (hm : Marked D) :
    UniformDecay ι (jacobi ι o.residual) := by
  obtain ⟨M, hm', he⟩ := o.residual_bound hq hd hm
  obtain ⟨N, hn⟩ := points_above o.exceptions_finite
  refine ⟨fun n ↦ ‖ι (b ^ n)‖ * (N * M), ?_, fun n h x _ ↦ ?_⟩
  · simpa only [zero_mul] using (tends_zero_half ι K).mul_const (N * M)
  obtain ⟨S, hs, hu⟩ := hn n
  refine (jacobi_bound (S := S) (fun y hy hy' ↦ o.residual_eq h hy' (hu y hy))
    hm' (he n h) (b ^ n) x).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) hm')
    (norm_nonneg _)

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
