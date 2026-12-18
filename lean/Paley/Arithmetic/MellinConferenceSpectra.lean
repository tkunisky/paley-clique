/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceAnyField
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
import Mathlib.Tactic

/-!
Collect and separate Frobenius spectra, retaining multiplicities.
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

variable {ι : E →+* ℂ}

/-- Union with multiplicity, over a list that can itself have repetitions. -/
def pool {I : Type*} (l : List I) (f : I → Multiset E) : Multiset E := (l.map f).sum

section Collect

variable {I : Type*} (l : List I) (f g : I → Multiset E)

@[simp] theorem pool_nil : pool [] f = 0 := rfl

@[simp] theorem pool_cons (i : I) : pool (i :: l) f = f i + pool l f := by simp [pool]

theorem pool_add : pool l (fun i ↦ f i + g i) = pool l f + pool l g := by
  induction l with
  | nil => simp
  | cons i l ih => rw [pool_cons, ih, pool_cons, pool_cons]; abel

theorem mem_pool (x : E) : x ∈ pool l f ↔ ∃ i ∈ l, x ∈ f i := by
  induction l with
  | nil => simp
  | cons i l ih => simp [ih]

theorem zero_not_pool (h : ∀ i ∈ l, 0 ∉ f i) : 0 ∉ pool l f := by
  rw [mem_pool]
  rintro ⟨i, hi, hz⟩
  exact h i hi hz

theorem psum_pool (n : ℕ) : psum (pool l f) n = (l.map fun i ↦ psum (f i) n).sum := by
  induction l with
  | nil => simp [psum]
  | cons i l ih => simp [ih]

theorem card_pool : (pool l f).card = (l.map fun i ↦ (f i).card).sum := by
  induction l with
  | nil => simp
  | cons i l ih => simp [ih]

theorem filter_pool (p : E → Prop) [DecidablePred p] :
    (pool l f).filter p = pool l (fun i ↦ (f i).filter p) := by
  induction l with
  | nil => simp
  | cons i l ih => simp [Multiset.filter_add, ih]

theorem map_pool (p : E → E) :
    (pool l f).map p = pool l (fun i ↦ (f i).map p) := by
  induction l with
  | nil => simp
  | cons i l ih => simp [ih]

theorem pool_congr (h : ∀ i ∈ l, f i = g i) : pool l f = pool l g := by
  unfold pool
  rw [List.map_congr_left h]

theorem sum_congr {M : Type*} [AddMonoid M] {l : List I} {f g : I → M}
    (h : ∀ i ∈ l, f i = g i) : (l.map f).sum = (l.map g).sum := by
  rw [List.map_congr_left h]

theorem sum_add {M : Type*} [AddCommMonoid M] (f g : I → M) :
    (l.map fun i ↦ f i + g i).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.map_cons, List.sum_cons, ih]; abel

theorem sum_scale (a : E) (f : I → E) :
    (l.map fun i ↦ a * f i).sum = a * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons i l ih => simp [ih, mul_add]

theorem sum_exchange {J : Type*} (s : Finset J) (f : I → J → E) :
    (l.map fun i ↦ ∑ j ∈ s, f i j).sum = ∑ j ∈ s, (l.map fun i ↦ f i j).sum := by
  induction l with
  | nil => simp
  | cons i l ih => simp [Finset.sum_add_distrib, ih]

end Collect

def light (ι : E →+* ℂ) (s : Multiset E) : Multiset E := s.filter (fun x ↦ ‖ι x‖ ≤ 1)

theorem light_sum (ι : E →+* ℂ) (s t : Multiset E) :
    light ι (s + t) = light ι s + light ι t := Multiset.filter_add _ _ _

theorem light_eq {s : Multiset E} (h : ∀ x ∈ s, ‖ι x‖ ≤ 1) : light ι s = s :=
  Multiset.filter_eq_self.mpr h

theorem light_zero {s : Multiset E} (h : ∀ x ∈ s, 1 < ‖ι x‖) : light ι s = 0 :=
  Multiset.filter_eq_nil.mpr fun x hx ↦ (h x hx).not_ge

theorem lower_power (s : Multiset E) {d : ℕ} (hd : d ≠ 0) :
    lower ι (s.map (· ^ d)) = (lower ι s).map (· ^ d) := by
  rw [lower, lower, Multiset.filter_map]
  have h (x : E) : ‖ι (x ^ d)‖ < 1 ↔ ‖ι x‖ < 1 := by
    rw [map_pow, norm_pow]
    exact pow_lt_one_iff_of_nonneg (norm_nonneg _) hd
  simp only [Function.comp_def, h]

/-- Trace comparison with a constant field extension, keeping multiplicities. -/
theorem power_pool {I : Type*} (l : List I) (X : FrobeniusModule.{1} E)
    (f : I → FrobeniusModule.{1} E) {d : ℕ}
    (h : ∀ n, n ≠ 0 → tr X (d * n) = (l.map fun i ↦ tr (f i) n).sum) :
    (rootsOf X).map (· ^ d) = pool l (fun i ↦ rootsOf (f i)) := by
  apply psum_ext (roots_dilate _ _) (zero_not_pool _ _ fun _ _ ↦ roots_nonzero _)
  intro n hn
  simp only [psum_dilate, psum_pool, psum_roots, h n hn]

theorem power_lower {I : Type*} (l : List I) (X : FrobeniusModule.{1} E)
    (f : I → FrobeniusModule.{1} E) {d : ℕ} (hd : d ≠ 0)
    (h : ∀ n, n ≠ 0 → tr X (d * n) = (l.map fun i ↦ tr (f i) n).sum) (n : ℕ) :
    low ι X (d * n) = (l.map fun i ↦ low ι (f i) n).sum := by
  rw [low, ← psum_dilate, ← lower_power _ hd, power_pool l X f h, lower, filter_pool, psum_pool]
  rfl

theorem separate {I : Type*} (l : List I) (X Y : FrobeniusModule.{1} E)
    (f g : I → FrobeniusModule.{1} E) {d : ℕ} (hd : d ≠ 0)
    (hx : ∀ x ∈ rootsOf X, ‖ι x‖ ≤ 1) (hy : ∀ x ∈ rootsOf Y, 1 < ‖ι x‖)
    (hf : ∀ i ∈ l, ∀ x ∈ rootsOf (f i), ‖ι x‖ ≤ 1)
    (hg : ∀ i ∈ l, ∀ x ∈ rootsOf (g i), 1 < ‖ι x‖)
    (h : ∀ n, n ≠ 0 → tr X (d * n) + tr Y (d * n) =
      (l.map fun i ↦ tr (f i) n + tr (g i) n).sum) (n : ℕ) :
    tr X (d * n) = (l.map fun i ↦ tr (f i) n).sum := by
  have he : (rootsOf X).map (· ^ d) + (rootsOf Y).map (· ^ d) =
      pool l (fun i ↦ rootsOf (f i)) + pool l (fun i ↦ rootsOf (g i)) := by
    apply psum_ext
    · simp only [Multiset.mem_add, roots_dilate, not_false_eq_true, or_self]
    · simp only [Multiset.mem_add, mem_pool, roots_nonzero, and_false, exists_false, or_self,
        not_false_eq_true]
    intro m hm
    simp only [psum_add, psum_dilate, psum_pool, psum_roots, h m hm, sum_add]
  have hx' : light ι ((rootsOf X).map (· ^ d)) = (rootsOf X).map (· ^ d) := by
    apply light_eq
    intro a ha
    obtain ⟨x, h', rfl⟩ := Multiset.mem_map.mp ha
    rw [map_pow, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hx _ h')
  have hy' : light ι ((rootsOf Y).map (· ^ d)) = 0 := by
    apply light_zero
    intro a ha
    obtain ⟨x, h', rfl⟩ := Multiset.mem_map.mp ha
    rw [map_pow, norm_pow]
    exact one_lt_pow₀ (hy _ h') hd
  have hf' : light ι (pool l fun i ↦ rootsOf (f i)) = pool l fun i ↦ rootsOf (f i) :=
    light_eq fun x h' ↦ by
      obtain ⟨i, hi, ht⟩ := (mem_pool _ _ _).mp h'
      exact hf i hi x ht
  have hg' : light ι (pool l fun i ↦ rootsOf (g i)) = 0 :=
    light_zero fun x h' ↦ by
      obtain ⟨i, hi, ht⟩ := (mem_pool _ _ _).mp h'
      exact hg i hi x ht
  have hs := congrArg (light ι) he
  rw [light_sum, light_sum, hx', hy', hf', hg', add_zero, add_zero] at hs
  simpa only [psum_dilate, psum_pool, psum_roots] using congrArg (fun s ↦ psum s n) hs

end

end Paley.Arithmetic.MellinByConference.Curve
