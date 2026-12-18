/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceOpposite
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
import Mathlib.Tactic

/-!
The positive spectrum of a signed convolution at a moving point.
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

open Splitting

/-- A sum of ordinary weight-zero eigenvalues. -/
def UnitRoots (ι : E →+* ℂ) (s : Multiset E) : Prop := ∀ x ∈ s, ‖ι x‖ = 1

/-- Eigenvalues of strictly negative weight, with no zero terms. -/
def SmallRoots (ι : E →+* ℂ) (s : Multiset E) : Prop :=
  0 ∉ s ∧ ∀ x ∈ s, ‖ι x‖ < 1

variable {s t : Multiset E}

theorem UnitRoots.nonzero (h : UnitRoots ι s) : 0 ∉ s := by
  intro e
  simpa using h 0 e

theorem UnitRoots.add (hs : UnitRoots ι s) (ht : UnitRoots ι t) : UnitRoots ι (s + t) :=
  fun x hx ↦ (Multiset.mem_add.mp hx).elim (hs x) (ht x)

theorem SmallRoots.add (hs : SmallRoots ι s) (ht : SmallRoots ι t) :
    SmallRoots ι (s + t) := by
  refine ⟨fun h ↦ (Multiset.mem_add.mp h).elim hs.1 ht.1, fun x hx ↦ ?_⟩
  exact (Multiset.mem_add.mp hx).elim (hs.2 x) (ht.2 x)

theorem SmallRoots.scale (hs : SmallRoots ι s) {a : E} (h : ‖ι a‖ = 1) :
    SmallRoots ι (s.map (a * ·)) := by
  have ha : a ≠ 0 := by intro e; simp [e] at h
  refine ⟨scaled_ne_zero ha hs.1, fun x hx ↦ ?_⟩
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
  rw [map_mul, norm_mul, h, one_mul]
  exact hs.2 y hy

theorem UnitRoots.lower_eq (hs : UnitRoots ι s) : lower ι s = 0 :=
  Multiset.filter_eq_nil.mpr fun x hx ↦ (hs x hx).not_lt

theorem SmallRoots.lower_eq (hs : SmallRoots ι s) : lower ι s = s :=
  Multiset.filter_eq_self.mpr hs.2

theorem SmallRoots.sep (hs : SmallRoots ι s) (ht : UnitRoots ι t) :
    lower ι (t + s) = s := by rw [lower_sum, ht.lower_eq, hs.lower_eq, zero_add]

def extraRoots (K : Type) [Field K] [Fintype K] (ι : E →+* ℂ) (s : Multiset E) :=
  lower ι s + s.map (((halfTwist K 2 ι : E) ^ 2) * ·)

omit [Fact (ringChar K ≠ 2)] in
theorem extraRoots_small (K : Type) [Field K] [Fintype K] (h : 0 ∉ s)
    (hs : ∀ x ∈ s, ‖ι x‖ ≤ 1) : SmallRoots ι (extraRoots K ι s) := by
  unfold extraRoots
  apply SmallRoots.add
  · exact ⟨fun he ↦ h (Multiset.mem_filter.mp he).1, fun _ hx ↦ (Multiset.mem_filter.mp hx).2⟩
  refine ⟨scaled_ne_zero (pow_ne_zero 2 (Units.ne_zero _)) h, fun x hx ↦ ?_⟩
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
  rw [map_mul, norm_mul, map_pow, norm_pow]
  exact (mul_le_of_le_one_right (by positivity) (hs y hy)).trans_lt
    (pow_lt_one₀ (norm_nonneg _) (half_lt_one K ι) two_ne_zero)

omit [Fact (ringChar K ≠ 2)] in
theorem extraRoots_psum (K : Type) [Field K] [Fintype K] (ι : E →+* ℂ)
    (X : FrobeniusModule.{1} E) (n : ℕ) :
    psum (extraRoots K ι (rootsOf X)) n = extra K ι X n := by
  rw [extraRoots, psum_add, psum_mul, pow_right_comm, psum_roots]
  rfl

theorem unit_middle (hd : SimplePure ι D) : UnitRoots ι ((rootsOf (middle D)).map (b * ·)) := by
  intro a ha
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp ha
  rw [map_mul, norm_mul, half_norm, hd.pure_middle _ (NecklaceTwistedOrigin.eigen hx),
    ← Real.sqrt_eq_rpow, Nat.card_eq_fintype_card, inv_mul_cancel₀ (by positivity)]

def oppositeRoots (D : W) (t : K) := rootsOf (stalkAt (twistAt t D) t)

open Classical in
def moving (ι : E →+* ℂ) (t : K) (s : Multiset E) :=
  (extraRoots K ι s).map (chi E t * ·)

open Classical in
omit [Fact (ringChar K ≠ 2)] in
theorem norm_chi_eq_one (ι : E →+* ℂ) {t : K} (ht : t ≠ 0) : ‖ι (chi E t)‖ = 1 := by
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp
  rw [← norm_pow, ← map_pow, chi_sq ht, map_one, norm_one, one_pow]

theorem moving_small (hd : SimplePure ι D) {t : K} (ht : t ≠ 0) :
    SmallRoots ι (moving ι t (oppositeRoots D t)) :=
  (extraRoots_small K (roots_nonzero _) (fun x hx ↦
    (hd.atRoot t).stalk_bound t x (NecklaceTwistedOrigin.eigen hx))).scale (norm_chi_eq_one ι ht)

theorem signed_roots (hq : q % 4 = 1) (hd : SimplePure ι D) (hm : Marked D)
    {t : K} (ht : t ≠ 0) : ∃ s, UnitRoots ι s ∧ ∀ n : ℕ, n ≠ 0 →
      signed ι D n ((A n) t) = psum s n + psum (moving ι t (oppositeRoots D t)) n := by
  classical
  obtain ⟨G, P, h⟩ := (hm.mask t).double hq hd
  refine ⟨_, unit_middle (h.outside.left.atRoot t), fun n hn ↦ ?_⟩
  rw [moving, oppositeRoots, psum_mul, psum_roots, psum_mul, extraRoots_psum]
  exact h.split_value hd ht hn

omit [Fact (ringChar K ≠ 2)] in
@[simp] theorem moving_zero (ι : E →+* ℂ) (t : K) : moving ι t 0 = 0 := by
  simp [moving, extraRoots, lower]

omit [Fact (ringChar K ≠ 2)] in
theorem moving_add (ι : E →+* ℂ) (t : K) (s u : Multiset E) :
    moving ι t (s + u) = moving ι t s + moving ι t u := by
  simp only [moving, extraRoots, lower_sum, Multiset.map_add]
  abel

theorem opposite_card (D : W) (t : K) :
    (oppositeRoots D t).card = lineRank (twistAt t D) t :=
  NecklaceTwistedOrigin.roots_card _

theorem full_opposite (D : W) (t : K) (he : lineRank D t = rk D) : oppositeRoots D t = 0 := by
  rw [← Multiset.card_eq_zero, opposite_card]
  have := lineRank_opposite D t
  omega

theorem signed_list (hq : q % 4 = 1) (l : List W)
    (hs : ∀ D ∈ l, SimplePure ι D) (hm : ∀ D ∈ l, Marked D)
    {t : K} (ht : t ≠ 0) :
    let r := moving ι t (pool l (fun D ↦ oppositeRoots D t))
    SmallRoots ι r ∧ ∃ s, UnitRoots ι s ∧ ∀ n : ℕ, n ≠ 0 →
      (l.map fun D ↦ signed ι D n ((A n) t)).sum = psum s n + psum r n := by
  induction l with
  | nil =>
    simp only [pool_nil, moving_zero, List.map_nil, List.sum_nil]
    exact ⟨by simp [SmallRoots], 0, by simp [UnitRoots], by simp [psum]⟩
  | cons D l ih =>
    have hd := hs D List.mem_cons_self
    obtain ⟨hr, s, h₁, he⟩ := ih (fun _ hx ↦ hs _ (List.mem_cons_of_mem _ hx))
      (fun _ hx ↦ hm _ (List.mem_cons_of_mem _ hx))
    obtain ⟨u, h₂, hf⟩ := signed_roots hq hd (hm D List.mem_cons_self) ht
    simp only [pool_cons, moving_add]
    refine ⟨(moving_small hd ht).add hr, u + s, h₂.add h₁, fun n hn ↦ ?_⟩
    rw [List.map_cons, List.sum_cons, he n hn, hf n hn, psum_add, psum_add]
    abel

end

end Paley.Arithmetic.MellinByConference.Curve
