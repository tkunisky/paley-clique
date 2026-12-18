/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceSize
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

/-!
Counting blocks by successive Frobenius weight cutoffs.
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

section Counts

omit [Fact (ringChar K ≠ 2)]

def height (K : Type) [Field K] [Fintype K] (ι : E →+* ℂ) (s : Multiset E) : ℕ → ℤ
  | 0 => s.card
  | n + 1 => (s.filter (fun t ↦ ‖ι t‖ < ‖ι (halfTwist K 2 ι : E)‖ ^ n)).card

local notation "ht" => height K ι

variable {s u : Multiset E}

theorem height_add (K : Type) [Field K] [Fintype K] (ι : E →+* ℂ) (s u : Multiset E)
    (n : ℕ) : height K ι (s + u) n = height K ι s n + height K ι u n := by
  cases n <;> simp [height, Multiset.filter_add]

theorem height_pool {I : Type*} (K : Type) [Field K] [Fintype K] (ι : E →+* ℂ)
    (l : List I) (f : I → Multiset E) (n : ℕ) :
    height K ι (pool l f) n = (l.map fun a ↦ height K ι (f a) n).sum := by
  cases n <;> simp only [height, filter_pool, card_pool, Nat.cast_list_sum,
    List.map_map, Function.comp_def]

theorem height_nonneg (K : Type) [Field K] [Fintype K] (ι : E →+* ℂ) (s : Multiset E)
    (n : ℕ) : 0 ≤ height K ι s n := by cases n <;> simp [height]

theorem height_lower (s : Multiset E) (n : ℕ) :
    ht (lower ι s) (n + 1) = ht s (n + 1) := by
  rw [height, height, lower, Multiset.filter_filter]
  have h (x : E) : (‖ι x‖ < ‖ι b‖ ^ n ∧ ‖ι x‖ < 1) ↔ ‖ι x‖ < ‖ι b‖ ^ n :=
    and_iff_left_of_imp fun hx ↦ hx.trans_le
      (pow_le_one₀ (norm_nonneg _) (half_lt_one K ι).le)
  simp only [h]

theorem height_scale {s : Multiset E} (hs : ∀ x ∈ s, ‖ι x‖ ≤ 1) (n : ℕ) :
    ht (s.map (b * ·)) (n + 1) = ht s n := by
  have hpos : 0 < ‖ι b‖ := norm_pos_iff.mpr ((map_ne_zero ι).mpr (Units.ne_zero _))
  cases n with
  | zero =>
    rw [height, height, pow_zero, Multiset.filter_eq_self.mpr, Multiset.card_map]
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
    rw [map_mul, norm_mul]
    exact (mul_le_of_le_one_right hpos.le (hs y hy)).trans_lt (half_lt_one K ι)
  | succ n =>
    rw [height, height, Multiset.filter_map, Multiset.card_map]
    simp only [Function.comp_def, map_mul, norm_mul, pow_succ', mul_lt_mul_iff_right₀ hpos]

theorem height_low (X Z : Space)
    (hl : lower ι (rootsOf X) = (rootsOf Z).map (b * ·))
    (hz : ∀ z ∈ rootsOf Z, ‖ι z‖ ≤ 1) (n : ℕ) :
    ht (rootsOf X) (n + 1) = ht (rootsOf Z) n := by
  rw [← height_lower, hl, height_scale hz]

theorem height_le (s : Multiset E) (n : ℕ) : ht s (n + 1) ≤ ht s n := by
  cases n with
  | zero => exact Int.ofNat_le.mpr (Multiset.card_le_card (Multiset.filter_le _ _))
  | succ n =>
    rw [height, height]
    apply Int.ofNat_le.mpr
    apply Multiset.card_le_card
    exact Multiset.monotone_filter_right _ (fun _ h ↦ h.trans_le
      (pow_le_pow_of_le_one (norm_nonneg _) (half_lt_one K ι).le n.le_succ))

theorem height_zero (K : Type) [Field K] [Fintype K] {s : Multiset E} (hs : 0 ∉ s)
    (ι : E →+* ℂ) : ∀ᶠ n in atTop, height K ι s n = 0 := by
  have he : ∀ᶠ n : ℕ in atTop, ∀ x ∈ s, ‖ι (halfTwist K 2 ι : E)‖ ^ n ≤ ‖ι x‖ := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons x s ih =>
      have hx : 0 < ‖ι x‖ := norm_pos_iff.mpr ((map_ne_zero ι).mpr (by
        intro e
        exact hs (e ▸ Multiset.mem_cons_self x s)))
      have hf := (tendsto_pow_atTop_nhds_zero_of_lt_one
        (norm_nonneg _) (half_lt_one K ι)).eventually (ge_mem_nhds hx)
      filter_upwards [ih (fun h ↦ hs (Multiset.mem_cons_of_mem h)), hf] with n hn he
      exact fun y hy ↦ (Multiset.mem_cons.mp hy).elim (fun e ↦ e.symm ▸ he) (hn y)
  obtain ⟨m, hm⟩ := eventually_atTop.1 he
  refine eventually_atTop.2 ⟨m + 1, ?_⟩
  rintro (_ | n) h
  · omega
  have hn := hm n (by omega)
  rw [height, Multiset.filter_eq_nil.mpr fun x hx ↦ (hn x hx).not_gt]
  simp

theorem height_extra (s : Multiset E) (hs : ∀ z ∈ s, ‖ι z‖ ≤ 1) (n : ℕ) :
    ht (extraRoots K ι s) (n + 1) = ht s (n + 1) + ht s (n - 1) := by
  have hb : ∀ z ∈ s.map (b * ·), ‖ι z‖ ≤ 1 := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hy
    rw [map_mul, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hs z hz)).trans (half_lt_one K ι).le
  rw [extraRoots, height_add, height_lower,
    show s.map (b ^ 2 * ·) = (s.map (b * ·)).map (b * ·) by
      simp only [Multiset.map_map, Function.comp_def, sq, mul_assoc],
    height_scale hb]
  cases n with
  | zero => rw [height, Multiset.card_map, Nat.zero_sub, height]
  | succ n => rw [height_scale hs, Nat.add_sub_cancel]

theorem height_unit (s : Multiset E) (h : ∀ z ∈ s, ‖ι z‖ = 1) (n : ℕ) :
    ht s (n + 1) = 0 := by
  rw [height, Multiset.filter_eq_nil.mpr]
  · simp
  intro x hx
  rw [h x hx]
  exact (pow_le_one₀ (norm_nonneg _) (half_lt_one K ι).le).not_gt

end Counts

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
