/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.OrdinaryInertiaCharacters
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic

/-!
# Detecting a nonconstant matrix coefficient modulo the maximal ideal

A function whose additive error is strictly smaller than its maximal norm
gives a binary character. Divide by a maximal value, take the residue, and
choose a linear functional over the prime field.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.Ordinary

noncomputable section

open Topology Filter

variable {G : Type*} [Group G] [TopologicalSpace G]

local notation "E" => PadicAlgCl 2

section Reduction

open scoped NNReal

local notation "v₂" => (Valued.v : Valuation E ℝ≥0)
local notation "O" => Valuation.valuationSubring v₂
local notation "k" => IsLocalRing.ResidueField O
local notation "red" => IsLocalRing.residue O

theorem vanishes (x : O) : red x = 0 ↔ ‖(x : E)‖ < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
  change (‖(x : E)‖₊ < 1) ↔ _
  rfl

theorem char_two : CharP k 2 := by
  rw [CharP.charP_iff_prime_eq_zero Nat.prime_two, ← map_natCast red,
    IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
  change v₂ ((2 : ℕ) : O).val < 1
  change v₂ ((2 : ℕ) : E) < 1
  rw [PadicAlgCl.valuation_p]
  norm_num

theorem binary_of_error (f : G → E) (hf : Continuous f) (h₁ : f 1 = 0)
    (g : G) (hg : f g ≠ 0) (hb : ∀ t, ‖f t‖ ≤ ‖f g‖)
    (he : ∀ s t, ‖f (s * t) - (f s + f t)‖ < ‖f g‖) :
    ∃ d : Binary G, d.val g ≠ 0 ∧ ∀ t, f t = 0 → d.val t = 0 := by
  have h : 0 < ‖f g‖ := norm_pos_iff.mpr hg
  let r (t : G) : O := ⟨f t / f g, by
    rw [Valuation.mem_valuationSubring_iff]
    change ‖f t / f g‖ ≤ 1
    rw [norm_div, div_le_one h]
    exact hb t⟩
  have hr (s t : G) : red (r (s * t)) = red (r s) + red (r t) := by
    rw [← map_add, ← sub_eq_zero, ← map_sub, vanishes]
    change ‖f (s * t) / f g - (f s / f g + f t / f g)‖ < 1
    rw [← add_div, ← sub_div, norm_div, div_lt_one h]
    exact he s t
  have : CharP k 2 := char_two
  let _ := ZMod.algebra k 2
  obtain ⟨p, hp⟩ := Module.Projective.exists_dual_ne_zero (ZMod 2) (one_ne_zero : (1 : k) ≠ 0)
  have ht (t : G) (h' : ‖f t‖ < ‖f g‖) : p (red (r t)) = 0 := by
    have hz : red (r t) = 0 := by
      rw [vanishes]
      change ‖f t / f g‖ < 1
      rw [norm_div, div_lt_one h]
      exact h'
    rw [hz, map_zero]
  have hs : ∀ᶠ t in 𝓝 (1 : G), ‖f t‖ < ‖f g‖ :=
    hf.norm.continuousAt.eventually (gt_mem_nhds (by simpa [h₁] using h))
  refine ⟨⟨fun s ↦ p (red (r s)), fun s t ↦ by rw [hr, map_add], hs.mono ht⟩,
    ?_, fun t h' ↦ ht _ (by simpa [h'] using h)⟩
  have hrg : r g = 1 := Subtype.ext (div_self hg)
  change p (red (r g)) ≠ 0
  rwa [hrg, map_one]

end Reduction

theorem binary_of_additive [CompactSpace G] (c : G → E)
    (hc : Continuous c) (hm : ∀ s t, c (s * t) = c s + c t)
    (hn : ∃ g, c g ≠ 0) : ∃ (d : Binary G) (g : G), d.val g ≠ 0 ∧ c g ≠ 0 := by
  obtain ⟨x, hx⟩ := hn
  obtain ⟨g, -, hg⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.norm.continuousOn
  have hp := (norm_pos_iff.mpr hx).trans_le (hg (Set.mem_univ x))
  have he : c 1 = 0 := by simpa using (hm 1 1).symm
  obtain ⟨d, hd, -⟩ := binary_of_error c hc he g (norm_pos_iff.mp hp)
    (fun t ↦ hg (Set.mem_univ t)) (by simpa [hm] using fun (_ _ : G) ↦ hp)
  exact ⟨d, g, hd, norm_pos_iff.mp hp⟩

end

end Paley.Arithmetic.Ordinary
