/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinUniformRankBounds
import all Paley.Arithmetic.MellinUniformRankBounds
import Mathlib.Tactic

/-!
# Finite top support for a general bounded Mellin multiplier
This is the energy estimate of MellinUniformRankBounds with the
constant left as a parameter. In particular no factor two is needed.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

open AlgebraicGeometry CategoryTheory Limits WeilSheaf
open scoped ProEtale

namespace Paley.Arithmetic.MellinMultConv.Bounded

open FiniteField QuadraticKummer MellinSheaf LegendreSymPower MellinModTwoEuler NecklaceSealing

attribute [local instance] extensionFintype extensionDecidableEq
attribute [local instance 1100] CategoryTheory.instOverClass

local notation "pt" k:max => Spec (CommRingCat.of k)
local notation "E" => PadicAlgCl 2

variable {K : Type} [Field K] [Fintype K] [Fact (ringChar K ≠ 2)] (ι : E →+* ℂ)

local notation "q" => Fintype.card K
local notation "L" n:max => galoisExtension K n
local notation "G" => gmScheme K
local notation "π₀" => G ↘ pt K

variable {B : ℝ}

attribute [local instance] torus_smooth smooth_mul

section Parseval

variable [DecidableEq K]

omit [Fact (ringChar K ≠ 2)] in
private lemma convolution_energy (f g : Kˣ → ℂ) (hf : ∀ η, ‖mellinTransform f η‖ ≤ B) :
    ∑ x, ‖conv f g x‖ ^ 2 ≤ B ^ 2 * ∑ x, ‖g x‖ ^ 2 := by
  let := Fintype.ofFinite (MulChar K ℂ)
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr
    (Fintype.card_pos (α := MulChar K ℂ)))
  rw [← parseval, mul_left_comm, ← parseval, Finset.mul_sum]
  refine Finset.sum_le_sum fun η _ ↦ ?_
  rw [mellinTransform_conv, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (hf η) 2) (sq_nonneg _)

end Parseval

section Upper

open WeilComplex

omit [Fintype K]
variable [Finite K]

private lemma finite_top (D : WeilComplex K 2 G) {w : ℝ}
    (hz : ∀ i : ℤ, i < 0 ∨ 2 < i → IsZero ((homologySheaf i).obj D))
    (h₀ : ((homologySheaf 0).obj D).HasWeightsAtMost ι w)
    (h₁ : ((homologySheaf 1).obj D).HasWeightsAtMost ι w)
    (h₂ : ((homologySheaf 2).obj D).IsPunctuallyPureOfWeight ι (w + 1))
    (F : WeilSheaf K 2 G) (hw : F.HasWeightsAtMost ι w)
    (he : ∀ n : ℕ, n ≠ 0 →
      ∑ x : (L n)ˣ, ‖ι (D.traceFunction n (gmPoint K n x))‖ ^ 2 ≤ B ^ 2 * F.traceEnergy ι n) :
    ((homologySheaf 2).obj D).support.Finite := by
  obtain ⟨a, ha, ha'⟩ := energy_bound ι _ h₀
  obtain ⟨b, hb, hb'⟩ := energy_bound ι _ h₁
  obtain ⟨c, hc, hc'⟩ := energy_bound ι _ hw
  refine finite_of_energy ι _ h₂ (C := 4 * (B ^ 2 * c + a + b)) (by positivity) fun n hn ↦ ?_
  rw [energy_eq]
  let f (i : ℤ) (x : (L n)ˣ) := ι (((homologySheaf i).obj D).traceFunction n (gmPoint K n x))
  let g (x : (L n)ˣ) := ι (D.traceFunction n (gmPoint K n x))
  have hh (x : (L n)ˣ) : f 2 x = g x - f 0 x + f 1 x := by
    have hs (i : ℤ) (hi : i ∉ ({0, 1, 2} : Finset ℤ)) := hz i (by simp at hi; omega)
    unfold f g
    rw [D.traceFunction_eq_sum _ hs]
    norm_num [show (2 : ℤ).negOnePow = 1 by decide]
  have bound (x : (L n)ˣ) :
      ‖f 2 x‖ ^ 2 ≤ 4 * (‖g x‖ ^ 2 + ‖f 0 x‖ ^ 2 + ‖f 1 x‖ ^ 2) := by
    rw [hh]
    refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans
      (add_le_add_left (norm_sub_le _ _) _)) 2).trans ?_
    nlinarith only [sq_nonneg (‖g x‖ - ‖f 0 x‖), sq_nonneg (‖g x‖ - ‖f 1 x‖),
      sq_nonneg (‖f 1 x‖ - ‖f 0 x‖), sq_nonneg (‖g x‖ + ‖f 0 x‖ + ‖f 1 x‖)]
  refine (Finset.sum_le_sum (fun x _ ↦ bound x)).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, mul_assoc 4,
    add_mul, add_mul, mul_assoc (B ^ 2) c]
  have h0 := ha' n hn
  have h1 := hb' n hn
  rw [energy_eq] at h0 h1
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add ((he n (by omega)).trans
    (mul_le_mul_of_nonneg_left (hc' n hn) (sq_nonneg _))) h0) h1) (by norm_num)

variable (A : Kernel K 2) [IsAffine A.X] [SmoothOfRelativeDimension 1 (A.X ↘ pt K)]

/-- A bounded Mellin multiplier forces the top direct image to have finite support. -/
theorem finite_support_top_multConv_of_pure (ha : A.sheaf.IsPunctuallyPureOfWeight ι (-1))
    (hm : ∀ (n : ℕ), n ≠ 0 → ∀ η,
      ‖mellinTransform (fun x ↦ ι (A.extend.traceFunction n (gmPoint K n x))) η‖ ≤ B)
    (F : WeilSheaf K 2 G) {w : ℝ} (hw : F.IsPunctuallyPureOfWeight ι w) :
    ((homologySheaf 2).obj (multConv A (toComplex.obj F))).support.Finite := by
  have h := hasWeightsAtMost_multConv A _ ha.isMixedOfWeightsAtMost
    ((isMixedOfWeightsAtMost_toComplex_iff _).mpr hw.isMixedOfWeightsAtMost)
  refine finite_top (B := B) ι (multConv A (toComplex.obj F)) ?_ ?_ ?_ ?_ F hw.hasWeightsAtMost ?_
  · rw [multConv, boxTensor]
    exact pull_range (fst K A.X) (snd K A.X) _ (affine_mul A) _ A.lisse F
  · exact (h 0).hasWeightsAtMost.mono (by norm_num)
  · exact (h 1).hasWeightsAtMost.mono (by norm_num)
  · rw [multConv, boxTensor]
    exact pull_top ι (fst K A.X) (snd K A.X) _ (affine_mul A) _ A.lisse ha F hw
  intro n hn
  rw [energy_eq]
  simp_rw [traceFunction_multConv _ _ hn, map_sum, map_mul, WeilComplex.traceFunction_toComplex]
  exact convolution_energy (fun x ↦ ι (A.extend.traceFunction n (gmPoint K n x)))
    (fun x ↦ ι (F.traceFunction n (gmPoint K n x))) (hm n hn)

section Mixed

/-- Finite support in degree two passes through a mixed filtration. -/
theorem finite_support_top_multConv (A : Kernel K 2) [IsAffine A.X]
    [SmoothOfRelativeDimension 1 (A.X ↘ pt K)]
    (ha : A.sheaf.IsPunctuallyPureOfWeight ι (-1))
    (hm : ∀ (n : ℕ), n ≠ 0 → ∀ η,
      ‖mellinTransform (fun x ↦ ι (A.extend.traceFunction n (gmPoint K n x))) η‖ ≤ B)
    (F : WeilSheaf K 2 G) {W : Set ℝ} (hw : F.IsMixedOfWeightsIn ι W) :
    ((homologySheaf 2).obj (multConv A (toComplex.obj F))).support.Finite := by
  rw [multConv, boxTensor]
  refine mixed_top_tensor ι (fst K A.X) (snd K A.X) (mulAlong K A.inc) _ A.lisse ?_ F hw
  intro D w hd
  have ht := finite_support_top_multConv_of_pure ι A ha hm D hd
  rw [multConv, boxTensor] at ht
  exact ht

end Mixed

end Upper

end Paley.Arithmetic.MellinMultConv.Bounded

end
