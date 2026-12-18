/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinMarginalRank
public import Paley.Arithmetic.MellinMixedMiddle
import Mathlib.Tactic

/-!
# The terminal rank and weight for the marginal

A unit drop gives an endpoint on each ray, even after Jacobi shifts.
The final rank is at least the product of the two Chebyshev dimensions.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinByConference.Curve.Convolution

open AlgebraicGeometry FiniteField MellinMultConv

noncomputable section

variable {K : Type} [Field K] [Fintype K] [Fact (ringChar K ≠ 2)]

local notation "E" => PadicAlgCl 2
variable {ι : E →+* ℂ}

namespace Vertex

local notation "q" => Fintype.card K
local notation "V" => Vertex K ι
variable (hq : Fintype.card K % 4 = 1)
variable {x y : Vertex K ι}

open MellinBlocks AppendixAAdmissible AppendixAMellinStep AppendixAL2 AppendixAColumnL2
open Paley.FreeProb.Row5PunctureAndRuleCombinatorics
  (vecNorm vecNorm_nonneg vecNorm_neg vecNorm_mulVec_le)
open scoped Matrix

local notation "δ" => Real.sqrt (q : ℝ)
local notation "nK" => (Fintype.card Kˣ : ℝ)
local notation "M" => Matrix Kˣ Kˣ ℝ

namespace Marginal

def degreeProduct (m n : ℕ) : ℝ := (m + 1 : ℝ) * (n + 1 : ℝ)

def polynomialBound (m n k : ℕ) : ℝ :=
  marginalCost m n (k : ℤ) * degreeProduct m n

theorem degree_pos (m n : ℕ) : 0 < degreeProduct m n := by
  unfold degreeProduct
  positivity

theorem degree_le (m n k : ℕ) : degreeProduct m n ≤ polynomialBound m n k := by
  unfold polynomialBound marginalCost
  apply le_mul_of_one_le_left (degree_pos _ _).le
  exact le_trans (le_add_of_nonneg_right (abs_nonneg _))
    (le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity)))

theorem bound_pos (m n k : ℕ) : 0 < polynomialBound m n k :=
  (degree_pos m n).trans_le (degree_le m n k)

variable {t a c : K}

theorem seed_ready (hs : x.Seed t a c) (ht : t ≠ 0) (k : ℕ) :
    ready hq (iterateJ hq x k) :=
  first_ready hq ht ((iterate_drop hq x k ht).trans (hs.unit _ (by simp)))

theorem output_large (hs : x.Seed t a c) (ht : t ≠ 0) {m n : ℕ} (hm : 0 < m + n)
    (k : ℕ) : 2 ≤ (output hq x m n k).size := by
  have he := defect_insertBoth hq (seed_ready hq hs ht k) m n ht
  rw [iterate_drop hq _ _ ht, hs.unit _ (by simp)] at he
  change (output hq x m n k).defect t = _ at he
  unfold defect fixedAt at he
  have hmn : (0 : ℤ) < m + n := by exact_mod_cast hm
  nlinarith [show (0 : ℤ) ≤ n * (m : ℤ) by positivity]

theorem seed_off (hs : x.Seed t a c) : x.off = 3 := by
  have h := hs.cost
  rw [cost, hs.size] at h
  omega

theorem seed_mass (hs : x.Seed t a c) : x.mass ≤ 4 := by
  have h := seed_off hs
  rw [off, defect, hs.size, fixedAt] at h
  omega

theorem output_off (hs : x.Seed t a c) (ht : t ≠ 0) (m n k : ℕ) :
    (output hq x m n k).off = (n + 1 : ℤ) * ((m + 1 : ℤ) * 3) := by
  have he : (iterateJ hq x k).off = x.off := by
    rw [off, off, iterate_mass, iterate_drop hq _ k one_ne_zero]
  rw [output, off_insertBoth hq (seed_ready hq hs ht k), he, seed_off hs]

theorem output_bound (hs : x.Seed t a c) (ht : t ≠ 0) (m n k : ℕ) :
    (output hq x m n k).weight ≤ 11 * polynomialBound m n k := by
  have hr := output_size hq m n k (seed_ready hq hs ht k)
  rw [hs.size] at hr
  have hs' := mul_le_mul_of_nonneg_left (seed_mass hs)
    (by positivity : (0 : ℤ) ≤ (m + 1 : ℤ) * (n + 1) *
      (k + m * (m + 2 : ℤ) + n * (n + 2 : ℤ)))
  have he : 2 * (output hq x m n k).size + (n + 1 : ℤ) * ((m + 1 : ℤ) * 3) ≤
      11 * ((1 + k + m * (m + 2 : ℤ) + n * (n + 2 : ℤ)) * ((m + 1 : ℤ) * (n + 1))) := by
    have hp : 0 ≤ (m + 1 : ℤ) * (n + 1) * (k + m * (m + 2 : ℤ) + n * (n + 2 : ℤ)) :=
      by positivity
    have ha : 0 ≤ (m + 1 : ℤ) * (n + 1) := by positivity
    linarith only [hr, hs', hp, ha]
  rw [weight_as, output_off hq hs ht, polynomialBound, degreeProduct, marginalCost,
    abs_of_nonneg (by positivity : 0 ≤ ((k : ℤ) : ℝ))]
  exact_mod_cast he

end Marginal

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
