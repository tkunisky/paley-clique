/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceAveraging
import Mathlib.Tactic

/-!
# Polynomial rank growth along the two Mellin rays

A Jacobi step adds at most the mass. On each Chebyshev ray the second
difference of the rank is bounded by four times the mass. The mass
grows linearly along the ray, so the rank bound is cubic.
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

theorem mass_ge (x : V) : 0 ≤ x.mass := by
  unfold mass z i p fixedAt
  omega

theorem middle_le (x : V) : x.p ≤ x.mass := by
  unfold mass z i fixedAt
  omega

theorem jacobi_size (x : V) : (j hq x).size ≤ x.size + x.mass := by
  rw [size_j]
  unfold mass z i fixedAt
  omega

/-- The inhomogeneous part of the second difference involves only four
middle ranks. Each is bounded by the same mass. -/
theorem step_size (x : V) :
    ((step hq x).map size).sum ≤ 2 * x.size + 4 * x.mass := by
  have a := middle_le (j hq x)
  have b := middle_le (ji hq x)
  rw [mass_j] at a
  rw [mass_ji] at b
  rw [size_step]
  linarith only [a, b, middle_le x]

theorem increment (hx : tip hq x) (n : ℕ) :
    (ray hq x (n+1)).size ≤ (ray hq x n).size + x.size +
      2 * (n + 1 : ℤ) * (n + 2) * x.mass := by
  induction n with
  | zero =>
    have he := step_size hq x
    rw [start_at hq hx size] at he
    rw [ray_zero]
    push_cast
    linarith only [he]
  | succ n ih =>
    have he := step_size hq (ray hq x (n + 1))
    rw [inside, mass_ray hq hx] at he
    push_cast at he ⊢
    linarith only [he, ih]

theorem ray_size (hx : tip hq x) (n : ℕ) :
    (ray hq x n).size ≤ (n + 1 : ℤ) * (x.size + n * (n + 2 : ℤ) * x.mass) := by
  induction n with
  | zero => simp [ray_zero]
  | succ n ih =>
    have hp : 0 ≤ (n + 1 : ℤ) * (n + 2) * x.mass :=
      mul_nonneg (by positivity) (mass_ge _)
    push_cast
    linarith only [increment hq hx n, ih, hp]

def iterateJ (x : V) (k : ℕ) : V := (j hq)^[k] x

theorem iterate_succ (x : V) (k : ℕ) :
    iterateJ hq x (k+1) = j hq (iterateJ hq x k) :=
  Function.iterate_succ_apply' _ _ _

theorem iterate_mass (x : V) (k : ℕ) : (iterateJ hq x k).mass = x.mass := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ, mass_j, ih]

theorem iterate_drop (x : V) (k : ℕ) {t : K} (ht : t ≠ 0) :
    (iterateJ hq x k).defect t = x.defect t := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ, j, defect_conf, defect_twist _ ht, ih]

theorem iterate_size (x : V) (k : ℕ) :
    (iterateJ hq x k).size ≤ x.size + k * x.mass := by
  induction k with
  | zero => simp [iterateJ]
  | succ k ih =>
    rw [iterate_succ]
    refine (jacobi_size hq _).trans ?_
    rw [iterate_mass]
    push_cast
    linarith only [ih]

def output (x : V) (m n k : ℕ) := insertBoth hq (iterateJ hq x k) m n

theorem output_mass (m n k : ℕ) (h : ready hq (iterateJ hq x k)) :
    (output hq x m n k).mass = (n + 1 : ℤ) * ((m + 1 : ℤ) * x.mass) := by
  rw [output, insertBoth, mass_twist, mass_ray hq (tip_twist_ray hq h.2 m),
    mass_twist, mass_ray hq h.1, iterate_mass]

theorem output_size (m n k : ℕ) (h : ready hq (iterateJ hq x k)) :
    (output hq x m n k).size ≤ (m + 1 : ℤ) * (n + 1) *
      (x.size + (k + m * (m + 2 : ℤ) + n * (n + 2 : ℤ)) * x.mass) := by
  rw [output, insertBoth, size_twist]
  refine (ray_size hq (tip_twist_ray hq h.2 m) n).trans ?_
  rw [size_twist, mass_twist, mass_ray hq h.1, iterate_mass]
  have ha := ray_size hq h.1 m
  rw [iterate_mass] at ha
  refine (mul_le_mul_of_nonneg_left (add_le_add_left ha _)
    (by positivity : (0 : ℤ) ≤ n + 1)).trans ?_
  have he := mul_le_mul_of_nonneg_left (iterate_size hq x k)
    (by positivity : (0 : ℤ) ≤ (m + 1 : ℤ) * (n + 1))
  linarith only [he]

end Marginal

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
