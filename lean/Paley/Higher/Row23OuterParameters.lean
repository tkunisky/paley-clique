/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row23OuterMean

import Mathlib.Tactic

/-!
Parameters for the two copies of the exterior comparison.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.RadialTree

open Paley.FreeProb Paley.Tree Paley.Tree.Cholesky PairCert.Row23 Finset
open SignedLines (quad)
open scoped RealInnerProductSpace

noncomputable section

open Matrix

def α23 : ℝ := α
def β23 : ℝ := β
def pen23 : ℝ := pen
def a23 : ℝ := PairCert.Row23.ext
def x23 : ℝ := xcoef
def u23 : ℝ := ucoef
def v23 : ℝ := vcoef
def am : ℝ := chargeC
def total23 : ℝ := totalB
def a₀ (b : ℝ) := (chargeA : ℝ) - 6 * θ23 * b^3
def b₁ (b : ℝ) := (chargeB : ℝ) - 12 * θ23 * b
def rate (b : ℝ) := b₁ b + (2 * γ23 - 3/4 * total23) * b

def A2 := scaled 2 ANum den
def B2 := scaled 2 BNum den
def C2 := scaled 2 CNum den
def U2 := scaled 2 UNum den

def HNum : Table := fun i j =>
  if i < 2 ∧ j < 2 then 6 * ANum i j + 2 * UNum i j
  else if 2 ≤ i ∧ 2 ≤ j then 6 * CNum (i - 2) (j - 2) - 8 * UNum (i - 2) (j - 2)
  else 3 * BNum (i % 2) (j % 2)

def H := scaled 4 HNum (6 * den)

theorem H_eq :
    H.submatrix (finSumFinEquiv (m := 2) (n := 2)) finSumFinEquiv =
      fromBlocks (A2 + (1 / 3 : ℝ) • U2)
        ((1 / 2 : ℝ) • B2) ((1 / 2 : ℝ) • B2) (C2 - (4 / 3 : ℝ) • U2) := by
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    norm_num [H, HNum, scaled, ANum, BNum, CNum, UNum, A2, B2, C2, U2,
      finSumFinEquiv, den, Degree8.readTable]

def p23 (t : ℝ) :=
  c23 * (t-c23)^2 * pen23 + a₀ c23 + rate c23 * c23 * (t-c23)

def k23 (t : ℝ) :=
  twoCopiesK c23 α23 (p23 t) a23 x23 (2 * u23) (-2 * v23) t -
    (!![0, 0; 0, am] : Square 2)

def b23 (t : ℝ) := twoCopiesB a23 β23 x23 t

def interior (s : ℝ) :=
  twoCopiesOuter (V s) R H (twoCopiesW c23 (2*s)) (k23 (2*s))

def exterior (s : ℝ) :=
  twoCopiesOuter (V s) R H twoCopiesY (-b23 (2*s))

theorem k23_form (t m : ℝ) :
    ![1, m] ⬝ᵥ k23 t *ᵥ ![1, m] =
      twoCopiesKScalar c23 α23 (p23 t) a23 x23 t + (2 * u23) * (t - c23 - m) +
        (3 * c23 * x23 / 2 - (-2 * v23)) * (m * (t - c23)) + (-2 * v23) * m ^ 2 -
        am * m^2 := by
  rw [k23, sub_mulVec, dotProduct_sub, twoCopiesK_quad]
  congr 1
  simp [mulVec, dotProduct, Fin.sum_univ_two]
  ring

end

end Paley.Higher.RadialTree
