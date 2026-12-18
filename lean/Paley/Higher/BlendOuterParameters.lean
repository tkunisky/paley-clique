/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.BlendOuterMean

import Mathlib.Tactic

/-!
Parameters for the two copies of the exterior comparison.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.BlendTree

open Paley.FreeProb Paley.Tree Paley.Tree.Cholesky PairCert.Blend Finset
open SignedLines (quad)
open scoped RealInnerProductSpace

noncomputable section

open Matrix

def αP : ℝ := α
def βP : ℝ := β
def penP : ℝ := pen
def aP : ℝ := PairCert.Blend.ext
def xP : ℝ := xcoef
def uP : ℝ := ucoef
def vP : ℝ := vcoef
def am : ℝ := chargeC
def totalP : ℝ := totalB
def a₀ (b : ℝ) := (chargeA : ℝ) - 6 * θP * b^3
def b₁ (b : ℝ) := (chargeB : ℝ) - 12 * θP * b
def rate (b : ℝ) := b₁ b + (2 * γP - 3/4 * totalP) * b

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

def pP (t : ℝ) :=
  cP * (t-cP)^2 * penP + a₀ cP + rate cP * cP * (t-cP)

def squareConstant := cubePay / 4
def squareSlope := cubeMix / 2

def bonusBlock (t : ℝ) : Square 2 :=
  !![cP * (t^2 - 1) * squareConstant, cP * (t^2 - 1) * squareSlope / 2;
    cP * (t^2 - 1) * squareSlope / 2, 0]

def kP (t : ℝ) :=
  twoCopiesK cP αP (pP t) aP xP (2 * uP) (-2 * vP) t -
    (!![0, 0; 0, am] : Square 2) + bonusBlock t

def bP (t : ℝ) := twoCopiesB aP βP xP t

def interior (s : ℝ) :=
  twoCopiesOuter (V s) R H (twoCopiesW cP (2*s)) (kP (2*s))

def exterior (s : ℝ) :=
  twoCopiesOuter (V s) R H twoCopiesY (-bP (2*s))

theorem k_form (t m : ℝ) :
    ![1, m] ⬝ᵥ kP t *ᵥ ![1, m] =
      twoCopiesKScalar cP αP (pP t) aP xP t + (2 * uP) * (t - cP - m) +
        (3 * cP * xP / 2 - (-2 * vP)) * (m * (t - cP)) + (-2 * vP) * m ^ 2 -
        am * m^2 + cP * (t^2 - 1) * (squareConstant + squareSlope * m) := by
  rw [kP, add_mulVec, dotProduct_add, sub_mulVec, dotProduct_sub, twoCopiesK_quad]
  simp [bonusBlock, mulVec, dotProduct, Fin.sum_univ_two]
  ring

end

end Paley.Higher.BlendTree
