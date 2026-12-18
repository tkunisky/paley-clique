/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row17OuterMean

public import Paley.Higher.Row17TreeCoefficients
import Mathlib.Tactic

/-!
# Source coefficients and scalar corrections

The outer correction uses the three remaining scalar charges after
the exterior Gram estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.ExchangeTree

open Paley.FreeProb Rows7To12ModelComparisonsPush
open Paley.Tree Paley.Tree.Cholesky SignedLines
open Row13Tree (embed)
open scoped RealInnerProductSpace

noncomputable section

variable (ho : Rows6To23.OpenWordCancellationStmt)

open PairCert.Row17 Finset

open Matrix

def α17 : ℝ := α
def β17 : ℝ := β
def pen17 : ℝ := pen
def a17 : ℝ := PairCert.Row17.ext
def x17 : ℝ := xcoef
def u17 : ℝ := ucoef
def v17 : ℝ := vcoef
def am : ℝ := chargeC
def total17 : ℝ := totalB
def a₀ (b : ℝ) := (chargeA : ℝ) - 6 * θ17 * b^3
def b₁ (b : ℝ) := (chargeB : ℝ) - 12 * θ17 * b
def rate (b : ℝ) := b₁ b + (2 * γ17 - 3/4 * total17) * b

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

def p17 (t : ℝ) :=
  c17 * (t-c17)^2 * pen17 + a₀ c17 + rate c17 * c17 * (t-c17)

def k17 (t : ℝ) :=
  twoCopiesK c17 α17 (p17 t) a17 x17 (2 * u17) (-2 * v17) t -
    (!![0, 0; 0, am] : Square 2)

def b17 (t : ℝ) := twoCopiesB a17 β17 x17 t

def interior (s : ℝ) :=
  twoCopiesOuter (V s) R H (twoCopiesW c17 (2*s)) (k17 (2*s))

def exterior (s : ℝ) :=
  twoCopiesOuter (V s) R H twoCopiesY (-b17 (2*s))

theorem k17_form (t m : ℝ) :
    ![1, m] ⬝ᵥ k17 t *ᵥ ![1, m] =
      twoCopiesKScalar c17 α17 (p17 t) a17 x17 t + (2 * u17) * (t - c17 - m) +
        (3 * c17 * x17 / 2 - (-2 * v17)) * (m * (t - c17)) + (-2 * v17) * m ^ 2 -
        am * m^2 := by
  rw [k17, sub_mulVec, dotProduct_sub, twoCopiesK_quad]
  congr 1
  simp [mulVec, dotProduct, Fin.sum_univ_two]
  ring

end

end Paley.Higher.ExchangeTree
