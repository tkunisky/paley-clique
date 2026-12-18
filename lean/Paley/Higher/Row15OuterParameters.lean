/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row15OuterMean

public import Paley.Higher.Row15GramCoefficients
import Mathlib.Tactic

/-!
# Source coefficients and scalar corrections

The two diagonal coefficients of the pair metric multiply different moments.
One is included in the affine term and the other multiplies the squared chart mean.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.ResidualTree

open Paley.FreeProb Rows7To12ModelComparisonsPush
open Paley.Tree Paley.Tree.Cholesky SignedLines
open Row13Tree (embed)
open scoped RealInnerProductSpace

noncomputable section

variable (ho : Rows6To23.OpenWordCancellationStmt)

open PairCert.Row15 Finset

open Matrix

def α15 : ℝ := α
def β15 : ℝ := β
def pen15 : ℝ := pen
def a15 : ℝ := PairCert.Row15.ext
def x15 : ℝ := xcoef
def u15 : ℝ := ucoef
def v15 : ℝ := vcoef
def am : ℝ := (MNum 0 0 : ℝ) / den
def dm : ℝ := (MNum 1 1 : ℝ) / den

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

def p15 (t : ℝ) :=
  c15 * (t^2 - c15^2) * pen15 + a₀ c15 + b₁ c15 * c15 * (t-c15) +
    2 * γ15 * c15^2 * (t-c15) + dm * c15 * (t-c15)

def k15 (t : ℝ) :=
  twoCopiesK c15 α15 (p15 t) a15 x15 (2 * u15) (-2 * v15) t -
    (!![0, 0; 0, am] : Square 2)

def b15 (t : ℝ) := twoCopiesB a15 β15 x15 t

def interior (s : ℝ) :=
  twoCopiesOuter (V s) R H (twoCopiesW c15 (2*s)) (k15 (2*s))

def exterior (s : ℝ) :=
  twoCopiesOuter (V s) R H twoCopiesY (-b15 (2*s))

theorem k15_form (t m : ℝ) :
    ![1, m] ⬝ᵥ k15 t *ᵥ ![1, m] =
      twoCopiesKScalar c15 α15 (p15 t) a15 x15 t + (2 * u15) * (t - c15 - m) +
        (3 * c15 * x15 / 2 - (-2 * v15)) * (m * (t - c15)) + (-2 * v15) * m ^ 2 -
        am * m^2 := by
  rw [k15, sub_mulVec, dotProduct_sub, twoCopiesK_quad]
  congr 1
  simp [mulVec, dotProduct, Fin.sum_univ_two]
  ring

end

end Paley.Higher.ResidualTree
