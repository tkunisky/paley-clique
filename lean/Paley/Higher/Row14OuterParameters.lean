/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row14OuterMean

import Mathlib.Tactic

/-!
# Source coefficients and scalar corrections

The two diagonal coefficients of the pair metric multiply different moments.
One is included in the affine term and the other multiplies the squared chart mean.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.AnchorTree

open Paley.FreeProb Rows7To12ModelComparisonsPush
open Paley.Tree Paley.Tree.Cholesky SignedLines
open Row13Tree (embed)
open scoped RealInnerProductSpace

noncomputable section

variable (ho : Rows6To23.OpenWordCancellationStmt)

open PairCert.Row14 Finset

open Matrix

def c14 : ℝ := centerC
def α14 : ℝ := α
def β14 : ℝ := β
def θ14 : ℝ := theta
def pen14 : ℝ := pen
def a14 : ℝ := PairCert.Row14.ext
def x14 : ℝ := xcoef
def u14 : ℝ := ucoef
def v14 : ℝ := vcoef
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

def p14 (t : ℝ) :=
  c14 * (t^2 - c14^2) * pen14 - 6 * θ14 * (c14^3 + (2*c14-1)*c14*(t-c14)) +
    dm * c14 * (t - c14)

def k14 (t : ℝ) :=
  twoCopiesK c14 α14 (p14 t) a14 x14 (2 * u14) (-2 * v14) t -
    (!![0, 0; 0, am] : Square 2)

def b14 (t : ℝ) := twoCopiesB a14 β14 x14 t

def interior (s : ℝ) :=
  twoCopiesOuter (V s) R H (twoCopiesW c14 (2*s)) (k14 (2*s))

def exterior (s : ℝ) :=
  twoCopiesOuter (V s) R H twoCopiesY (-b14 (2*s))

theorem k14_form (t m : ℝ) :
    ![1, m] ⬝ᵥ k14 t *ᵥ ![1, m] =
      twoCopiesKScalar c14 α14 (p14 t) a14 x14 t + (2 * u14) * (t - c14 - m) +
        (3 * c14 * x14 / 2 - (-2 * v14)) * (m * (t - c14)) + (-2 * v14) * m ^ 2 -
        am * m^2 := by
  rw [k14, sub_mulVec, dotProduct_sub, twoCopiesK_quad]
  congr 1
  simp [mulVec, dotProduct, Fin.sum_univ_two]
  ring

end

end Paley.Higher.AnchorTree
