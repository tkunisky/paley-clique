/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row15PairData

import Mathlib.Tactic

/-!
The five-dimensional dual Gram matrix and the path coefficients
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

def N := scaled 5 NNum den

private def nWitness : Table := Degree8.readTable [
  [807789, 0, 0, 0, 0],
  [4394139, 20036595, 0, 0, 0],
  [-15049147, 3305524, 13522861, 0, 0],
  [3464440, -760916, 4040380, 19785983, 0],
  [10476310, -2300947, 12227846, -4422799, 11676975]]

theorem N_posDef : N.PosDef :=
  checkCongruencePD_sound (W := nWitness) (by decide +kernel) (by decide +kernel)

def jRat := 2 * input 5 NNum 3 4
def lRat := input 5 NNum 4 4
def qRat := -2 * input 5 NNum 1 4

def j15 : ℝ := jRat
def l15 : ℝ := lRat
def q15 : ℝ := qRat
def γ15 : ℝ := shiftG
def θ15 : ℝ := theta
def c15 : ℝ := centerC

theorem j15_eq : j15 = 2 * N 3 4 := by
  simp [j15, jRat, input, N, scaled]

theorem l15_eq : l15 = N 4 4 := by
  simp [l15, lRat, input, N, scaled]

theorem q15_eq : q15 = -2 * N 1 4 := by
  simp [q15, qRat, input, N, scaled]

theorem theta_eq : 3 * θ15 = N 2 3 + N 2 4 + γ15 := by
  norm_num [θ15, theta, N, scaled, γ15, shiftG, NNum, den, Degree8.readTable]

def a₀ (b : ℝ) :=
  N 0 0 + N 1 1 + 2*b*N 0 1 + 2*b^2*N 0 4 - 6*θ15*b^3

def b₁ (b : ℝ) :=
  2*(N 0 3 + N 1 2 + N 0 4 + b*N 2 4) + N 2 2 + N 3 3 - 12*θ15*b

end

end Paley.Higher.ResidualTree
