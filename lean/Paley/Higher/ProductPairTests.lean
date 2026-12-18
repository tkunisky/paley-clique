/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisProductPairCharts
public import Paley.Higher.PairInputs
public import Paley.Higher.ProductExchangePencil

import Mathlib.Tactic

/-!
Four inputs, seven multipliers, and the cost of the eight residual rows.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.ProductPairs

open Paley.FreeProb Paley.Quartet Paley.Spectral Paley.Tree
open CliqueFrameArithmeticBridge Row12TwoCopyOperatorBridge Row12FromOpenWordBridge
open Row12AndRows911BulkMomentsPush FiveFaceCliqueBridge
open Paley.Arithmetic Row5SineDiagonalization ChartToOpenPathComparison
open Filter Topology Matrix Finset
open SignedLines
open scoped BigOperators
open Paley.Tree.Cholesky
open SignedLines.PairInput (unit)
open Rows9And11And12OutlierSectorBridge

noncomputable section

def testInput (c : ℝ) (a : PairInput) (p : PairWord) : Family := p.mixed (a.fam c) (unit.fam c)

def squareStep : Family := fun l => PairInput.step.fam 0 l * PairInput.step.fam 0 l

def basic (c : ℝ) : Fin 4 → PairWord → Family :=
  ![testInput c unit, testInput c PairInput.weight, testInput c PairInput.step,
    fun p => p.mixed squareStep (unit.fam c)]

abbrev Tests := (Fin 4 × PairWord) →₀ ℝ

def readAt (f : Fin 4 → PairWord → ℝ) : Tests →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ (fun r => f r.1 r.2)

def term (i : Fin 4) (p : PairWord) : Tests := Finsupp.single (i,p) 1

theorem read_term (f : Fin 4 → PairWord → ℝ) (i : Fin 4) (p : PairWord) :
    readAt f (term i p) = f i p := by
  rw [readAt, term, Finsupp.linearCombination_single, one_smul]

def first (c : ℝ) (p : PairWord) :=
  (2 : ℝ) • term 2 p - term 0 (.cross .adj p) - c • term 0 p

def last (c : ℝ) (p : PairWord) :=
  (4 : ℝ) • term 3 p - (2 : ℝ) • term 2 (.cross .adj p) - c • term 2 p -
    (1/2 : ℝ) • term 0 p + (c/2) • term 0 (.cross .adj p) - (c/2) • term 1 p

def signals (c : ℝ) (p : Fin 7 → PairWord) :=
  term 1 (p 0) + first c (p 1) + term 0 (p 2) + term 0 (.cross .adj (p 3)) +
    first c (p 4) + first c (.cross .adj (p 5)) + last c (p 6)

def cost (M : Square 8) (p : Fin 7 → PairWord) :=
  ∑ i, ∑ j, M⁻¹ i j • term 0 ((p (WideCert.slot i)).cross (p (WideCert.slot j)))

def price (M : Square 8) (c : ℝ) (p : Fin 7 → PairWord) :=
  cost M p + (2 : ℝ) • signals c p

def adjusted (c γ u v : ℝ) :=
  (2 * γ) • first c .signed + u • term 0 (.cross .adj .signed) +
    (2 * v) • term 1 (.cross .adj .signed)

def exchange (i : Fin 4) :=
  term i (.cross .signed .adj) - term i (.basic (PairCert.harmonic 3))

def matrix (c : ℝ) (t : Tests) : Family := fun q =>
  ∑ r ∈ t.support, t r • basic c r.1 r.2 q

def test (w g : WideCert.Spec ℝ) (m : ℕ) (i : Fin 7) : PairWord :=
  .add (.basic (w.test m i)) (.scale (-1) (.mul .cube (.basic (PairCert.combo (g.l i) m))))

def blendTest (w g : WideCert.Spec ℝ) (m : ℕ) (i : Fin 7) : PairWord :=
  .add (.basic (w.test m i)) (.scale (-1) (.mul (.add .cube (.scale (1/4) .centered))
    (.basic (PairCert.combo (g.l i) m))))

end

end Paley.Higher.ProductPairs
