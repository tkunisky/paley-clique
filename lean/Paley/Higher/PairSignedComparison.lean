/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.PairWaveTerms

import Mathlib.Tactic

/-!
# A signed comparison with three inputs

The conclusion charges the signed coupling and the pair penalty to the drift
and the projection at the start of the line. It applies to every input vector.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.PairCert

open Paley.FreeProb Rows7To12ModelComparisonsPush
open Paley.Tree Paley.Tree.Cholesky SignedLines Finset
open scoped RealInnerProductSpace

noncomputable section

variable (ho : Rows6To23.OpenWordCancellationStmt)

structure Spec (R : Type) where
  c : R
  γ : R
  ρ : R
  a : R
  b : R
  d : R
  D : ℕ → Mat R 3
  T : ℕ → Mat R 3
  U : Mat R 3
  f : ℕ → R
  g : ℕ → R
  l : ℕ → R
  r : ℕ → R

namespace Spec

variable {R : Type} [CommRing R] (p : Spec R)

def mass : Mat R 2 := !![p.a, p.b; p.b, p.d]

def leading (m : ℕ) :=
  side m p.c (fun k => p.D k + p.T k) p.mass p.f p.g 0

def coupling (m : ℕ) (k : ℕ) := -side m p.c (constant p.U) 0 p.l p.r p.γ k

def charge (m : ℕ) := side m 0 p.T (p.ρ • (1 : Mat R 2)) 0 0 0

variable (w : Spec ℝ)

def pair : PairMetric := ⟨w.a, w.b, w.d⟩

def test (m : ℕ) : PairTest := ⟨w.pair, affine m w.f w.l, affine m w.g w.r⟩

structure Valid (m : ℕ) : Prop where
  count : 0 < m
  positive : w.pair.Positive
  aux : 0 ≤ w.ρ
  symm : ∀ k : Fin (m + 2), (w.leading m k).IsSymm ∧ (w.coupling m k).IsSymm ∧
    (w.charge m k).IsSymm
  pd : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
    (chebEval (m + 1) (fun k => w.charge m k) s).PosDef ∧
      (chain (chebEval (m + 1) (fun k => w.leading m k) s)
        (chebEval (m + 1) (fun k => w.coupling m k) s)
        (chebEval (m + 1) (fun k => w.charge m k) s)).PosDef

variable {w} {m : ℕ}

theorem leading_eval (w : Spec ℝ) (m : ℕ) (a : Axis) (x : Vec ho 3) (y : Vec ho 2) :
    lineSeries (d := m + 1) ho a (fun k => w.leading m k) 1 (pack x y) =
      weighted ho m a (fun k => w.D k + w.T k) 1 x + evalForm ho (metric w.pair) 1 y +
      leftTerms ho w.c a x (sideValue ho m a 1 w.f (x 0))
        (sideValue ho m a 1 (extra w.g 0) (x 0)) +
      2 * ⟪y 0, sideValue ho m a 1 w.f (x 0)⟫ + 2 * ⟪y 1, sideValue ho m a 1 w.g (x 0)⟫ := by
  rw [leading, side_eval ho _ _ _ (Commute.one_left _) (fun _ _ => rfl)]
  have he : w.mass = metric w.pair := rfl
  rw [he, leftTerms]
  ring

theorem coupling_eval (h : w.Valid m) (a : Axis) (x : Vec ho 3) (y : Vec ho 2) :
    -lineSeries (d := m + 1) ho a (fun k => w.coupling m k) (lineMean ho a) (pack x y) =
      -evalForm ho w.U (lineMean ho a) x +
      leftTerms ho w.c a x (sideValue ho m a (lineMean ho a) w.l (x 0))
        (sideValue ho m a (lineMean ho a) (extra w.r w.γ) (x 0)) +
      2 * ⟪y 0, sideValue ho m a (lineMean ho a) w.l (x 0)⟫ +
      2 * ⟪y 1, sideValue ho m a (lineMean ho a) w.r (x 0)⟫ := by
  unfold coupling
  rw [neg_series, neg_neg, side_eval ho _ _ _ (lineAdj_commutes ho a) (lineMean_symm ho a),
    weighted_one ho h.count, leftTerms, show evalForm ho 0 (lineMean ho a) y = 0 by simp [evalForm]]
  ring

theorem charge_eval (w : Spec ℝ) (m : ℕ) (a : Axis) (x : Vec ho 3) (y : Vec ho 2) :
    lineSeries (d := m + 1) ho a (fun k => w.charge m k) (offLine ho a) (pack x y) =
      weighted ho m a w.T (offLine ho a) x +
        evalForm ho (w.ρ • (1 : Square 2)) (offLine ho a) y := by
  have hc : Commute (offLine ho a) (lineAdj ho a) := by
    unfold lineAdj
    exact ((offLine_commutes ho ((along_iff a _).mpr (.inl rfl))).add_right
      (offLine_commutes ho ((along_iff a _).mpr (.inr rfl)))).smul_right _
  rw [charge, side_eval ho _ _ _ hc (offLine_symm ho a), extra_zero]
  simp only [zero_apply, inner_zero_right, mul_zero, add_zero, sub_zero]

theorem compare (h : w.Valid m) (a : Axis) (x : Vec ho 3) :
    evalForm ho w.U (lineMean ho a) x + price ho w.c a (w.test m) x +
      2 * w.γ * response ho w.c a .signed x ≤
    weighted ho m a w.D 1 x + weighted ho m a w.T (axisQ ho a) x := by
  let y := optimizer ho a (w.test m) (x 0)
  have hp := pencil_series (d := m + 1) ho (fun k => w.leading m k)
    (fun k => w.coupling m k) (fun k => w.charge m k) h.symm h.pd a (pack x y)
  rw [sub_eq_add_neg, sub_eq_add_neg, leading_eval, coupling_eval ho h, charge_eval] at hp
  have ht := terms_eq ho h.count w.c w.γ a x w.f w.g w.l w.r
  have he := minimize ho a (w := w.test m) h.positive (x 0)
  change evalForm ho (metric w.pair) 1 y +
    2 * ⟪y 0, (affine m w.f w.l).lineOp ho a (x 0)⟫ +
    2 * ⟪y 1, (affine m w.g w.r).lineOp ho a (x 0)⟫ =
    -⟪x 0, ((w.test m).m.cost (w.test m).f (w.test m).g).lineOp ho a (x 0)⟫ at he
  rw [affine_apply, affine_apply, inner_add_right, inner_add_right] at he
  rw [← weighted_split, price]
  have hf : (w.test m).f = affine m w.f w.l := rfl
  have hg : (w.test m).g = affine m w.g w.r := rfl
  rw [← hf, ← hg] at ht
  linarith only [he, ht, hp, discard ho a h.aux y]

end Spec

end

end Paley.Higher.PairCert
