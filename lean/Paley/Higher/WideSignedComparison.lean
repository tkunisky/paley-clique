/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.WideQuadraticCost

import Mathlib.Tactic

/-!
# A signed test on four inputs

The resulting bound keeps both mixed moments. A separate argument will
exchange their two anchors before applying the finite penalty.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.WideCert

open Paley.FreeProb Rows7To12ModelComparisonsPush
open Paley.Tree Paley.Tree.Cholesky SignedLines Finset
open scoped RealInnerProductSpace

noncomputable section

variable (ho : Rows6To23.OpenWordCancellationStmt)

open PairCert (Vec Mat mode mode_zero mode_one scalar sideValue affine
  offLine combo_op cut delta timesShift)

structure Spec (R : Type) where
  c : R
  γ : R
  u : R
  v : R
  ρ : R
  D : ℕ → Mat R 4
  T : ℕ → Mat R 4
  U : Mat R 4
  M : Mat R 8
  f : Fin 7 → ℕ → R
  l : Fin 7 → ℕ → R

namespace Spec

variable {R : Type} [Field R] (p : Spec R)

def leading (m : ℕ) := side m p.c (fun k => p.D k + p.T k) p.M p.f 0 0 0

def coupling (m : ℕ) (k : ℕ) :=
  -side m p.c (constant p.U) 0 p.l p.γ p.u p.v k

def charge (m : ℕ) := side m 0 p.T (p.ρ • (1 : Mat R 8)) 0 0 0 0

variable (w : Spec ℝ)

def test (m : ℕ) (i : Fin 7) := affine m (w.f i) (w.l i)

structure Valid (m : ℕ) : Prop where
  count : 0 < m
  positive : w.M.PosDef
  aux : 0 ≤ w.ρ
  symm : ∀ k : Fin (m + 2), (w.leading m k).IsSymm ∧ (w.coupling m k).IsSymm ∧
    (w.charge m k).IsSymm
  pd : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
    (chebEval (m + 1) (fun k => w.charge m k) s).PosDef ∧
    (chain (chebEval (m + 1) (fun k => w.leading m k) s)
      (chebEval (m + 1) (fun k => w.coupling m k) s)
      (chebEval (m + 1) (fun k => w.charge m k) s)).PosDef

def model (m : ℕ) (a : Axis) (z : Space ho) : Vec ho 7 :=
  fun i => (w.test m i).lineOp ho a z

def price (m : ℕ) (a : Axis) (x : Vec ho 4) :=
  invCost w.M (fun i => w.model ho m a (x 0) (slot i)) +
    2 * signals ho a w.c x (w.model ho m a (x 0))

variable {w} {m : ℕ}

theorem leading_eval (h : w.Valid m) (a : Axis) (x : Vec ho 4) (y : Vec ho 8) :
    lineSeries (d := m+1) ho a (fun k => w.leading m k) 1 (Fin.append x y) =
      weighted ho m a (fun k => w.D k + w.T k) 1 x + evalForm ho w.M 1 y -
      2 * signals ho a w.c x (images ho m a 1 w.f (x 0)) +
      2 * (∑ i, ⟪y i, images ho m a 1 w.f (x 0) (slot i)⟫) := by
  rw [leading, side_eval ho h.count a (Commute.one_left _) (fun _ _ => rfl)]
  simp only [adjustment, mul_zero, zero_mul, add_zero]

theorem coupling_eval (h : w.Valid m) (a : Axis) (x : Vec ho 4) (y : Vec ho 8) :
    -lineSeries (d := m+1) ho a (fun k => w.coupling m k) (lineMean ho a) (Fin.append x y) =
      -evalForm ho w.U (lineMean ho a) x -
      (2 * signals ho a w.c x (images ho m a (lineMean ho a) w.l (x 0)) +
        adjustment ho a w.c w.γ w.u w.v x (lineMean ho a (x 0))) +
      2 * (∑ i, ⟪y i, images ho m a (lineMean ho a) w.l (x 0) (slot i)⟫) := by
  unfold coupling
  rw [neg_series, neg_neg, side_eval ho h.count a (lineAdj_commutes ho a)
      (lineMean_symm ho a), weighted_one ho h.count,
    show evalForm ho 0 (lineMean ho a) y = 0 by simp [evalForm], add_zero]

theorem charge_eval (h : w.Valid m) (a : Axis) (x : Vec ho 4) (y : Vec ho 8) :
    lineSeries (d := m+1) ho a (fun k => w.charge m k) (offLine ho a) (Fin.append x y) =
      weighted ho m a w.T (offLine ho a) x +
        evalForm ho (w.ρ • (1 : Square 8)) (offLine ho a) y := by
  have hc : Commute (offLine ho a) (lineAdj ho a) := by
    unfold lineAdj
    exact ((PairCert.offLine_commutes ho ((along_iff a _).mpr (.inl rfl))).add_right
      (PairCert.offLine_commutes ho ((along_iff a _).mpr (.inr rfl)))).smul_right _
  rw [charge, side_eval ho h.count a hc (PairCert.offLine_symm ho a)]
  simp only [signals, adjustment, images, firstResponse, secondResponse, lastResponse,
    Pi.zero_apply, PairCert.zero_apply, inner_zero_right, sum_const_zero, zero_mul, mul_zero,
    add_zero, sub_zero]

theorem compare (h : w.Valid m) (a : Axis) (x : Vec ho 4) :
    evalForm ho w.U (lineMean ho a) x + w.price ho m a x +
      adjustment ho a w.c w.γ w.u w.v x (lineMean ho a (x 0)) ≤
    weighted ho m a w.D 1 x + weighted ho m a w.T (axisQ ho a) x := by
  let f := fun i => w.model ho m a (x 0) (slot i)
  let y := -mix w.M⁻¹ f
  have hp := pencil_series (d := m+1) ho (fun k => w.leading m k)
    (fun k => w.coupling m k) (fun k => w.charge m k) h.symm h.pd a (Fin.append x y)
  rw [sub_eq_add_neg, sub_eq_add_neg, leading_eval ho h, coupling_eval ho h, charge_eval ho h]
    at hp
  have he : evalForm ho w.M 1 y + 2 * (∑ i, ⟪y i, f i⟫) = -invCost w.M f :=
    optimize ho h.positive f
  have hf : w.model ho m a (x 0) =
      images ho m a 1 w.f (x 0) + images ho m a (lineMean ho a) w.l (x 0) := rfl
  simp only [f, hf, Pi.add_apply, inner_add_right, sum_add_distrib] at he
  rw [← weighted_split, price, hf, signals_add]
  simp only [Pi.add_apply]
  linarith only [hp, he, discard ho a h.aux y]

end Spec

end

end Paley.Higher.WideCert
