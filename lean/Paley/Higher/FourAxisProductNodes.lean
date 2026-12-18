/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisProductContraction
import all Paley.FreeProb.Rows7To12FromOpenWordCascade
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import all Paley.Tree.FreeProductRealization
import all Paley.Tree.FreeProductProjection
import all Paley.Tree.CliqueStateFaces
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic

/-!
Two Lagrange bases for a Lobatto rule. Removing an endpoint lowers the degree by one.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.FourAxis.ProductRule

open Paley.Arithmetic AppendixAAdmissible AppendixAL2
open MellinByConference.Curve.Convolution.Vertex
open MellinBlocks.Radial (Token Script project extent)
open Paley.FreeProb Row5PunctureAndRuleCombinatorics Row5DetAndAltOpenPaths Row5SineDiagonalization
open AmalgamatedCentering Row10AndRow7OpenWordBridge ChartToOpenPathComparison
open Rows6And8And10ChartBridge QuartetFreeMoments
open Rows9And11And12OutlierSectorBridge CliqueFrameArithmeticBridge
open Paley.Tree Paley.Quartet Filter Topology Matrix
open scoped RealInnerProductSpace Matrix
open Cholesky Row13Tree Finset
open Polynomial hiding degree
open scoped Kronecker Matrix.Norms.Elementwise

noncomputable section

structure Rule (n : ℕ) where
  z : Fin n → ℝ
  w : Fin n → ℝ
  different : Function.Injective z
  weight : ∀ i, 0 < w i
  radius : ℝ
  rad_pos : 0 < radius
  operator : ∀ ho : Rate, Op ho
  symmetric : ∀ ho, SymOp (operator ho)
  bound : ∀ ho, ‖operator ho‖ ≤ radius
  commutes : ∀ ho, Commute (operator ho) (signedMean ho)
  support : ∀ i, z i ∈ Set.Icc (-radius) radius
  left : ∃ i, z i = -radius
  right : ∃ i, z i = radius
  moment : ∀ (ho : Rate) (x y : Space ho) (k : ℕ), k ≤ 2*n - 3 →
    ⟪oldProjection ho x, (operator ho ^ k) (oldProjection ho y)⟫ =
      (∑ i, w i * (z i)^k) * ⟪oldProjection ho x, oldProjection ho y⟫

namespace Rule

variable {n : ℕ} (r : Rule n)

def basis (i : Fin n) : ℝ[X] := Lagrange.basis univ r.z i

def edged (k i : Fin n) : ℝ[X] := Lagrange.basis (univ.erase k) r.z i

theorem sum_basis : ∑ i, r.basis i = 1 :=
  Lagrange.sum_basis r.different.injOn ⟨r.left.choose, mem_univ _⟩

theorem at_node (i j : Fin n) :
    (r.basis i).eval (r.z j) = if i = j then 1 else 0 := by
  split
  · subst j
    exact Lagrange.eval_basis_self r.different.injOn (mem_univ _)
  exact Lagrange.eval_basis_of_ne ‹_› (mem_univ _)

theorem edge_at_node {k i j : Fin n} (h : j ≠ k) :
    (r.edged k i).eval (r.z j) = if i = j then 1 else 0 := by
  split
  · subst i
    exact Lagrange.eval_basis_self r.different.injOn (mem_erase.mpr ⟨h, mem_univ _⟩)
  exact Lagrange.eval_basis_of_ne ‹_› (mem_erase.mpr ⟨h, mem_univ _⟩)

theorem degree_bound {k j : Fin n} (h : j ≠ k) (i : Fin n) :
    (r.basis i * r.edged k j).natDegree ≤ 2*n - 3 := by
  refine natDegree_mul_le.trans ?_
  rw [basis, edged, Lagrange.natDegree_basis r.different.injOn (mem_univ _),
    Lagrange.natDegree_basis r.different.injOn (mem_erase.mpr ⟨h, mem_univ _⟩),
    card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  omega

theorem eliminate {k : Fin n} {t : ℝ} (ht : t * r.z k = 1) {i : Fin n} (h : i ≠ k) :
    (1 - C t * Polynomial.X) * r.edged k i = C (1 - t * r.z i) * r.basis i := by
  have he : r.basis i = Lagrange.basisDivisor (r.z i) (r.z k) * r.edged k i := by
    unfold basis edged Lagrange.basis
    rw [← mul_prod_erase _ _ (mem_erase.mpr ⟨h.symm, mem_univ _⟩), erase_right_comm]
  have hl : (1 - t * r.z i) * (r.z i - r.z k)⁻¹ = -t := by
    rw [← div_eq_mul_inv, div_eq_iff (sub_ne_zero.mpr (r.different.ne h))]
    linarith
  rw [he, ← mul_assoc, Lagrange.basisDivisor, ← mul_assoc, ← map_mul, hl,
    mul_sub, ← map_mul, neg_mul, ht, map_neg, map_neg, map_one]
  ring

end Rule

end

end Paley.Higher.FourAxis.ProductRule
