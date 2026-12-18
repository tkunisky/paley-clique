/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisProductComparison
import all Paley.FreeProb.Rows7To12FromOpenWordCascade
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import all Paley.Tree.FreeProductRealization
import all Paley.Tree.FreeProductProjection
import all Paley.Tree.CliqueStateFaces
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

import Mathlib.Tactic

/-!
Reflect the cubic nodes. The common charge is unchanged up to a permutation.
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

theorem scale_rev (i : Fin 4) : scale ℝ i.rev = scale ℝ i := by fin_cases i <;> rfl
def revBlocks : Equiv.Perm (Fin (4 * 12)) :=
  finProdFinEquiv.symm.trans ((Fin.revPerm.prodCongr (Equiv.refl _)).trans finProdFinEquiv)

theorem rev_index (i : Fin (4 * 12)) :
    (finProdFinEquiv (m := 4) (n := 12)).symm (revBlocks i) =
      (((finProdFinEquiv (m := 4) (n := 12)).symm i).1.rev,
        ((finProdFinEquiv (m := 4) (n := 12)).symm i).2) := by
  unfold revBlocks
  rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

theorem reflect (R : Grid) {A B C T : Square 12} {M : Fin 4 → Square 12}
    (h : Checks R A B (-C) T M) :
    Checks R A B C T (fun i => M i.rev) := by
  refine ⟨h.nonzero, ?_, fun i => h.toll _, ?_⟩
  · have e : ledger R.rule.w (scale ℝ) (fun i => M i.rev) T =
        (ledger R.rule.w (scale ℝ) M T).submatrix revBlocks revBlocks := by
      ext i j
      simp only [ledger, nodes, common, Matrix.sub_apply, Matrix.submatrix_apply,
        Matrix.of_apply, rev_index, R.mass_rev, scale_rev, Fin.rev_inj]
    rw [e]
    exact h.common.submatrix revBlocks.injective
  · intro i
    have e := h.chain i.rev
    rw [R.loc_rev, neg_smul, smul_neg, neg_neg] at e
    exact e

end

end Paley.Higher.FourAxis.ProductRule
