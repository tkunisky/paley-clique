/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisProductLedger
import all Paley.FreeProb.Rows7To12FromOpenWordCascade
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import all Paley.Tree.FreeProductRealization
import all Paley.Tree.FreeProductProjection
import all Paley.Tree.CliqueStateFaces
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import all Paley.Higher.LobattoQuadratureBound
import Mathlib.Tactic

/-!
Join independent ten-node estimates with the common block inequality.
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

namespace Rule

variable {n : ℕ} (r : Rule n) (ho : Rate)

local notation "P" => oldProjection ho
local notation "Y" => cubicMean ho
local notation "S" => signedMean ho
local notation "J" => aeval (cubicMean ho)
local notation "V" => Space ho

local notation "L" => diagAct (k := 12) (lineAway ho)
local notation "W" => Column 12 (Space ho)

structure Test (w z u : Fin n → ℝ) (A B C T : Square 12) (M : Fin n → Square 12) :
    Prop where
  nonzero : ∀ i, u i ≠ 0
  common : (ledger w u M T).PosDef
  toll : ∀ i, (M i).PosDef
  chain : ∀ i, (WideCert.chain (A + z i • C) B (M i)).PosDef

theorem nodal {T : Square 12} (x : W) :
    ⟪L x,matrixLift T (L x)⟫ = ⟪x,matrixLift T (L x)⟫ := by
  rw [diagAct_symm (lineAway_proj ho).symm, matrixLift_comm, diagAct_idem (lineAway_proj ho)]

theorem nodal_sum (x : W) :
    blend r.w (fun i => L (diagAct (r.sample ho i) x)) = L x := by
  ext j
  change (∑ i, r.w i • lineAway ho (r.sample ho i (x j))) = lineAway ho (x j)
  simp_rw [← map_smul (lineAway ho)]
  rw [← map_sum, sample_sum, line_oldProjection]

theorem test_bound {z u : Fin n → ℝ} {A B C T : Square 12} {M : Fin n → Square 12}
    (h : Test r.w z u A B C T M) (x : W) :
    ⟪x,matrixLift T (L x)⟫ ≤
      ∑ i, r.w i * score ho (A + z i • C) B (diagAct (r.sample ho i) x) := by
  have he := amplify r.w u (fun i => (r.weight i).ne') h.nonzero h.common
    (fun i => L (diagAct (r.sample ho i) x))
  rw [nodal_sum, nodal] at he
  apply he.trans
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (r.weight i).le
  rw [nodal]
  exact chain_bound ho (h.toll i) (h.chain i) _

theorem Test.endpoint {w z u : Fin n → ℝ} {A B C T : Square 12} {M : Fin n → Square 12}
    (h : Test w z u A B C T M) (i : Fin n) :
    (A + z i • C - (2 : ℝ) • B).PosDef ∧
      (A + z i • C + (2 : ℝ) • B).PosDef := by
  have hnode := posDef_at_lobatto_node (lobattoOperator_isHermitian 10)
    (WideCert.corner (h.toll i) (h.chain i)).1
  obtain ⟨a,ha⟩ := lobatto_endpoints.1
  obtain ⟨b,hb⟩ := lobatto_endpoints.2
  have hp := hnode a
  have hm := hnode b
  rw [ha, neg_smul, sub_neg_eq_add] at hp
  rw [hb] at hm
  exact ⟨hm,hp⟩

end Rule

end

end Paley.Higher.FourAxis.ProductRule
