/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ProductPairFamily
public import Paley.Higher.FourAxisTransposes
public import Paley.Higher.FourAxisPairCharts
public import Paley.Higher.SixAxisLines
import all Paley.FreeProb.Rows7To12FromOpenWordCascade
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import all Paley.Tree.FreeProductRealization
import all Paley.Tree.FreeProductProjection
import all Paley.Tree.CliqueStateFaces
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import all Paley.FreeProb.Rows7To12ModelComparisons
import all Paley.FreeProb.Rows7To12UnconditionalComparison

import Mathlib.Tactic

/-!
On the positive mask, compression averages the two cubic multipliers.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.ProductPairs

open Paley.Arithmetic AppendixAAdmissible AppendixAL2
open MellinByConference.Curve.Convolution.Vertex
open MellinBlocks.Radial (Token Script project extent)
open Paley.FreeProb Row5PunctureAndRuleCombinatorics Row5DetAndAltOpenPaths Row5SineDiagonalization
open AmalgamatedCentering Row10AndRow7OpenWordBridge ChartToOpenPathComparison
open Rows6And8And10ChartBridge QuartetFreeMoments
open Rows9And11And12OutlierSectorBridge CliqueFrameArithmeticBridge
open Paley.Tree Paley.Quartet Filter Topology Matrix
open scoped RealInnerProductSpace Matrix
open AppendixACofactor MonodromyRecord Row5PureCovariantMarginalClosure
open Row5DetRuleAndCenterComplete
open scoped Matrix.Norms.Elementwise
open SignedLines (Color Axis Marks maskLetters rot frame edge edges edge_nf edges_nf frame_gap
  frames_separate frame_cover pull Along axis_stabilizer edge_stabilizer frame_mask Tracks Position
  Outward first second pairAxis along_iff along_pair first_ne axis_ext Label relabel relabel_along
  relabel_pair relabel_mul onLines axis axis_along axis_mul axis_surjective labels_card
  label_sum scalar_sum sum_branch sum_axis site sum_positions)
open FourAxis Finset
open Rows7To12FromOpenWordCascadePush (Represents)
open SignedLines (PairInput PairExpr evenLine oddLine selfPart)

noncomputable section

attribute [local instance] instPrime
open UniformSpace

variable (ho : Rate)

namespace PairWord

def base (p : PairWord) := p.eval (pairBase ho) (cubicMean ho) (FourAxis.squareMean ho)
def radialOp (a : Axis) (p : PairWord) :=
  p.eval (PairExpr.radialOp ho a) (cubeLine ho a) (squareLine ho a)

theorem compressed (x : Space ho) (hx : pairMaskOp ho x = x) :
    op ho cube.combo x = cubicMean ho x := by
  rw [combo, op_mul, op_mul, mul_apply_eq_comp, ← old, posMask_fixed ho hx,
    mul_apply_eq_comp, posMask_combo]
  change ((1/2 : ℝ) • (1 + pairMaskOp ho)) (otherCheb ho 1 0 x) = _
  rw [cubicMean, ← mask_cubic, _root_.smul_apply, _root_.add_apply, one_apply_eq_self,
    _root_.smul_apply, _root_.add_apply, mul_apply_eq_comp, mul_apply_eq_comp, hx]

theorem centered_compressed (x : Space ho) (hx : pairMaskOp ho x = x) :
    op ho centered.combo x = FourAxis.squareMean ho x := by
  rw [combo, op_mul, op_mul, mul_apply_eq_comp, ← old, posMask_fixed ho hx,
    mul_apply_eq_comp, posMask_combo]
  change ((1/2 : ℝ) • (1 + pairMaskOp ho)) (lastCheb ho 1 0 x) = _
  rw [FourAxis.squareMean, pairAverage, ← mask_last,
    _root_.smul_apply, _root_.add_apply, one_apply_eq_self,
    _root_.smul_apply, _root_.add_apply, mul_apply_eq_comp, mul_apply_eq_comp, hx]

theorem on_base (a : PairWord) (x : Space ho) (hx : pairMaskOp ho x = x) :
    op ho a.combo x = a.base ho x ∧ pairMaskOp ho (a.base ho x) = a.base ho x := by
  unfold base
  induction a generalizing x with
  | basic p => exact pair_on_base ho p x hx
  | cube =>
    refine ⟨compressed ho x hx, ?_⟩
    rw [eval, ← compressed ho x hx, combo, op_mul, op_mul, mul_apply_eq_comp, mul_apply_eq_comp]
    exact posMask_apply ho _
  | centered =>
    refine ⟨centered_compressed ho x hx, ?_⟩
    rw [eval, ← centered_compressed ho x hx, combo, op_mul, op_mul,
      mul_apply_eq_comp, mul_apply_eq_comp]
    exact posMask_apply ho _
  | scale r a ih =>
    rw [combo, op_scale, eval, _root_.smul_apply, _root_.smul_apply, (ih _ hx).1,
      map_smul, (ih _ hx).2]
    exact ⟨rfl,rfl⟩
  | add a b ha hb =>
    rw [combo, op_append, eval, _root_.add_apply, _root_.add_apply, (ha _ hx).1, (hb _ hx).1,
      map_add, (ha _ hx).2, (hb _ hx).2]
    exact ⟨rfl,rfl⟩
  | mul a b ha hb =>
    rw [combo, op_mul, eval, mul_apply_eq_comp, mul_apply_eq_comp, (hb _ hx).1]
    exact ha _ (hb _ hx).2

theorem line_frame (a : Axis) (p : PairWord) :
    FourAxis.reindex ho (frame a) (p.base ho) = p.radialOp ho a := by
  unfold base radialOp
  induction p with
  | basic q => exact pair_line_frame ho a q
  | cube => rfl
  | centered => rfl
  | scale r p ih =>
    rw [eval, eval, ← ih, FourAxis.reindex, FourAxis.reindex, mul_smul_comm, smul_mul_assoc]
  | add p q hp hq =>
    rw [eval, eval, ← hp, ← hq, FourAxis.reindex, FourAxis.reindex, FourAxis.reindex,
      mul_add, add_mul]
  | mul p q hp hq =>
    rw [eval, eval, ← hp, ← hq, FourAxis.reindex, FourAxis.reindex, FourAxis.reindex]
    simp only [← mul_assoc]
    rw [mul_assoc _ (shiftBy ho (detPathAdj _)) (shiftBy ho _), act_back, mul_one]

end PairWord

end

end Paley.Higher.ProductPairs
