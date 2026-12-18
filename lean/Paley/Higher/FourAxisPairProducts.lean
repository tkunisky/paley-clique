/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisSignedTails
public import Paley.Higher.FourAxisVertexCompression
public import Paley.Higher.SignedLineMoments
import all Paley.FreeProb.Rows7To12FromOpenWordCascade
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import all Paley.Tree.FreeProductRealization
import all Paley.Tree.FreeProductProjection
import all Paley.Tree.CliqueStateFaces
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import all Paley.FreeProb.Rows7To12ModelComparisons
import all Paley.FreeProb.Rows7To12UnconditionalComparison
import all Paley.Higher.SignedLineMoments
import all Paley.Arithmetic.Row5MellinCommutationCollapse
import Mathlib.Tactic

/-!
Multiplication of the two pairs of Chebyshev operators on a signed line.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.FourAxis

open Paley.Arithmetic AppendixAAdmissible AppendixAL2
open MellinByConference.Curve.Convolution.Vertex
open MellinBlocks.SquareAxis (Token Script project extent)
open Paley.FreeProb Row5PunctureAndRuleCombinatorics Row5DetAndAltOpenPaths Row5SineDiagonalization
open AmalgamatedCentering Row10AndRow7OpenWordBridge ChartToOpenPathComparison
open Rows6And8And10ChartBridge QuartetFreeMoments
open Rows9And11And12OutlierSectorBridge CliqueFrameArithmeticBridge
open Paley.Tree Paley.Quartet Filter Topology Matrix
open scoped RealInnerProductSpace Matrix
open AppendixACofactor MonodromyRecord Row5PureCovariantMarginalClosure
open Row5DetRuleAndCenterComplete
open scoped Matrix.Norms.Elementwise
open Row5MellinCommutationCollapsePush
open SignedLines (visits check_visits)

noncomputable section

attribute [local instance] instPrime
open UniformSpace

variable (ho : Rate)

theorem six_zero_op : sixCheb ho 0 0 0 0 0 0 = 1 := by
  rw [← path_id ho]
  apply op_eq ho (A := fun _ => 1) (R := 0) (S := 0)
  · intro n
    rw [ev_single, eval_singleton]
    exact Near.of_eq (six_zero (card_zmod_mod_four _ (good n))).symm
  · intro n
    rw [ev_single]
    exact Near.of_eq rfl

theorem six_op_bound (a b c d i j : ℕ) :
    ‖sixCheb ho a b c d i j‖ ≤ dimSix (((a,b),(c,d)),(i,j)) := by
  apply rep_bound
  intro n
  change Quartet.matOpNormLe (ev (single [.mellin a b c d i j]) n) _
  rw [ev_single, eval_singleton]
  exact six_bound (card_zmod_mod_four _ (good n)) _ _ _ _ _ _

def axial (p : Sextet) := sixCheb ho p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2.1 p.2.2

theorem six_fuse (p r : Sextet) :
    axial ho p * axial ho r = ∑ i ∈ fuseSix p r, axial ho i := by
  unfold axial sixCheb
  rw [← path_append]
  apply path_sum ho (R := 0)
  intro n
  dsimp only
  simp only [eval_append, eval_singleton]
  exact Near.of_eq (six_product (card_zmod_mod_four _ (good n)) p r)

theorem degrees_left_zero (a b : ℕ) : degrees (0,0) (a,b) = {(a,b)} := by simp [degrees, couple]
theorem degrees_right_zero (a b : ℕ) : degrees (a,b) (0,0) = {(a,b)} := by simp [degrees, couple]

theorem joint_zero : jointCheb ho 0 0 0 0 = 1 := six_zero_op ho

theorem joint_bound (a b c d : ℕ) :
    ‖jointCheb ho a b c d‖ ≤ ((a : ℝ)+1) * (b+1) * (((c : ℝ)+1) * (d+1)) := by
  simpa [dimSix, dim, dimPair] using! six_op_bound ho a b c d 0 0

theorem joint_fuse (p r : Quad) :
    jointCheb ho p.1.1 p.1.2 p.2.1 p.2.2 * jointCheb ho r.1.1 r.1.2 r.2.1 r.2.2 =
      ∑ i ∈ fuseSet p r, jointCheb ho i.1.1 i.1.2 i.2.1 i.2.2 := by
  simpa only [fuseSix, Finset.sum_product, degrees_left_zero, Finset.sum_singleton]
    using! six_fuse ho (p,(0,0)) (r,(0,0))

def otherCheb (a b : ℕ) := jointCheb ho 0 0 a b

theorem joint_left (a b c d : ℕ) :
    signedCheb ho a b * otherCheb ho c d = jointCheb ho a b c d := by
  simpa only [fuseSet, Finset.sum_product, degrees_left_zero, degrees_right_zero,
    Finset.sum_singleton] using! joint_fuse ho ((a,b),(0,0)) ((0,0),(c,d))

theorem joint_right (a b c d : ℕ) :
    otherCheb ho c d * signedCheb ho a b = jointCheb ho a b c d := by
  simpa only [fuseSet, Finset.sum_product, degrees_left_zero, degrees_right_zero,
    Finset.sum_singleton] using! joint_fuse ho ((0,0),(c,d)) ((a,b),(0,0))

def pairOp (j : Bool) (a b : ℕ) : Op ho :=
  if j then otherCheb ho a b else signedCheb ho a b

theorem pair_zero (j : Bool) : pairOp ho j 0 0 = 1 := by cases j <;> exact joint_zero ho

theorem pair_symm (j : Bool) (a b : ℕ) : SymOp (pairOp ho j a b) := by
  cases j
  · exact jointCheb_symm ho a b 0 0
  exact jointCheb_symm ho 0 0 a b

theorem pair_bound (j : Bool) (a b : ℕ) : ‖pairOp ho j a b‖ ≤ ((a : ℝ)+1) * (b+1) := by
  cases j
  · simpa [pairOp, signedCheb] using joint_bound ho a b 0 0
  simpa [pairOp, otherCheb] using joint_bound ho 0 0 a b

theorem pair_fuse (j : Bool) (p r : Pair) :
    pairOp ho j p.1 p.2 * pairOp ho j r.1 r.2 =
      ∑ i ∈ degrees p r, pairOp ho j i.1 i.2 := by
  cases j
  · simpa only [fuseSet, Finset.sum_product, degrees_left_zero,
      Finset.sum_singleton] using! joint_fuse ho (p,(0,0)) (r,(0,0))
  simpa only [fuseSet, Finset.sum_product, degrees_left_zero,
    Finset.sum_singleton] using! joint_fuse ho ((0,0),p) ((0,0),r)

end

end Paley.Higher.FourAxis
