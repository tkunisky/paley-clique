/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisStabilizer
import all Paley.Arithmetic.Row5MellinCommutationCollapse
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import all Paley.FreeProb.Rows7To12FromOpenWordCascade
import Mathlib.Tactic

/-!
Encode either kind of insertion with six degrees and one bit.
Only the first degree is active for an ordinary letter.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.FourAxis

open Paley.Arithmetic AppendixAAdmissible AppendixAL2 AppendixAMellinStep
open MellinByConference.Curve.Convolution MellinBlocks
open MellinByConference.Curve.Convolution.Vertex
open SquareAxis (Token Script project extent)
open Paley.FreeProb Row5PureCovariantMarginalClosure
open Row5MellinCommutationCollapsePush Row5CycleWitnessAndBalancedCovClosure
open Row5PunctureAndRuleCombinatorics Row5DetRuleAndCenterComplete
open Row5RuleAndCenterClosing Row5DetAndAltOpenPaths Row5SineDiagonalization
open AmalgamatedCentering NonRetainedDetSheafPush TwistedNonRetainedClosing
open Finset Polynomial.Chebyshev
open scoped Matrix

noncomputable section

def atom (o : Bool) (p : Sextet) : Token :=
  if o then .ordinary (p.1.1.1 + 1) else
    .mellin p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2.1 p.2.2

def fits (o : Bool) (p : Sextet) := o = true → restSix p = 0

theorem dim_ord {p : Sextet} (h : fits true p) : dimSix p = (p.1.1.1:ℝ) + 1 := by
  have ht := h rfl
  unfold restSix at ht
  simp [dimSix, dim, dimPair, show p.1.1.2 = 0 by omega,
      show p.1.2.1 = 0 by omega, show p.1.2.2 = 0 by omega,
      show p.2.1 = 0 by omega,
    show p.2.2 = 0 by omega]

theorem atom_dim {o : Bool} {p : Sextet} (h : fits o p) :
    tokenWeight (atom o p) = dimSix p := by
  cases o
  · rfl
  · simp [tokenWeight, atom, dim_ord h]

theorem atom_cost {o : Bool} {p : Sextet} (h : fits o p) :
    cost (atom o p) = degreeSix p + 9 := by
  cases o
  · rfl
  · have ht := h rfl
    unfold restSix at ht
    simp only [atom, ite_true, cost, degreeSix, degree]
    omega

theorem fuse {o : Bool} {p r : Sextet} (hp : fits o p) (hr : fits o r)
    {F : Type} [Field F] [Fintype F] [DecidableEq F] (hq : Fintype.card F % 4 = 1) :
    QuartetSquare.matrix hq (atom o p) * QuartetSquare.matrix hq (atom o r) =
      ∑ s ∈ fuseSix p r, QuartetSquare.matrix hq (atom o s) := by
  cases o
  · exact six_product hq _ _
  · rw [fuseSix, sum_product, fuseSet, sum_product]
    simp_rw [sum_pair]
    have ht := hp rfl
    have hu := hr rfl
    unfold restSix at ht hu
    ext x y
    simp only [show p.1.1.2 = 0 by omega,
      show p.1.2.1 = 0 by omega, show p.1.2.2 = 0 by omega,
      show p.2.1 = 0 by omega, show p.2.2 = 0 by omega,
      show r.1.1.2 = 0 by omega,
      show r.1.2.1 = 0 by omega, show r.1.2.2 = 0 by omega,
      show r.2.1 = 0 by omega, show r.2.2 = 0 by omega, min_self,
      zero_add, sum_range_one, atom, ite_true,
      QuartetSquare.matrix, ordinaryOp, Matrix.diagonal_mul_diagonal, Matrix.sum_apply,
      Matrix.diagonal_apply, Nat.add_sub_cancel]
    split_ifs
    · rw [← Polynomial.eval_mul, chebyshevU_mul_eq_sum, Polynomial.eval_finsetSum]
    · simp

def retained (o : Bool) (g : List DetLetter) : Prop :=
  if o then inMaskPermGap g else inPairStabGap g

theorem slide {o : Bool} {g : List DetLetter} (hg : retained o g)
    {q : Sextet} (hq : fits o q) :
    ∃ (r : Sextet) (f : List DetLetter), fits o r ∧ dimSix r = dimSix q ∧
      degreeSix r = degreeSix q ∧ f.length ≤ g.length + 7 ∧
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (h : Fintype.card F % 4 = 1),
        Near (QuartetSquare.eval h (ds g) * QuartetSquare.matrix h (atom o q))
          (QuartetSquare.matrix h (atom o r) * QuartetSquare.eval h (ds f))
          (debt g * dimSix q) := by
  cases o
  · obtain ⟨r, hd, he, hh⟩ := slide_mel g hg q
    exact ⟨r, g, by simp [fits], hd, he, by omega, hh⟩
  · obtain ⟨f, hf, hh⟩ := Rows7To12FromOpenWordCascadePush.slide_ord g hg q.1.1.1
    refine ⟨q, f, hq, rfl, rfl, hf, fun F _ _ _ h => ?_⟩
    rw [eval_ds, eval_ds, dim_ord hq]
    exact hh F h

def Branch (w : Script) (S : Finset Sextet) (u : Sextet → Script) : Prop :=
  (∀ i ∈ S, size (u i) < size w) ∧ (∑ i ∈ S, weight (u i)) = weight w ∧
    ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (h : Fintype.card F % 4 = 1),
      Near (QuartetSquare.eval h w) (∑ i ∈ S, QuartetSquare.eval h (u i))
        (48 * 3 ^ size w * weight w)

def Splits (w : Script) : Prop := ∃ S u, Branch w S u

end

end Paley.Higher.FourAxis
