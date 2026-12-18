/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.QuarticWords

import Mathlib.Tactic

/-!
Chart representatives for the two quartics and the alternating cubic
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

open Paley.Arithmetic AppendixAAdmissible Row5PunctureAndRuleCombinatorics
open Row5DetAndAltOpenPaths Row5SineDiagonalization AmalgamatedCentering
open Rows7To12FromOpenWordCascadePush ChartToOpenPathComparison
open Rows9And11And12OutlierSectorBridge Row12SpectralTailAndAnchorBridge
open FiveFaceCliqueBridge Paley.Quartet Paley.Spectral QuartetFreeMoments
open Row12AndRows911BulkMomentsPush Row10AndRow7OpenWordBridge

def fieldAlt : Family := fun p =>
  (1/3 : ℝ) • ∑ a : Fin 3, symmetricDet (pairWord a a) p

def field4 (d : Fin 3 → Fin 3 → Fin 3) : Family := fun p =>
  (1/6 : ℝ) • ∑ a : Fin 3, ∑ b : Fin 3,
    if a = b then 0 else symmetricDet (quarticWord a (d a b) b) p

def contrastField : Family := fun p =>
  θ15 • fieldCubic p + j15 • field4 (fun a _ => a) p + l15 • field4 third p +
    (-(c15*j15+q15)) • fieldAlt p

theorem alt_link :
    Link ho fieldAlt (fun x => alternatingThree ho (chart ho x) (chart ho x)) := by
  simp_rw [alt_form ho _ ((chart_projection ho).idem _)]
  exact (Link.sum univ (fun a => symmetricDet_link ho (pairWord a a))).scale _

theorem four_link (d : Fin 3 → Fin 3 → Fin 3) :
    Link ho (field4 d) (fun x => 1/6 * ∑ a : Fin 3, ∑ b : Fin 3,
      if a = b then 0 else path4 ho (chart ho x) a (d a b) b) := by
  let E (a b : Fin 3) : Family := fun p =>
    if a = b then 0 else symmetricDet (quarticWord a (d a b) b) p
  let f (a b : Fin 3) (x : Space ho) :=
    if a = b then 0 else path4 ho (chart ho x) a (d a b) b
  have h (i j : Fin 3) : Link ho (E i j) (f i j) := by
    unfold E f
    split
    · exact Link.zero
    · exact symmetricDet_link ho _
  exact (Link.sum univ (B := fun i p => ∑ j, E i j p)
    (f := fun i x => ∑ j, f i j x) fun i => Link.sum univ (h i)).scale _

theorem contrast_link :
    Link ho contrastField (fun x => contrast ho (chart ho x) (chart ho x)) := by
  simp_rw [contrast, sub_eq_add_neg, ← neg_mul, near_form ho _ ((chart_projection ho).idem _),
    end_form ho _ ((chart_projection ho).idem _)]
  exact ((((cubic_link ho).scale θ15).add ((four_link ho (fun a _ => a)).scale j15)).add
    ((four_link ho third).scale l15)).add ((alt_link ho).scale _)

end

end Paley.Higher.ResidualTree
