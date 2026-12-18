/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.VertexPairInputs

import Mathlib.Tactic

/-!
The quadratic and linear pair expressions on the three inputs
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.VertexTest

open Paley.FreeProb Rows7To12ModelComparisonsPush
open Paley.Tree SignedLines
open Row13Tree (embed)
open scoped RealInnerProductSpace

noncomputable section

variable (d : VertexTest) (ho : Rows6To23.OpenWordCancellationStmt)

open PairInput Finset

def inputs (x : Space ho) : Fin 3 → Space ho :=
  ![d.weighted ho x 0, d.weighted ho x 1, meanStep ho (d.weighted ho x 0)]

theorem response_link (g : PairExpr) :
    Link ho (g.response d.c) (fun x =>
      (∑ a, PairCert.response ho d.c a g (d.inputs ho x)) / 6) := by
  have h := ((test_link ho d.c g PairInput.step).scale 2).add
    ((test_link ho d.c (g.subtractor d.c) unit).scale (-1))
  simp only [d.step_input, d.unit_input, neg_one_smul, ← sub_eq_add_neg] at h
  obtain ⟨hs,L,hr,he⟩ := h
  refine ⟨hs,L,hr,fun x => ?_⟩
  rw [he]
  have hz : d.inputs ho x 0 = chart ho x := d.weighted_zero ho x
  have hf : d.inputs ho x 2 = meanStep ho (d.weighted ho x 0) := rfl
  simp only [PairCert.response, sum_sub_distrib, ← mul_sum, hz, hf, d.weighted_zero]
  ring

theorem price_link (w : PairTest) :
    Link ho (w.matrix d.c) (fun x =>
      (∑ a, PairCert.price ho d.c a w (d.inputs ho x)) / 6) := by
  have h := ((test_link ho d.c (w.m.cost w.f w.g) unit).add
    ((test_link ho d.c w.f weight).scale 2)).add ((d.response_link ho w.g).scale 2)
  simp only [d.weight_input, d.unit_input] at h
  obtain ⟨hs,L,hr,he⟩ := h
  refine ⟨hs,L,hr,fun x => ?_⟩
  rw [he]
  have hz : d.inputs ho x 0 = chart ho x := d.weighted_zero ho x
  have hf : d.inputs ho x 1 = d.weighted ho x 1 := rfl
  simp only [PairCert.price, sum_add_distrib, ← mul_sum, hz, hf, d.weighted_zero]
  ring

end

end Paley.Higher.VertexTest
