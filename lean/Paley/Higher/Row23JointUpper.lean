/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisGapState
public import Paley.Higher.Row23LinkedUpper
public import Paley.Higher.VertexUpper

import Mathlib.Tactic

/-!
Transfer the full chart inequality to a prime clique sequence.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.RadialTree

open Paley.FreeProb Paley.Tree Paley.Tree.Cholesky
open scoped RealInnerProductSpace
open SignedLines (Color Axis Marks maskLetters rot frame edge edges edge_nf edges_nf frame_gap
  frames_separate frame_cover pull Along axis_stabilizer edge_stabilizer frame_mask Tracks Position
  Outward first second pairAxis along_iff along_pair first_ne axis_ext Label relabel relabel_along
  relabel_pair relabel_mul onLines axis axis_along axis_mul axis_surjective labels_card
  label_sum scalar_sum sum_branch sum_axis site sum_positions)
open SignedLines (mass mass_nil mass_cons mass_append mass_map mass_flat mass_filter mass_congr
  mass_perm mass_fin mass_range mass_add mass_scale mass_sum mass_comm Walk Cut cuts forward
  incoming keep Item Entry shade paint IdentityUnderLabels localList local_permute zig zig_map
  fromPair sum_triple)
open SignedLines (alternate_fix zig_on_line zig_back)
open ResidualTree (moves moves_invariant moves_reduced cell axisWord axisCut diagList axisList
  distanceCode lineCharges root_paths branch_paths axis_paths charge_paths charge)
open SignedLines (copies visible visible_two visible_three visible_four)
open FourAxis Finset
open Row13Tree (embed)
open SignedLines (colors flip01 flip_fix squareList)
open Paley.Arithmetic AppendixAAdmissible Row5PunctureAndRuleCombinatorics
open ChartToOpenPathComparison Row5DetAndAltOpenPaths
open Row12AndRows911BulkMomentsPush Rows9And11And12OutlierSectorBridge Row12IndependentMarkBridge
open Rows7To12FromOpenWordCascadePush (Represents)
open SignedLines (PairInput PairExpr rep_x rep_mul)
open SignedLines.PairInput (unit)
open ExchangeTree (Tests readAt term read_term)
open PairCert.Row23 WideCert.Row23
open Paley.Quartet Paley.Spectral
open CliqueFrameArithmeticBridge Row12TwoCopyOperatorBridge Row12FromOpenWordBridge
open FiveFaceCliqueBridge Row5SineDiagonalization
open Row12SpectralTailAndAnchorBridge TwoCopiesRowLimitBridge Row12DistinctTripleRepair
open SignedLines (testValue errorSize_limit)
open Filter Topology Matrix

noncomputable section

variable (ho : Rate)

def evaluated (seq : PrimeCliqueSeq) (k : ℕ) :=
  have : Fact (seq.p k).Prime := seq.prime k
  vertex.energyMean (seq.S k) + testValue seq extra k

include ho in
theorem joint_upper (seq : PrimeCliqueSeq) (hp : Tendsto seq.p atTop atTop)
    (hr : Tendsto (fun i => ((seq.S i).card : ℝ) / Real.sqrt (seq.p i : ℝ)) atTop (𝓝 c23)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, evaluated seq k ≤ ε := by
  have : ∀ k, Fact (seq.p k).Prime := seq.prime
  obtain ⟨hs,L,hL,he⟩ := ((plain_link ho).add (tests_link ho bill)).add
    ((gap_link ho).scale (-cubePay))
  have hf := combo_upper ho 1 vertex.terms hL hs
    (fun x => by rw [he]; exact linked_upper ho x) seq plan.positive hp hr
  have hd := (errorSize_limit.comp
    (tendsto_natCast_atTop_atTop.comp hp)).const_mul vertex.correctionFactor
  have hh := (gap_vanishes seq hp).const_mul cubePay
  rw [mul_zero] at hd hh
  have hu := hd.add hh
  rw [zero_add] at hu
  intro ε hε
  filter_upwards [hf _ (half_pos hε), hu.eventually (ge_mem_nhds (half_pos hε))] with k hk he'
  have hq := card_zmod_mod_four _ (seq.mod_four k)
  have herr := vertex.state_correction plan.bounded hq (seq.clique k) (seq.card_ge_five k)
  rw [ZMod.card] at herr
  simp only [testValue, map_add, map_smul, smul_eq_mul, neg_mul, vertex.state_combo hq,
    zero_add] at hk
  simp only [Function.comp_apply, testValue] at he'
  simp only [evaluated, extra, testValue, map_add]
  linarith only [herr, hk, he']

end

end Paley.Higher.RadialTree
