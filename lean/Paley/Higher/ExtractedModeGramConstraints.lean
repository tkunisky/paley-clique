/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.LowMidHighConcreteEnvelope

/-! # Exact chart coordinates and joint truncated moment constraints -/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.Higher.FinalExtractedModeGramConstraintsPush

open Paley.Higher.FinalLowMidHighConcreteEnvelopePush

open Paley.Higher.FinalCliqueBilinearTransferBridge

open Paley.Higher.FinalStaticChartPolyWordMaximization
open Paley.Higher.FinalChartOpenWordBridge
open Filter Finset Matrix Topology
open Paley.Spectral Paley.Tree Paley.Higher.Exterior
open Paley.Higher.FinalChebyshevChartTraceBridge
open Paley.Higher.FinalReducedSourceOpenWordBridge
open Paley.Higher.FinalHigherExteriorCoordsConstruction
open Paley.Higher.FinalCliqueFiniteFieldChartConstruction
open Paley.Higher.FinalFiniteFieldSpectralLimitBridge
open Paley.Higher.FinalStrictCompactnessRepair
open Paley.Higher.FinalOpenPathChartBridge
open Paley.Higher.FinalChartCoreAndRoundingBridge
open Paley.Higher.FinalBoxBoundsAndExteriorReduction
open Paley.Higher.FinalConcreteBoxes Paley.Higher.FinalExteriorDischarge
open Paley.Higher.FinalResidualBridge Paley.Higher.FinalSlotIdentification
open Paley.Higher.FinalCliqueChartBridge Paley.Higher.FinalAssembly
open Paley.Higher.FiniteFieldAnova Paley.Higher.SignedChainBridge
open Paley.FreeProb Paley.FreeProb.FiveFaceCliqueBridge
open Paley.FreeProb.AmalgamatedCentering
open Paley.FreeProb.ChartToOpenPathComparison
open Paley.FreeProb.Row10AndRow7OpenWordBridge
open Paley.FreeProb.Row12IndependentMarkBridge
open Paley.FreeProb.Row12SpectralTailAndAnchorBridge
open Paley.FreeProb.CliqueFrameArithmeticBridge
open Paley.Arithmetic.AppendixAAdmissible
open scoped BigOperators Polynomial

variable {a : Replay} {H : ℝ} {p : Mega9OuterParams}
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

variable (tr : StrictConvergentPrimeCliqueTraces a H)
variable (I : ChebMat 4) (D : ChebMat 3) (E : ChebMat 5)

abbrev Modes (d : ℕ) := ℕ → Fin d → Fin d → ℝ

/-- Independent coordinates, including the four already charged to the static budget. -/
def known (Q : Modes 4) (V : Modes 3) (W : Modes 5) : Fin 11 → ℝ :=
  ![Q 0 0 0, Q 0 0 1, Q 0 0 2, Q 1 0 0, Q 1 0 1, Q 2 0 0, W 0 0 1, W 1 0 0,
    Q 0 1 1, V 0 0 0, W 0 0 0]

def targets : Fin 11 → ℝ :=
  let c := (a.q.c : ℝ)
  ![1, tr.m 1 / c, tr.m 56 + 2 * tr.m 1 + c ^ 2 - 1, c + tr.m 1 / c,
    tr.m 2 + tr.m 1, tr.m 56 + 2 * tr.m 1 + c ^ 2 - 1,
    (1 - c ^ 2) / 4 * (tr.m 1 / c) + 3 * c / 4 * tr.m 2, tr.m 57,
    (tr.m 2 + 3 * tr.m 8) / 4, 3 * (tr.m 2 - tr.m 8) / 4,
    (1 - c ^ 2 + 3 * tr.m 1) / 4]

def observed (k : ℕ) : Fin 11 → ℝ :=
  have : Fact (tr.seq.p k).Prime := tr.seq.prime k
  known (quartetChebMode (tr.seq.S k) a.q.c) (deviationChebMode (tr.seq.S k) a.q.c)
    (extChebMode (tr.seq.S k) a.q.c)

theorem observed_tendsto : Tendsto (observed tr) atTop (𝓝 (targets tr)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  fin_cases i
  · exact quartet_constant_tendsto tr
  · exact quartet_centered_tendsto tr
  · exact quartet_quadratic_tendsto tr
  · exact quartet_one_tendsto tr
  · exact quartet_linear_cross_tendsto tr
  · exact quartet_two_tendsto tr
  · exact exterior_centered_tendsto tr
  · exact extChebMode_one_zero_zero_tendsto tr
  · exact quartet_diagonal_tendsto tr
  · exact deviation_diagonal_tendsto tr
  · exact extChebMode_zero_zero_zero_tendsto tr

theorem transpose_tendsto :
    Tendsto (fun k =>
      have : Fact (tr.seq.p k).Prime := tr.seq.prime k
      known (fun m i j => quartetChebMode (tr.seq.S k) a.q.c m j i)
        (deviationChebMode (tr.seq.S k) a.q.c)
        (fun m i j => extChebMode (tr.seq.S k) a.q.c m j i)) atTop (𝓝 (targets tr)) := by
  refine (observed_tendsto tr).congr fun k => ?_
  have : Fact (tr.seq.p k).Prime := tr.seq.prime k
  unfold observed
  apply congrArg₂ (fun q w => known q (deviationChebMode (tr.seq.S k) a.q.c) w)
  · exact funext fun m => funext fun i => funext fun j => quartet_symm _ _ m i j
  · exact funext fun m => funext fun i => funext fun j => extChebMode_symm _ _ m i j

def price (I : ChebMat 4) (E : ChebMat 5) (x : Fin 11 → ℝ) : ℝ :=
  (I.coeff 0 0 1 + I.coeff 0 1 0) * x 1 +
  (I.coeff 0 0 2 + I.coeff 0 2 0) * x 2 +
  (if 1 ≤ I.deg then I.coeff 1 0 0 else 0) * x 3 +
  (if 1 ≤ I.deg then I.coeff 1 0 1 + I.coeff 1 1 0 else 0) * x 4 +
  (if 2 ≤ I.deg then I.coeff 2 0 0 else 0) * x 5 +
  (E.coeff 0 0 1 + E.coeff 0 1 0) * x 6 +
  (if 1 ≤ E.deg then E.coeff 1 0 0 else 0) * x 7

def extractedModeLimit (a : Replay) (_p : Mega9OuterParams)
    (tr : StrictConvergentPrimeCliqueTraces a H) (I : ChebMat 4) (_D : ChebMat 3)
    (E : ChebMat 5) : ℝ := price I E (targets tr)

/-- The identity trace correction travels with its degree-one entry. -/
def extractedModeFinite (I : ChebMat 4) (_D : ChebMat 3) (E : ChebMat 5)
    (S : Finset (Option K)) (c : ℝ) : ℝ :=
  price I E (known (quartetChebMode S c) (deviationChebMode S c) (extChebMode S c)) -
    (tracePart K I - I.coeff 0 0 0)

theorem extractedModeFinite_tendsto (p : Mega9OuterParams) :
    Tendsto (fun k =>
      have : Fact (tr.seq.p k).Prime := tr.seq.prime k
      extractedModeFinite I D E (tr.seq.S k) a.q.c)
      atTop (𝓝 (extractedModeLimit a p tr I D E)) := by
  have hc : Continuous (price I E) := by unfold price; fun_prop
  have h := (hc.continuousAt.tendsto.comp (observed_tendsto tr)).sub
    ((tracePart_tendsto tr I).sub_const (I.coeff 0 0 0))
  rw [sub_self, sub_zero] at h
  exact h

def remaining (Q : Modes 4) (V : Modes 3) (W : Modes 5) : ℝ :=
  contract I Q + contract D V + contract E W -
    (I.coeff 0 0 0 * Q 0 0 0 + I.coeff 0 1 1 * Q 0 1 1 +
      D.coeff 0 0 0 * V 0 0 0 + E.coeff 0 0 0 * W 0 0 0) -
    price I E (known Q V W)

def extractedBilinearTail (S : Finset (Option K)) (c : ℝ) : ℝ :=
  remaining I D E (quartetChebMode S c) (deviationChebMode S c) (extChebMode S c)

theorem tail_split (S : Finset (Option K)) (c : ℝ) :
    cliqueFrameBilinearTail I D E S c =
      extractedModeFinite I D E S c + extractedBilinearTail I D E S c := by
  unfold extractedBilinearTail remaining extractedModeFinite
  rw [contract_split, contract_split, contract_split]
  simp only [cliqueFrameBilinearTail, otherGram, liftedGram_eq, tracePart, degreeCost,
    quartetChebMode, deviationChebMode, extChebMode]
  ring

def tripleGram (S : Finset (Option K)) (c : ℝ) (i j : Fin 3) : ℝ :=
  ∑ q : quartetIndex S, quartetWeight S q *
    (quadZ₁ (cliqueTripleVec S c) q i * quadZ₁ (cliqueTripleVec S c) q j)

theorem pythagorean {S : Finset (Option K)} (hs : 4 ≤ S.card) (c : ℝ) (i j : Fin 3) :
    quartetChebMode S c 0 i.succ j.succ + deviationChebMode S c 0 i j =
      tripleGram S c i j := by
  rw [quartetChebMode_zero_add_deviationChebMode_zero_eq hs, ← sum_quartet_of_triple hs
    (fun x y z => cliqueTripleVec S c x y z i * cliqueTripleVec S c x y z j)]
  rfl

theorem lagrange {S : Finset (Option K)} (hs : 4 ≤ S.card) (c : ℝ) (i j : Fin 3) :
    tripleGram S c i j = ∑ q : quartetIndex S, quartetWeight S q *
      (vertexPolyVec c (quartetVal q) i * quadZ₁ (cliqueTripleVec S c) q j) := by
  have h := sum_quartet_lagrange_eq_zero hs c i j.succ
  have lift (v : Fin 3 → ℝ) : mega9Lift v j.succ = v j := by fin_cases j <;> rfl
  simp only [lift, mul_sub, sub_mul, sum_sub_distrib, mul_assoc] at h
  exact (sub_eq_zero.mp h).symm

def mixed (c : ℝ) (Q : Modes 4) (i j : Fin 3) : ℝ :=
  Q (i.val + 1) 0 j.succ - (if i = 0 then c else 0) * Q 0 0 j.succ

theorem gram_mixed {S : Finset (Option K)} (hs : 4 ≤ S.card) (c : ℝ) (i j : Fin 3) :
    tripleGram S c i j = mixed c (quartetChebMode S c) i j := by
  have h (m : ℕ) : quartetChebMode S c m 0 j.succ =
      ∑ q : quartetIndex S, quartetWeight S q *
        (chebUHalf m (quartetVal q) * quadZ₁ (cliqueTripleVec S c) q j) := by
    rw [quartetChebMode_zero_succ_eq_tripleAvg hs, ← sum_quartet_val_mul_triple hs
      (chebUHalf m) (fun x y z => cliqueTripleVec S c x y z j)]
    rfl
  rw [lagrange hs, mixed, h, h, Finset.mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun q _ => ?_
  fin_cases i <;> norm_num [vertexPolyVec, chebUHalf_zero, chebUHalf_one, chebUHalf_two,
    chebUHalf_three]
  ring

abbrev Block (L d : ℕ) := Matrix (Fin (L + 1) × Fin d) (Fin (L + 1) × Fin d) ℝ

abbrev PairBlock (L d : ℕ) := Block L d × Block L d

variable {L d : ℕ} {ι : Type} [Fintype ι]

def atom (L : ℕ) (t : ℝ) (u : Fin d → ℝ) : PairBlock L d :=
  let v : Fin (L + 1) × Fin d → ℝ := fun r => chebUHalf r.1.val t * u r.2
  let B := vecMulVec v (star v)
  (B, (4 - t ^ 2) • B)

/-- The span imposes all linear identities between products of the test polynomials
and their localizations, with no positivity assumption on the expansion coefficients. -/
def feasible (B : PairBlock L d) : Prop :=
  B ∈ Submodule.span ℝ (Set.range fun x : ℝ × (Fin d → ℝ) => atom L x.1 x.2) ∧
    B.1.PosSemidef ∧ B.2.PosSemidef

def momentPair (L : ℕ) (w t : ι → ℝ) (v : ι → Fin d → ℝ) : PairBlock L d :=
  ∑ x, w x • atom L (t x) (v x)

theorem momentPair_feasible (L : ℕ) {w t : ι → ℝ} (v : ι → Fin d → ℝ)
    (hw : ∀ x, 0 ≤ w x) (ht : ∀ x, t x ∈ Set.Icc (-2 : ℝ) 2) :
    feasible (momentPair L w t v) := by
  have pos (x : ι) : (atom L (t x) (v x)).1.PosSemidef :=
    posSemidef_vecMulVec_self_star _
  unfold feasible momentPair
  refine ⟨Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ ?_, ?_, ?_⟩
  · exact Submodule.subset_span ⟨(t x, v x), rfl⟩
  · rw [Prod.fst_sum]
    exact posSemidef_sum _ fun x _ => (pos x).smul (hw x)
  · rw [Prod.snd_sum]
    refine posSemidef_sum _ fun x _ => ((pos x).smul ?_).smul (hw x)
    have hx := ht x
    change 0 ≤ 4 - t x ^ 2
    nlinarith [hx.1, hx.2]

theorem feasible_limit {B : ℕ → PairBlock L d} {b : PairBlock L d}
    (h : ∀ k, feasible (B k)) (hb : Tendsto B atTop (𝓝 b)) : feasible b := by
  unfold feasible
  exact ⟨Submodule.isClosed_of_finiteDimensional _ |>.mem_of_tendsto hb
      (Eventually.of_forall fun k => (h k).1),
    isClosed_setOfPred_posSemidef.mem_of_tendsto hb.fst_nhds
      (Eventually.of_forall fun k => (h k).2.1),
    isClosed_setOfPred_posSemidef.mem_of_tendsto hb.snd_nhds
      (Eventually.of_forall fun k => (h k).2.2)⟩

def readMode (B : PairBlock L d) : Modes d :=
  fun m i j => if h : m ≤ L then B.1 (0, i) (⟨m, by omega⟩, j) else 0

theorem read_momentPair (w t : ι → ℝ) (v : ι → Fin d → ℝ) {m : ℕ} (hm : m ≤ L)
    (i j : Fin d) :
    readMode (momentPair L w t v) m i j =
      ∑ x, w x * (chebUHalf m (t x) * v x i * v x j) := by
  simp only [readMode, dite_eq_left hm, momentPair, Prod.fst_sum, Matrix.sum_apply]
  refine sum_congr rfl fun x _ => ?_
  simp [atom, vecMulVec_apply, chebUHalf_zero, mul_left_comm, mul_comm]

def Represents (B : PairBlock L d) (Q : Modes d) : Prop :=
  ∀ m ≤ L, readMode B m = Q m

/-- Both matrices use the same transformed vectors, even at repeated exterior marks. -/
theorem finite_psd {q : ℕ} [Fact q.Prime] (hp : q % 4 = 1)
    (S : Finset (Option (ZMod q))) (c : ℝ) (L : ℕ) :
    feasible (momentPair L (quartetWeight S) quartetVal
      (fun x => mega9Lift (quadY (cliqueTripleVec S c) x))) ∧
    feasible (momentPair L (quartetWeight S) quartetVal (quadD (cliqueTripleVec S c))) ∧
    feasible (momentPair L (extWeight S) extVal (cliqueExtVec S c)) :=
  ⟨momentPair_feasible L _ (quartetWeight_nonneg S) (quartetVal_mem_Icc hp),
    momentPair_feasible L _ (quartetWeight_nonneg S) (quartetVal_mem_Icc hp),
    momentPair_feasible L _ (extWeight_nonneg S) (extVal_mem_Icc hp)⟩

theorem chart_blocks {q : ℕ} [Fact q.Prime] (hp : q % 4 = 1)
    (S : Finset (Option (ZMod q))) (c : ℝ) (L : ℕ) :
    ∃ (X : PairBlock L 4) (Y : PairBlock L 3) (Z : PairBlock L 5),
      feasible X ∧ feasible Y ∧ feasible Z ∧
      Represents X (quartetChebMode S c) ∧ Represents Y (deviationChebMode S c) ∧
      Represents Z (extChebMode S c) := by
  let u := fun x : quartetIndex S => mega9Lift (quadY (cliqueTripleVec S c) x)
  let v := quadD (cliqueTripleVec S c) (S := S)
  let w := cliqueExtVec S c
  obtain ⟨hu, hv, hw⟩ := finite_psd hp S c L
  refine ⟨momentPair L (quartetWeight S) quartetVal u,
    momentPair L (quartetWeight S) quartetVal v, momentPair L (extWeight S) extVal w,
    hu, hv, hw, ?_, ?_, ?_⟩
  · exact fun _ h => funext fun i => funext fun j => read_momentPair _ _ u h i j
  · exact fun _ h => funext fun i => funext fun j => read_momentPair _ _ v h i j
  · exact fun _ h => funext fun i => funext fun j => read_momentPair _ _ w h i j

private theorem cost_eq {C : ChebMat d} {B : PairBlock L d} {Q : Modes d}
    (h : Represents B Q) (hc : C.deg ≤ L) : contract C (readMode B) = contract C Q := by
  unfold contract
  refine sum_congr rfl fun m hm => ?_
  rw [h m (le_trans (Nat.le_of_lt_succ (mem_range.mp hm)) hc)]

def Joint (c : ℝ) (X : PairBlock L 4) (Y : PairBlock L 3) (Z : PairBlock L 5) : Prop :=
  feasible X ∧ feasible Y ∧ feasible Z ∧
    ∀ i j : Fin 3, readMode X 0 i.succ j.succ + readMode Y 0 i j = mixed c (readMode X) i j

theorem finite_constraints {q : ℕ} [Fact q.Prime] (hp : q % 4 = 1)
    {S : Finset (Option (ZMod q))} (hs : 4 ≤ S.card) (c : ℝ) (hL : 3 ≤ L)
    (hi : I.deg ≤ L) (hd : D.deg ≤ L) (he : E.deg ≤ L) :
    ∃ (X : PairBlock L 4) (Y : PairBlock L 3) (Z : PairBlock L 5),
      Joint c X Y Z ∧
      known (readMode X) (readMode Y) (readMode Z) =
        known (quartetChebMode S c) (deviationChebMode S c) (extChebMode S c) ∧
      remaining I D E (readMode X) (readMode Y) (readMode Z) =
        extractedBilinearTail I D E S c := by
  obtain ⟨X, Y, Z, hx, hy, hz, rx, ry, rz⟩ := chart_blocks hp S c L
  have hk : known (readMode X) (readMode Y) (readMode Z) =
      known (quartetChebMode S c) (deviationChebMode S c) (extChebMode S c) := by
    unfold known
    rw [rx 0 (by omega), rx 1 (by omega), rx 2 (by omega), ry 0 (by omega),
      rz 0 (by omega), rz 1 (by omega)]
  refine ⟨X, Y, Z, ⟨hx, hy, hz, ?_⟩, hk, ?_⟩
  · intro i j
    rw [rx 0 (by omega), ry 0 (by omega), pythagorean hs, gram_mixed hs, mixed, mixed,
      rx (i.val + 1) (by omega), rx 0 (by omega)]
  · unfold extractedBilinearTail remaining
    rw [hk, cost_eq rx hi, cost_eq ry hd, cost_eq rz he,
      rx 0 (by omega), ry 0 (by omega), rz 0 (by omega)]

def ExtractedTailBound (a : Replay) (p : Mega9OuterParams) (H : ℝ)
    (tr : StrictConvergentPrimeCliqueTraces a H) : Prop :=
  ∀ ε > 0, ∃ (I : ChebMat 4) (D : ChebMat 3) (E : ChebMat 5),
    I.IsSymm ∧ D.IsSymm ∧ E.IsSymm ∧
    IsChebUpperEnvelope (combinedInteriorMat p) I ∧
    IsChebUpperEnvelope (combinedDeviationMat p) D ∧
    IsChebUpperEnvelope (combinedExteriorMat p) E ∧
    ∀ᶠ k in atTop,
      have : Fact (tr.seq.p k).Prime := tr.seq.prime k
      extractedBilinearTail I D E (tr.seq.S k) a.q.c ≤
        residualStaticBudget a p tr I D E - extractedModeLimit a p tr I D E + ε

theorem extractedTailBound_iff_tailBound :
    ExtractedTailBound a p H tr ↔ TailBound a p H tr := by
  constructor <;> intro h ε hε <;>
    obtain ⟨I, D, E, si, sd, se, hi, hd, he, hu⟩ := h (ε / 2) (half_pos hε) <;>
    refine ⟨I, D, E, si, sd, se, hi, hd, he, ?_⟩
  all_goals
    let b := extractedModeLimit a p tr I D E
    have hn : Set.Ioo (b - ε / 2) (b + ε / 2) ∈ 𝓝 b := Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [hu, (extractedModeFinite_tendsto tr I D E p).eventually hn] with k hk herr
    have : Fact (tr.seq.p k).Prime := tr.seq.prime k
    dsimp only [b] at hk herr ⊢
    linarith only [hk, tail_split I D E (tr.seq.S k) a.q.c, herr.1, herr.2]

private theorem read_limit {B : ℕ → PairBlock L d} {b : PairBlock L d}
    (hb : Tendsto B atTop (𝓝 b)) (m : ℕ) (i j : Fin d) :
    Tendsto (fun k => readMode (B k) m i j) atTop (𝓝 (readMode b m i j)) := by
  have hc : Continuous (fun x : PairBlock L d => readMode x m i j) := by
    unfold readMode
    split <;> fun_prop
  exact (hc.tendsto b).comp hb

/-- Any simultaneous limit retains the support constraints and the mixed Gram identities. -/
theorem joint_limit {X : ℕ → PairBlock L 4} {Y : ℕ → PairBlock L 3}
    {Z : ℕ → PairBlock L 5} {x : PairBlock L 4} {y : PairBlock L 3} {z : PairBlock L 5}
    {c : ℝ} (h : ∀ k, Joint c (X k) (Y k) (Z k))
    (hx : Tendsto X atTop (𝓝 x)) (hy : Tendsto Y atTop (𝓝 y))
    (hz : Tendsto Z atTop (𝓝 z)) : Joint c x y z := by
  refine ⟨feasible_limit (fun k => (h k).1) hx,
    feasible_limit (fun k => (h k).2.1) hy, feasible_limit (fun k => (h k).2.2.1) hz, ?_⟩
  intro i j
  have ha := (read_limit hx 0 i.succ j.succ).add (read_limit hy 0 i j)
  have hb := (read_limit hx (i.val + 1) 0 j.succ).sub
    ((read_limit hx 0 0 j.succ).const_mul (if i = 0 then c else 0))
  exact tendsto_nhds_unique (ha.congr fun k => (h k).2.2.2 i j) hb

/-- For fixed envelopes the test involves only three pairs of finite real matrices.
The radius may depend on the envelopes and on the requested accuracy. -/
def TruncatedMomentTailCertificate (a : Replay) (p : Mega9OuterParams) (H : ℝ)
    (tr : StrictConvergentPrimeCliqueTraces a H) : Prop :=
  ∀ ε > 0, ∃ (I : ChebMat 4) (D : ChebMat 3) (E : ChebMat 5),
    I.IsSymm ∧ D.IsSymm ∧ E.IsSymm ∧
    IsChebUpperEnvelope (combinedInteriorMat p) I ∧
    IsChebUpperEnvelope (combinedDeviationMat p) D ∧
    IsChebUpperEnvelope (combinedExteriorMat p) E ∧
    ∃ L : ℕ, 3 ≤ L ∧ I.deg ≤ L ∧ D.deg ≤ L ∧ E.deg ≤ L ∧
    ∃ δ > 0, ∀ (X : PairBlock L 4) (Y : PairBlock L 3) (Z : PairBlock L 5),
      Joint a.q.c X Y Z →
      dist (known (readMode X) (readMode Y) (readMode Z)) (targets tr) < δ →
      remaining I D E (readMode X) (readMode Y) (readMode Z) ≤
        residualStaticBudget a p tr I D E - extractedModeLimit a p tr I D E + ε

theorem extractedTailBound_of_certificate (h : TruncatedMomentTailCertificate a p H tr) :
    ExtractedTailBound a p H tr := by
  intro ε hε
  obtain ⟨I, D, E, si, sd, se, hi, hd, he, L, hl, li, ld, le, δ, hδ, bound⟩ := h ε hε
  refine ⟨I, D, E, si, sd, se, hi, hd, he, ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp (observed_tendsto tr) δ hδ] with k hk
  have : Fact (tr.seq.p k).Prime := tr.seq.prime k
  have hs : 4 ≤ (tr.seq.S k).card := le_trans (by decide : 4 ≤ 5) (tr.seq.card_ge_five k)
  obtain ⟨X, Y, Z, hj, ht, hr⟩ :=
    finite_constraints I D E (tr.seq.mod_four k) hs a.q.c hl li ld le
  dsimp only
  rw [← hr]
  apply bound X Y Z hj
  rw [ht]
  exact hk

def LowExtractedTailBound : Prop :=
  ∀ {H : ℝ} (tr : StrictConvergentPrimeCliqueTraces FinalAssembly.low H),
    H ∈ Set.Icc 0 (161 / 100000) →
    ExtractedTailBound FinalAssembly.low finalLow H tr

theorem low_of_certificate (h :
  ∀ {H : ℝ} (tr : StrictConvergentPrimeCliqueTraces FinalAssembly.low H),
    H ∈ Set.Icc 0 (161 / 100000) →
    TruncatedMomentTailCertificate FinalAssembly.low finalLow H tr) :
    LowExtractedTailBound :=
  fun tr hr => extractedTailBound_of_certificate tr (h tr hr)

private theorem low_tail (h : LowExtractedTailBound) : LowIntervalTailBound :=
  fun tr hr => (extractedTailBound_iff_tailBound tr).mp (h tr hr)

def MidExtractedTailBound : Prop :=
  ∀ {H : ℝ} (tr : StrictConvergentPrimeCliqueTraces FinalAssembly.mid H),
    H ∈ Set.Icc (161 / 100000) (6 / 1000) →
    ExtractedTailBound FinalAssembly.mid finalMid H tr

theorem mid_of_certificate (h :
  ∀ {H : ℝ} (tr : StrictConvergentPrimeCliqueTraces FinalAssembly.mid H),
    H ∈ Set.Icc (161 / 100000) (6 / 1000) →
    TruncatedMomentTailCertificate FinalAssembly.mid finalMid H tr) :
    MidExtractedTailBound :=
  fun tr hr => extractedTailBound_of_certificate tr (h tr hr)

private theorem mid_tail (h : MidExtractedTailBound) : MidIntervalTailBound :=
  fun tr hr => (extractedTailBound_iff_tailBound tr).mp (h tr hr)

def HighExtractedTailBound : Prop :=
  ∀ {Hr : ℝ} (tr : StrictConvergentPrimeCliqueTraces FinalAssembly.high Hr),
    6 / 1000 ≤ Hr →
    ExtractedTailBound FinalAssembly.high finalHigh Hr tr

theorem high_of_certificate (h :
  ∀ {Hr : ℝ} (tr : StrictConvergentPrimeCliqueTraces FinalAssembly.high Hr),
    6 / 1000 ≤ Hr →
    TruncatedMomentTailCertificate FinalAssembly.high finalHigh Hr tr) :
    HighExtractedTailBound :=
  fun tr hr => extractedTailBound_of_certificate tr (h tr hr)

private theorem high_tail (h : HighExtractedTailBound) : HighIntervalTailBound :=
  fun tr hr => (extractedTailBound_iff_tailBound tr).mp (h tr hr)

theorem main_of_three_interval_extracted_tail_bounds (hl : LowExtractedTailBound)
    (hm : MidExtractedTailBound) (hh : HighExtractedTailBound) :
    ∃ P₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1), P₀ ≤ p →
      let G := paleyGraph (ZMod p) (by simpa [ZMod.card] using hp4)
      G.indepNum = G.cliqueNum ∧
        (G.cliqueNum : ℝ) ≤ (11879 : ℝ) / 20000 * Real.sqrt (p : ℝ) :=
  main_of_three_interval_tail_bounds (low_tail hl) (mid_tail hm) (high_tail hh)

theorem table1_cascade_of_three_interval_extracted_tail_bounds (hl : LowExtractedTailBound)
    (hm : MidExtractedTailBound) (hh : HighExtractedTailBound) :
    paleyCliqueConst < ((59455 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((59525 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((59650 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((59760 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((59795 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((5989 / 10000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((5996 / 10000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((6055 / 10000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((6100 / 10000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((6148 / 10000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((5 / 8 : ℝ) : EReal) ∧
    paleyCliqueConst < ((63299 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((64180 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((65785 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((66195 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((66605 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((68030 / 100000 : ℝ) : EReal) :=
  table1_cascade_of_three_interval_tail_bounds (low_tail hl) (mid_tail hm) (high_tail hh)

theorem row12_of_three_interval_extracted_tail_bounds (hl : LowExtractedTailBound)
    (hm : MidExtractedTailBound) (hh : HighExtractedTailBound) :
    paleyCliqueConst < ((5 / 8 : ℝ) : EReal) :=
  row12_of_three_interval_tail_bounds (low_tail hl) (mid_tail hm) (high_tail hh)

end Paley.Higher.FinalExtractedModeGramConstraintsPush

end
