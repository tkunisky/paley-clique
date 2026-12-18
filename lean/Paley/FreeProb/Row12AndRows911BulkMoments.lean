/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.Row12FourCycleTopAverage
public import Paley.FreeProb.Rows9And11And12OutlierSectorBridge
import all Paley.FreeProb.Rows9And11And12OutlierSectorBridge
import all Paley.FreeProb.QuartetWordExpansion
import Mathlib.Tactic

/-!
# Second moments on the chart and reduction of the third moment

The pair formula extends the centered polynomial cancellations to continuous weights.
It gives the second moments as finite sums of semicircle integrals. For the cube,
we evaluate every triple of degree at most four and subtract the diagonal part
of the remaining double edges. The two centered traces in `centeredCubicRest`
are still open.

The normalized trace sees every sector, including vectors fixed by the chart symmetries.
A bound on the fraction of eigenvalues alone need not give logarithmic decay.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.FreeProb.Row12AndRows911BulkMomentsPush

open Paley.Spectral Paley.Quartet Paley.Tree
open Paley.Tree.Realization hiding D
open Matrix Filter Topology Finset MeasureTheory
open Polynomial hiding expand
open Row12CenteredCycleExpansionPush Row12GrowingShiftedMomentsBridge
open Row12SecondMomentPush Row12FromOpenWordBridge ChartToOpenPathComparison
open FiveFaceCliqueBridge TwoCopiesRowLimitBridge Row12TwoCopyOperatorBridge
open Row12SpectralTailAndAnchorBridge Row12IndependentMarkBridge Row12DistinctTripleRepair
open CliqueFrameArithmeticBridge QuartetFreeMoments Row10AndRow7OpenWordBridge
open Rows9And11DominanceDiagnosticAndFiniteFieldPush Rows9And11FiniteFieldSpectralMomentBridge
open Rows9And11And12OutlierSectorBridge Row12FourCycleTopAveragePush WeightedInverse
open Paley.Arithmetic.AppendixAAdmissible

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- A block has zero, one or two ordinary steps, or one marked step. -/
inductive Piece (α : Type) where
  | diag (a : α)
  | edge (a c : α)
  | two (a t c : α)
  | mark (a c : α)

/-- The two possible pairings of four ordinary steps have a common correction.
The mark paired with an ordinary square only sees its unsigned component. -/
def pairFormula {α : Type} [Mul α] (m : α → ℝ) (b : ℝ) : Piece α → Piece α → ℝ
  | .diag a, .diag c => m (a * c)
  | .diag p, .two a t c => 1 / 4 * (m (c * (p * a)) * m t)
  | .two a t c, .diag p => 1 / 4 * (m ((c * p) * a) * m t)
  | .edge a c, .edge d e => 1 / 4 * (m (e * a) * m (c * d))
  | .mark a c, .mark d e => m (e * a) * m (c * d) * sameWeight b b * (3 / 64)
  | .mark a c, .two d s e | .two d s e, .mark a c =>
    m s * (m (e * a) * m (c * d) * sameWeight b 0 * (3 / 64))
  | .two a t c, .two d s e =>
    (m ((c * d) * (e * a)) * m t * m s + m (s * t) * m (e * a) * m (c * d)) / 16 -
      m (e * a) * m t * m (c * d) * m s / 64
  | _, _ => 0

def polyBlock : Piece ℝ[X] → Block
  | .diag a => .diag a
  | .edge a c => .edge a c
  | .two a t c => .two a t c
  | .mark a c => .marked a c

private theorem formula_eq (u v : Piece ℝ[X]) (b : ℝ) :
    pairFormula mean b u v =
      ((prediction (polyBlock u) (polyBlock v)).getD (0, 0)).1 +
      (expand b (cycle (polyBlock u) (polyBlock v))).main := by
  cases u <;> cases v <;>
    simp [polyBlock, pairFormula, prediction, cycle, expand, tri,
      Row12CenteredCycleExpansionPush.branch, plus, times,
      gap, keep, Row12CenteredCycleExpansionPush.scalar, mark_main, doubleMark_main, quad_main]

section Fields

variable (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
variable (hq : ∀ n, Fintype.card (F n) % 4 = 1)
variable (hg : Tendsto (fun n => Fintype.card (F n)) atTop atTop)

include hq hg

omit [∀ n, Field (F n)] [∀ n, DecidableEq (F n)] in
private theorem small_error {x : ℕ → ℝ} (C : ℝ)
    (h : ∀ n, Fintype.card (F n) % 4 = 1 → 13 ≤ Fintype.card (F n) →
      |x n| ≤ C / Real.sqrt (Fintype.card (F n))) :
    Tendsto x atTop (𝓝 0) := by
  have ht := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hg)
  refine squeeze_zero_norm' ?_ (ht.const_div_atTop C)
  filter_upwards [hg.eventually_ge_atTop 13] with n hn
  rw [Real.norm_eq_abs]
  exact h n (hq n) hn

theorem cycle_limit (b : ℝ) (w : Cycle) :
    Tendsto (fun n => value (F n) b w) atTop (𝓝 (expand b w).main) := by
  have ht := total_limit F (cancellation_unconditional F hq hg) (expand b w).words
  have he : Tendsto (fun n => value (F n) b w - (expand b w).main -
      total (F n) (expand b w).words) atTop (𝓝 0) :=
    small_error F hq hg (expand b w).cost fun _ h₁ h₂ =>
      centeredReduceCycle_valid h₁ h₂ b w
  simpa only [sub_add_cancel, add_zero, zero_add] using (he.add ht).add_const (expand b w).main

theorem poly_pair_limit (b : ℝ) (u v : Piece ℝ[X]) :
    Tendsto (fun n => normTrace (realize (F n) b (polyBlock u) *
      realize (F n) b (polyBlock v))) atTop (𝓝 (pairFormula mean b u v)) := by
  rw [formula_eq]
  generalize polyBlock u = a
  generalize polyBlock v = c
  have he : Tendsto (fun n => normTrace (realize (F n) b a * realize (F n) b c) -
      ((prediction a c).getD (0, 0)).1 - value (F n) b (cycle a c)) atTop (𝓝 0) := by
    apply small_error F hq hg ((prediction a c).getD (0, 0)).2
    intro n h₁ h₂
    rw [← cycle_eq]
    cases hp : prediction a c with
    | none => simp
    | some z =>
      obtain ⟨x, e⟩ := z
      simpa using prediction_bound h₁ h₂ b a c hp
  simpa only [sub_add_cancel, zero_add, add_comm (expand b _).main] using
    (he.add (cycle_limit F hq hg b (cycle a c))).add_const ((prediction a c).getD (0, 0)).1

end Fields

open Rows9And11FaithfulSpectrumObstruction

local notation "I₂" => Set.Icc (-2 : ℝ) 2

/-- Only values on the Hasse interval enter the formulas. -/
structure Weight where
  fn : ℝ → ℝ
  cont : ContinuousOn fn I₂

namespace Weight

instance : Mul Weight := ⟨fun a b => ⟨a.fn * b.fn, a.cont.mul b.cont⟩⟩
instance : One Weight := ⟨⟨fun _ => 1, continuousOn_const⟩⟩

def avg (w : Weight) := ∫ t, w.fn t ∂semicircle

def diag (K : Type) [Field K] [Fintype K] [DecidableEq K] (w : Weight) :=
  diagF K w.fn

theorem diag_mul (a b : Weight) : diag K (a * b) = diag K a * diag K b := by
  rw [diag, diag, diag, diagF, diagF, diagF, Matrix.diagonal_mul_diagonal]
  rfl

theorem diag_one : diag K 1 = 1 := by
  exact Matrix.diagonal_one

private def res (w : Weight) : C(I₂, ℝ) :=
  ⟨_, continuousOn_iff_continuous_domRestrict.mp w.cont⟩

private def onBox (p : ℝ[X]) : C(I₂, ℝ) := ⟨fun t => p.eval t, by fun_prop⟩

private def approx (w : Weight) (j : ℕ) : ℝ[X] :=
  (exists_polynomial_near_of_continuousOn (-2) 2 w.fn w.cont
    (1 / ((j : ℝ) + 1)) (by positivity)).choose

private def Fits (u : ℕ → ℝ[X]) (w : Weight) :=
  Tendsto (fun j => onBox (u j)) atTop (𝓝 w.res)

private theorem fits (w : Weight) : Fits w.approx w := by
  rw [Fits, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ tendsto_one_div_add_atTop_nhds_zero_nat
  intro j
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro t
  rw [Real.norm_eq_abs]
  exact ((exists_polynomial_near_of_continuousOn (-2) 2 w.fn w.cont
    (1 / ((j : ℝ) + 1)) (by positivity)).choose_spec t t.property).le

private theorem Fits.mul {u v : ℕ → ℝ[X]} {a c : Weight} (hu : Fits u a) (hv : Fits v c) :
    Fits (fun j => u j * v j) (a * c) := by
  unfold Fits at *
  refine (Tendsto.mul hu hv).congr fun j => ?_
  ext t
  simp [onBox]

private theorem Fits.limit {u : ℕ → ℝ[X]} {w : Weight} (hu : Fits u w) :
    Tendsto (fun j => mean (u j)) atTop (𝓝 w.avg) := by
  rw [Fits, tendsto_iff_norm_sub_tendsto_zero] at hu
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) hu
  have hi (a : Weight) : Integrable a.fn semicircle := by
    rw [← Measure.restrict_eq_self_of_ae_mem semicircle_interval]
    exact a.cont.integrableOn_compact isCompact_Icc
  rw [mean_eq_integral, avg, ← integral_sub (hi ⟨_, (u j).continuous.continuousOn⟩) (hi w)]
  simpa using norm_integral_le_of_norm_le_const (μ := semicircle)
    (f := fun t => (u j).eval t - w.fn t) (C := ‖onBox (u j) - w.res‖)
    (semicircle_interval.mono fun t ht =>
      ContinuousMap.norm_coe_le_norm (onBox (u j) - w.res) ⟨t, ht⟩)

end Weight

/-- Actual finite-field matrices, with no polynomial truncation. -/
def run (K : Type) [Field K] [Fintype K] [DecidableEq K] (b : ℝ) : Piece Weight → ChartMat K
  | .diag a => a.diag K
  | .edge a c => a.diag K * localX K * c.diag K
  | .two a t c => a.diag K * localX K * t.diag K * localX K * c.diag K
  | .mark a c => a.diag K * opBb K b * c.diag K

private def approxPiece (j : ℕ) : Piece Weight → Piece ℝ[X]
  | .diag a => .diag (a.approx j)
  | .edge a c => .edge (a.approx j) (c.approx j)
  | .two a t c => .two (a.approx j) (t.approx j) (c.approx j)
  | .mark a c => .mark (a.approx j) (c.approx j)

private theorem approx_formula (u v : Piece Weight) (b : ℝ) :
    Tendsto (fun j => pairFormula mean b (approxPiece j u) (approxPiece j v))
      atTop (𝓝 (pairFormula Weight.avg b u v)) := by
  cases u <;> cases v <;> simp only [approxPiece, pairFormula] <;>
    repeat' first
      | exact tendsto_const_nhds
      | apply Tendsto.mul
      | apply Tendsto.sub
      | apply Tendsto.add
      | apply Weight.Fits.limit
      | apply Weight.Fits.mul
      | exact Weight.fits _

section Transfer

variable {F : ℕ → Type} [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]

private def Near (A : ℕ → ∀ n, ChartMat (F n)) (B : ∀ n, ChartMat (F n)) : Prop :=
  ∃ (R : ℝ) (e : ℕ → ℝ), Tendsto e atTop (𝓝 0) ∧
    ∀ j n, matOpNormLe (B n) R ∧ matOpNormLe (A j n - B n) (e j)

private theorem Near.mul {A C : ℕ → ∀ n, ChartMat (F n)} {B D : ∀ n, ChartMat (F n)}
    (ha : Near A B) (hc : Near C D) :
    Near (fun j n => A j n * C j n) (fun n => B n * D n) := by
  obtain ⟨R, e, he, h⟩ := ha
  obtain ⟨S, f, hf, k⟩ := hc
  refine ⟨R * S, fun j => e j * (f j + S) + R * f j, ?_, fun j n => ?_⟩
  · simpa using (he.mul (hf.add_const S)).add (hf.const_mul R)
  obtain ⟨hb, hab⟩ := h j n
  obtain ⟨hd, hcd⟩ := k j n
  refine ⟨matOpNormLe_mul hb hd, ?_⟩
  have hC : matOpNormLe (C j n) (f j + S) := by
    simpa using matOpNormLe_add hcd hd
  rw [show A j n * C j n - B n * D n =
    (A j n - B n) * C j n + B n * (C j n - D n) by
      rw [sub_mul, mul_sub]; abel]
  exact matOpNormLe_add (matOpNormLe_mul hab hC) (matOpNormLe_mul hb hcd)

private theorem near_const {B : ∀ n, ChartMat (F n)} {R : ℝ}
    (h : ∀ n, matOpNormLe (B n) R) : Near (fun _ => B) B := by
  refine ⟨R, fun _ => 0, tendsto_const_nhds, fun _ n => ⟨h n, ?_⟩⟩
  simp [matOpNormLe]

private theorem Near.trace_limit {A : ℕ → ∀ n, ChartMat (F n)} {B : ∀ n, ChartMat (F n)}
    (h : Near A B) {x : ℕ → ℝ} {y : ℝ}
    (ha : ∀ j, Tendsto (fun n => normTrace (A j n)) atTop (𝓝 (x j)))
    (hx : Tendsto x atTop (𝓝 y)) : Tendsto (fun n => normTrace (B n)) atTop (𝓝 y) := by
  obtain ⟨R, e, he, hb⟩ := h
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hd : 0 < ε / 3 := by positivity
  obtain ⟨j, hj, hy⟩ := ((he.eventually (gt_mem_nhds hd)).and
    (Metric.tendsto_nhds.mp hx _ hd)).exists
  filter_upwards [Metric.tendsto_nhds.mp (ha j) _ hd] with n hn
  have ht : dist (normTrace (A j n)) (normTrace (B n)) ≤ e j := by
    rw [Real.dist_eq, normTrace, normTrace, ← sub_div, ← trace_sub, abs_div, Nat.abs_cast]
    apply div_le_of_le_mul₀ (by positivity) (hb j n).2.1
    rw [mul_comm]
    exact QuartetWordExpansion.abs_trace_le_card_mul_of_matOpNormLe (hb j n).2
  rw [dist_comm] at ht
  exact (dist_triangle _ (normTrace (A j n)) _).trans_lt
    (lt_of_le_of_lt (add_le_add ht (dist_triangle _ (x j) _)) (by linarith))

variable (F) (hq : ∀ n, Fintype.card (F n) % 4 = 1)
  (hg : Tendsto (fun n => Fintype.card (F n)) atTop atTop)

include hq

private theorem near_diag (w : Weight) :
    Near (F := F) (fun j n => D (F n) (w.approx j)) (fun n => w.diag (F n)) := by
  refine ⟨‖w.res‖, fun j => ‖Weight.onBox (w.approx j) - w.res‖,
    tendsto_iff_norm_sub_tendsto_zero.mp (Weight.fits w), fun j n => ?_⟩
  have hv (x : localSet (F n)) : vertexV (F n) x ∈ I₂ :=
    abs_le.mp (abs_torusVertexV_le_two (hq n) (localToUnit x))
  constructor
  · exact matOpNormLe_diagonal (norm_nonneg _) fun x =>
      ContinuousMap.norm_coe_le_norm w.res ⟨_, hv x⟩
  · dsimp only [D, Weight.diag, diagF]
    rw [Matrix.diagonal_sub]
    exact matOpNormLe_diagonal (norm_nonneg _) fun x =>
      ContinuousMap.norm_coe_le_norm (Weight.onBox (w.approx j) - w.res) ⟨_, hv x⟩

private theorem near_piece (b : ℝ) (u : Piece Weight) :
    Near (F := F) (fun j n => realize (F n) b (polyBlock (approxPiece j u)))
      (fun n => run (F n) b u) := by
  have hx := near_const (F := F) (B := fun n => localX (F n))
    (fun n => matOpNormLe_localX (hq n))
  have hm := near_const (F := F) (B := fun n => opBb (F n) b)
    (fun n => matOpNormLe_opBb (hq n) b)
  have hd := near_diag F hq
  cases u with
  | diag a => exact hd a
  | edge a c => exact ((hd a).mul hx).mul (hd c)
  | two a t c => exact ((((hd a).mul hx).mul (hd t)).mul hx).mul (hd c)
  | mark a c => exact ((hd a).mul hm).mul (hd c)

include hg in
theorem pair_limit (b : ℝ) (u v : Piece Weight) :
    Tendsto (fun n => normTrace (run (F n) b u * run (F n) b v)) atTop
      (𝓝 (pairFormula Weight.avg b u v)) :=
  ((near_piece F hq b u).mul (near_piece F hq b v)).trace_limit
    (fun j => poly_pair_limit F hq hg b (approxPiece j u) (approxPiece j v))
    (approx_formula u v b)

end Transfer

variable {ι : Type} [Fintype ι]

/-- A finite linear combination with coefficients independent of the field. -/
def combo (K : Type) [Field K] [Fintype K] [DecidableEq K] (b : ℝ)
    (w : ι → ℝ × Piece Weight) : ChartMat K :=
  ∑ i, (w i).1 • run K b (w i).2

def second (b : ℝ) (w : ι → ℝ × Piece Weight) :=
  ∑ i, ∑ j, (w i).1 * (w j).1 * pairFormula Weight.avg b (w i).2 (w j).2

private theorem trace_sum (f : ι → ChartMat K) :
    normTrace (∑ i, f i) = ∑ i, normTrace (f i) := by
  simp only [normTrace, Matrix.trace_sum, Finset.sum_div]

private theorem combo_sq (b : ℝ) (w : ι → ℝ × Piece Weight) :
    normTrace (combo K b w ^ 2) =
      ∑ i, ∑ j, (w i).1 * (w j).1 * normTrace (run K b (w i).2 * run K b (w j).2) := by
  rw [sq, combo, Matrix.sum_mul]
  simp only [Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    trace_sum, normTrace_smul', mul_comm]

section Limits

variable (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
variable (hq : ∀ n, Fintype.card (F n) % 4 = 1)
  (hg : Tendsto (fun n => Fintype.card (F n)) atTop atTop)

include hq hg in
theorem second_limit (b : ℝ) (w : ι → ℝ × Piece Weight) :
    Tendsto (fun n => normTrace (combo (F n) b w ^ 2)) atTop (𝓝 (second b w)) := by
  simp only [combo_sq, second]
  exact tendsto_finsetSum univ fun i _ => tendsto_finsetSum univ fun j _ =>
    (pair_limit F hq hg b (w i).2 (w j).2).const_mul _

/-- The same six terms apply to either face test. -/
def faceTerms (p : Test) : Fin 6 → ℝ × Piece Weight :=
  let a : Weight := ⟨p.face.a, p.face.ha⟩
  let f : Weight := ⟨p.face.f, p.face.hf⟩
  let l : Weight := ⟨p.face.ℓ, p.face.hℓ⟩
  ![(1, Piece.diag a), (1, .edge l f), (1, .edge f l), (p.g, .two f 1 f),
    (-(p.g / 4), .diag (f * f)), (1, .mark f f)]

theorem face_expansion (p : Test) (b : ℝ) :
    finiteSandwichOp K p b = combo K b (faceTerms p) := by
  simp [combo, faceTerms, Fin.sum_univ_succ, run, Weight.diag_mul, Weight.diag_one,
    finiteSandwichOp, sq, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_assoc, smul_sub, smul_smul, div_eq_mul_inv]
  simp only [Weight.diag]
  abel

include hq hg in
theorem sandwich_second_limit (p : Test) (b : ℝ) :
    Tendsto (fun n => normTrace (finiteSandwichOp (F n) p b ^ 2)) atTop
      (𝓝 (second b (faceTerms p))) := by
  simp only [face_expansion]
  exact second_limit F hq hg b _

end Limits

namespace Weight

private theorem avg_one : avg 1 = 1 := by
  change (∫ _ : ℝ, (1 : ℝ) ∂semicircle) = _
  simp

private theorem mul_eq {a b : Weight} (h : a.fn = b.fn) : a = b := by
  cases a
  cases b
  congr

private theorem comm (a c : Weight) : a * c = c * a := mul_eq (mul_comm a.fn c.fn)

private theorem swap (a c d : Weight) : a * (c * d) = c * (a * d) :=
  mul_eq (mul_left_comm a.fn c.fn d.fn)

end Weight

/-- Closed semicircle formula for both tests, including the covariance of the
centered square with the mark. -/
def sandwichSecond (p : Test) (b : ℝ) :=
  let a : Weight := ⟨p.face.a, p.face.ha⟩
  let f : Weight := ⟨p.face.f, p.face.hf⟩
  let l : Weight := ⟨p.face.ℓ, p.face.hℓ⟩
  Weight.avg (a * a) + (Weight.avg (f * f) * Weight.avg (l * l) + Weight.avg (f * l) ^ 2) / 2 +
    (3 / 64) * Weight.avg (f * f) ^ 2 * ((1 - b + p.g) ^ 2 + b ^ 2)

set_option maxHeartbeats 800000 in
-- Expand all 36 products before collecting the four semicircle moments.
theorem face_second (p : Test) (b : ℝ) : second b (faceTerms p) = sandwichSecond p b := by
  have hr (w : Weight) : w * 1 = w := Weight.mul_eq (mul_one w.fn)
  simp only [second, faceTerms, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty,
    Matrix.cons_val_zero, Matrix.cons_val_succ, pairFormula, sameWeight, sandwichSecond,
    Weight.avg_one, hr, Weight.swap, Weight.comm]
  ring

def liftWeight : Fin 2 → Weight :=
  ![1, ⟨chartShift, by unfold chartShift; fun_prop⟩]

theorem lift_diag (i : Fin 2) : (liftWeight i).diag K = liftCol K chartShift i := by
  fin_cases i
  · exact Weight.diag_one
  · rfl

def kernelWeight (i j : Fin 4) : Weight :=
  ⟨fun t => row12G t i j, ((continuous_apply j).comp
    ((continuous_apply i).comp continuous_row12G)).continuousOn⟩

def kernelPiece (i j : Fin 4) : Piece Weight :=
  let a := liftWeight (Fin.ofNat 2 i.val)
  let t := kernelWeight i j
  let c := liftWeight (Fin.ofNat 2 j.val)
  if i.val < 2 then
    if j.val < 2 then .diag (a * t * c) else .edge (a * t) c
  else
    if j.val < 2 then .edge a (t * c) else .two a t c

private theorem kernel_diag (i j : Fin 4) :
    (kernelWeight i j).diag K = Matrix.diagonal fun x => chartG K x i j := by
  simp only [Weight.diag, diagF, kernelWeight, row12G_vertexV]

private theorem run_kernel (b : ℝ) (i j : Fin 4) :
    run K b (kernelPiece i j) = frameColT K chartShift i *
      Matrix.diagonal (fun x => chartG K x i j) * frameCol K chartShift j := by
  fin_cases i <;> fin_cases j <;>
    simp [kernelPiece, run, Weight.diag_mul, lift_diag, kernel_diag, liftCol, frameColT,
      frameCol, Matrix.mul_assoc, Fin.ofNat]

/-- All 32 terms, using the actual resolvent at the vertex value. -/
def chartTerms : Index → ℝ × Piece Weight
  | .inr (i, j) => (-1, kernelPiece i j)
  | .inl (i, j, k) =>
    let a := liftWeight i
    let c := liftWeight j
    ![(fiveCertZ * fiveCertP i j + fiveCertN i j, Piece.diag (a * c)),
      (-fiveCertP i j, .mark a c), (-(fiveCertLam * fiveCertP i j), .edge a c),
      (fiveCertN i j, .two a 1 c)] k

private theorem chart_rhs (b : ℝ) (i j : Fin 2) :
    (∑ k : Fin 4, (chartTerms (.inl (i, j, k))).1 • run K b (chartTerms (.inl (i, j, k))).2) =
      fiveCertP i j • (liftCol K chartShift i * chartAplus K b * liftCol K chartShift j) +
      fiveCertN i j • (liftCol K chartShift i * chartAminus K * liftCol K chartShift j) := by
  simp [Fin.sum_univ_four, chartTerms, run, Weight.diag_mul, lift_diag, Weight.diag_one,
    chartAplus, chartAminus, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_assoc, smul_sub, smul_add, smul_smul, add_smul, mul_comm]
  abel

theorem chart_expansion (hq : Fintype.card K % 4 = 1) (b : ℝ) :
    chartCompressed (K := K) chartShift b = combo K b chartTerms := by
  rw [chartCompressed_eq_row12Op, row12Op, row12CompressedRHS_eq, row12CompressedLHS_eq hq,
    combo, Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type, chart_rhs]
  simp [chartTerms, run_kernel, Finset.sum_neg_distrib, sub_eq_add_neg]

def chartSecond (b : ℝ) : ℝ := second b chartTerms

section Moments

variable (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
variable (hq : ∀ n, Fintype.card (F n) % 4 = 1)
  (hg : Tendsto (fun n => Fintype.card (F n)) atTop atTop)

include hq hg

theorem tendsto_sandwich_sq (p : Test) (b : ℝ) :
    Tendsto (fun n => normTrace (finiteSandwichOp (F n) p b ^ 2)) atTop
      (𝓝 (sandwichSecond p b)) := by
  rw [← face_second]
  exact sandwich_second_limit F hq hg p b

theorem tendsto_chart (b : ℝ) :
    Tendsto (fun n => normTrace (chartCompressed (K := F n) chartShift b)) atTop
      (𝓝 row12TrueLimitTrace) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨N, hN⟩ := uniform_first_moment he
  filter_upwards [hg.eventually_ge_atTop N] with n hn
  rw [Real.dist_eq]
  exact hN _ (hq n) hn b

theorem tendsto_chart_sq (b : ℝ) :
    Tendsto (fun n => normTrace (chartCompressed (K := F n) chartShift b ^ 2)) atTop
      (𝓝 (chartSecond b)) :=
  (second_limit F hq hg b chartTerms).congr fun n => by rw [chart_expansion (hq n)]

end Moments

/-- Error certificate for computing the integral formula with any symmetric Chebyshev list. -/
theorem chartSecond_error (b : ℝ) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ (G : ChebMat4) (δ : ℝ),
      0 ≤ δ → δ ≤ 1 → Approximates G δ →
      (∀ i j, G i j = G j i) →
      |chartSecond b - (knownSquare G + centeredCorrection b G)| ≤ 2 * r * (64 * δ) := by
  let F (n : ℕ) := ZMod (primeModFourSeq n).val
  let hf (n : ℕ) : Fact (primeModFourSeq n).val.Prime := ⟨(primeModFourSeq n).property.1⟩
  have hq (n : ℕ) : Fintype.card (F n) % 4 = 1 := by
    simpa [F] using (primeModFourSeq n).property.2
  have hg : Tendsto (fun n => Fintype.card (F n)) atTop atTop := by
    simpa [F] using primeModFourSeq_tendsto_atTop
  obtain ⟨r, hr, h⟩ := centered_limsup_unconditional F hq hg b
  refine ⟨r, hr, fun G δ hd hd' ha hs => ?_⟩
  have ht := ((tendsto_chart_sq F hq hg b).sub_const
    (knownSquare G + centeredCorrection b G)).abs
  rw [← ht.limsup_eq]
  exact h G δ hd hd' ha hs

theorem kernel_second_limit (b : ℝ) :
    Tendsto (fun j => knownSquare (kernelApprox j) + centeredCorrection b (kernelApprox j))
      atTop (𝓝 (chartSecond b)) := by
  obtain ⟨r, _, hr⟩ := chartSecond_error b
  have h := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 64).const_mul (2 * r)
  simp only [mul_zero] at h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) h
  rw [Real.norm_eq_abs, abs_sub_comm]
  have ha := (exists_chebMat4_approx (δ := 1 / ((j : ℝ) + 1)) (by positivity)).choose_spec
  refine hr _ _ (by positivity) ?_ ha.2 ha.1
  rw [div_le_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) j]

/-! ## Variance and adverse eigenvalues -/

def variance (A : ChartMat K) : ℝ := normTrace (A ^ 2) - normTrace A ^ 2

theorem variance_eq (hq : Fintype.card K % 4 = 1) (hn : 13 ≤ Fintype.card K)
    (A : ChartMat K) (h : A.IsHermitian) :
    variance A = (Fintype.card (localSet K) : ℝ)⁻¹ *
      ∑ i, (normTrace A - h.eigenvalues i) ^ 2 := by
  rw [← normTrace_shift_pow h, shifted_square hq hn, variance]
  ring

/-- Multiplicity is counted by indexing the whole eigenbasis. -/
def fraction {A : ChartMat K} (h : A.IsHermitian) (ε : ℝ) :=
  (Fintype.card (localSet K) : ℝ)⁻¹ * ↑(univ.filter fun i => h.eigenvalues i < -ε).card

/-- The shift may be chosen after seeing the moments. For an upper tail apply this
to the negative of the operator. -/
theorem finite_tail {A : ChartMat K} (h : A.IsHermitian) {c ε : ℝ}
    (hc : 0 ≤ c) (he : 0 ≤ ε) :
    max (fraction h ε * (c + ε) ^ 2) (normTrace (tailPart h ε * tailPart h ε)) ≤
      normTrace ((c • 1 - A) ^ 2) := by
  rw [normTrace_shift_pow h, normTrace_tailPart_sq, fraction, mul_assoc, max_le_iff]
  have hn := inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (Fintype.card (localSet K)))
  constructor
  · apply mul_le_mul_of_nonneg_left _ hn
    rw [← nsmul_eq_mul, ← sum_const, sum_filter]
    refine sum_le_sum fun i _ => ?_
    split
    · next hi => exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    · exact sq_nonneg _
  · apply mul_le_mul_of_nonneg_left _ hn
    refine sum_le_sum fun i _ => ?_
    unfold tailFun
    split
    · next hi => exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    · simp [sq_nonneg]

theorem finite_chart_tail (hq : Fintype.card K % 4 = 1) (hn : 13 ≤ Fintype.card K)
    (b : ℝ) {c ε : ℝ} (hc : 0 ≤ c) (he : 0 ≤ ε) :
    let A := chartCompressed (K := K) chartShift b
    let h := chartCompressed_isHermitian hq chartShift b
    max (fraction h ε * (c + ε) ^ 2) (normTrace (tailPart h ε * tailPart h ε)) ≤
      variance A + (c - normTrace A) ^ 2 := by
  intro A h
  refine (finite_tail h hc he).trans_eq ?_
  rw [shifted_square hq hn, variance]
  ring

section Tail

variable (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
variable (hq : ∀ n, Fintype.card (F n) % 4 = 1)
  (hg : Tendsto (fun n => Fintype.card (F n)) atTop atTop)

include hq hg

theorem tendsto_chart_variance (b : ℝ) :
    Tendsto (fun n => variance (chartCompressed (K := F n) chartShift b)) atTop
      (𝓝 (chartSecond b - row12TrueLimitTrace ^ 2)) :=
  (tendsto_chart_sq F hq hg b).sub ((tendsto_chart F hq hg b).pow 2)

theorem chart_tail_eventually (b : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n in atTop, ∀ ε : ℝ, 0 ≤ ε →
      let h := chartCompressed_isHermitian (hq n) chartShift b
      max (fraction h ε * (row12TrueLimitTrace + ε) ^ 2)
        (normTrace (tailPart h ε * tailPart h ε)) ≤
        chartSecond b - row12TrueLimitTrace ^ 2 + δ := by
  have hp : 0 ≤ row12TrueLimitTrace := le_trans (by norm_num) row12TrueLimitTrace_bounds.1.le
  have ht := (tendsto_chart_variance F hq hg b).add
    (((tendsto_chart F hq hg b).const_sub row12TrueLimitTrace).pow 2)
  simp only [sub_self, zero_pow (by decide : 2 ≠ 0), add_zero] at ht
  filter_upwards [hg.eventually_ge_atTop 13,
    ht.eventually (ge_mem_nhds (lt_add_of_pos_right _ hd))] with n hn h
  exact fun _ he => (finite_chart_tail (hq n) hn b hp he).trans h

end Tail

section SandwichTail

variable (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
variable (hq : ∀ n, Fintype.card (F n) % 4 = 1)
  (hg : Tendsto (fun n => Fintype.card (F n)) atTop atTop)

include hq hg

private theorem tendsto_diag (a : Weight) :
    Tendsto (fun n => normTrace (a.diag (F n))) atTop (𝓝 a.avg) := by
  have ha : a * 1 = a := Weight.mul_eq (mul_one a.fn)
  simpa only [pairFormula, run, Weight.diag_one, Matrix.mul_one, ha] using
    pair_limit F hq hg 0 (.diag a) (.diag 1)

/-- The first moment also extends to prime powers. -/
theorem tendsto_sandwich (p : Test) (b : ℝ) :
    Tendsto (fun n => normTrace (finiteSandwichOp (F n) p b)) atTop
      (𝓝 (rowLimitTrace p)) := by
  have hz : Tendsto (fun n => 9 / (4 * (Fintype.card (F n) : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.comp hg).const_mul_atTop (by norm_num))
  have ht := (tendsto_diag F hq hg ⟨_, p.face.ha⟩).sub ((hz.const_mul p.g).mul
    (tendsto_diag F hq hg ⟨_, p.face.hf.mul p.face.hf⟩))
  simp only [mul_zero, zero_mul, sub_zero] at ht
  exact ht.congr fun n => (normTrace_finiteSandwichOp (hq n) p b).symm

theorem tendsto_sandwich_variance (p : Test) (b : ℝ) :
    Tendsto (fun n => variance (finiteSandwichOp (F n) p b)) atTop
      (𝓝 (sandwichSecond p b - rowLimitTrace p ^ 2)) :=
  (tendsto_sandwich_sq F hq hg p b).sub ((tendsto_sandwich F hq hg p b).pow 2)

theorem sandwich_tail_eventually (p : Test) (hp : rowLimitTrace p ≤ 0) (b : ℝ)
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n in atTop, ∀ ε : ℝ, 0 ≤ ε →
      let h := (Matrix.isHermitian_iff_isSymm.mpr (finiteSandwichOp_isSymm (hq n) p b)).neg
      max (fraction h ε * (-rowLimitTrace p + ε) ^ 2)
        (normTrace (tailPart h ε * tailPart h ε)) ≤
        sandwichSecond p b - rowLimitTrace p ^ 2 + δ := by
  have ht := (tendsto_sandwich_variance F hq hg p b).add
    (((tendsto_sandwich F hq hg p b).const_sub (rowLimitTrace p)).pow 2)
  simp only [sub_self, zero_pow (by decide : 2 ≠ 0), add_zero] at ht
  filter_upwards [hg.eventually_ge_atTop 13,
    ht.eventually (ge_mem_nhds (lt_add_of_pos_right _ hd))] with n hn h
  intro ε he ha
  refine (finite_tail ha (neg_nonneg.mpr hp) he).trans (le_trans (le_of_eq ?_) h)
  rw [shifted_square (hq n) hn, neg_sq, neg_sq, variance]
  simp only [normTrace, Matrix.trace_neg]
  ring

end SandwichTail

/-! ## Cubic moments

Give a mark degree two. A triple of total degree at most four has two cyclically
adjacent blocks that can be replaced by one block. Only degrees five and six survive.
-/

local notation "Step" => Piece Weight

def degree : Step → ℕ
  | .diag _ => 0
  | .edge .. => 1
  | .mark .. | .two .. => 2

def fuse : Step → Step → Option Step
  | .diag a, .diag c => some (.diag (a * c))
  | .diag p, .edge a c => some (.edge (p * a) c)
  | .diag p, .mark a c => some (.mark (p * a) c)
  | .diag p, .two a t c => some (.two (p * a) t c)
  | .edge a c, .diag p => some (.edge a (c * p))
  | .mark a c, .diag p => some (.mark a (c * p))
  | .two a t c, .diag p => some (.two a t (c * p))
  | .edge a c, .edge d e => some (.two a (c * d) e)
  | _, _ => none

theorem fuse_none (u v : Step) : fuse u v = none ↔ 2 < degree u + degree v := by
  cases u <;> cases v <;> simp [fuse, degree]

theorem fuse_run (b : ℝ) {u v z : Step} (h : fuse u v = some z) :
    run K b u * run K b v = run K b z := by
  cases u <;> cases v <;> simp only [fuse, reduceCtorEq, Option.some.injEq] at h <;>
    subst z <;> simp only [run, Weight.diag_mul, Matrix.mul_assoc]

def shorten (u v w : Step) : Option (Step × Step) :=
  match fuse u v with
  | some z => some (z, w)
  | none =>
    match fuse v w with
    | some z => some (z, u)
    | none => (fuse w u).map fun z => (z, v)

private theorem degree_bound (u : Step) : degree u ≤ 2 := by cases u <;> simp [degree]

theorem shorten_none (u v w : Step) :
    shorten u v w = none ↔ 5 ≤ degree u + degree v + degree w := by
  have h (a c : Step) := fuse_none a c
  have hu := degree_bound u
  have hv := degree_bound v
  have hw := degree_bound w
  unfold shorten
  split
  · next z hz =>
      have hh := mt (h u v).mpr (show fuse u v ≠ none by simp [hz])
      simp only [reduceCtorEq, false_iff]
      omega
  · next hz =>
      have h₁ := (h u v).mp hz
      split
      · next z he =>
          have hh := mt (h v w).mpr (show fuse v w ≠ none by simp [he])
          simp only [reduceCtorEq, false_iff]
          omega
      · next he =>
          have h₂ := (h v w).mp he
          rw [Option.map_eq_none_iff, h]
          omega

def triple (K : Type) [Field K] [Fintype K] [DecidableEq K] (b : ℝ) (u v w : Step) :=
  normTrace (run K b u * run K b v * run K b w)

private theorem triple_rotate (b : ℝ) (u v w : Step) :
    triple K b u v w = triple K b v w u := by
  rw [triple, triple, Matrix.mul_assoc, normTrace, normTrace, Matrix.trace_mul_comm]

theorem shorten_exact (b : ℝ) {u v w a c : Step} (h : shorten u v w = some (a, c)) :
    triple K b u v w = normTrace (run K b a * run K b c) := by
  unfold shorten at h
  split at h
  · next z hz =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rw [triple, fuse_run b hz]
  · split at h
    · next z hz =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        rw [triple_rotate, triple, fuse_run b hz]
    · obtain ⟨z, hz, he⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      rw [triple_rotate, triple_rotate, triple, fuse_run b hz]

def shortMain (b : ℝ) (u v w : Step) :=
  (shorten u v w).elim 0 fun z => pairFormula Weight.avg b z.1 z.2

def longPart (K : Type) [Field K] [Fintype K] [DecidableEq K] (b : ℝ) (u v w : Step) :=
  if 5 ≤ degree u + degree v + degree w then triple K b u v w else 0

theorem short_limit (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, Fintype (F n)]
    [∀ n, DecidableEq (F n)] (hq : ∀ n, Fintype.card (F n) % 4 = 1)
    (hg : Tendsto (fun n => Fintype.card (F n)) atTop atTop) (b : ℝ) (u v w : Step) :
    Tendsto (fun n => triple (F n) b u v w - longPart (F n) b u v w) atTop
      (𝓝 (shortMain b u v w)) := by
  cases h : shorten u v w with
  | none =>
    simp only [longPart, (shorten_none u v w).mp h, ↓reduceIte, sub_self,
      shortMain, h, Option.elim_none]
    exact tendsto_const_nhds
  | some z =>
    obtain ⟨a, c⟩ := z
    have hn := mt (shorten_none u v w).mpr (show shorten u v w ≠ none by simp [h])
    simp only [longPart, hn, ↓reduceIte, sub_zero, shorten_exact b h, shortMain, h,
      Option.elim_some]
    exact pair_limit F hq hg b a c

def cubeSum (s : ι → ℝ × Step) (f : Step → Step → Step → ℝ) :=
  ∑ i, ∑ j, ∑ k, (s i).1 * (s j).1 * (s k).1 * f (s i).2 (s j).2 (s k).2

private theorem mixed_sum (b : ℝ) (s t u : ι → ℝ × Step) :
    normTrace (combo K b s * combo K b t * combo K b u) =
      ∑ i, ∑ j, ∑ k, (s i).1 * (t j).1 * (u k).1 * triple K b (s i).2 (t j).2 (u k).2 := by
  unfold combo
  rw [Matrix.sum_mul, Matrix.sum_mul]
  simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    trace_sum, normTrace_smul', triple, Finset.mul_sum, mul_assoc, mul_comm, mul_left_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]

theorem cube_expansion (b : ℝ) (s : ι → ℝ × Step) :
    normTrace (combo K b s ^ 3) = cubeSum s (triple K b) := by
  rw [pow_succ, sq]
  exact mixed_sum b s s s

theorem chart_cube_exact (hq : Fintype.card K % 4 = 1) (b : ℝ) :
    normTrace (chartCompressed (K := K) chartShift b ^ 3) = cubeSum chartTerms (triple K b) := by
  rw [chart_expansion hq, cube_expansion]

/-- The remaining terms have two degree-two blocks and an ordinary edge, or
three degree-two blocks. A degree-two block is either a mark or two ordinary edges. -/
def cubicRest (K : Type) [Field K] [Fintype K] [DecidableEq K] (b : ℝ) :=
  cubeSum chartTerms (longPart K b)

def cubicKnown (b : ℝ) := cubeSum chartTerms (shortMain b)

section Cubic

variable (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
variable (hq : ∀ n, Fintype.card (F n) % 4 = 1)
  (hg : Tendsto (fun n => Fintype.card (F n)) atTop atTop)

include hq hg

theorem tendsto_short_cube (b : ℝ) :
    Tendsto (fun n => normTrace (chartCompressed (K := F n) chartShift b ^ 3) -
      cubicRest (F n) b) atTop (𝓝 (cubicKnown b)) := by
  have ht (i j k : Index) := (short_limit F hq hg b (chartTerms i).2 (chartTerms j).2
    (chartTerms k).2).const_mul ((chartTerms i).1 * (chartTerms j).1 * (chartTerms k).1)
  have e (n : ℕ) := chart_cube_exact (hq n) b
  simp only [e, cubicRest, cubicKnown, cubeSum, ← sum_sub_distrib, ← mul_sub]
  exact tendsto_finsetSum univ fun i _ => tendsto_finsetSum univ fun j _ =>
    tendsto_finsetSum univ fun k _ => ht i j k

/-- No termwise vanishing or independence assumption on the long cycles is needed. -/
theorem chart_cube_limit_iff (b L : ℝ) :
    Tendsto (fun n => normTrace (chartCompressed (K := F n) chartShift b ^ 3)) atTop (𝓝 L) ↔
      Tendsto (fun n => cubicRest (F n) b) atTop (𝓝 (L - cubicKnown b)) := by
  have ht := tendsto_short_cube F hq hg b
  constructor
  · intro h
    simpa only [sub_sub_cancel] using h.sub ht
  · intro h
    simpa only [sub_add_cancel, add_sub_cancel] using ht.add h

end Cubic

/-- Extract the sum of all blocks of degree d. -/
def layer (K : Type) [Field K] [Fintype K] [DecidableEq K] (b : ℝ) (d : ℕ) :=
  combo K b (fun i => (if degree (chartTerms i).2 = d then (chartTerms i).1 else 0,
    (chartTerms i).2))

def select (i : Index) (d : ℕ) :=
  if degree (chartTerms i).2 = d then (chartTerms i).1 else 0

private theorem layer_product (b : ℝ) (d e f : ℕ) :
    normTrace (layer K b d * layer K b e * layer K b f) =
      ∑ i, ∑ j, ∑ k, select i d * select j e * select k f *
        triple K b (chartTerms i).2 (chartTerms j).2 (chartTerms k).2 := by
  unfold layer
  exact mixed_sum b _ _ _

private theorem long_coeff (b : ℝ) (i j k : Index) :
    (chartTerms i).1 * (chartTerms j).1 * (chartTerms k).1 *
      longPart K b (chartTerms i).2 (chartTerms j).2 (chartTerms k).2 =
      (select i 2 * select j 2 * select k 2 + select i 1 * select j 2 * select k 2 +
       select i 2 * select j 1 * select k 2 + select i 2 * select j 2 * select k 1) *
        triple K b (chartTerms i).2 (chartTerms j).2 (chartTerms k).2 := by
  have h (a : Index) := degree_bound (chartTerms a).2
  have hd (a : Index) : degree (chartTerms a).2 = 0 ∨ degree (chartTerms a).2 = 1 ∨
      degree (chartTerms a).2 = 2 := by have := h a; omega
  rcases hd i with hi | hi | hi <;> rcases hd j with hj | hj | hj <;>
    rcases hd k with hk | hk | hk <;> norm_num [longPart, select, hi, hj, hk]

private theorem rotate_trace (A B C : ChartMat K) :
    normTrace (A * B * C) = normTrace (B * C * A) := by
  rw [Matrix.mul_assoc, normTrace, normTrace, Matrix.trace_mul_comm]

/-- Two traces suffice, even at finite size. E is the sum of single edges and
H is the sum of double edges and marks, including their coefficients. -/
theorem cubicRest_eq (b : ℝ) :
    let E := layer K b 1
    let H := layer K b 2
    cubicRest K b = normTrace (H ^ 3) + 3 * normTrace (E * H ^ 2) := by
  intro E H
  have he : cubicRest K b = normTrace (H * H * H) + normTrace (E * H * H) +
      normTrace (H * E * H) + normTrace (H * H * E) := by
    simp only [E, H, cubicRest, cubeSum, long_coeff, add_mul, sum_add_distrib, layer_product]
  rw [he, rotate_trace H E H, rotate_trace H H E, rotate_trace H E H,
    pow_succ, sq, ← Matrix.mul_assoc]
  ring

/-! ## Removing the diagonal part of the long cycles -/

def part (d : ℕ) (i : Index) : ℝ × Step := (select i d, (chartTerms i).2)

/-- The diagonal seen by tests against the vertex algebra. -/
def contraction : Step → ℝ × Weight
  | .two a t c => (t.avg / 4, a * c)
  | _ => (0, 1)

def diagonalTerms (i : Index) : ℝ × Step :=
  let z := contraction (chartTerms i).2
  ((chartTerms i).1 * z.1, .diag z.2)

def centerLayer (K : Type) [Field K] [Fintype K] [DecidableEq K] (b : ℝ) :=
  layer K b 2 - combo K b diagonalTerms

private theorem contracted_pair (b : ℝ) (p : Weight) (u : Step) (r : ℝ) :
    (if degree u = 2 then r else 0) * pairFormula Weight.avg b (.diag p) u =
      r * (contraction u).1 * pairFormula Weight.avg b (.diag p) (.diag (contraction u).2) := by
  cases u <;> simp [degree, contraction, pairFormula, Weight.comm, Weight.swap]
  ring

private theorem pair_combo (b : ℝ) (p : Weight) (s : Index → ℝ × Step) :
    normTrace (p.diag K * combo K b s) =
      ∑ i, (s i).1 * normTrace (run K b (.diag p) * run K b (s i).2) := by
  simp only [combo, Matrix.mul_sum, Matrix.mul_smul, trace_sum, normTrace_smul', run]

def inserted (b : ℝ) (s t : Index → ℝ × Step) :=
  ∑ i, ∑ j, ∑ k, (diagonalTerms i).1 * (s j).1 * (t k).1 *
    shortMain b (diagonalTerms i).2 (s j).2 (t k).2

private theorem short_diag (b : ℝ) (p : Weight) (u v : Step) (hu : degree u = 1)
    (hv : degree v = 2) :
    shortMain b (.diag p) u v = 0 ∧ shortMain b (.diag p) v u = 0 := by
  cases u <;> cases v <;> simp [degree, shortMain, shorten, fuse, pairFormula] at *

private theorem inserted_zero (b : ℝ) :
    inserted b (part 1) (part 2) = 0 ∧ inserted b (part 2) (part 1) = 0 := by
  have h (i j k : Index) := short_diag b (contraction (chartTerms i).2).2
    (chartTerms j).2 (chartTerms k).2
  constructor <;> unfold inserted <;>
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => sum_eq_zero fun k _ => ?_
  · by_cases hj : degree (chartTerms j).2 = 1 <;> by_cases hk : degree (chartTerms k).2 = 2
    · simp only [part, diagonalTerms, (h i j k hj hk).1, mul_zero]
    all_goals simp [part, select, hj, hk]
  · by_cases hj : degree (chartTerms j).2 = 2 <;> by_cases hk : degree (chartTerms k).2 = 1
    · simp only [part, diagonalTerms, (h i k j hk hj).2, mul_zero]
    all_goals simp [part, select, hj, hk]

private theorem inserted_edge (b : ℝ) : inserted b diagonalTerms (part 1) = 0 := by
  unfold inserted
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => sum_eq_zero fun k _ => ?_
  simp only [diagonalTerms, part, select, shortMain, shorten, fuse, Option.elim_some]
  cases (chartTerms k).2 <;> simp [degree, pairFormula]

private theorem inserted_contract (b : ℝ) :
    inserted b diagonalTerms (part 2) = inserted b diagonalTerms diagonalTerms := by
  unfold inserted
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  have h := contracted_pair b ((contraction (chartTerms i).2).2 *
    (contraction (chartTerms j).2).2) (chartTerms k).2 (chartTerms k).1
  simp only [diagonalTerms, part, select, shortMain, shorten, fuse, Option.elim_some]
  rw [mul_assoc _ _ (pairFormula _ _ _ _), mul_assoc _ _ (pairFormula _ _ _ _), h]

section Centered

variable (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
variable (hq : ∀ n, Fintype.card (F n) % 4 = 1)
  (hg : Tendsto (fun n => Fintype.card (F n)) atTop atTop)

include hq hg

theorem centered_against_diagonal (b : ℝ) (p : Weight) :
    Tendsto (fun n => normTrace (p.diag (F n) * centerLayer (F n) b)) atTop (𝓝 0) := by
  have ht (s : Index → ℝ × Step) :
      Tendsto (fun n => normTrace (p.diag (F n) * combo (F n) b s)) atTop
        (𝓝 (∑ i, (s i).1 * pairFormula Weight.avg b (.diag p) (s i).2)) := by
    simp only [pair_combo]
    exact tendsto_finsetSum univ fun i _ =>
      (pair_limit F hq hg b (.diag p) (s i).2).const_mul _
  have he (i : Index) : (part 2 i).1 * pairFormula Weight.avg b (.diag p) (part 2 i).2 =
      (diagonalTerms i).1 * pairFormula Weight.avg b (.diag p) (diagonalTerms i).2 := by
    exact contracted_pair b p (chartTerms i).2 (chartTerms i).1
  have h := (ht (part 2)).sub (ht diagonalTerms)
  simp only [he, sub_self] at h
  refine h.congr fun n => ?_
  rw [centerLayer, Matrix.mul_sub, normTrace, normTrace, normTrace, Matrix.trace_sub, sub_div]
  rfl

private theorem tendsto_inserted (b : ℝ) (s t : Index → ℝ × Step) :
    Tendsto (fun n => normTrace (combo (F n) b diagonalTerms * combo (F n) b s *
      combo (F n) b t)) atTop (𝓝 (inserted b s t)) := by
  simp only [mixed_sum, inserted]
  refine tendsto_finsetSum univ fun i _ => tendsto_finsetSum univ fun j _ =>
    tendsto_finsetSum univ fun k _ => Tendsto.const_mul _ ?_
  have h : ¬5 ≤ degree (diagonalTerms i).2 + degree (s j).2 + degree (t k).2 := by
    have hi : degree (diagonalTerms i).2 = 0 := rfl
    have hj := degree_bound (s j).2
    have hk := degree_bound (t k).2
    omega
  simpa only [longPart, h, ↓reduceIte, sub_zero] using
    short_limit F hq hg b (diagonalTerms i).2 (s j).2 (t k).2

end Centered

private theorem trace_sub' (A B : ChartMat K) :
    normTrace (A - B) = normTrace A - normTrace B := by
  rw [normTrace, Matrix.trace_sub, sub_div]
  rfl

private theorem recenter (E H J : ChartMat K) :
    normTrace (H ^ 3) + 3 * normTrace (E * H ^ 2) -
      (normTrace ((H - J) ^ 3) + 3 * normTrace (E * (H - J) ^ 2)) =
    3 * normTrace (J * H * H) - 3 * normTrace (J * J * H) + normTrace (J * J * J) +
      3 * (normTrace (J * E * H) + normTrace (J * H * E) - normTrace (J * J * E)) := by
  simp only [pow_succ, pow_zero, one_mul, Matrix.sub_mul, Matrix.mul_sub,
    ← Matrix.mul_assoc, trace_sub']
  rw [rotate_trace H H J, rotate_trace H J H, rotate_trace H J J, rotate_trace J H J,
    rotate_trace H J J, rotate_trace E H J, rotate_trace H J E, rotate_trace E J H,
    rotate_trace E J J]
  ring

/-- Only the centered degree-two layer and its mixed trace with the ordinary
edge layer remain. Neither term is assumed to have mean zero. -/
def centeredCubicRest (K : Type) [Field K] [Fintype K] [DecidableEq K] (b : ℝ) :=
  normTrace (centerLayer K b ^ 3) + 3 * normTrace (layer K b 1 * centerLayer K b ^ 2)

def centeredCubicKnown (b : ℝ) :=
  cubicKnown b + (3 * inserted b (part 2) (part 2) - 2 * inserted b diagonalTerms diagonalTerms)

theorem tendsto_centered_cube (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, Fintype (F n)]
    [∀ n, DecidableEq (F n)] (hq : ∀ n, Fintype.card (F n) % 4 = 1)
    (hg : Tendsto (fun n => Fintype.card (F n)) atTop atTop) (b : ℝ) :
    Tendsto (fun n => normTrace (chartCompressed (K := F n) chartShift b ^ 3) -
      centeredCubicRest (F n) b) atTop (𝓝 (centeredCubicKnown b)) := by
  have ht := tendsto_inserted F hq hg b
  have h := (((ht (part 2) (part 2)).const_mul 3).sub
    ((ht diagonalTerms (part 2)).const_mul 3) |>.add (ht diagonalTerms diagonalTerms)).add
    ((((ht (part 1) (part 2)).add (ht (part 2) (part 1))).sub
      (ht diagonalTerms (part 1))).const_mul 3)
  have he : Tendsto (fun n => cubicRest (F n) b - centeredCubicRest (F n) b)
      atTop (𝓝 (3 * inserted b (part 2) (part 2) -
        2 * inserted b diagonalTerms diagonalTerms)) := by
    rw [inserted_contract, (inserted_zero b).1, (inserted_zero b).2, inserted_edge] at h
    convert h using 1
    · funext n
      rw [cubicRest_eq, centeredCubicRest, centerLayer]
      exact recenter _ _ _
    · congr 1
      ring
  simpa only [sub_add_sub_cancel, centeredCubicKnown] using (tendsto_short_cube F hq hg b).add he

theorem centered_cube_limit_iff (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, Fintype (F n)]
    [∀ n, DecidableEq (F n)] (hq : ∀ n, Fintype.card (F n) % 4 = 1)
    (hg : Tendsto (fun n => Fintype.card (F n)) atTop atTop) (b L : ℝ) :
    Tendsto (fun n => normTrace (chartCompressed (K := F n) chartShift b ^ 3)) atTop (𝓝 L) ↔
      Tendsto (fun n => centeredCubicRest (F n) b) atTop (𝓝 (L - centeredCubicKnown b)) := by
  have ht := tendsto_centered_cube F hq hg b
  constructor
  · intro h
    simpa only [sub_sub_cancel] using h.sub ht
  · intro h
    simpa only [sub_add_cancel, add_sub_cancel] using ht.add h

/-! ## The three isotypic components -/

def standardSector (K : Type) [Field K] [Fintype K] [DecidableEq K] : ChartMat K :=
  1 - trivialSector K - signProj K

theorem sign_trivial (hq : Fintype.card K % 4 = 1) :
    signProj K * trivialSector K = 0 := by
  rw [signProj, Matrix.smul_mul, Matrix.sum_mul]
  simp only [Matrix.smul_mul, trivialSector_fixed hq, ← Finset.sum_smul,
    QuartetWordExpansion.sum_sign_perm_fin_three, zero_smul, smul_zero]

theorem trivial_sign (hq : Fintype.card K % 4 = 1) :
    trivialSector K * signProj K = 0 := by
  simpa only [Matrix.transpose_mul, signProj_isSymm.eq, (trivialSector_isSymm K).eq,
    Matrix.transpose_zero] using congrArg Matrix.transpose (sign_trivial hq)

theorem standard_projection (hq : Fintype.card K % 4 = 1) :
    standardSector K * standardSector K = standardSector K := by
  simp only [standardSector, sub_mul, one_mul, mul_sub, mul_one, trivial_sign hq, sign_trivial hq,
    trivialSector_projection hq, signProj_mul_self hq]
  abel

theorem standard_isSymm (K : Type) [Field K] [Fintype K] [DecidableEq K] :
    (standardSector K).IsSymm := by
  simp only [Matrix.IsSymm, standardSector, Matrix.transpose_sub, Matrix.transpose_one,
    (trivialSector_isSymm K).eq, signProj_isSymm.eq]

def Equivariant (A : ChartMat K) : Prop :=
  ∀ π : Equiv.Perm (Fin 3), Commute (permMat K π) A

theorem run_equivariant (hq : Fintype.card K % 4 = 1) (b : ℝ) (u : Step) :
    Equivariant (run K b u) := by
  intro π
  have hd (a : Weight) : Commute (permMat K π) (a.diag K) :=
    Rows9And11And12OutlierSectorBridge.diag_commute hq π a.fn
  have hx : Commute (permMat K π) (localX K) := commute_permMat_localX hq π
  have hm : Commute (permMat K π) (opBb K b) := commute_permMat_opBb hq π b
  cases u with
  | diag a => exact hd a
  | edge a c => exact ((hd a).mul_right hx).mul_right (hd c)
  | two a t c => exact ((((hd a).mul_right hx).mul_right (hd t)).mul_right hx).mul_right (hd c)
  | mark a c => exact ((hd a).mul_right hm).mul_right (hd c)

theorem chart_equivariant (hq : Fintype.card K % 4 = 1) (b : ℝ) :
    Equivariant (chartCompressed (K := K) chartShift b) := by
  rw [chart_expansion hq, combo]
  intro π
  change _ * _ = _ * _
  rw [Matrix.mul_sum, Matrix.sum_mul]
  exact sum_congr rfl fun i _ =>
    ((run_equivariant hq b (chartTerms i).2 π).smul_right (chartTerms i).1).eq

theorem sandwich_equivariant (hq : Fintype.card K % 4 = 1) (p : Test) (b : ℝ) :
    Equivariant (finiteSandwichOp K p b) := fun π => commute_finiteSandwichOp hq π p b

theorem Equivariant.projections {A : ChartMat K} (h : Equivariant A) :
    Commute (trivialSector K) A ∧ Commute (signProj K) A ∧ Commute (standardSector K) A := by
  have ht : Commute (trivialSector K) A := by
    change _ * _ = _ * _
    rw [trivialSector, Matrix.smul_mul, Matrix.mul_smul, Matrix.sum_mul, Matrix.mul_sum]
    exact congrArg _ (sum_congr rfl fun π _ => (h π).eq)
  have hs : Commute (signProj K) A := commute_signProj_of_commute_permMat (fun π => (h π).eq)
  exact ⟨ht, hs, ((Commute.one_left _).sub_left ht).sub_left hs⟩

private theorem proj_pow {P A : ChartMat K} (hp : P * P = P) (hc : Commute P A) (k : ℕ) :
    (P * A) ^ (k + 1) = P * A ^ (k + 1) := by
  rw [hc.mul_pow, pow_succ']
  have h (n : ℕ) : P * P ^ n = P := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', ← Matrix.mul_assoc, hp, ih]
  rw [h]

/-- Common normalization by the dimension of the full chart. The power is positive
so that the zero extension of each sector adds nothing. -/
theorem sector_power (hq : Fintype.card K % 4 = 1) {A : ChartMat K}
    (h : Equivariant A) (k : ℕ) :
    normTrace (A ^ (k + 1)) = normTrace ((trivialSector K * A) ^ (k + 1)) +
      normTrace ((signProj K * A) ^ (k + 1)) + normTrace ((standardSector K * A) ^ (k + 1)) := by
  obtain ⟨ht, hs, hr⟩ := h.projections
  rw [proj_pow (trivialSector_projection hq) ht, proj_pow (signProj_mul_self hq) hs,
    proj_pow (standard_projection hq) hr, ← normTrace_add', ← normTrace_add',
    ← Matrix.add_mul, ← Matrix.add_mul,
    show trivialSector K + signProj K + standardSector K = 1 by unfold standardSector; abel,
    Matrix.one_mul]

/-- Contribution to variance about the global mean. -/
def sectorVariance (P A : ChartMat K) :=
  normTrace ((P * (normTrace A • 1 - A)) ^ 2)

theorem sector_variance (hq : Fintype.card K % 4 = 1) (hn : 13 ≤ Fintype.card K)
    {A : ChartMat K} (h : Equivariant A) :
    variance A = sectorVariance (trivialSector K) A + sectorVariance (signProj K) A +
      sectorVariance (standardSector K) A := by
  have he : Equivariant (normTrace A • 1 - A) :=
    fun π => ((Commute.one_right _).smul_right _).sub_right (h π)
  refine Eq.trans ?_ (sector_power hq he 1)
  change variance A = normTrace ((normTrace A • 1 - A) ^ 2)
  rw [shifted_square hq hn, variance]
  ring

private theorem sector_nonneg {A P : ChartMat K} (ha : A.IsSymm) (hp : P.IsSymm)
    (h : Commute P A) : 0 ≤ sectorVariance P A := by
  rw [sectorVariance, sq]
  apply normTrace_mul_self_nonneg
  simp only [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_smul,
    Matrix.transpose_one, hp.eq, ha.eq]
  exact (((Commute.one_right _).smul_right _).sub_right h).eq.symm

theorem sector_variances_nonneg {A : ChartMat K} (ha : A.IsSymm) (h : Equivariant A) :
    0 ≤ sectorVariance (trivialSector K) A ∧ 0 ≤ sectorVariance (signProj K) A ∧
      0 ≤ sectorVariance (standardSector K) A := by
  obtain ⟨ht, hs, hr⟩ := h.projections
  exact ⟨sector_nonneg ha (trivialSector_isSymm K) ht, sector_nonneg ha signProj_isSymm hs,
    sector_nonneg ha (standard_isSymm K) hr⟩

/-- In an eigenbasis, the symmetry can mix indices only within an eigenspace.
This applies to discontinuous cutoffs and repeated eigenvalues. -/
theorem Equivariant.spectral {A : ChartMat K} (h : Equivariant A) (ha : A.IsHermitian)
    (f : ℝ → ℝ) : Equivariant (specFun ha f) := by
  intro π
  let U := (Unitary.conjStarAlgAut ℝ _ ha.eigenvectorUnitary).toAlgEquiv
  let R := U.symm (permMat K π)
  have hr : U R = permMat K π := U.apply_symm_apply _
  have hd : U (diagonal ha.eigenvalues) = A := specFun_id ha
  have he : R * diagonal ha.eigenvalues = diagonal ha.eigenvalues * R := by
    apply U.injective
    rw [map_mul, map_mul, hr, hd]
    exact (h π).eq
  have hf : R * diagonal (f ∘ ha.eigenvalues) = diagonal (f ∘ ha.eigenvalues) * R := by
    ext i j
    have hij := congrFun (congrFun he i) j
    simp only [mul_diagonal, diagonal_mul, Function.comp_apply] at hij ⊢
    by_cases hz : R i j = 0
    · simp [hz]
    rw [mul_comm _ (R i j)] at hij
    rw [mul_left_cancel₀ hz hij, mul_comm]
  change permMat K π * U _ = U _ * permMat K π
  rw [← hr, ← map_mul, ← map_mul, hf]

def sectorMass {A : ChartMat K} (P : ChartMat K) (ha : A.IsHermitian) (ε : ℝ) :=
  normTrace ((P * tailPart ha ε) ^ 2)

theorem sector_tail (hq : Fintype.card K % 4 = 1) {A : ChartMat K}
    (h : Equivariant A) (ha : A.IsHermitian) (ε : ℝ) :
    normTrace (tailPart ha ε * tailPart ha ε) =
      sectorMass (trivialSector K) ha ε + sectorMass (signProj K) ha ε +
        sectorMass (standardSector K) ha ε := by
  rw [← sq]
  exact sector_power hq (h.spectral ha (tailFun ε)) 1

theorem sector_masses_nonneg {A : ChartMat K} (h : Equivariant A)
    (ha : A.IsHermitian) (ε : ℝ) :
    0 ≤ sectorMass (trivialSector K) ha ε ∧ 0 ≤ sectorMass (signProj K) ha ε ∧
      0 ≤ sectorMass (standardSector K) ha ε := by
  have hn (P : ChartMat K) (hp : P.IsSymm) (hc : Commute P (tailPart ha ε)) :
      0 ≤ sectorMass P ha ε := by
    rw [sectorMass, sq]
    apply normTrace_mul_self_nonneg
    rw [Matrix.IsSymm, Matrix.transpose_mul, hp.eq, (tailPart_isSymm ha ε).eq, hc.eq]
  obtain ⟨ht, hs, hr⟩ := (h.spectral ha (tailFun ε)).projections
  exact ⟨hn _ (trivialSector_isSymm K) ht, hn _ signProj_isSymm hs,
    hn _ (standard_isSymm K) hr⟩

/-- tail condition with one isotypic component retained. -/
def TailOn (A P : Family) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∀ᶠ q in atTop,
    ∀ [Fact q.Prime], q % 4 = 1 →
      ∃ ha : (A q).IsHermitian, Real.log (q : ℝ) * sectorMass (P q) ha ε ≤ δ

def SectorTails (A : Family) : Prop :=
  TailOn A (fun q => trivialSector (ZMod q)) ∧ TailOn A (fun q => signProj (ZMod q)) ∧
    TailOn A (fun q => standardSector (ZMod q))

theorem bulkTail_iff_sectors {A : Family}
    (h : ∀ q [Fact q.Prime], q % 4 = 1 → Equivariant (A q)) :
    BulkTail A ↔ SectorTails A := by
  constructor
  · intro ht
    have aux (P : Family) (hp : ∀ q [Fact q.Prime], q % 4 = 1 →
        ∀ (ha : (A q).IsHermitian) (ε : ℝ), sectorMass (P q) ha ε ≤
          normTrace (tailPart ha ε * tailPart ha ε)) : TailOn A P := by
      intro ε he δ hd
      filter_upwards [ht ε he δ hd, eventually_ge_atTop 1] with q hq h1
      intro inst h4
      obtain ⟨ha, hb⟩ := hq h4
      have hn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast h1)
      exact ⟨ha, (mul_le_mul_of_nonneg_left (hp q h4 ha ε) hn).trans hb⟩
    refine ⟨aux _ ?_, aux _ ?_, aux _ ?_⟩ <;> intro q inst h4 ha ε <;>
      rw [sector_tail (by simpa using h4) (h q h4)] <;>
      obtain ⟨h₁, h₂, h₃⟩ := sector_masses_nonneg (h q h4) ha ε <;> linarith
  · rintro ⟨ht, hs, hr⟩ ε he δ hd
    have hδ : 0 < δ / 3 := by positivity
    filter_upwards [ht ε he _ hδ, hs ε he _ hδ, hr ε he _ hδ] with q h₁ h₂ h₃
    intro inst h4
    obtain ⟨ha, h₁⟩ := h₁ h4
    obtain ⟨_, h₂⟩ := h₂ h4
    obtain ⟨_, h₃⟩ := h₃ h4
    refine ⟨ha, ?_⟩
    rw [sector_tail (by simpa using h4) (h q h4), mul_add, mul_add]
    linarith

theorem compressed_bulkTail_iff (b : ℝ) :
    BulkTail (compressed b) ↔ SectorTails (compressed b) :=
  bulkTail_iff_sectors fun _ _ hq => chart_equivariant (by simpa using hq) b

theorem sandwich_bulkTail_iff (p : Test) (b : ℝ) :
    BulkTail (negativeSandwich p b) ↔ SectorTails (negativeSandwich p b) :=
  bulkTail_iff_sectors fun _ _ hq π =>
    (sandwich_equivariant (by simpa using hq) p b π).neg_right

end Paley.FreeProb.Row12AndRows911BulkMomentsPush

end
