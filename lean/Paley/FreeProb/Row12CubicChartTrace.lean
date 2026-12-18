/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Frozen.Theorems.NecklaceEstimate
public import Paley.FreeProb.Row12AndRows911BulkMoments
import all Paley.FreeProb.Row12AndRows911BulkMoments
import all Paley.FreeProb.Row12GrowingShiftedMomentsBridge
import all Paley.FreeProb.Row12ChebyshevBasisAndMarkedTwoReduction
import Mathlib.Tactic

/-!
# The two long traces in the cubic chart moment

Join the end weights cyclically. The three remaining sides are single edges,
centered double edges or marks. We separate repeated vertices from the triangle
on three distinct vertices. The latter requires a new correlation estimate.

The proposed limit is a semicircle integral. The convergence theorem below is
conditional. In particular, a pair estimate does not evaluate a triangle of marks.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.FreeProb.Row12CubicChartTracePush

open Paley.Spectral Paley.Quartet Matrix Filter Topology Finset
open Polynomial hiding degree monomial
open Row12CenteredCycleExpansionPush Row12GrowingShiftedMomentsBridge
open Row12SecondMomentPush Row12FromOpenWordBridge ChartToOpenPathComparison
open FiveFaceCliqueBridge TwoCopiesRowLimitBridge Row12TwoCopyOperatorBridge
open Row12SpectralTailAndAnchorBridge Row12IndependentMarkBridge Row12DistinctTripleRepair
open CliqueFrameArithmeticBridge QuartetFreeMoments Row10AndRow7OpenWordBridge
open Row12AndRows911BulkMomentsPush Row12ChebyshevBasisAndMarkedTwoReductionPush
open Rows9And11And12OutlierSectorBridge

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

local notation "Wgt" => Row12AndRows911BulkMomentsPush.Weight
local notation "Q" => (Fintype.card K : ℝ)
local notation "R" => Real.sqrt Q
local notation "L" => localX K

/-- A mark carries its own interpolation parameter. -/
inductive Side (α : Type) where
  | edge
  | two (t : α)
  | mark (b : ℝ)

/-- A side with both vertex factors attached. -/
structure Term where
  left : Wgt
  side : Side Wgt
  right : Wgt

def core (K : Type) [Field K] [Fintype K] [DecidableEq K] : Side Wgt → ChartMat K
  | .edge => localX K
  | .two t => localX K * t.diag K * localX K - (t.avg / 4) • (1 : ChartMat K)
  | .mark b => opBb K b

def block (K : Type) [Field K] [Fintype K] [DecidableEq K] (u : Term) :=
  u.left.diag K * core K u.side * u.right.diag K

/-- Each trace has three joins. For example, the first vertex carries the
last right weight times the first left weight. -/
def circuit (A B C : ChartMat K) := normTrace (A * B * C)

theorem circuit_rotate (A B C : ChartMat K) : circuit A B C = circuit B C A :=
  rotate_trace A B C

def word (K : Type) [Field K] [Fintype K] [DecidableEq K] (p r s : Wgt)
    (a c d : Side Wgt) :=
  circuit (p.diag K * core K a) (r.diag K * core K c) (s.diag K * core K d)

theorem join_word (u v w : Term) :
    circuit (block K u) (block K v) (block K w) =
      word K (w.right * u.left) (u.right * v.left) (v.right * w.left)
        u.side v.side w.side := by
  unfold block word circuit normTrace
  rw [← Matrix.mul_assoc _ _ (w.right.diag K), Matrix.trace_mul_comm]
  simp only [Weight.diag_mul, Matrix.mul_assoc]

/-- Degree one has just the edge. At degree two the double edge is already centered. -/
def weighted (b : ℝ) (d : ℕ) (i : Index) : ℝ × Term :=
  let u := chartTerms i
  match u.2 with
  | .diag .. => (0, ⟨1, .edge, 1⟩)
  | .edge a c => (if d = 1 then u.1 else 0, ⟨a, .edge, c⟩)
  | .two a t c => (if d = 2 then u.1 else 0, ⟨a, .two t, c⟩)
  | .mark a c => (if d = 2 then u.1 else 0, ⟨a, .mark b, c⟩)

def mixture (K : Type) [Field K] [Fintype K] [DecidableEq K] (b : ℝ) (d : ℕ) :=
  ∑ i, (weighted b d i).1 • block K (weighted b d i).2

theorem mixture_one (b : ℝ) : mixture K b 1 = layer K b 1 := by
  unfold mixture layer combo
  refine sum_congr rfl fun i _ => ?_
  simp only [weighted]
  cases (chartTerms i).2 <;> simp [degree, block, core, run]

theorem mixture_two (b : ℝ) : mixture K b 2 = centerLayer K b := by
  unfold mixture centerLayer layer combo
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [weighted, diagonalTerms]
  cases (chartTerms i).2 <;>
    simp [degree, contraction, block, core, run, Weight.diag_mul, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_assoc, smul_sub, smul_smul]

def collect (b : ℝ) (d : ℕ) (f : Term → Term → Term → ℝ) :=
  ∑ i, ∑ j, ∑ k, (weighted b d i).1 * (weighted b 2 j).1 * (weighted b 2 k).1 *
    f (weighted b d i).2 (weighted b 2 j).2 (weighted b 2 k).2

def monomial (K : Type) [Field K] [Fintype K] [DecidableEq K] (u v w : Term) :=
  word K (w.right * u.left) (u.right * v.left) (v.right * w.left) u.side v.side w.side

private theorem collect_exact (b : ℝ) (d : ℕ) :
    collect b d (monomial K) = circuit (mixture K b d) (mixture K b 2) (mixture K b 2) := by
  unfold collect monomial
  simp only [← join_word, circuit, mixture]
  rw [Matrix.sum_mul, Matrix.sum_mul]
  simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Row12AndRows911BulkMomentsPush.trace_sum, normTrace_smul', Finset.mul_sum,
    mul_assoc, mul_comm, mul_left_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

/-- The four ordered families are EMM, EMT, ETM and ETT. -/
theorem degree_five_exact (b : ℝ) :
    normTrace (layer K b 1 * centerLayer K b ^ 2) = collect b 1 (monomial K) := by
  rw [collect_exact, mixture_one, mixture_two, circuit, sq, Matrix.mul_assoc]

/-- All eight choices from M and T occur, with each orientation retained. -/
theorem degree_six_exact (b : ℝ) :
    normTrace (centerLayer K b ^ 3) = collect b 2 (monomial K) := by
  rw [collect_exact, mixture_two, circuit, pow_succ, sq]

/-- With three successive inner weights, the three types of contractions are
one triple, a pair and a singleton, and three singletons. -/
def inner {α : Type} [Mul α] (m : α → ℝ) (t u v : α) :=
  m (t * u * v) / 64 -
    (m t * m (u * v) + m u * m (v * t) + m v * m (t * u)) / 256 +
    m t * m u * m v / 512

def factor {α : Type} : Side α → ℝ
  | .edge => 0
  | .two _ => 1
  | .mark b => 1 - b

def middle {α : Type} [One α] : Side α → α
  | .two t => t
  | _ => 1

def prediction3 {α : Type} [Mul α] [One α] (m : α → ℝ) (p r s : α)
    (a c d : Side α) :=
  m p * m r * m s * (factor a * factor c * factor d) *
    inner m (middle a) (middle c) (middle d)

def mainTerm (u v w : Term) :=
  prediction3 Weight.avg (w.right * u.left) (u.right * v.left) (v.right * w.left)
    u.side v.side w.side

def chartCube (b : ℝ) := centeredCubicKnown b + collect b 2 mainTerm

theorem three_marks (p r s : Wgt) (a c d : ℝ) :
    prediction3 Weight.avg p r s (.mark a) (.mark c) (.mark d) =
      p.avg * r.avg * s.avg * ((1 - a) * (1 - c) * (1 - d)) * (3 / 512) := by
  have he : (1 : Wgt) * 1 = 1 := Weight.mul_eq (one_mul (1 : Wgt).fn)
  simp only [prediction3, factor, middle, inner, he, Weight.avg_one]
  ring

/-! ## Removing collisions

The diagonal of a centered double edge is small even though the double edge can
have operator norm of order one. A mark or a single edge has exactly zero diagonal.
-/

def off (A : ChartMat K) := A - Matrix.diagonal A.diag

theorem off_apply (A : ChartMat K) (x y : localSet K) :
    off A x y = if x = y then 0 else A x y := by
  by_cases h : x = y <;> simp [off, h]

def distinct (A B C : ChartMat K) := circuit (off A) (off B) (off C)

theorem distinct_sum (A B C : ChartMat K) :
    distinct A B C = (∑ x, ∑ z, ∑ y,
      if x ≠ y ∧ y ≠ z ∧ z ≠ x then A x y * B y z * C z x else 0) /
        Fintype.card (localSet K) := by
  simp only [distinct, circuit, normTrace, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Finset.sum_mul, off_apply]
  congr 1
  refine sum_congr rfl fun x _ => sum_congr rfl fun z _ => sum_congr rfl fun y _ => ?_
  split_ifs <;> grind

private theorem trace_bound {A : ChartMat K} {a : ℝ} (h : matOpNormLe A a) :
    |normTrace A| ≤ a := by
  rw [normTrace, abs_div, Nat.abs_cast]
  apply div_le_of_le_mul₀ (by positivity) h.1
  rw [mul_comm]
  exact QuartetWordExpansion.abs_trace_le_card_mul_of_matOpNormLe h

private theorem off_bound {A : ChartMat K} {a : ℝ} (h : matOpNormLe A a) :
    matOpNormLe (off A) (a + a) :=
  matOpNormLe_sub h (matOpNormLe_diagonal h.1
    (fun i => QuartetWordExpansion.abs_diag_le_of_matOpNormLe h i))

private theorem one_collision {A B C : ChartMat K} {a b c : ℝ}
    (ha : ∀ x, |A x x| ≤ a / R) (hna : 0 ≤ a)
    (hb : matOpNormLe B b) (hc : matOpNormLe C c) :
    |circuit A B C - circuit (off A) B C| ≤ a * b * c / R := by
  have hd : matOpNormLe (Matrix.diagonal A.diag) (a / R) :=
    matOpNormLe_diagonal (by positivity) ha
  simp only [circuit, off, Matrix.sub_mul, trace_sub', sub_sub_cancel]
  rw [← div_mul_eq_mul_div, ← div_mul_eq_mul_div]
  exact trace_bound (matOpNormLe_mul (matOpNormLe_mul hd hb) hc)

/-- The error from all three possible equalities of outer vertices. -/
theorem abs_collisions {A B C : ChartMat K} {a b c x y z : ℝ}
    (ha : matOpNormLe A a) (hb : matOpNormLe B b) (hc : matOpNormLe C c)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hA : ∀ i, |A i i| ≤ x / R) (hB : ∀ i, |B i i| ≤ y / R)
    (hC : ∀ i, |C i i| ≤ z / R) :
    |circuit A B C - distinct A B C| ≤
      (x * b * c + y * c * (a + a) + z * (a + a) * (b + b)) / R := by
  have h₁ := one_collision hA hx hb hc
  have h₂ := one_collision hB hy hc (off_bound ha)
  have h₃ := one_collision hC hz (off_bound ha) (off_bound hb)
  rw [circuit_rotate (off A)] at h₁
  rw [circuit_rotate (off B)] at h₂
  rw [circuit_rotate (off C)] at h₃
  rw [distinct, add_div, add_div]
  exact (abs_sub_le _ (circuit C (off A) (off B)) _).trans
    (add_le_add ((abs_sub_le _ (circuit B C (off A)) _).trans (add_le_add h₁ h₂)) h₃)

def polyCore (K : Type) [Field K] [Fintype K] [DecidableEq K] : Side ℝ[X] → ChartMat K
  | .edge => localX K
  | .two t => sandwich K t - (mean t / 4) • (1 : ChartMat K)
  | .mark b => opBb K b

def leg (K : Type) [Field K] [Fintype K] [DecidableEq K] (p : ℝ[X]) (a : Side ℝ[X]) :=
  D K p * polyCore K a

def onInterval (t : ℝ[X]) : C(Set.Icc (-2 : ℝ) 2, ℝ) :=
  ⟨fun x => t.eval x, by fun_prop⟩

def sizePoly (t : ℝ[X]) := ‖onInterval t‖

private theorem eval_bound (hq : Fintype.card K % 4 = 1) (p : ℝ[X]) (x : localSet K) :
    |p.eval (vertexV K x)| ≤ sizePoly p :=
  ContinuousMap.norm_coe_le_norm (onInterval p)
    ⟨_, abs_le.mp (abs_torusVertexV_le_two hq (localToUnit x))⟩

private theorem diag_bound (hq : Fintype.card K % 4 = 1) (p : ℝ[X]) :
    matOpNormLe (D K p) (sizePoly p) :=
  matOpNormLe_diagonal (norm_nonneg _) (eval_bound hq p)

def radius : Side ℝ[X] → ℝ
  | .edge => 1
  | .two t => sizePoly t + |mean t / 4|
  | .mark b => markedNorm b

theorem leg_bound (hq : Fintype.card K % 4 = 1) (p : ℝ[X]) (a : Side ℝ[X]) :
    matOpNormLe (leg K p a) (sizePoly p * radius a) := by
  apply matOpNormLe_mul (diag_bound hq p)
  have hx := matOpNormLe_localX hq
  cases a with
  | edge => exact hx
  | mark b => exact matOpNormLe_opBb hq b
  | two t =>
    simpa only [polyCore, radius, sandwich, one_mul, mul_one] using matOpNormLe_sub
      (matOpNormLe_mul (matOpNormLe_mul hx (diag_bound hq t)) hx)
      (matOpNormLe_smul matOpNormLe_one (mean t / 4))

theorem two_diagonal (hq : Fintype.card K % 4 = 1) (t : ℝ[X]) (x : localSet K) :
    polyCore K (.two t) x x =
      (1 / 4 - 5 / (4 * Q)) * (normTrace (D K t) - mean t) -
        (5 / 4 * mean t + t.eval (vertexV K x)) / Q := by
  have hcard : 4 * (Fintype.card (localSet K) : ℝ) + 5 = Q := by
    rw [Fintype.card_coe]
    have h5 := Paley.Basic.card_ge_five_of_card_mod_four hq
    have := four_mul_card_localSet hq
    exact_mod_cast (show 4 * (localSet K).card + 5 = Fintype.card K by omega)
  have hp : 0 < Q := by positivity
  have ht : (∑ y : localSet K, t.eval (vertexV K y)) =
      (Fintype.card (localSet K) : ℝ) * normTrace (D K t) := by
    rcases isEmpty_or_nonempty (localSet K) with h | h
    · simp
    rw [normTrace, D, trace_diagonal, mul_div_cancel₀ _ (by positivity)]
  have e (y : localSet K) :
      (L * D K t) x y * L y x =
        (t.eval (vertexV K y) - if x = y then t.eval (vertexV K y) else 0) / Q := by
    rw [D, Matrix.mul_diagonal, ← Matrix.transpose_apply L x y, (localX_isSymm hq).eq,
      mul_right_comm, ← sq, localX_apply_sq hq]
    by_cases h : x = y <;> simp [h, div_eq_mul_inv, mul_comm]
  rw [polyCore, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    sandwich, Matrix.mul_apply]
  simp only [e, ← sum_div, sum_sub_distrib, sum_ite_eq, mem_univ, ↓reduceIte, ht]
  field_simp
  linear_combination normTrace (D K t) * hcard

def diagCost : Side ℝ[X] → ℝ
  | .two t => |err t| / 4 + (5 / 4 * |mean t| + sizePoly t)
  | _ => 0

private theorem cost_nonneg (a : Side ℝ[X]) : 0 ≤ diagCost a := by
  cases a <;> simp only [diagCost, sizePoly] <;> positivity

theorem abs_two_diagonal (hq : Fintype.card K % 4 = 1) (hn : 13 ≤ Fintype.card K)
    (t : ℝ[X]) (x : localSet K) :
    |polyCore K (.two t) x x| ≤ diagCost (.two t) / R := by
  have hq' : 13 ≤ Q := by exact_mod_cast hn
  have hr : R ≤ Q := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith⟩
  have hc : |1 / 4 - 5 / (4 * Q)| ≤ 1 / 4 := by
    rw [abs_le]
    constructor
    · rw [le_sub_comm, div_le_iff₀ (by positivity)]
      linarith
    · exact sub_le_self _ (by positivity)
  rw [two_diagonal hq, diagCost]
  conv_rhs => rw [add_div]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    have h := (abs_trace_D hq hn t).trans (div_le_div_of_nonneg_right (le_abs_self _) (by
      positivity))
    exact (mul_le_mul hc h (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  · rw [abs_div, Nat.abs_cast]
    apply (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hr).trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine (abs_add_le _ _).trans (add_le_add ?_ (eval_bound hq t x))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 4)]

theorem abs_leg_diagonal (hq : Fintype.card K % 4 = 1) (hn : 13 ≤ Fintype.card K)
    (p : ℝ[X]) (a : Side ℝ[X]) (x : localSet K) :
    |leg K p a x x| ≤ sizePoly p * diagCost a / R := by
  rw [leg, D, Matrix.diagonal_mul, abs_mul, mul_div_assoc]
  apply mul_le_mul (eval_bound hq p x) _ (abs_nonneg _) (norm_nonneg _)
  cases a with
  | two t => exact abs_two_diagonal hq hn t x
  | edge =>
    have e : L x x = 0 := sq_eq_zero_iff.mp (by simp [localX_apply_sq hq])
    simp [polyCore, diagCost, e]
  | mark b => simp [polyCore, diagCost, opBb, opB0, opB1]

def cost (p r s : ℝ[X]) (a c d : Side ℝ[X]) :=
  let x := sizePoly p * radius a
  let y := sizePoly r * radius c
  let z := sizePoly s * radius d
  sizePoly p * diagCost a * y * z + sizePoly r * diagCost c * z * (x + x) +
    sizePoly s * diagCost d * (x + x) * (y + y)

/-- In particular, this bound is zero for three marks or two marks and one edge. -/
theorem abs_repeated_vertices (hq : Fintype.card K % 4 = 1) (hn : 13 ≤ Fintype.card K)
    (p r s : ℝ[X]) (a c d : Side ℝ[X]) :
    |circuit (leg K p a) (leg K r c) (leg K s d) -
      distinct (leg K p a) (leg K r c) (leg K s d)| ≤ cost p r s a c d / R :=
  abs_collisions (leg_bound hq p a) (leg_bound hq r c) (leg_bound hq s d)
    (mul_nonneg (norm_nonneg _) (cost_nonneg a))
    (mul_nonneg (norm_nonneg _) (cost_nonneg c))
    (mul_nonneg (norm_nonneg _) (cost_nonneg d))
    (abs_leg_diagonal hq hn p a) (abs_leg_diagonal hq hn r c) (abs_leg_diagonal hq hn s d)

/-! ## The unsigned mark

Replacing it by the constant double edge leaves a scalar correction and
a matrix of rank at most one. The two other sides need no cancellation.
-/

theorem abs_unsigned_sub_two (hq : Fintype.card K % 4 = 1) (hn : 13 ≤ Fintype.card K)
    (p : ℝ[X]) {A B : ChartMat K} {a b : ℝ} (ha : matOpNormLe A a) (hb : matOpNormLe B b) :
    |circuit (leg K p (.mark 0)) A B - circuit (leg K p (.two 1)) A B| ≤
      (a * b * sizePoly p + 2 * (a * b) * pairScale 1 p) / R := by
  have hq' : 13 ≤ Q := by exact_mod_cast hn
  have hs : 3 / (4 * Q) ≤ 1 / R := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ Q), sq_nonneg (R - 1)]
  have hi := trace_bound (matOpNormLe_mul (matOpNormLe_mul ha hb) (diag_bound hq p))
  have hj := rank_bound hq hn 1 p (matOpNormLe_mul ha hb)
  simp only [pairing, D_one, Matrix.one_mul] at hj
  have e : polyCore K (.mark 0) = polyCore K (.two 1) +
      (3 / (4 * Q)) • (1 : ChartMat K) + (3 / (2 * Q)) • chartOnes K := by
    simp only [polyCore, opBb, sub_zero, one_smul, zero_smul, add_zero,
      opB0_eq_localX_sq hq, sandwich, D_one, mean_one, Matrix.mul_one]
    module
  rw [circuit_rotate, circuit_rotate (leg K p (.two 1))]
  simp only [circuit, leg, e, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one,
    normTrace_add', normTrace_smul', ← Matrix.mul_assoc, add_assoc, add_sub_cancel_left]
  conv_rhs => rw [add_div]
  refine (abs_add_le _ _).trans (add_le_add ?_ hj)
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3 / (4 * Q))]
  exact (mul_le_mul hs hi (abs_nonneg _) (by positivity)).trans_eq (by ring)

/-- At most one side of a long word is a bare edge. -/
def singles {α : Type} : Side α → ℕ
  | .edge => 1
  | _ => 0

/-- Nonnegative degrees index ordinary convolutions. Only the signed mark
is needed in addition to these and the single edge. -/
inductive BasicSide : Side ℝ[X] → Prop
  | edge : BasicSide .edge
  | two (i : ℕ) : BasicSide (.two (chebUPoly i))
  | signed : BasicSide (.mark 1)

/-! ## Constant ordinary words

Let V be the inclusion of the chart, W = U V and M = U (4 V Vᵀ - I).
Then M W = 4 W X - V and M V = 3 W. The resulting recurrence gives
both odd and even trace identities without choosing an eigenbasis.
-/

section Transfer

local notation "U₀" => projU K
local notation "M₀" => transferM K
local notation "N₀" => (Fintype.card (localSet K) : ℝ)

private def incl (K : Type) [Field K] [Fintype K] [DecidableEq K] :
    Matrix (Option K) (localSet K) ℝ :=
  Matrix.of fun i x => if i = some x.val then 1 else 0

local notation "V₀" => incl K
local notation "W₀" => (projU K * incl K)

private theorem incl_left : V₀ᵀ * V₀ = 1 := by
  ext x y
  simp [incl, Matrix.mul_apply, Matrix.one_apply, Function.swap, eq_comm]

private theorem incl_right : V₀ * V₀ᵀ = localProj K := by
  ext i j
  cases i with
  | none => simp [incl, Matrix.mul_apply, localProj, diagonal_apply]
  | some x =>
    by_cases h : x ∈ localSet K
    · have he (y : localSet K) : some x = some y.val ↔ (⟨x, h⟩ : localSet K) = y := by
        simp [Subtype.ext_iff]
      simp only [incl, Matrix.mul_apply, Matrix.transpose_apply, of_apply, he, ite_mul,
        one_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte, localProj, diagonal_apply, h]
      simp [eq_comm]
    · have he (y : localSet K) : some x ≠ some y.val :=
        fun e => h ((Option.some.inj e).symm ▸ y.property)
      simp [incl, Matrix.mul_apply, localProj, diagonal_apply, h, he]

private theorem incl_chart : V₀ᵀ * W₀ = L := by
  ext x y
  simp [incl, Matrix.mul_apply, localX]

private theorem transfer_eq : M₀ = (4 : ℝ) • (W₀ * V₀ᵀ) - U₀ := by
  rw [transferM, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_assoc, incl_right]

private theorem transfer_w (hq : Fintype.card K % 4 = 1) :
    M₀ * W₀ = (4 : ℝ) • (W₀ * L) - V₀ := by
  rw [transfer_eq, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc W₀,
    incl_chart, ← Matrix.mul_assoc U₀, projU_mul_self hq, Matrix.one_mul]

private theorem transfer_v : M₀ * V₀ = (3 : ℝ) • W₀ := by
  rw [transfer_eq, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc W₀, incl_left,
    Matrix.mul_one]
  module

private theorem transfer_left (hq : Fintype.card K % 4 = 1) :
    V₀ᵀ * (U₀ * M₀) = (3 : ℝ) • V₀ᵀ := by
  rw [transferM, ← Matrix.mul_assoc U₀, projU_mul_self hq, Matrix.one_mul,
    Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ← incl_right,
    ← Matrix.mul_assoc, incl_left, Matrix.one_mul]
  module

private def path (K : Type) [Field K] [Fintype K] [DecidableEq K] (n : ℕ) :=
  (incl K)ᵀ * (transferM K ^ n * (projU K * incl K))

private theorem path_zero : path K 0 = L := by
  rw [path, pow_zero, Matrix.one_mul, incl_chart]

private theorem path_one (hq : Fintype.card K % 4 = 1) :
    path K 1 = (4 : ℝ) • (L * L) - 1 := by
  rw [path, pow_one, transfer_w hq, Matrix.mul_sub, Matrix.mul_smul, incl_left,
    ← Matrix.mul_assoc, incl_chart]

private theorem path_step (hq : Fintype.card K % 4 = 1) (n : ℕ) :
    path K (n + 2) = (4 : ℝ) • (path K (n + 1) * L) - (3 : ℝ) • path K n := by
  unfold path
  rw [pow_succ M₀ (n + 1), Matrix.mul_assoc, transfer_w hq, Matrix.mul_sub,
    Matrix.mul_smul, ← Matrix.mul_assoc _ W₀, pow_succ, Matrix.mul_assoc _ M₀ V₀,
    transfer_v, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
    ← Matrix.mul_assoc _ _ L]

private theorem trace_step (hq : Fintype.card K % 4 = 1) (n : ℕ) :
    (M₀ ^ (n + 3)).trace = (M₀ ^ (n + 1)).trace +
      4 * ((path K (n + 2)).trace - 3 * (path K n).trace) := by
  have e : M₀ * M₀ = (4 : ℝ) • (M₀ * W₀ * V₀ᵀ) -
      (4 : ℝ) • (W₀ * V₀ᵀ * U₀) + 1 := by
    conv_lhs => rhs; rw [transfer_eq]
    rw [Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc]
    conv_lhs => rhs; lhs; rw [transfer_eq]
    rw [Matrix.sub_mul, Matrix.smul_mul, projU_mul_self hq]
    abel
  have g : (M₀ ^ (n + 1) * (M₀ * W₀ * V₀ᵀ)).trace = (path K (n + 2)).trace := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm, path, pow_succ M₀ (n + 1)]
  have f : (M₀ ^ (n + 1) * (W₀ * V₀ᵀ * U₀)).trace = 3 * (path K n).trace := by
    rw [Matrix.mul_assoc W₀, ← Matrix.mul_assoc, Matrix.trace_mul_comm,
      pow_succ', Matrix.mul_assoc M₀, ← Matrix.mul_assoc _ M₀, Matrix.mul_assoc V₀ᵀ,
      transfer_left hq,
      Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, path]
  rw [show M₀ ^ (n + 3) = M₀ ^ (n + 1) * (M₀ * M₀) by rw [← sq, ← pow_add], e,
    Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, g, f]
  simp only [smul_eq_mul]
  ring

private theorem trace_one_transfer (hq : Fintype.card K % 4 = 1) : (M₀).trace = 0 := by
  have he : (U₀).trace = 0 := by
    simp [Matrix.trace, projU, projConfR_diag hq]
  rw [transfer_eq, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_mul_comm W₀,
    incl_chart, trace_localX hq, he, smul_zero, sub_zero]

private theorem trace_two_transfer (hq : Fintype.card K % 4 = 1) :
    (M₀ ^ 2).trace = 16 * (L * L).trace - 4 * N₀ + 6 := by
  have hcard : 4 * N₀ + 5 = Q := by
    rw [Fintype.card_coe]
    have h5 := Paley.Basic.card_ge_five_of_card_mod_four hq
    have := four_mul_card_localSet hq
    exact_mod_cast (show 4 * (localSet K).card + 5 = Fintype.card K by omega)
  have e : M₀ * M₀ = (4 : ℝ) • (M₀ * W₀ * V₀ᵀ) -
      (4 : ℝ) • (W₀ * V₀ᵀ * U₀) + 1 := by
    conv_lhs => rhs; rw [transfer_eq]
    rw [Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc]
    conv_lhs => rhs; lhs; rw [transfer_eq]
    rw [Matrix.sub_mul, Matrix.smul_mul, projU_mul_self hq]
    abel
  have g : (M₀ * W₀ * V₀ᵀ).trace = (path K 1).trace := by
    rw [Matrix.trace_mul_comm, path, pow_one]
  have f : (W₀ * V₀ᵀ * U₀).trace = N₀ := by
    rw [Matrix.mul_assoc W₀, Matrix.trace_mul_comm, Matrix.mul_assoc,
      ← Matrix.mul_assoc U₀, projU_mul_self hq, Matrix.one_mul, incl_left, Matrix.trace_one]
  rw [sq, e, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, g, f,
    path_one hq, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Matrix.trace_one,
    Fintype.card_option, Nat.cast_add, Nat.cast_one]
  simp only [smul_eq_mul]
  linarith

def squarePart (K : Type) [Field K] [Fintype K] [DecidableEq K] :=
  localX K * localX K - (1 / 4 : ℝ) • (1 : ChartMat K)

local macro "trace_expand" : tactic => `(tactic|
  simp only [squarePart, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc, Matrix.trace_sub, Matrix.trace_smul,
    Matrix.trace_one, smul_eq_mul] at *)

/-- The constant degree-five term is controlled by two odd necklace traces. -/
theorem transfer_five (hq : Fintype.card K % 4 = 1) :
    1024 * (L * squarePart K * squarePart K).trace =
      (M₀ ^ 5).trace + 7 * (M₀ ^ 3).trace := by
  have h₃ := trace_step hq 0
  have h₅ := trace_step hq 2
  norm_num only [Nat.reduceAdd, pow_one] at h₃ h₅
  rw [trace_one_transfer hq, path_step hq 0, path_one hq, path_zero] at h₃
  rw [path_step hq 2, path_step hq 1, path_step hq 0, path_one hq, path_zero] at h₅
  trace_expand
  linarith [trace_localX hq]

/-- The term 276 includes the contribution of the three missing chart points
and the finite correction to the chart size. -/
theorem transfer_six (hq : Fintype.card K % 4 = 1) :
    4096 * (squarePart K * squarePart K * squarePart K).trace - 24 * N₀ =
      (M₀ ^ 6).trace + 6 * (M₀ ^ 4).trace + 39 * (M₀ ^ 2).trace - 276 := by
  have h₂ := trace_two_transfer hq
  have h₄ := trace_step hq 1
  have h₆ := trace_step hq 3
  norm_num only [Nat.reduceAdd] at h₄ h₆
  rw [path_step hq 1, path_step hq 0, path_one hq, path_zero] at h₄
  rw [path_step hq 3, path_step hq 2, path_step hq 1, path_step hq 0,
    path_one hq, path_zero] at h₆
  trace_expand
  linarith

/-- Uniform constants in terms of the two-point necklace estimate. -/
def necklaceCost (m : ℕ) : ℝ :=
  3 ^ m * ((Paley.necklace_estimate 2).choose * 3 ^ (m - 2) + 8 * m)

private theorem transfer_bound (hq : Fintype.card K % 4 = 1) (hn : 13 ≤ Fintype.card K)
    {m : ℕ} (hm : 1 ≤ m) : |(M₀ ^ m).trace| ≤ necklaceCost m * R := by
  have hs : 1 ≤ R := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    exact le_trans (by norm_num : (1 : ℝ) ^ 2 ≤ 13) (by exact_mod_cast hn)
  have hc := (Paley.necklace_estimate 2).choose_spec
  have ht := Rows9And11PhysicalVarianceFix.abs_trace_transferM_pow_le hc.1
    (fun K _ _ _ h B hb k hk Z hz => by simpa using hc.2 K h B hb k hk Z hz) hq hm
  unfold necklaceCost
  refine ht.trans ?_
  conv_rhs => rw [mul_assoc, add_mul]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_
    (le_mul_of_one_le_right (by positivity) hs)) (by positivity)
  norm_num

private theorem norm_bound (hq : Fintype.card K % 4 = 1) (hn : 13 ≤ Fintype.card K)
    {x y c : ℝ} (hc : 0 ≤ c) (h : |x - y * N₀| ≤ c * R) :
    |x / N₀ - y| ≤ 7 * c / R := by
  have hcard : 4 * N₀ + 5 = Q := by
    rw [Fintype.card_coe]
    have := four_mul_card_localSet hq
    exact_mod_cast (show 4 * (localSet K).card + 5 = Fintype.card K by omega)
  have hn' : 13 ≤ Q := by exact_mod_cast hn
  have hp : 0 < N₀ := by linarith
  rw [div_sub' hp.ne', mul_comm N₀ y, abs_div, abs_of_pos hp, div_le_div_iff₀ hp (by positivity)]
  apply (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)).trans
  rw [mul_assoc, Real.mul_self_sqrt (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left (show Q ≤ 7 * N₀ by linarith) hc]

private theorem necklace_nonneg (m : ℕ) : 0 ≤ necklaceCost m := by
  have h := (Paley.necklace_estimate 2).choose_spec.1
  unfold necklaceCost
  positivity

def fiveCost := 7 * ((necklaceCost 5 + 7 * necklaceCost 3) / 1024)

def sixCost := 7 * ((necklaceCost 6 + 6 * necklaceCost 4 + 39 * necklaceCost 2 + 276) / 4096)

theorem abs_constant_five (hq : Fintype.card K % 4 = 1) (hn : 13 ≤ Fintype.card K) :
    |circuit L (squarePart K) (squarePart K)| ≤ fiveCost / R := by
  have h₃ := abs_le.mp (transfer_bound hq hn (m := 3) (by decide))
  have h₅ := abs_le.mp (transfer_bound hq hn (m := 5) (by decide))
  unfold circuit normTrace fiveCost
  rw [← sub_zero (Matrix.trace _ / _)]
  apply norm_bound hq hn
  · have h3 := necklace_nonneg 3
    have h5 := necklace_nonneg 5
    positivity
  · rw [abs_le]
    constructor <;> linarith [transfer_five hq]

theorem abs_constant_six (hq : Fintype.card K % 4 = 1) (hn : 13 ≤ Fintype.card K) :
    |circuit (squarePart K) (squarePart K) (squarePart K) - 3 / 512| ≤ sixCost / R := by
  have h₂ := abs_le.mp (transfer_bound hq hn (m := 2) (by decide))
  have h₄ := abs_le.mp (transfer_bound hq hn (m := 4) (by decide))
  have h₆ := abs_le.mp (transfer_bound hq hn (m := 6) (by decide))
  have hs : 1 ≤ R := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    exact le_trans (by norm_num : (1 : ℝ) ^ 2 ≤ 13) (by exact_mod_cast hn)
  unfold circuit normTrace sixCost
  apply norm_bound hq hn
  · have h2 := necklace_nonneg 2
    have h4 := necklace_nonneg 4
    have h6 := necklace_nonneg 6
    positivity
  · rw [abs_le]
    constructor <;> linarith [transfer_six hq]

/-- Uniform cost of changing one constant double edge to an unsigned mark
in a circuit whose other sides have norm at most three. -/
def markCost3 := 3 * 3 * sizePoly 1 + 2 * (3 * 3) * pairScale 1 1

private theorem switch_bound (hq : Fintype.card K % 4 = 1) (hn : 13 ≤ Fintype.card K)
    {A B : ChartMat K} (ha : matOpNormLe A 3) (hb : matOpNormLe B 3) :
    |circuit (opB0 K) A B - circuit (squarePart K) A B| ≤ markCost3 / R := by
  simpa only [leg, polyCore, opBb, sub_zero, one_smul, zero_smul, add_zero, D_one,
    Matrix.one_mul, Matrix.mul_one, sandwich, mean_one, squarePart, markCost3] using
    abs_unsigned_sub_two hq hn 1 ha hb

private theorem square_bound (hq : Fintype.card K % 4 = 1) :
    matOpNormLe (squarePart K) 3 := by
  have h := matOpNormLe_localX hq
  exact QuartetWordExpansion.matOpNormLe_of_le
    (matOpNormLe_sub (matOpNormLe_mul h h) (matOpNormLe_smul matOpNormLe_one (1 / 4)))
    (by norm_num)

theorem abs_unsigned_cube (hq : Fintype.card K % 4 = 1) (hn : 13 ≤ Fintype.card K) :
    |normTrace (opB0 K ^ 3) - 3 / 512| ≤ (3 * markCost3 + sixCost) / R := by
  have hb := matOpNormLe_opB0 hq
  have hs := square_bound hq
  have h₁ := switch_bound hq hn hb hb
  have h₂ := switch_bound hq hn hb hs
  have h₃ := switch_bound hq hn hs hs
  rw [circuit_rotate (squarePart K)] at h₁ h₂
  rw [pow_succ, sq, ← circuit]
  have h := abs_constant_six hq hn
  rw [add_div, mul_div_assoc, abs_le]
  constructor <;> linarith only [abs_le.mp h₁, abs_le.mp h₂, abs_le.mp h₃, abs_le.mp h]

theorem abs_edge_unsigned_sq (hq : Fintype.card K % 4 = 1) (hn : 13 ≤ Fintype.card K) :
    |normTrace (L * opB0 K ^ 2)| ≤ (2 * markCost3 + fiveCost) / R := by
  have hx := QuartetWordExpansion.matOpNormLe_of_le (matOpNormLe_localX hq)
    (by norm_num : (1 : ℝ) ≤ 3)
  have h₁ := switch_bound hq hn (matOpNormLe_opB0 hq) hx
  have h₂ := switch_bound hq hn hx (square_bound hq)
  rw [circuit_rotate (squarePart K)] at h₁ h₂
  rw [sq, ← Matrix.mul_assoc, ← circuit, circuit_rotate, add_div, mul_div_assoc, abs_le]
  have h := abs_constant_five hq hn
  constructor <;> linarith only [abs_le.mp h₁, abs_le.mp h₂, abs_le.mp h]

end Transfer

/-- A side with no positive Chebyshev degree and no signed mark. -/
def plain (a : Side ℝ[X]) := a = .edge ∨ a = .two 1

section Fields

variable (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
variable (hq : ∀ n, Fintype.card (F n) % 4 = 1)
  (hg : Tendsto (fun n => Fintype.card (F n)) atTop atTop)

/-- Open correlation on three distinct chart vertices, in the Chebyshev basis.
A signed side has zero prediction, as does a bare edge. In an ordinary side
of index i the intermediate vertex has the symmetric power of rank i + 1.
All outer ranks are at most three, except possibly at one endpoint of a bare edge.
Cyclically put that edge first. -/
def Residual : Prop :=
  ∀ (i j k : ℕ) (a c d : Side ℝ[X]), BasicSide a → BasicSide c → BasicSide d →
    singles c = 0 → singles d = 0 → k ≤ 2 →
    ((i ≤ 2 ∧ j ≤ 2) ∨ (singles a = 1 ∧ (i ≤ 2 ∨ j ≤ 2))) →
    ¬(i = 0 ∧ j = 0 ∧ k = 0 ∧ plain a ∧ plain c ∧ plain d) →
    Tendsto (fun n => distinct (leg (F n) (chebUPoly i) a) (leg (F n) (chebUPoly j) c)
      (leg (F n) (chebUPoly k) d)) atTop
        (𝓝 (prediction3 mean (chebUPoly i) (chebUPoly j) (chebUPoly k) a c d))

private def Good (p r s : ℝ[X]) (a c d : Side ℝ[X]) :=
  Tendsto (fun n => circuit (leg (F n) p a) (leg (F n) r c) (leg (F n) s d)) atTop
    (𝓝 (prediction3 mean p r s a c d))

private theorem rotate_good (p r s : ℝ[X]) (a c d : Side ℝ[X]) :
    Good F p r s a c d → Good F r s p c d a := by
  have h : prediction3 mean p r s a c d = prediction3 mean r s p c d a := by
    unfold prediction3 inner
    rw [show middle a * middle c * middle d = middle c * middle d * middle a by ring]
    ring
  unfold Good
  rw [h]
  exact fun ht => ht.congr fun _ => circuit_rotate _ _ _

private theorem poly_induction (p : ℝ[X]) (P : ℝ[X] → Prop)
    (base : ∀ i, i ≤ p.natDegree → P (chebUPoly i))
    (add : ∀ p r, P p → P r → P (p + r)) (scale : ∀ p (c : ℝ), P p → P (c • p)) : P p := by
  have h : P 1 := chebUPoly_zero ▸ base 0 (Nat.zero_le _)
  obtain ⟨a, ha⟩ := chebUPoly_expansion p
  rw [ha]
  apply add
  · simpa [Polynomial.smul_eq_C_mul] using scale 1 (mean p) h
  · suffices ∀ n ≤ p.natDegree, P (∑ i ∈ range n, a i • chebUPoly (i + 1)) from
      this _ le_rfl
    intro n
    induction n with
    | zero => intro _; simpa using scale 1 0 h
    | succ n ih =>
      intro hn
      rw [sum_range_succ]
      exact add _ _ (ih (by omega)) (scale _ _ (base _ hn))

private theorem outer_extend (p r s : ℝ[X]) (a c d : Side ℝ[X])
    (h : ∀ i, i ≤ p.natDegree → Good F (chebUPoly i) r s a c d) : Good F p r s a c d := by
  refine poly_induction p (fun q => Good F q r s a c d) h ?_ ?_
  · intro u v hu hv
    unfold Good at *
    simpa only [leg, D_add, circuit, Matrix.add_mul, normTrace_add', prediction3,
      mean_add, add_mul] using hu.add hv
  · intro u k hu
    unfold Good at *
    simpa only [leg, D_smul, circuit, Matrix.smul_mul, normTrace_smul', prediction3,
      meanScale, mul_assoc] using hu.const_mul k

private theorem inner_extend (p r s : ℝ[X]) (c d : Side ℝ[X])
    (h : ∀ i, Good F p r s (.two (chebUPoly i)) c d) (t : ℝ[X]) :
    Good F p r s (.two t) c d := by
  refine poly_induction t (fun q => Good F p r s (.two q) c d) (fun i _ => h i) ?_ ?_
  · intro u v hu hv
    have he (n : ℕ) : leg (F n) p (.two (u + v)) =
        leg (F n) p (.two u) + leg (F n) p (.two v) := by
      simp only [leg, polyCore, sandwich, D_add, Matrix.mul_add, Matrix.add_mul, mean_add,
        add_div, add_smul, Matrix.mul_sub]
      abel
    have hm : prediction3 mean p r s (.two (u + v)) c d =
        prediction3 mean p r s (.two u) c d + prediction3 mean p r s (.two v) c d := by
      simp only [prediction3, factor, middle, inner, mul_add, add_mul, mean_add]
      ring
    unfold Good at *
    simpa only [hm, he, circuit, Matrix.add_mul, normTrace_add'] using hu.add hv
  · intro u k hu
    have he (n : ℕ) : leg (F n) p (.two (k • u)) = k • leg (F n) p (.two u) := by
      simp only [leg, polyCore, sandwich, D_smul, Matrix.mul_smul, Matrix.smul_mul,
        meanScale, mul_div_assoc, Matrix.mul_sub, smul_sub, smul_smul]
    have hm : prediction3 mean p r s (.two (k • u)) c d =
        k * prediction3 mean p r s (.two u) c d := by
      simp only [prediction3, factor, middle, inner, mul_smul_comm, smul_mul_assoc, meanScale]
      ring
    unfold Good at *
    simpa only [hm, he, circuit, Matrix.smul_mul, normTrace_smul'] using hu.const_mul k

include hq hg

private theorem mark_extend (p r s : ℝ[X]) (c d : Side ℝ[X])
    (ht : Good F p r s (.two 1) c d) (hs : Good F p r s (.mark 1) c d) (b : ℝ) :
    Good F p r s (.mark b) c d := by
  have h₀ : Good F p r s (.mark 0) c d := by
    let M := sizePoly r * radius c * (sizePoly s * radius d)
    have he : Tendsto (fun n =>
        circuit (leg (F n) p (.mark 0)) (leg (F n) r c) (leg (F n) s d) -
        circuit (leg (F n) p (.two 1)) (leg (F n) r c) (leg (F n) s d)) atTop (𝓝 0) :=
      small_error F hq hg (M * sizePoly p + 2 * M * pairScale 1 p) fun _ h hn =>
        abs_unsigned_sub_two h hn p (leg_bound h r c) (leg_bound h s d)
    unfold Good at *
    simpa only [sub_add_cancel, zero_add, prediction3, factor, middle, sub_zero] using he.add ht
  have he (n : ℕ) : leg (F n) p (.mark b) =
      (1 - b) • leg (F n) p (.mark 0) + b • leg (F n) p (.mark 1) := by
    simp [leg, polyCore, opBb, Matrix.mul_add]
  have hm : prediction3 mean p r s (.mark b) c d =
      (1 - b) * prediction3 mean p r s (.mark 0) c d +
        b * prediction3 mean p r s (.mark 1) c d := by
    simp only [prediction3, factor, middle]
    ring
  unfold Good at *
  simpa only [hm, he, circuit, Matrix.add_mul, Matrix.smul_mul, normTrace_add',
    normTrace_smul'] using (h₀.const_mul (1 - b)).add (hs.const_mul b)

private theorem extend (p r s : ℝ[X]) (a c d : Side ℝ[X])
    (h : ∀ i x, i ≤ p.natDegree → BasicSide x → singles x = singles a →
      Good F (chebUPoly i) r s x c d) : Good F p r s a c d := by
  apply outer_extend
  intro i hi
  cases a with
  | edge => exact h i _ hi .edge rfl
  | two t => exact inner_extend F _ _ _ _ _ (fun j => h i _ hi (.two j) rfl) t
  | mark b =>
    apply mark_extend F hq hg
    · rw [← chebUPoly_zero]
      exact h i _ hi (.two 0) rfl
    · exact h i _ hi .signed rfl

private theorem plain_good (a c d : Side ℝ[X]) (ha : plain a) (hc : plain c) (hd : plain d)
    (h₁ : singles c = 0) (h₂ : singles d = 0) : Good F 1 1 1 a c d := by
  have e (x : Side ℝ[X]) (hx : plain x) (hs : singles x = 0) : x = .two 1 := by
    rcases hx with rfl | h
    · simp [singles] at hs
    · exact h
  rw [e c hc h₁, e d hd h₂, Good]
  rcases ha with rfl | rfl
  · simp only [leg, D_one, Matrix.one_mul, polyCore, sandwich, Matrix.mul_one,
      prediction3, factor, zero_mul, mul_zero, mean_one]
    exact small_error F hq hg fiveCost fun _ h hn => abs_constant_five h hn
  · have he : prediction3 mean 1 1 1 (.two 1) (.two 1) (.two 1) = 3 / 512 := by
      norm_num [prediction3, factor, middle, inner, mean_one]
    rw [he, ← tendsto_sub_nhds_zero_iff]
    simp only [leg, D_one, Matrix.one_mul, polyCore, sandwich, Matrix.mul_one, mean_one]
    exact small_error F hq hg sixCost fun _ h hn => abs_constant_six h hn

theorem poly_limit (h : Residual F) (p r s : ℝ[X]) (a c d : Side ℝ[X])
    (hc : singles c = 0) (hd : singles d = 0) (hs : s.natDegree ≤ 2)
    (hp : (p.natDegree ≤ 2 ∧ r.natDegree ≤ 2) ∨
      (singles a = 1 ∧ (p.natDegree ≤ 2 ∨ r.natDegree ≤ 2))) :
    Tendsto (fun n => circuit (leg (F n) p a) (leg (F n) r c) (leg (F n) s d))
      atTop (𝓝 (prediction3 mean p r s a c d)) := by
  apply extend F hq hg
  intro i x hi hx h₁
  apply rotate_good F
  apply extend F hq hg
  intro k z hk hz h₂
  apply rotate_good F
  apply extend F hq hg
  intro j y hj hy h₃
  apply rotate_good F
  by_cases he : i = 0 ∧ j = 0 ∧ k = 0 ∧ plain x ∧ plain y ∧ plain z
  · obtain ⟨rfl, rfl, rfl, hx', hy', hz'⟩ := he
    rw [chebUPoly_zero]
    exact plain_good F hq hg _ _ _ hx' hy' hz' (by omega) (by omega)
  have ht := h i j k x y z hx hy hz (by omega) (by omega) (by omega) (by omega) he
  have hdiff : Tendsto (fun n =>
      circuit (leg (F n) (chebUPoly i) x) (leg (F n) (chebUPoly j) y)
        (leg (F n) (chebUPoly k) z) -
      distinct (leg (F n) (chebUPoly i) x) (leg (F n) (chebUPoly j) y)
        (leg (F n) (chebUPoly k) z)) atTop (𝓝 0) :=
    small_error F hq hg (cost (chebUPoly i) (chebUPoly j) (chebUPoly k) x y z)
      fun _ h hn => abs_repeated_vertices h hn _ _ _ _ _ _
  simpa only [Good, sub_add_cancel, zero_add] using hdiff.add ht

omit hq hg in
private theorem near_sub {A C : ℕ → ∀ n, ChartMat (F n)} {B D : ∀ n, ChartMat (F n)}
    (ha : Near A B) (hc : Near C D) :
    Near (fun j n => A j n - C j n) (fun n => B n - D n) := by
  obtain ⟨r, e, he, h⟩ := ha
  obtain ⟨s, f, hf, k⟩ := hc
  refine ⟨r + s, fun j => e j + f j, by simpa using he.add hf, fun j n => ?_⟩
  rw [sub_sub_sub_comm]
  exact ⟨matOpNormLe_sub (h j n).1 (k j n).1, matOpNormLe_sub (h j n).2 (k j n).2⟩

omit hq hg in
private theorem near_scalar {x : ℕ → ℝ} {y : ℝ} (hx : Tendsto x atTop (𝓝 y)) :
    Near (F := F) (fun j _ => x j • 1) (fun _ => y • 1) := by
  refine ⟨|y| * 1, fun j => |x j - y| * 1, ?_, fun j n => ?_⟩
  · simpa using (hx.sub_const y).abs
  rw [← sub_smul]
  exact ⟨matOpNormLe_smul matOpNormLe_one _, matOpNormLe_smul matOpNormLe_one _⟩

private def approxSide (j : ℕ) : Side Wgt → Side ℝ[X]
  | .edge => .edge
  | .two t => .two (t.approx j)
  | .mark b => .mark b

omit hq hg in
private theorem approx_middle (a : Side Wgt) :
    Weight.Fits (fun j => middle (approxSide j a)) (middle a) := by
  have e : Weight.onBox 1 = Weight.res 1 := by
    ext
    simp [Weight.onBox, Weight.res]
    rfl
  cases a with
  | two t => exact Weight.fits t
  | _ =>
    simp only [Weight.Fits, approxSide, middle, e]
    exact tendsto_const_nhds

/-- The two factors at a join are affine unless one includes a resolvent entry. -/
def Low (n : ℕ) (w : Wgt) : Prop :=
  ∃ p : ℝ[X], p.natDegree ≤ n ∧ ∀ t, p.eval t = w.fn t

omit hq hg in
private theorem low_product {p r : Wgt} (hp : Low 1 p) (hr : Low 1 r) : Low 2 (p * r) := by
  obtain ⟨u, hu, eu⟩ := hp
  obtain ⟨v, hv, ev⟩ := hr
  refine ⟨u * v, natDegree_mul_le.trans (by omega), fun t => ?_⟩
  rw [eval_mul, eu, ev]
  rfl

omit hq hg in
private theorem low_lift (i : Fin 2) : Low 1 (liftWeight i) := by
  fin_cases i
  · exact ⟨1, by simp, fun t => by rw [eval_one]; rfl⟩
  · refine ⟨X - Polynomial.C (5 / 8), (natDegree_sub_le _ _).trans (by simp), fun t => ?_⟩
    rw [eval_sub, eval_X, eval_C]
    rfl

omit hq hg in
private theorem ends (b : ℝ) (i : Index) (d : ℕ) (h : (weighted b d i).1 ≠ 0) :
    let u := (weighted b d i).2
    (Low 1 u.left ∧ Low 1 u.right) ∨
      (d = 1 ∧ (Low 1 u.left ∨ Low 1 u.right)) := by
  rcases i with ⟨i, j, k⟩ | ⟨i, j⟩
  · fin_cases k <;> simp [weighted, chartTerms, low_lift] at h ⊢
  · simp only [weighted, chartTerms, kernelPiece] at h ⊢
    split_ifs at h ⊢ <;> simp_all [low_lift]

open scoped Classical in
private def approxJoin (w : Wgt) (j : ℕ) : ℝ[X] :=
  if h : Low 2 w then h.choose else w.approx j

omit hq hg in
private theorem join_degree {w : Wgt} (h : Low 2 w) (j : ℕ) :
    (approxJoin w j).natDegree ≤ 2 := by
  rw [approxJoin, dite_eq_left h]
  exact h.choose_spec.1

omit hq hg in
private theorem join_fits (w : Wgt) : Weight.Fits (approxJoin w) w := by
  by_cases h : Low 2 w
  · have he : Weight.onBox h.choose = w.res := by
      ext x
      exact h.choose_spec.2 x
    simp only [Weight.Fits, approxJoin, dite_eq_left h, he]
    exact tendsto_const_nhds
  · simp only [Weight.Fits, approxJoin, dite_eq_right h]
    exact Weight.fits w

omit hg in
private theorem near_join (p : Wgt) :
    Near (F := F) (fun j n => D (F n) (approxJoin p j)) (fun n => p.diag (F n)) := by
  by_cases h : Low 2 p
  · have e (n : ℕ) : D (F n) h.choose = p.diag (F n) := by
      simp only [D, Weight.diag, diagF, h.choose_spec.2]
    simp only [approxJoin, dite_eq_left h, e]
    apply near_const («R» := sizePoly h.choose)
    intro n
    rw [← e n]
    exact diag_bound (hq n) h.choose
  · simp only [approxJoin, dite_eq_right h]
    exact near_diag F hq p

omit hg in
private theorem near_leg (p : Wgt) (a : Side Wgt) :
    Near (F := F) (fun j n => leg (F n) (approxJoin p j) (approxSide j a))
      (fun n => p.diag (F n) * core (F n) a) := by
  have hx := near_const (F := F) (B := fun n => localX (F n))
    (fun n => matOpNormLe_localX (hq n))
  unfold leg
  apply Near.mul (near_join F hq p)
  cases a with
  | edge => exact hx
  | mark b =>
    exact near_const (B := fun n => opBb (F n) b) (fun n => matOpNormLe_opBb (hq n) b)
  | two t =>
    exact near_sub F ((hx.mul (near_diag F hq t)).mul hx)
      (near_scalar F ((Weight.fits t).limit.div_const 4))

omit hq hg in
private theorem approx_prediction (p r s : Wgt) (a c d : Side Wgt) :
    Tendsto (fun j => prediction3 mean (approxJoin p j) (approxJoin r j) (approxJoin s j)
      (approxSide j a) (approxSide j c) (approxSide j d)) atTop
      (𝓝 (prediction3 Weight.avg p r s a c d)) := by
  have he (j : ℕ) (x : Side Wgt) : factor (approxSide j x) = factor x := by
    cases x <;> rfl
  simp only [prediction3, inner, he]
  repeat' first
    | exact tendsto_const_nhds
    | apply Tendsto.div_const
    | apply Tendsto.mul
    | apply Tendsto.sub
    | apply Tendsto.add
    | apply Weight.Fits.limit
    | apply Weight.Fits.mul
    | exact approx_middle _
    | exact join_fits _

theorem word_limit (h : Residual F) (p r s : Wgt) (a c d : Side Wgt)
    (hc : singles c = 0) (hd : singles d = 0) (hs : Low 2 s)
    (hp : (Low 2 p ∧ Low 2 r) ∨ (singles a = 1 ∧ (Low 2 p ∨ Low 2 r))) :
    Tendsto (fun n => word (F n) p r s a c d) atTop
      (𝓝 (prediction3 Weight.avg p r s a c d)) := by
  have he (j : ℕ) (x : Side Wgt) : singles (approxSide j x) = singles x := by
    cases x <;> rfl
  refine (((near_leg F hq p a).mul (near_leg F hq r c)).mul
    (near_leg F hq s d)).trace_limit ?_ (approx_prediction p r s a c d)
  intro j
  refine poly_limit F hq hg h _ _ _ _ _ _ ?_ ?_ (join_degree hs j) ?_
  · rw [he, hc]
  · rw [he, hd]
  · rw [he]
    exact hp.imp (fun e => ⟨join_degree e.1 j, join_degree e.2 j⟩)
      (fun e => ⟨e.1, e.2.imp (fun u => join_degree u j) (fun u => join_degree u j)⟩)

omit hq hg in
private theorem active (b : ℝ) (i : Index) (d : ℕ) (h : (weighted b d i).1 ≠ 0) :
    singles (weighted b d i).2.side + d = 2 := by
  simp only [weighted] at *
  cases e : (chartTerms i).2 <;> simp [e, singles] at * <;> omega

private theorem collect_limit (h : Residual F) (b : ℝ) (d : ℕ) :
    Tendsto (fun n => collect b d (monomial (F n))) atTop (𝓝 (collect b d mainTerm)) := by
  unfold collect
  refine tendsto_finsetSum univ fun i _ => tendsto_finsetSum univ fun j _ =>
    tendsto_finsetSum univ fun k _ => ?_
  by_cases hi : (weighted b d i).1 = 0
  · simp only [hi, zero_mul]
    exact tendsto_const_nhds
  by_cases hj : (weighted b 2 j).1 = 0
  · simp only [hj, mul_zero, zero_mul]
    exact tendsto_const_nhds
  by_cases hk : (weighted b 2 k).1 = 0
  · simp only [hk, mul_zero, zero_mul]
    exact tendsto_const_nhds
  have h₁ := active b i d hi
  have h₂ := active b j 2 hj
  have h₃ := active b k 2 hk
  apply Tendsto.const_mul
  unfold monomial mainTerm
  have hj' := (ends b j 2 hj).resolve_right (by simp)
  have hk' := (ends b k 2 hk).resolve_right (by simp)
  refine word_limit F hq hg h _ _ _ _ _ _ (by omega) (by omega)
    (low_product hj'.2 hk'.1) ?_
  rcases ends b i d hi with e | ⟨hd', e⟩
  · exact .inl ⟨low_product hk'.2 e.1, low_product e.2 hj'.1⟩
  · exact .inr ⟨by omega, e.imp (low_product hk'.2) (fun u => low_product u hj'.1)⟩

theorem tendsto_edge_two (h : Residual F) (b : ℝ) :
    Tendsto (fun n => normTrace (layer (F n) b 1 * centerLayer (F n) b ^ 2))
      atTop (𝓝 0) := by
  have he : collect b 1 mainTerm = 0 := by
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => sum_eq_zero fun k _ => ?_
    by_cases hi : (weighted b 1 i).1 = 0
    · simp [hi]
    have h₁ := active b i 1 hi
    have h₂ : (weighted b 1 i).2.side = .edge := by
      cases e : (weighted b 1 i).2.side <;> simp [e, singles] at h₁ ⊢
    simp [mainTerm, prediction3, h₂, factor]
  simp only [degree_five_exact]
  rw [← he]
  exact collect_limit F hq hg h b 1

theorem tendsto_centerLayer_cube (h : Residual F) (b : ℝ) :
    Tendsto (fun n => normTrace (centerLayer (F n) b ^ 3)) atTop
      (𝓝 (collect b 2 mainTerm)) := by
  simp only [degree_six_exact]
  exact collect_limit F hq hg h b 2

theorem tendsto_cube_of_residual (h : Residual F) (b : ℝ) :
    Tendsto (fun n => normTrace (chartCompressed (K := F n) chartShift b ^ 3)) atTop
      (𝓝 (chartCube b)) := by
  have ht := (tendsto_centerLayer_cube F hq hg h b).add ((tendsto_edge_two F hq hg h b).const_mul 3)
  simpa only [centeredCubicRest, sub_add_cancel, mul_zero, add_zero, chartCube]
    using (tendsto_centered_cube F hq hg b).add ht

end Fields

theorem tendsto_chart_cube_of_residual (p : ℕ → ℕ) [∀ n, Fact (p n).Prime]
    (hp : ∀ n, p n % 4 = 1) (hg : Tendsto p atTop atTop)
    (h : Residual (fun n => ZMod (p n))) (b : ℝ) :
    Tendsto (fun n => normTrace (compressed b (p n) ^ 3)) atTop (𝓝 (chartCube b)) :=
  tendsto_cube_of_residual (fun n => ZMod (p n)) (by simpa using hp) (by simpa using hg) h b

end Paley.FreeProb.Row12CubicChartTracePush

end
