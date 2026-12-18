/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Tree.CliqueStateFaces
public import Paley.Tree.VertexFiberCert
public import Paley.Tree.InnerBranchCert
public import Paley.Quartet.FreeModel
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inverse integrals for the two weighted face tests

The precision uses the inner shift and multiplier, and the outer moments.
Rescale each signed cell to $[-1,1]$.
After clearing denominators, the constant term of the common denominator dominates its tail.
Integer power series division supplies a polynomial of degree at most 14 for each entry.
We integrate it exactly and bound the residual by the sum of the absolute values of its
coefficients.
-/

public section

open Matrix MeasureTheory Real
open scoped Matrix.Norms.Elementwise

namespace Paley.Tree
namespace WeightedInverse

noncomputable section

private abbrev Poly := List ℤ

private def ev (x : ℝ) : Poly → ℝ
  | [] => 0
  | a :: p => a + x * ev x p

private def plus : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: plus p q

private def times (c : ℤ) (p : Poly) := p.map (c * ·)

private def prod (q : Poly) : Poly → Poly
  | [] => []
  | a :: p => plus (times a q) (0 :: prod q p)

private def size : Poly → ℤ
  | [] => 0
  | a :: p => |a| + size p

private def lower (p : Poly) := p.headD 0 - size p.tail

private lemma ev_plus (x : ℝ) (p q : Poly) :
    ev x (plus p q) = ev x p + ev x q := by
  induction p generalizing q with
  | nil => simp [ev, plus]
  | cons a p ih =>
    cases q with
    | nil => simp [plus, ev]
    | cons b q => rw [plus, ev, ev, ev, ih, Int.cast_add]; ring

private lemma ev_times (x : ℝ) (c : ℤ) (p : Poly) :
    ev x (times c p) = c * ev x p := by
  induction p with
  | nil => simp [ev, times]
  | cons a p ih =>
    change ev x (c * a :: times c p) = _
    rw [ev, ev, Int.cast_mul, ih]
    ring

private lemma ev_prod (x : ℝ) (p q : Poly) :
    ev x (prod p q) = ev x p * ev x q := by
  induction q with
  | nil => simp [ev, prod]
  | cons a q ih =>
    rw [prod, ev_plus, ev_times, ev, ev, ih, Int.cast_zero]
    ring

private lemma ev_bound {x : ℝ} (hx : |x| ≤ 1) (p : Poly) : |ev x p| ≤ size p := by
  induction p with
  | nil => simp [ev, size]
  | cons a p ih =>
    rw [ev, size, Int.cast_add, Int.cast_abs]
    exact (abs_add_le ..).trans (add_le_add le_rfl (by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans ih))

private lemma ev_lower {x : ℝ} (hx : |x| ≤ 1) (p : Poly) : (lower p : ℝ) ≤ ev x p := by
  cases p with
  | nil => simp [ev, lower, size]
  | cons a p =>
    have h := (mul_le_of_le_one_left (abs_nonneg (ev x p)) hx).trans (ev_bound hx p)
    rw [← abs_mul] at h
    simp only [lower, List.headD_cons, List.tail_cons, Int.cast_sub, ev]
    linarith only [(abs_le.mp h).1]

private lemma ev_cont (p : Poly) : Continuous fun x => ev x p := by
  induction p with
  | nil => exact continuous_const
  | cons a p ih => exact continuous_const.add (continuous_id.mul ih)

/- Store coefficients divided by the exponent of the corresponding primitive.
This makes the integral an integer, even after rounding the coefficients. -/
private def coeff : ℕ → Poly → Poly
  | _, [] => []
  | k, a :: p => ((k + 1 : ℤ) * a) :: coeff (k + 1) p

private def mass : ℕ → Poly → ℤ
  | _, [] => 0
  | k, a :: p => a * (1 - (-1) ^ (k + 1)) + mass (k + 1) p

private lemma integral_coeff (k : ℕ) (p : Poly) :
    (∫ x in (-1 : ℝ)..1, x ^ k * ev x (coeff k p)) = mass k p := by
  induction p generalizing k with
  | nil => simp [ev, coeff, mass]
  | cons a p ih =>
    have eq (x : ℝ) : x ^ k * ev x (coeff k (a :: p)) =
        (((k : ℝ) + 1) * a) * x ^ k + x ^ (k + 1) * ev x (coeff (k + 1) p) := by
      rw [coeff, ev, pow_succ]
      push_cast
      ring
    simp_rw [eq]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul, integral_pow, ih,
      mass]
    · push_cast
      rw [one_pow]
      field_simp
    · exact (continuous_const.mul (continuous_pow _)).intervalIntegrable _ _
    · exact ((continuous_pow _).mul (ev_cont _)).intervalIntegrable _ _

/- Cancel the lowest remaining coefficient, rounding the coefficient of the primitive down.
Only the residual check below matters for soundness. -/
private def fit (d : Poly) : ℕ → ℕ → Poly → Poly
  | 0, _, _ => []
  | n + 1, k, p =>
    let c := p.headD 0 / ((k + 1 : ℤ) * d.headD 0)
    c :: fit d n (k + 1) (plus p (times (-((k + 1 : ℤ) * c)) d)).tail

private def close (n d p : Poly) : Bool :=
  decide (size (plus (times (10 ^ 12) n) (prod (times (-1) d) (coeff 0 p))) ≤
    10 ^ 6 * lower d)

private lemma integral_bound {n d p : Poly} (hd : 0 < lower d) (hp : close n d p) :
    |(∫ x in (-1 : ℝ)..1, ev x n / ev x d) - (mass 0 p : ℝ) / 10 ^ 12| ≤
      2 / 10 ^ 6 := by
  have hb : ∀ x ∈ Set.Icc (-1 : ℝ) 1, (lower d : ℝ) ≤ ev x d :=
    fun _ hx => ev_lower (abs_le.mpr hx) d
  have hpos : (0 : ℝ) < lower d := by exact_mod_cast hd
  have hcont : ContinuousOn (fun x => ev x n / ev x d) (Set.uIcc (-1 : ℝ) 1) := by
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact (ev_cont n).continuousOn.div (ev_cont d).continuousOn fun x hx =>
      (hpos.trans_le (hb x hx)).ne'
  have hmass := integral_coeff 0 p
  simp only [pow_zero, one_mul] at hmass
  rw [← hmass, ← intervalIntegral.integral_div, ← intervalIntegral.integral_sub
    hcont.intervalIntegrable ((ev_cont _).div_const _ |>.intervalIntegrable _ _)]
  rw [← Real.norm_eq_abs]
  suffices h : ∀ x ∈ Set.uIoc (-1 : ℝ) 1,
      ‖ev x n / ev x d - ev x (coeff 0 p) / 10 ^ 12‖ ≤ 1 / 10 ^ 6 by
    exact (intervalIntegral.norm_integral_le_of_norm_le_const h).trans (by norm_num)
  intro x hx
  rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
  have hx' := Set.Ioc_subset_Icc_self hx
  have hdx := hpos.trans_le (hb x hx')
  have h := ev_bound (abs_le.mpr hx')
    (plus (times (10 ^ 12) n) (prod (times (-1) d) (coeff 0 p)))
  have hh := h.trans (Int.cast_le (R := ℝ) |>.mpr (of_decide_eq_true hp))
  rw [ev_plus, ev_prod, ev_times, ev_times] at hh
  push_cast at hh
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> field_simp <;> linarith only [(abs_le.mp hh).1, (abs_le.mp hh).2, hb x hx']

/-- Moment matrix in the sources $(I,X)$, including the change of precision. -/
@[expose] def moment (m₀ m₁ m₂ γ η : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let r := 1 + η ^ 2 * m₀
  let b := (m₁ - γ / 2 * m₀) * r / η
  !![m₀ * r, b; b, (m₂ - γ * m₁ + γ ^ 2 / 4 * m₀) * r / η ^ 2]

/-- Parameters of the second projection test. -/
structure Test where
  face : FaceTest
  M : Matrix (Fin 2) (Fin 2) ℝ
  z : ℝ
  lam : ℝ
  g : ℝ

namespace Test

variable (p : Test)

@[expose] def A (v : ℝ) :=
  p.M⁻¹ 0 0 - p.z + p.g / 4 - p.face.a v / p.face.f v ^ 2

@[expose] def B (v : ℝ) :=
  p.M⁻¹ 0 1 + p.lam / 2 - p.face.ℓ v / p.face.f v

@[expose] def D := p.M⁻¹ 1 1 - p.g

@[expose] def det (v : ℝ) := p.A v * p.D - p.B v ^ 2

/-- The symmetric difference $M^{-1}-G(v)$ (valid when $M$, hence $M^{-1}$, is symmetric). -/
@[expose] def Q (v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![p.A v, p.B v; p.B v, p.D]

/-- Entrywise integral of the two inverse matrices. -/
@[expose] def integrated (factor : ℝ) (w y : ℝ → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let a := ∫ u in (0 : ℝ)..1, factor * w u * (p.D / p.det (-y u) + p.D / p.det (y u))
  let b := ∫ u in (0 : ℝ)..1, factor * w u *
    (-p.B (-y u) / p.det (-y u) + -p.B (y u) / p.det (y u))
  let d := ∫ u in (0 : ℝ)..1, factor * w u *
    (p.A (-y u) / p.det (-y u) + p.A (y u) / p.det (y u))
  !![a, b; b, d]

end Test

/-- Cubic outer-root test, with the inner parameters of the vertex witness. -/
@[expose] def weighted : Test where
  face := weightedFaceTest
  M := moment VertexFiber.m0 VertexFiber.m1 VertexFiber.m2 VertexFiber.gam VertexFiber.eta
  z := 1441068521839070158621453855311407883 / 4064735335918424550148234844678451268
  lam := 9846595817617280897837267811636410 / 1016183833979606137537058711169612817
  g := (weightedData.g : ℝ) / weightedData.D

/-- Semicircular test with the primed shift and multiplier of the inner branch. -/
@[expose] def semiweight : Test where
  face := semiweightFaceTest
  M := moment Degree8.m0 Degree8.m1 Degree8.m2 Degree8.gam Degree8.eta
  z := Degree8.z'
  lam := Degree8.lam'
  g := (semiweightData.g : ℝ) / semiweightData.D

@[expose] def semiRight (u : ℝ) := 2 * (1 - u ^ 2) / (1 + u ^ 2)

@[expose] def semiWeight (u : ℝ) := 16 * u ^ 2 / (1 + u ^ 2) ^ 3

@[expose] def weightedI := weighted.integrated (6 * √3 / π) rootWeight rootRight

@[expose] def semiweightI := semiweight.integrated (1 / π) semiWeight semiRight

private lemma inv_pair (a b d : ℝ) :
    (!![a, b; b, d] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ =
      !![d / (a * d - b ^ 2), -b / (a * d - b ^ 2);
         -b / (a * d - b ^ 2), a / (a * d - b ^ 2)] := by
  rw [Matrix.inv_def, Matrix.adjugate_fin_two_of, Matrix.det_fin_two_of, Ring.inverse_eq_inv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sq, div_eq_mul_inv, mul_comm]

theorem Test.Q_inv (p : Test) (v : ℝ) :
    (p.Q v)⁻¹ = !![p.D / p.det v, -p.B v / p.det v; -p.B v / p.det v, p.A v / p.det v] :=
  inv_pair ..

private inductive Entry
  | aa | ab | bb

private def Entry.pick (j : Entry) {α : Type} (a b d : α) : α :=
  match j with
  | .aa => a
  | .ab => b
  | .bb => d

private def integrand (p : Test) (j : Entry) (v : ℝ) :=
  j.pick p.D (-p.B v) (p.A v) / p.det v

variable {m : ℕ}

private structure Input (m : ℕ) where
  w : FaceData (m + 2)
  k : ℤ
  C : ℤ
  ca : ℤ
  cb : ℤ
  cd : ℤ

private def ordinate (k : ℤ) (u : ℝ) := 2 * (k - u ^ 2) / (k + u ^ 2)

private def density (k : ℤ) (u : ℝ) :=
  (if k = 1 then 16 * u ^ 2 else 2 * u * (3 - u ^ 2 + 6 * u)) / (k + u ^ 2) ^ 3

private structure Valid (r : Input m) (p : Test) : Prop where
  grid : FaceGrid r.w.knots
  hD : 0 < r.w.D
  hk : 0 < r.k
  hC : 0 < r.C
  hd : 0 < p.D
  ha : (r.ca : ℝ) = r.C * (p.M⁻¹ 0 0 - p.z + p.g / 4)
  hb : (r.cb : ℝ) = r.C * (p.M⁻¹ 0 1 + p.lam / 2)
  hc : (r.cd : ℝ) = r.C * p.D
  a : p.face.a = r.w.adjAInterp
  b : p.face.ℓ = r.w.hInterp
  f : p.face.f = r.w.fInterp

private def cubic : Input 10 where
  w := weightedData
  k := 3
  C := 51579815276888592802520496006254780845126652890072108866334000000000000000000
  ca := -6604365648877529854594765252705702954972371259435194709288772706054714066561
  cb := -1655111062543694336490939781017906266667025844177775508090000000000000000000
  cd := 33205419262573766349114902852071928195911992081243934692089090824218856266244

private def semi : Input 11 where
  w := semiweightData
  k := 1
  C := 1265982551411222537680988362614769600041593812729480284627000000000000000000
  ca := -156616371314085116182228817345101752347033587423523121966121657973638479857
  cb := -44676238750147322348779484600331643591701847065333790893000000000000000000
  cd := 890592068102021351635784629663155449805271067789370247639486631894553919428

private lemma cubic_valid : Valid cubic weighted := by
  refine ⟨weighted_grid, by decide +kernel, by decide +kernel, by decide +kernel,
    ?_, ?_, ?_, ?_, rfl, rfl, rfl⟩ <;>
    norm_num [Test.D, weighted, cubic, moment, VertexFiber.m0, VertexFiber.m1,
      VertexFiber.m2, VertexFiber.gam, VertexFiber.eta, inv_pair, weightedData, decimalFaces]

private lemma semi_valid : Valid semi semiweight := by
  refine ⟨semiweight_grid, by decide +kernel, by decide +kernel, by decide +kernel,
    ?_, ?_, ?_, ?_, rfl, rfl, rfl⟩ <;>
    norm_num [Test.D, semiweight, semi, moment, Degree8.m0, Degree8.m1, Degree8.m2,
      Degree8.gam, Degree8.eta, Degree8.z', Degree8.lam', inv_pair, semiweightData,
      decimalFaces]

private def point (l : ℤ) : ℝ := l / 100000000

private def coord (l r : ℤ) (x : ℝ) :=
  ((l : ℝ) + r + ((r : ℝ) - l) * x) / 200000000

private lemma coord_mem {l r : ℤ} (hlr : l < r) {x : ℝ} (hx : |x| ≤ 1) :
    coord l r x ∈ Set.Icc (point l) (point r) := by
  have hp : (0 : ℝ) ≤ r - (l : ℝ) := sub_nonneg.mpr (by exact_mod_cast hlr.le)
  obtain ⟨h₁, h₂⟩ := abs_le.mp hx
  unfold coord point
  constructor <;> linarith only [mul_le_mul_of_nonneg_left h₁ hp, mul_le_mul_of_nonneg_left h₂ hp]

private lemma exists_coord {l r : ℤ} (hlr : l < r) {u : ℝ}
    (hu : u ∈ Set.Icc (point l) (point r)) : ∃ x : ℝ, |x| ≤ 1 ∧ coord l r x = u := by
  have hp : (0 : ℝ) < r - (l : ℝ) := sub_pos.mpr (by exact_mod_cast hlr)
  refine ⟨(200000000 * u - (l + (r : ℝ))) / (r - (l : ℝ)), ?_, ?_⟩
  · rw [abs_le, le_div_iff₀ hp, div_le_iff₀ hp]
    unfold point at hu
    constructor <;> linarith only [hu.1, hu.2]
  · unfold coord
    rw [mul_div_cancel₀ _ hp.ne']
    ring

private def inside (o : Input m) (s l : ℤ) (i : Fin (m + 1)) : Bool :=
  let y := o.k * 100000000 ^ 2 + l ^ 2
  let v := s * 2 * (o.k * 100000000 ^ 2 - l ^ 2) * o.w.D
  decide (o.w.t i.castSucc * y ≤ v ∧ v ≤ o.w.t i.succ * y)

variable {p : Test} {s l r : ℤ} {i : Fin (m + 1)}

private lemma inside_sound {o : Input m} (ho : Valid o p) (hi : inside o s l i) :
    (s : ℝ) * ordinate o.k (point l) ∈
      Set.Icc (o.w.knots i.castSucc) (o.w.knots i.succ) := by
  have hd : (0 : ℝ) < o.w.D := by exact_mod_cast ho.hD
  have hk : (0 : ℝ) < o.k := by exact_mod_cast ho.hk
  have hh := of_decide_eq_true hi
  have h₁ := Int.cast_le (R := ℝ) |>.mpr hh.1
  have h₂ := Int.cast_le (R := ℝ) |>.mpr hh.2
  push_cast at h₁ h₂
  unfold ordinate point FaceData.knots
  constructor <;> field_simp <;> linarith only [h₁, h₂]

private lemma ordinate_anti {k : ℤ} (hk : 0 < k) {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) :
    ordinate k v ≤ ordinate k u := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  unfold ordinate
  field_simp
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu hv 2) hk'.le]

private lemma on_cell {o : Input m} (ho : Valid o p) (hs : s = -1 ∨ s = 1) (hl : 0 ≤ l)
    (hl' : inside o s l i) (hr' : inside o s r i)
    {u : ℝ} (hu : u ∈ Set.Icc (point l) (point r)) :
    (s : ℝ) * ordinate o.k u ∈ Set.Icc (o.w.knots i.castSucc) (o.w.knots i.succ) := by
  have h₁ := inside_sound ho hl'
  have h₂ := inside_sound ho hr'
  have hz : 0 ≤ point l := by unfold point; positivity
  have a := ordinate_anti ho.hk hz hu.1
  have b := ordinate_anti ho.hk (hz.trans hu.1) hu.2
  rcases hs with rfl | rfl <;> norm_num at h₁ h₂ ⊢ <;>
    constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2, a, b]

private lemma on_support {o : Input m} (ho : Valid o p) (hs : s = -1 ∨ s = 1) (u : ℝ) :
    (s : ℝ) * ordinate o.k u ∈ Set.Icc (-2 : ℝ) 2 := by
  have hk : (0 : ℝ) < o.k := by exact_mod_cast ho.hk
  have h : ordinate o.k u ∈ Set.Icc (-2 : ℝ) 2 := by
    unfold ordinate
    constructor <;> field_simp <;> linarith only [sq_nonneg u, hk]
  rcases hs with rfl | rfl <;> norm_num <;> constructor <;> linarith only [h.1, h.2]

/- Interpolation with one scale for all three nodal functions. -/
private def common (w : FaceData (m + 2)) := 16000 * w.D ^ 4

private def span (w : FaceData (m + 2)) (i : Fin (m + 1)) :=
  common w * (w.t i.succ - w.t i.castSucc)

private def blend (w : FaceData (m + 2)) (i : Fin (m + 1)) (Y V : Poly)
    (a : Fin (m + 2) → ℤ) : Poly :=
  plus (times (a i.castSucc * w.t i.succ - a i.succ * w.t i.castSucc) Y)
    (times ((a i.succ - a i.castSucc) * w.D) V)

private lemma blend_eq {o : Input m} (ho : Valid o p) {Y V : Poly} {x v : ℝ}
    (hv : v ∈ Set.Icc (o.w.knots i.castSucc) (o.w.knots i.succ))
    (he : ev x V = v * ev x Y) (a : Fin (m + 2) → ℤ) (f : Fin (m + 2) → ℝ)
    (ha : ∀ j, (a j : ℝ) = common o.w * f j) :
    ev x (blend o.w i Y V a) =
      ev x Y * span o.w i * piecewiseLinear o.w.knots f v := by
  have hd : (0 : ℝ) < o.w.D := by exact_mod_cast ho.hD
  have ht := sub_pos.mpr (ho.grid.mono (Fin.castSucc_lt_succ (i := i)))
  rw [piecewiseLinear_on_cell f ho.grid.mono i hv, cellLine, blend, ev_plus, ev_times,
    ev_times, he, span]
  push_cast
  rw [ha, ha]
  unfold FaceData.knots at ht ⊢
  rw [← sub_div] at ht ⊢
  rw [lt_div_iff₀ hd, zero_mul] at ht
  field_simp
  ring

private def nodeA (w : FaceData (m + 2)) (j : Fin (m + 2)) :=
  16000 * w.D ^ 3 * w.a j - w.fInt j ^ 2

private def nodeH (w : FaceData (m + 2)) (j : Fin (m + 2)) :=
  16000 * w.D ^ 3 * w.h j

private def nodeF (w : FaceData (m + 2)) (j : Fin (m + 2)) :=
  16000 * w.D ^ 2 * w.fInt j

private lemma nodes {o : Input m} (ho : Valid o p) {Y V : Poly} {x v : ℝ}
    (hv : v ∈ Set.Icc (o.w.knots i.castSucc) (o.w.knots i.succ))
    (he : ev x V = v * ev x Y) :
    ev x (blend o.w i Y V (nodeA o.w)) = ev x Y * span o.w i * p.face.a v ∧
    ev x (blend o.w i Y V (nodeH o.w)) = ev x Y * span o.w i * p.face.ℓ v ∧
    ev x (blend o.w i Y V (nodeF o.w)) = ev x Y * span o.w i * p.face.f v := by
  have hd : (0 : ℝ) < o.w.D := by exact_mod_cast ho.hD
  rw [ho.a, ho.b, ho.f]
  refine ⟨blend_eq ho hv he _ _ ?_, blend_eq ho hv he _ _ ?_, blend_eq ho hv he _ _ ?_⟩
  · intro j
    unfold nodeA common FaceData.adjustedA
    push_cast
    rw [o.w.fInt_eq ho.hD]
    field_simp
  · intro j
    unfold nodeH common
    push_cast
    field_simp
  · intro j
    unfold nodeF common
    push_cast
    rw [o.w.fInt_eq ho.hD]
    ring

private structure Chart where
  Y : Poly
  V : Poly
  W : Poly

private def chart (k s l r : ℤ) : Chart :=
  let H := (200000000 : ℤ)
  let U := [l + r, r - l]
  let sq := prod U U
  let Y := plus [k * H ^ 2] sq
  let V := times (s * 2) (plus [k * H ^ 2] (times (-1) sq))
  let W := if k = 1 then times (16 * H ^ 4) sq else
    times (2 * H ^ 3) (prod U (plus [3 * H ^ 2] (plus (times (-1) sq) (times (6 * H) U))))
  ⟨Y, V, W⟩

private lemma ev_const (x : ℝ) (n : ℤ) : ev x [n] = n := by simp [ev]

private lemma chart_eq {k : ℤ} (hk : 0 < k) (s l r : ℤ) (x : ℝ) :
    let c := chart k s l r
    let u := coord l r x
    0 < ev x c.Y ∧ ev x c.V = (s * ordinate k u) * ev x c.Y ∧
      ev x c.W = density k u * ev x c.Y ^ 3 := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  let u := coord l r x
  have hu : ev x [l + r, r - l] = 200000000 * u := by
    simp only [u, coord, ev, Int.cast_add, Int.cast_sub]
    ring
  have hy : ev x (chart k s l r).Y = (k + u ^ 2) * 200000000 ^ 2 := by
    simp only [chart, ev_plus, ev_prod, hu, ev_const]
    push_cast
    ring
  refine ⟨hy.symm ▸ (by positivity : (0 : ℝ) < (k + u ^ 2) * 200000000 ^ 2), ?_, ?_⟩
  · rw [hy]
    change _ = (s * ordinate k u) * _
    simp only [chart, ev_times, ev_plus, ev_prod, hu, ev_const, ordinate]
    push_cast
    field_simp
    ring
  · rw [hy]
    change _ = density k u * _
    by_cases h : k = 1 <;>
      simp only [chart, density, h, ite_true, ite_false, ev_times, ev_plus, ev_prod,
        hu, ev_const] <;>
      push_cast <;> field_simp <;> ring

/- With F the scaled weight, the three polynomials represent C F² A, C F B and C D.
The determinant therefore carries the common multiplier C² F². -/
private def ratio (o : Input m) (i : Fin (m + 1)) (j : Entry) (c : Chart) : Poly × Poly :=
  let f := blend o.w i c.Y c.V (nodeF o.w)
  let a := blend o.w i c.Y c.V (nodeA o.w)
  let h := blend o.w i c.Y c.V (nodeH o.w)
  let f₂ := prod f f
  let A := plus (times o.ca f₂) (times (-(o.C * span o.w i)) (prod c.Y a))
  let B := plus (times o.cb f) (times (-o.C) h)
  let T := plus (times o.cd A) (times (-1) (prod B B))
  let N := j.pick (times o.cd f₂) (times (-1) (prod B f)) A
  (times o.C (prod c.W N), prod (prod c.Y (prod c.Y c.Y)) T)

private lemma ratio_eq {o : Input m} (ho : Valid o p) (j : Entry) (c : Chart)
    {x v w : ℝ} (hv : v ∈ Set.Icc (o.w.knots i.castSucc) (o.w.knots i.succ))
    (hf : 0 < p.face.f v) (he : ev x c.V = v * ev x c.Y)
    (hw : ev x c.W = w * ev x c.Y ^ 3) :
    let z := ev x c.Y ^ 3 * (o.C * (ev x c.Y * span o.w i * p.face.f v)) ^ 2
    ev x (ratio o i j c).2 = z * p.det v ∧
    ev x (ratio o i j c).1 = z * w * j.pick p.D (-p.B v) (p.A v) := by
  obtain ⟨ha, hb, hF⟩ := nodes ho hv he
  constructor
  · simp only [ratio, ev_plus, ev_times, ev_prod, ha, hb, hF, ho.ha, ho.hb, ho.hc,
      Int.cast_neg, Int.cast_one, Int.cast_mul, Test.det, Test.A, Test.B]
    field_simp
    ring
  · cases j <;>
      simp only [ratio, Entry.pick, ev_plus, ev_times, ev_prod, ha, hb, hF, hw, ho.ha, ho.hb,
        ho.hc, Int.cast_neg, Int.cast_one, Int.cast_mul, Test.A, Test.B] <;>
      field_simp <;> ring

private def branch (o : Input m) (p : Test) (s : ℤ) (j : Entry) (u : ℝ) :=
  density o.k u * integrand p j (s * ordinate o.k u)

private lemma ratio_sound {o : Input m} (ho : Valid o p) (hs : s = -1 ∨ s = 1)
    (hl : 0 ≤ l) (hlr : l < r) (hl' : inside o s l i) (hr' : inside o s r i)
    (j : Entry) (hd : 0 < lower (ratio o i j (chart o.k s l r)).2)
    {x : ℝ} (hx : |x| ≤ 1) :
    let q := ratio o i j (chart o.k s l r)
    0 < p.det (s * ordinate o.k (coord l r x)) ∧
    branch o p s j (coord l r x) = ev x q.1 / ev x q.2 := by
  obtain ⟨hy, hv, hw⟩ := chart_eq ho.hk s l r x
  have hcell := on_cell ho hs hl hl' hr' (coord_mem hlr hx)
  obtain ⟨hd', hn⟩ := ratio_eq ho j _ hcell (p.face.pos _ (on_support ho hs _)) hv hw
  have hdpos := lt_of_lt_of_le (Int.cast_pos (R := ℝ) |>.mpr hd) (ev_lower hx _)
  rw [hd'] at hdpos
  have hdet := pos_of_mul_pos_right hdpos (mul_nonneg (pow_nonneg hy.le _) (sq_nonneg _))
  refine ⟨hdet, ?_⟩
  rw [hn, hd', branch, integrand, mul_assoc, mul_div_mul_left _ _
    (left_ne_zero_of_mul hdpos.ne'), mul_div_assoc]

/- Endpoints are in units of 10⁻⁸. On each cell the Jacobian is (r - l) / (2 · 10⁸).
The numerator in the power series division has a further factor of 10¹², so the second
output of the scan is the integral of the approximant in units of 1 / (2 · 10²⁰). -/
private def scan (o : Input m) (s : ℤ) (j : Entry) :
    ℤ → List (ℤ × Fin (m + 1)) → Bool × ℤ
  | l, [] => (decide (l = 100000000), 0)
  | l, (r, i) :: rest =>
    let q := ratio o i j (chart o.k s l r)
    let a := fit q.2 15 0 (times (10 ^ 12) q.1)
    let next := scan o s j r rest
    (decide (0 ≤ l ∧ l < r) && inside o s l i && inside o s r i &&
      decide (0 < lower q.2) && close q.1 q.2 a && next.1,
      (r - l) * mass 0 a + next.2)

private def cubicNeg : List (ℤ × Fin 11) :=
  [(39735970, 0), (57735026, 1), (72760687, 2), (86602540, 3), (100000000, 4)]

private def cubicPos : List (ℤ × Fin 11) :=
  [(39735970, 10), (57735026, 9), (72760687, 8), (86602540, 7), (100000000, 6)]

private def semiNeg : List (ℤ × Fin 12) :=
  [(30151134, 0), (44721359, 1), (57735026, 2), (70710678, 3), (84515425, 4),
   (100000000, 5)]

private def semiPos : List (ℤ × Fin 12) :=
  [(30151134, 11), (44721359, 10), (57735026, 9), (70710678, 8), (84515425, 7),
   (100000000, 6)]

section Checks

set_option maxRecDepth 8000

private lemma cubic_neg_aa :
    scan cubic (-1) .aa 0 cubicNeg = (true, 110582662218108833492) := by decide +kernel

private lemma cubic_neg_ab :
    scan cubic (-1) .ab 0 cubicNeg = (true, -5786731931485566092) := by decide +kernel

private lemma cubic_neg_bb :
    scan cubic (-1) .bb 0 cubicNeg = (true, 47290983521750162654) := by decide +kernel

private lemma cubic_pos_aa :
    scan cubic 1 .aa 0 cubicPos = (true, 154097123439673522272) := by decide +kernel

private lemma cubic_pos_ab :
    scan cubic 1 .ab 0 cubicPos = (true, 21362447966446226558) := by decide +kernel

private lemma cubic_pos_bb :
    scan cubic 1 .bb 0 cubicPos = (true, 49963950878536475766) := by decide +kernel

private lemma semi_neg_aa :
    scan semi (-1) .aa 0 semiNeg = (true, 993956353408996731362) := by decide +kernel

private lemma semi_neg_ab :
    scan semi (-1) .ab 0 semiNeg = (true, -65858301708685878236) := by decide +kernel

private lemma semi_neg_bb :
    scan semi (-1) .bb 0 semiNeg = (true, 454055569849636752436) := by decide +kernel

private lemma semi_pos_aa :
    scan semi 1 .aa 0 semiPos = (true, 1630247647001037537016) := by decide +kernel

private lemma semi_pos_ab :
    scan semi 1 .ab 0 semiPos = (true, 230187462139130970374) := by decide +kernel

private lemma semi_pos_bb :
    scan semi 1 .bb 0 semiPos = (true, 485308360275562749518) := by decide +kernel

end Checks

private lemma integrand_cont {S : Set ℝ} {v : ℝ → ℝ} (j : Entry) (hv : ContinuousOn v S)
    (hs : Set.MapsTo v S (Set.Icc (-2 : ℝ) 2)) (hd : ∀ u ∈ S, 0 < p.det (v u)) :
    ContinuousOn (fun u => integrand p j (v u)) S := by
  have hf : ContinuousOn (fun u => p.face.f (v u)) S := p.face.hf.comp hv hs
  have hne : ∀ u ∈ S, p.face.f (v u) ≠ 0 := fun u hu => (p.face.pos _ (hs hu)).ne'
  have ha : ContinuousOn (fun u => p.A (v u)) S :=
    continuousOn_const.sub ((p.face.ha.comp hv hs).div (hf.pow 2) fun u hu =>
      pow_ne_zero _ (hne u hu))
  have hb : ContinuousOn (fun u => p.B (v u)) S :=
    continuousOn_const.sub ((p.face.hℓ.comp hv hs).div hf hne)
  apply ContinuousOn.div _ ((ha.mul continuousOn_const).sub (hb.pow 2)) (fun u h => (hd u h).ne')
  cases j
  · exact continuousOn_const
  · exact hb.neg
  · exact ha

private lemma branch_int {o : Input m} (ho : Valid o p) (hs : s = -1 ∨ s = 1)
    (j : Entry) {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ u ∈ Set.Icc a b, 0 < p.det (s * ordinate o.k u)) :
    IntervalIntegrable (branch o p s j) volume a b := by
  have hk : (0 : ℝ) < o.k := by exact_mod_cast ho.hk
  have hv : Continuous (fun u => (s : ℝ) * ordinate o.k u) := by
    unfold ordinate
    fun_prop (disch := intro x; positivity)
  have hw : Continuous (density o.k) := by
    unfold density
    split_ifs <;> fun_prop (disch := intro x; positivity)
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  exact hw.continuousOn.mul (integrand_cont j hv.continuousOn (fun u _ => on_support ho hs u) hd)

private lemma rescale (f : ℝ → ℝ) :
    (∫ u in point l..point r, f u) = ((r : ℝ) - l) / 200000000 *
      ∫ x in (-1 : ℝ)..1, f (coord l r x) := by
  have h := intervalIntegral.smul_integral_comp_add_mul f (a := -1) (b := 1)
    (((r : ℝ) - l) / 200000000) (((l : ℝ) + r) / 200000000)
  rw [smul_eq_mul] at h
  have hc (x : ℝ) : coord l r x =
      ((l : ℝ) + r) / 200000000 + ((r : ℝ) - l) / 200000000 * x := by unfold coord; ring
  simp_rw [hc]
  rw [h]
  congr 1 <;> unfold point <;> ring

private lemma cell_bound {o : Input m} (ho : Valid o p) (hs : s = -1 ∨ s = 1)
    (hl : 0 ≤ l) (hlr : l < r) (hl' : inside o s l i) (hr' : inside o s r i)
    (j : Entry) (hd : 0 < lower (ratio o i j (chart o.k s l r)).2) {a : Poly}
    (hclose : close (ratio o i j (chart o.k s l r)).1 (ratio o i j (chart o.k s l r)).2 a) :
    (∀ u ∈ Set.Icc (point l) (point r), 0 < p.det (s * ordinate o.k u)) ∧
    |(∫ u in point l..point r, branch o p s j u) -
      ((r : ℝ) - l) * mass 0 a / (2 * 10 ^ 20)| ≤ (point r - point l) / 10 ^ 6 := by
  have h := fun {x : ℝ} (hx : |x| ≤ 1) => ratio_sound ho hs hl hlr hl' hr' j hd hx
  constructor
  · intro u hu
    obtain ⟨x, hx, rfl⟩ := exists_coord hlr hu
    exact (h hx).1
  · let q := ratio o i j (chart o.k s l r)
    have hi : (∫ x in (-1 : ℝ)..1, branch o p s j (coord l r x)) =
        ∫ x in (-1 : ℝ)..1, ev x q.1 / ev x q.2 := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact fun x hx => (h (abs_le.mpr hx)).2
    have hr : (0 : ℝ) ≤ r - (l : ℝ) := sub_nonneg.mpr (by exact_mod_cast hlr.le)
    have hb := mul_le_mul_of_nonneg_left (integral_bound hd hclose) hr
    rw [rescale, hi, abs_le]
    unfold point
    conv_lhs at hb => lhs; rw [← abs_of_nonneg hr]
    rw [← abs_mul, abs_le] at hb
    constructor <;> linarith only [hb.1, hb.2]

private lemma scan_sound {o : Input m} (ho : Valid o p) (hs : s = -1 ∨ s = 1)
    (j : Entry) (cells : List (ℤ × Fin (m + 1))) (h : (scan o s j l cells).1) :
    (point l < 1 → ∀ u ∈ Set.Icc (point l) 1, 0 < p.det (s * ordinate o.k u)) ∧
    IntervalIntegrable (branch o p s j) volume (point l) 1 ∧
    |(∫ u in point l..1, branch o p s j u) - ((scan o s j l cells).2 : ℝ) / (2 * 10 ^ 20)| ≤
      (1 - point l) / 10 ^ 6 := by
  induction cells generalizing l with
  | nil =>
    simp only [scan, decide_eq_true_eq] at h
    subst l
    norm_num [point, scan]
  | cons cell cells ih =>
    obtain ⟨r, i⟩ := cell
    simp only [scan, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨hl, hlr⟩, hl'⟩, hr'⟩, hd⟩, hc⟩, hn⟩ := h
    obtain ⟨hdet, hb⟩ := cell_bound ho hs hl hlr hl' hr' j hd hc
    obtain ⟨hnDet, hnInt, hnB⟩ := ih hn
    have hle : point l ≤ point r := by
      unfold point
      exact div_le_div_of_nonneg_right (by exact_mod_cast hlr.le) (by norm_num)
    have hi := branch_int ho hs j hle hdet
    refine ⟨?_, hi.trans hnInt, ?_⟩
    · intro _ u hu
      rcases le_or_gt u (point r) with h | h
      · exact hdet _ ⟨hu.1, h⟩
      · exact hnDet (h.trans_le hu.2) _ ⟨h.le, hu.2⟩
    · rw [← intervalIntegral.integral_add_adjacent_intervals hi hnInt, scan, abs_le]
      push_cast
      rw [abs_le] at hb hnB
      constructor <;> linarith only [hb.1, hb.2, hnB.1, hnB.2]

private lemma pair_pos {a b d : ℝ} (ha : 0 < a) (hd : 0 < a * d - b ^ 2) :
    (!![a, b; b, d] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos
  · rw [isHermitian_iff_isSymm]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  intro v hv
  have hp : 0 < (a * v 0 + b * v 1) ^ 2 + (a * d - b ^ 2) * v 1 ^ 2 := by
    by_cases h : v 1 = 0
    · have h₀ : v 0 ≠ 0 := by
        intro hz
        apply hv
        ext i
        fin_cases i
        · exact hz
        · exact h
      simpa [h] using sq_pos_of_ne_zero (mul_ne_zero ha.ne' h₀)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hd (sq_pos_of_ne_zero h))
  apply pos_of_mul_pos_right _ ha.le
  simp [star_trivial, mulVec, dotProduct, Fin.sum_univ_two]
  linarith only [hp]

private lemma full_scan {o : Input m} (ho : Valid o p) (hs : s = -1 ∨ s = 1)
    {j : Entry} {cells : List (ℤ × Fin (m + 1))} {n : ℤ}
    (h : scan o s j 0 cells = (true, n)) :
    (∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < p.det (s * ordinate o.k u)) ∧
    IntervalIntegrable (branch o p s j) volume 0 1 ∧
    |(∫ u in (0 : ℝ)..1, branch o p s j u) - (n : ℝ) / (2 * 10 ^ 20)| ≤ 1 / 10 ^ 6 := by
  have hh := scan_sound ho hs j cells (l := 0) (by rw [h])
  rw [h] at hh
  simpa [point] using hh

private lemma cubic_y (u : ℝ) : ordinate cubic.k u = rootRight u := by
  norm_num [ordinate, cubic, rootRight]

private lemma semi_y (u : ℝ) : ordinate semi.k u = semiRight u := by
  norm_num [ordinate, semi, semiRight]

private lemma cubic_w (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    density cubic.k u = rootWeight u := by
  norm_num [density, cubic, rootWeight_eq hu]

private lemma semi_w (u : ℝ) (_ : u ∈ Set.Icc (0 : ℝ) 1) :
    density semi.k u = semiWeight u := by
  norm_num [density, semi, semiWeight]

private lemma positive {v : ℝ} (hd : 0 < p.D) (h : 0 < p.det v) :
    0 < p.D ∧ 0 < p.A v ∧ 0 < p.det v ∧ (p.Q v).PosDef := by
  have ha : 0 < p.A v := pos_of_mul_pos_left
    (lt_of_le_of_lt (sq_nonneg _) (sub_pos.mp h)) hd.le
  exact ⟨hd, ha, h, pair_pos ha h⟩

/-- Row 9, both signs and all endpoints. -/
theorem weighted_pointwise {u s : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hs : s = -1 ∨ s = 1) :
    0 < weighted.D ∧ 0 < weighted.A (s * rootRight u) ∧
    0 < weighted.det (s * rootRight u) ∧ (weighted.Q (s * rootRight u)).PosDef := by
  apply positive cubic_valid.hd
  rcases hs with rfl | rfl
  · simpa only [cubic_y, Int.cast_neg, Int.cast_one] using
      (full_scan cubic_valid (.inl rfl) cubic_neg_aa).1 u hu
  · simpa only [cubic_y, Int.cast_one] using
      (full_scan cubic_valid (.inr rfl) cubic_pos_aa).1 u hu

/-- Row 11, both signs and all endpoints. -/
theorem semiweight_pointwise {u s : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hs : s = -1 ∨ s = 1) :
    0 < semiweight.D ∧ 0 < semiweight.A (s * semiRight u) ∧
    0 < semiweight.det (s * semiRight u) ∧ (semiweight.Q (s * semiRight u)).PosDef := by
  apply positive semi_valid.hd
  rcases hs with rfl | rfl
  · simpa only [semi_y, Int.cast_neg, Int.cast_one] using
      (full_scan semi_valid (.inl rfl) semi_neg_aa).1 u hu
  · simpa only [semi_y, Int.cast_one] using
      (full_scan semi_valid (.inr rfl) semi_pos_aa).1 u hu

private def joint (p : Test) (z : ℝ) (w y : ℝ → ℝ) (j : Entry) :=
  ∫ u in (0 : ℝ)..1, z * w u * (integrand p j (-y u) + integrand p j (y u))

private lemma joint_bound {o : Input m} (ho : Valid o p) {w y : ℝ → ℝ}
    (hw : ∀ u ∈ Set.Icc (0 : ℝ) 1, density o.k u = w u) (hy : ∀ u, ordinate o.k u = y u)
    {z : ℝ} (hz : 0 < z) {j : Entry} {a b : List (ℤ × Fin (m + 1))} {n₁ n₂ : ℤ}
    (hn : scan o (-1) j 0 a = (true, n₁)) (hp : scan o 1 j 0 b = (true, n₂)) :
    |joint p z w y j - z * (((n₁ : ℝ) + n₂) / (2 * 10 ^ 20))| ≤ z * (2 / 10 ^ 6) := by
  obtain ⟨_, hi, he⟩ := full_scan ho (.inl rfl) hn
  obtain ⟨_, hi', he'⟩ := full_scan ho (.inr rfl) hp
  have eq : joint p z w y j = z * ((∫ u in (0 : ℝ)..1, branch o p (-1) j u) +
      ∫ u in (0 : ℝ)..1, branch o p 1 j u) := by
    rw [joint, ← intervalIntegral.integral_add hi hi', ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le zero_le_one]
    intro u hu
    simp only [branch, hw u hu, hy, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
    ring
  rw [eq, ← mul_sub, abs_mul, abs_of_pos hz]
  apply mul_le_mul_of_nonneg_left _ hz.le
  rw [abs_le] at he he' ⊢
  constructor <;> linarith only [he.1, he.2, he'.1, he'.2]

private lemma lower_pos {a b d : ℝ} (ha : 0.0008 < a) (hb : |b| < 0.0002)
    (hd : 0.0001 < d) : (!![a, b; b, d] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  have hp : 0 < a := lt_trans (by norm_num) ha
  apply pair_pos hp
  have h := mul_lt_mul_of_pos_left hd hp
  have he := pow_le_pow_left₀ (abs_nonneg _) hb.le 2
  rw [sq_abs] at he
  linarith only [ha, h, he]

private lemma integrated_pos {z : ℝ} {w y : ℝ → ℝ} (hm : p.M 1 0 = p.M 0 1)
    (ha : 0.0008 < p.M 0 0 - joint p z w y .aa)
    (hb : |p.M 0 1 - joint p z w y .ab| < 0.0002)
    (hd : 0.0001 < p.M 1 1 - joint p z w y .bb) :
    (p.M - p.integrated z w y).PosDef := by
  have eq : p.M - p.integrated z w y =
      !![p.M 0 0 - joint p z w y .aa, p.M 0 1 - joint p z w y .ab;
         p.M 0 1 - joint p z w y .ab, p.M 1 1 - joint p z w y .bb] := by
    ext i j
    fin_cases i <;> fin_cases j
    · rfl
    · rfl
    · exact congrArg (· - joint p z w y .ab) hm
    · rfl
  rw [eq]
  exact lower_pos ha hb hd

private lemma cubic_factor : 3.30797 < 6 * √3 / π ∧ 6 * √3 / π < 3.30798 := by
  have hlo : 1.732050 < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hhi : √3 < 1.732051 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  rw [lt_div_iff₀ Real.pi_pos, div_lt_iff₀ Real.pi_pos]
  constructor <;> linarith only [hlo, hhi, Real.pi_gt_d6, Real.pi_lt_d6]

private lemma semi_factor : 0.318309 < 1 / π ∧ 1 / π < 0.318311 := by
  rw [lt_div_iff₀ Real.pi_pos, div_lt_iff₀ Real.pi_pos]
  constructor <;> linarith only [Real.pi_gt_d6, Real.pi_lt_d6]

/-- The second projection test at 0.65785. -/
theorem weighted_integral_posDef : (weighted.M - weightedI).PosDef := by
  have hz : 0 < 6 * √3 / π := by positivity
  apply integrated_pos (p := weighted) (z := 6 * √3 / π) (w := rootWeight) (y := rootRight) rfl
  · have h := joint_bound cubic_valid cubic_w cubic_y hz cubic_neg_aa cubic_pos_aa
    have hm : 4.37877 < weighted.M 0 0 := by
      norm_num [weighted, moment, VertexFiber.m0, VertexFiber.eta]
    linarith only [hm, (abs_le.mp h).2, cubic_factor.2]
  · have h := joint_bound cubic_valid cubic_w cubic_y hz cubic_neg_ab cubic_pos_ab
    have hm : 0.25771 < weighted.M 0 1 ∧ weighted.M 0 1 < 0.25772 := by
      norm_num [weighted, moment, VertexFiber.m0, VertexFiber.m1, VertexFiber.gam, VertexFiber.eta]
    rw [abs_lt]
    constructor <;> linarith only [hm.1, hm.2, (abs_le.mp h).1, (abs_le.mp h).2,
      cubic_factor.1, cubic_factor.2]
  · have h := joint_bound cubic_valid cubic_w cubic_y hz cubic_neg_bb cubic_pos_bb
    have hm : 1.60872 < weighted.M 1 1 := by
      norm_num [weighted, moment, VertexFiber.m0, VertexFiber.m1, VertexFiber.m2, VertexFiber.gam,
        VertexFiber.eta]
    linarith only [hm, (abs_le.mp h).2, cubic_factor.2]

/-- The second projection test at 0.63299. -/
theorem semiweight_integral_posDef : (semiweight.M - semiweightI).PosDef := by
  have hz : 0 < 1 / π := by positivity
  apply integrated_pos (p := semiweight) (z := 1 / π) (w := semiWeight) (y := semiRight) rfl
  · have h := joint_bound semi_valid semi_w semi_y hz semi_neg_aa semi_pos_aa
    have hm : 4.17752 < semiweight.M 0 0 := by
      norm_num [semiweight, moment, Degree8.m0, Degree8.eta]
    linarith only [hm, (abs_le.mp h).2, semi_factor.2]
  · have h := joint_bound semi_valid semi_w semi_y hz semi_neg_ab semi_pos_ab
    have hm : 0.26165 < semiweight.M 0 1 ∧ semiweight.M 0 1 < 0.26166 := by
      norm_num [semiweight, moment, Degree8.m0, Degree8.m1, Degree8.gam, Degree8.eta]
    rw [abs_lt]
    constructor <;> linarith only [hm.1, hm.2, (abs_le.mp h).1, (abs_le.mp h).2,
      semi_factor.1, semi_factor.2]
  · have h := joint_bound semi_valid semi_w semi_y hz semi_neg_bb semi_pos_bb
    have hm : 1.49517 < semiweight.M 1 1 := by
      norm_num [semiweight, moment, Degree8.m0, Degree8.m1, Degree8.m2, Degree8.gam, Degree8.eta]
    linarith only [hm, (abs_le.mp h).2, semi_factor.2]

/- Passing between the three scalar integrals and the matrix integral. -/
private lemma inv_cont {S : Set ℝ} {v : ℝ → ℝ} (hv : ContinuousOn v S)
    (hs : Set.MapsTo v S (Set.Icc (-2 : ℝ) 2)) (hd : ∀ u ∈ S, 0 < p.det (v u)) :
    ContinuousOn (fun u => (p.Q (v u))⁻¹) S := by
  simp_rw [Test.Q_inv]
  apply continuousOn_pi.2
  intro i
  apply continuousOn_pi.2
  intro j
  fin_cases i <;> fin_cases j
  · exact integrand_cont .aa hv hs hd
  · exact integrand_cont .ab hv hs hd
  · exact integrand_cont .ab hv hs hd
  · exact integrand_cont .bb hv hs hd

private lemma integral_entry {F : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (h : ContinuousOn F (Set.uIcc 0 1)) (i j : Fin 2) :
    (∫ u in (0 : ℝ)..1, F u) i j = ∫ u in (0 : ℝ)..1, F u i j := by
  let L : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
    { Matrix.entryLinearMap ℝ ℝ i j with
      cont := (continuous_apply j).comp (continuous_apply i) }
  exact (L.intervalIntegral_comp_comm h.intervalIntegrable).symm

private lemma matrix_integral (p : Test) (z : ℝ) {w y : ℝ → ℝ}
    (hw : ContinuousOn w (Set.Icc 0 1)) (hy : ContinuousOn y (Set.Icc 0 1))
    (hs : Set.MapsTo y (Set.Icc 0 1) (Set.Icc (-2 : ℝ) 2))
    (hd : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ s : ℝ, s = -1 ∨ s = 1 → 0 < p.det (s * y u)) :
    p.integrated z w y =
      ∫ u in (0 : ℝ)..1, (z * w u) • ((p.Q (-y u))⁻¹ + (p.Q (y u))⁻¹) := by
  have hn : Set.MapsTo (fun u => -y u) (Set.Icc 0 1) (Set.Icc (-2 : ℝ) 2) := by
    intro u hu
    obtain ⟨hl, hr⟩ := hs hu
    constructor <;> dsimp <;> linarith
  have h₁ := inv_cont (p := p) hy.neg hn (fun u hu => by
    simpa using hd u hu (-1) (.inl rfl))
  have h₂ := inv_cont (p := p) hy hs (fun u hu => by
    simpa using hd u hu 1 (.inr rfl))
  have hi : ContinuousOn
      (fun u => (z * w u) • ((p.Q (-y u))⁻¹ + (p.Q (y u))⁻¹)) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact (continuousOn_const.mul hw).smul (h₁.add h₂)
  ext i j
  rw [integral_entry hi]
  simp_rw [Test.Q_inv]
  fin_cases i <;> fin_cases j <;> rfl

private lemma semiRight_cont : Continuous semiRight := by
  unfold semiRight
  fun_prop (disch := intro x; positivity)

private lemma semiRight_mem :
    Set.MapsTo semiRight (Set.Icc 0 1) (Set.Icc (-2 : ℝ) 2) := by
  intro u _
  simpa only [semi_y, Int.cast_one, one_mul] using
    on_support semi_valid (s := 1) (.inr rfl) u

/-- Row 9 in the parametrization of the cubic outer-root law. -/
theorem weightedI_eq :
    weightedI = ∫ u in (0 : ℝ)..1, (6 * √3 / π * rootWeight u) •
      ((weighted.Q (-rootRight u))⁻¹ + (weighted.Q (rootRight u))⁻¹) := by
  apply matrix_integral
  · have hw : Continuous (fun u : ℝ => 2 * u * (3 - u ^ 2 + 6 * u) / (3 + u ^ 2) ^ 3) := by
      fun_prop (disch := intro x; positivity)
    exact hw.continuousOn.congr fun _ h => rootWeight_eq h
  · unfold rootRight
    fun_prop (disch := intros; positivity)
  · intro u hu
    exact ⟨by linarith only [(rootRight_mem hu).1], (rootRight_mem hu).2⟩
  · exact fun _ hu _ hs => (weighted_pointwise hu hs).2.2.1

/-- The matrix inequality for the cubic outer-root density. -/
theorem weighted_outerRoot_posDef :
    (weighted.M - ∫ u in (0 : ℝ)..1, (6 * √3 / π * rootWeight u) •
      ((weighted.Q (-rootRight u))⁻¹ + (weighted.Q (rootRight u))⁻¹)).PosDef := by
  rw [← weightedI_eq]
  exact weighted_integral_posDef

/-- Row 11 before the substitution back to the semicircle variable. -/
theorem semiweightI_param :
    semiweightI = ∫ u in (0 : ℝ)..1, (1 / π * semiWeight u) •
      ((semiweight.Q (-semiRight u))⁻¹ + (semiweight.Q (semiRight u))⁻¹) := by
  apply matrix_integral
  · unfold semiWeight
    fun_prop (disch := intros; positivity)
  · exact semiRight_cont.continuousOn
  · exact semiRight_mem
  · exact fun _ hu _ hs => (semiweight_pointwise hu hs).2.2.1

private lemma signed_image {y : ℝ → ℝ} (hy : Continuous y) {a : ℝ}
    (h₀ : y 0 = 2) (h₁ : y 1 = a) {v : ℝ} (hv : |v| ∈ Set.Icc a 2) :
    ∃ (u s : ℝ), u ∈ Set.Icc (0 : ℝ) 1 ∧ (s = -1 ∨ s = 1) ∧ s * y u = v := by
  rw [← h₁, ← h₀] at hv
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc' zero_le_one hy.continuousOn hv
  rcases le_total v 0 with h | h
  · exact ⟨u, -1, hu, .inl rfl, by rw [he, abs_of_nonpos h]; ring⟩
  · exact ⟨u, 1, hu, .inr rfl, by rw [he, abs_of_nonneg h, one_mul]⟩

/-- Positive definiteness on both components of the cubic support. -/
theorem weighted_Q_posDef {v : ℝ} (hv : |v| ∈ Set.Icc (1 : ℝ) 2) : (weighted.Q v).PosDef := by
  have hy : Continuous rootRight := by
    unfold rootRight
    fun_prop (disch := intro x; positivity)
  obtain ⟨u, s, hu, hs, rfl⟩ := signed_image hy (by norm_num [rootRight])
    (by norm_num [rootRight]) hv
  exact (weighted_pointwise hu hs).2.2.2

private lemma semi_det {v : ℝ} (hv : v ∈ Set.Icc (-2 : ℝ) 2) : 0 < semiweight.det v := by
  have ha : |v| ∈ Set.Icc (0 : ℝ) 2 := ⟨abs_nonneg _, abs_le.mpr hv⟩
  obtain ⟨u, s, hu, hs, rfl⟩ := signed_image semiRight_cont (by norm_num [semiRight])
    (by norm_num [semiRight]) ha
  exact (semiweight_pointwise hu hs).2.2.1

/-- Positive definiteness on the full semicircle support. -/
theorem semiweight_Q_posDef {v : ℝ} (hv : v ∈ Set.Icc (-2 : ℝ) 2) :
    (semiweight.Q v).PosDef :=
  (positive semi_valid.hd (semi_det hv)).2.2.2

private def jac (u : ℝ) := 8 * u / (1 + u ^ 2) ^ 2

private lemma neg_semi_deriv (u : ℝ) : HasDerivAt (fun x => -semiRight x) (jac u) u := by
  have hx := (hasDerivAt_id' u).pow 2
  have h := (((hx.const_sub 1).const_mul 2).div (hx.const_add 1)
    (by change 1 + u ^ 2 ≠ 0; positivity)).neg
  convert h using 1
  · rfl
  simp only [jac, Pi.pow_apply]
  ring

private lemma jac_density {u : ℝ} (hu : 0 ≤ u) :
    jac u * Quartet.semicircleDensity (semiRight u) = 1 / π * semiWeight u := by
  have he : 4 - semiRight u ^ 2 = (4 * u / (1 + u ^ 2)) ^ 2 := by
    unfold semiRight
    field_simp
    ring
  rw [Quartet.semicircleDensity, he, Real.sqrt_sq (by positivity), jac, semiWeight]
  field_simp
  ring

private lemma semicircle_substitution {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} (hf : ContinuousOn f (Set.Icc (-2 : ℝ) 2)) :
    (∫ u in (0 : ℝ)..1, (1 / π * semiWeight u) • (f (-semiRight u) + f (semiRight u))) =
      ∫ t in (-2 : ℝ)..2, Quartet.semicircleDensity t • f t := by
  let g := fun t => Quartet.semicircleDensity t • f t
  have hg : ContinuousOn g (Set.Icc (-2 : ℝ) 2) :=
    Quartet.continuous_semicircleDensity.continuousOn.smul hf
  have hl : IntervalIntegrable g volume (-2) 0 :=
    (hg.mono (Set.Icc_subset_Icc le_rfl (by norm_num))).intervalIntegrable_of_Icc (by norm_num)
  have hr : IntervalIntegrable g volume 0 2 :=
    (hg.mono (Set.Icc_subset_Icc (by norm_num) le_rfl)).intervalIntegrable_of_Icc (by norm_num)
  have hn : IntervalIntegrable (fun t => g (-t)) volume (-2) 0 := by
    simpa using (IntervalIntegrable.iff_comp_neg (by finiteness)).mp hr.symm
  have hsub := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
    (a := 0) (b := 1) (f := fun u => -semiRight u) (f' := jac)
    (g := fun t => g t + g (-t)) semiRight_cont.neg.continuousOn
    (fun u _ => neg_semi_deriv u) (fun u hu => by
      have hu' : 0 < u := by simpa using hu.1
      unfold jac
      positivity)
  rw [show semiRight 0 = 2 by norm_num [semiRight], show semiRight 1 = 0 by norm_num [semiRight],
    neg_zero, intervalIntegral.integral_add hl hn, intervalIntegral.integral_comp_neg,
    neg_zero, neg_neg, intervalIntegral.integral_add_adjacent_intervals hl hr] at hsub
  refine Eq.trans ?_ hsub
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le zero_le_one]
  intro u hu
  simp only [Function.comp_apply, g, neg_neg, Quartet.semicircleDensity_neg, ← smul_add,
    smul_smul, jac_density hu.1]

/-- Returning to the vertex coordinate gives the semicircle integral on its full support. -/
theorem semiweightI_eq :
    semiweightI = ∫ t in (-2 : ℝ)..2, Quartet.semicircleDensity t • (semiweight.Q t)⁻¹ := by
  rw [semiweightI_param]
  exact semicircle_substitution (f := fun v => (semiweight.Q v)⁻¹)
    (inv_cont continuousOn_id (fun _ h => h) fun _ h => semi_det h)

/-- The matrix inequality in the original semicircle coordinate. -/
theorem semiweight_semicircle_posDef :
    (semiweight.M -
      ∫ t in (-2 : ℝ)..2, Quartet.semicircleDensity t • (semiweight.Q t)⁻¹).PosDef := by
  rw [← semiweightI_eq]
  exact semiweight_integral_posDef

end

end WeightedInverse
end Paley.Tree
