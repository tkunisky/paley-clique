/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceBoundaryModes
import all Paley.Arithmetic.MellinPhaseAndMixed
import all Paley.Arithmetic.NecklaceLocalFourier
import all Paley.Arithmetic.NecklaceTwistedOrigin
import all Paley.Arithmetic.NecklaceKatzSealing
import all Paley.Arithmetic.MellinModTwoEuler
import all Paley.Arithmetic.FourierGeometricIrred
import WeilConjectures.WeilSheaf.ExtensionByZeroAdjunction
import WeilConjectures.WeilSheaf.StalkExtensionByZero
import all Paley.Arithmetic.MellinConferenceFourier
import all Paley.Arithmetic.MellinParityAndKatzMonodromy
import WeilConjectures.EtaleCohomology.Purity.RealSheaves.BoundaryStalkInvariantsUnconditional
import WeilConjectures.RepresentationTheory.WeilGroupBoundedExtension
import WeilConjectures.WeilSheaf.RealPurity
import WeilConjectures.WeilSheaf.BaseChangeField.Stalk
import WeilConjectures.WeilSheaf.BaseChangeField.Comparison
import WeilConjectures.WeilSheaf.FrobeniusTwistSubobject
import WeilConjectures.WeilSheaf.GeometricConstituentMono
import WeilConjectures.WeilSheaf.LisseFiltration
import WeilConjectures.WeilSheaf.CondensedModelWeil
import all Paley.Arithmetic.MellinConferenceGerms
import all Paley.Arithmetic.MellinConferenceSplitting
import all Paley.Arithmetic.MellinMixedMiddle
import all Paley.Arithmetic.MellinUniformRankBounds
import all Paley.Arithmetic.MellinRawCurvePerversity
import all Paley.Arithmetic.MellinMultConv
import all Paley.Arithmetic.LegendreIrreducibility
import WeilConjectures.DeligneLaumon.Reduction.QuasiFiniteMixed
import WeilConjectures.DeligneLaumon.AffineLine.CurvePunctualPart
import WeilConjectures.DeligneLaumon.Reduction.MixedLisseOpen
import Mathlib.Tactic

/-!
Recovery of a list of marked vertices from its traces up to an error tending to zero.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinByConference.Curve.Convolution

open AlgebraicGeometry CategoryTheory WeilSheaf FiniteField
open QuadraticKummer NecklaceMC NecklaceSealing FourierGeom MellinMultConv
open NecklaceTwistedOrigin MellinModTwoEuler

noncomputable section

variable {K : Type} [Field K] [Fintype K] [Fact (ringChar K ≠ 2)]
attribute [local instance] extensionFintype extensionDecidableEq

local notation "E" => PadicAlgCl 2
local notation "L" n:max => galoisExtension K n
local notation "W" => LisseOnDenseOpen K 2
local notation "pt" => Spec (CommRingCat.of K)
local notation "Y" => affineLine K
local notation "i∞" => ProjectiveLine.infinityChart pt

open Limits LegendreSymPower MellinSheaf
local notation "T" => gmScheme K
local notation "π₀" => T ↘ pt
attribute [local instance 1100] CategoryTheory.instOverClass

variable {ι : E →+* ℂ}

open Splitting

local notation "q" => Fintype.card K
variable {D : LisseOnDenseOpen K 2}

open Recurrence Filter Topology Scheme.Hom Extension TameCurveBound

variable {u : Eˣ}

local notation "Q" => (Nat.card K : ℝ)
local notation "ρ" => (Q ^ ((1 : ℝ) / 2))
open scoped ComplexConjugate

variable {G : LisseOnDenseOpen K 2}

namespace Vertex

local notation "V" => Vertex K ι
local notation "b" => (halfTwist K 2 ι : E)
variable (hq : Fintype.card K % 4 = 1)

def seriesAt (l : List V) (n : ℕ) (t : L n) := traceList (l.map rep) n t

theorem seriesAt_eq (l : List V) (n : ℕ) (t : L n) :
    seriesAt l n t = (l.map fun y ↦ values y.rep n t).sum := by
  rw [seriesAt, traceList, List.map_map]
  rfl

theorem count_mean [DecidableEq V] (l : List V) (x : V) :
    Mean (fun n ↦ dot ι n (totalTor (l.map rep) n) (tor x.rep n))
      (l.count x * (dot_self x.pure).choose : ℝ) := by
  induction l with
  | nil =>
    rw [List.count_nil, Nat.cast_zero, zero_mul]
    exact total_nil _ _
  | cons y l ih =>
    simp only [List.map_cons, total_cons, dot_add]
    by_cases h : y = x
    · subst y
      rw [List.count_cons_self, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
      exact mean_add (dot_self x.pure).choose_spec.2 ih
    rw [List.count_cons_of_ne h]
    simpa only [zero_add] using mean_add
      (dot_distinct y.pure x.pure (fun e ↦ h (ext e))) ih

theorem perm_of_close {l s : List V} {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0))
    (he : ∀ n, n ≠ 0 → ∀ t : L n, t ≠ 0 → ‖ι (seriesAt l n t - seriesAt s n t)‖ ≤ a n) :
    l.Perm s := by
  classical
  apply List.perm_iff_count.mpr
  intro x
  have hd := dot_small x.pure (F := fun n ↦ totalTor (l.map rep) n - totalTor (s.map rep) n)
    ha (fun n hn t ↦ he n hn _ t.ne_zero)
  simp only [dot_sub] at hd
  have heq := tendsto_nhds_unique (count_mean l x) ((count_mean s x).of_diff hd)
  have hp : (0 : ℝ) < (dot_self x.pure).choose := Nat.cast_pos.mpr (dot_self x.pure).choose_spec.1
  exact Nat.cast_injective (R := ℝ) (mul_right_cancel₀ hp.ne' heq)

def Vanish (ι : E →+* ℂ) (f : ℕ → E) := Tendsto (fun n ↦ ι (f n)) atTop (𝓝 0)

namespace Vanish

variable {f g : ℕ → E}

theorem add (hf : Vanish ι f) (hg : Vanish ι g) : Vanish ι (fun n ↦ f n + g n) := by
  unfold Vanish at *
  simpa only [map_add, zero_add] using hf.add hg

theorem sub (hf : Vanish ι f) (hg : Vanish ι g) : Vanish ι (fun n ↦ f n - g n) := by
  unfold Vanish at *
  simpa only [map_sub, sub_self] using hf.sub hg

theorem mul (hf : Vanish ι f) (hg : Vanish ι g) : Vanish ι (fun n ↦ f n * g n) := by
  unfold Vanish at *
  simpa only [map_mul, zero_mul] using hf.mul hg

theorem mul_const (hf : Vanish ι f) (c : E) : Vanish ι (fun n ↦ f n * c) := by
  unfold Vanish at *
  simpa only [map_mul, zero_mul] using hf.mul_const (ι c)

theorem mul_unit (hf : Vanish ι f) {u : E} (hu : ‖ι u‖ = 1) :
    Vanish ι (fun n ↦ u ^ n * f n) := by
  unfold Vanish at *
  rw [tendsto_zero_iff_norm_tendsto_zero] at *
  simpa only [map_mul, map_pow, norm_mul, norm_pow, hu, one_pow, one_mul] using hf

theorem mul_sum (hf : Vanish ι f) {u : Multiset E} (hu : ∀ y ∈ u, ‖ι y‖ = 1) :
    Vanish ι (fun n ↦ psum u n * f n) := by
  induction u using Multiset.induction_on with
  | empty => simp [Vanish, psum]
  | cons y u ih =>
    simp only [Multiset.forall_mem_cons] at hu
    simpa only [psum, Multiset.map_cons, Multiset.sum_cons, add_mul] using
      (hf.mul_unit hu.1).add (ih hu.2)

theorem list {I : Type*} (l : List I) (u : I → ℕ → E) (hu : ∀ i, Vanish ι (u i)) :
    Vanish ι (fun n ↦ (l.map fun i ↦ u i n).sum) := by
  induction l with
  | nil => simp [Vanish]
  | cons i l ih => simpa only [List.map_cons, List.sum_cons] using (hu i).add ih

omit [Fact (ringChar K ≠ 2)] in
theorem scaled (Z : FrobeniusModule.{1} E) (h : ∀ z ∈ rootsOf Z, ‖ι z‖ ≤ 1) :
    Vanish ι (fun n ↦ b ^ n * tr Z n) := by
  have hs : SmallRoots ι ((rootsOf Z).map (b * ·)) := by
    refine ⟨scaled_ne_zero (Units.ne_zero _) (roots_nonzero _), ?_⟩
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hy
    rw [map_mul, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (h z hz)).trans_lt (half_lt_one K ι)
  simpa only [Vanish, psum_mul, psum_roots] using psum_decay hs

theorem half (K : Type) [Field K] [Fintype K] (ι : E →+* ℂ) :
    Vanish ι (fun n ↦ (halfTwist K 2 ι : E) ^ n) := by
  simpa only [Vanish, map_pow] using
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one (half_lt_one K ι)

theorem correction (x : V) : Vanish ι (ends ι x.rep) := by
  simpa only [Vanish, endRoots_trace] using psum_decay (endRoots_small x.pure)

theorem left (x : V) : Vanish ι (fun n ↦ b ^ n * x.near n) :=
  scaled (stalkAt x.rep 0) (fun _ hz ↦ x.pure.stalk_bound 0 _ (NecklaceTwistedOrigin.eigen hz))

theorem right (x : V) : Vanish ι (fun n ↦ b ^ n * x.far n) :=
  scaled (atInfinity x.rep) (infinity_small x.pure)

theorem unique {l s : List V} (hf : Vanish ι f) (hg : Vanish ι g)
    (he : ∀ n, n ≠ 0 → ∀ t : L n, t ≠ 0 →
      seriesAt l n t - seriesAt s n t = f n + chi E t * g n) : l.Perm s := by
  unfold Vanish at hf hg
  have ht := hf.norm.add hg.norm
  rw [norm_zero, zero_add] at ht
  refine perm_of_close ht fun n hn t ht ↦ ?_
  rw [he n hn t ht, map_add, map_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, sign_norm ht, one_mul]

end Vanish

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
