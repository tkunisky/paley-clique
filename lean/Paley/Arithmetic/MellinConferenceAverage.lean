/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceNegligible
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
The mean pairing of the signed convolution with a simple trace detects the reverse factors.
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

def totalTor (l : List W) (n : ℕ) (x : (L n)ˣ) := traceList l n x.val

def measured (F : WeilSheaf K 2 T) (n : ℕ) (x : (L n)ˣ) :=
  F.traceFunction n (gmPoint K n x)

theorem combined_sum (l : List W) (n : ℕ) (x : (L n)ˣ) :
    psum (combined l (place x)) (exponent x) = totalTor l n x := by
  rw [combined, psum_pool, totalTor, traceList]
  refine sum_congr fun H _ ↦ ?_
  rw [psum_roots, ← input_trace H n x, traceFunction_eq_trace]
  rfl

theorem measured_sum (F : WeilSheaf K 2 T) (n : ℕ) (x : (L n)ˣ) :
    psum (rootsOf (F.stalk (place x))) (exponent x) = measured F n x := by
  rw [measured, psum_roots, traceFunction_eq_trace]
  rfl

theorem Factors.measure {F : WeilSheaf K 2 T} (o : Factors ι F)
    (n : ℕ) (x : (L n)ˣ) (hx : place x ∉ o.bad) :
    measured F n x = totalTor o.terms n x := by
  rw [← measured_sum, o.equal _ hx, combined_sum]

theorem total_bound (l : List W) (h : ∀ A ∈ l, Factor ι A) (n : ℕ) (x : (L n)ˣ) :
    ‖ι (totalTor l n x)‖ ≤ ((l.map rk).sum : ℝ) := by
  induction l with
  | nil => simp [totalTor, traceList]
  | cons A l ih =>
    obtain ⟨w, hw, hp⟩ := (h _ List.mem_cons_self).2
    have hq : 1 ≤ Q := by exact_mod_cast (Nat.card_pos : 0 < Nat.card K)
    have hl : Q ^ (w / 2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hq (by linarith)
    have ht := (value_estimate hp n x.val).trans
      (mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ (by positivity) hl))
    simp only [totalTor, traceList, List.map_cons, List.sum_cons, map_add, Nat.cast_add]
    exact (norm_add_le _ _).trans (add_le_add ht (ih (fun H hH ↦ h _ (List.mem_cons_of_mem _ hH))))

theorem sparse_measure {F : WeilSheaf K 2 T} (o : Factors ι F)
    (hw : F.HasWeightsAtMost ι 0) (hg : SimplePure ι G) :
    Tendsto (fun n ↦ dot ι n (measured F n - totalTor o.terms n) (tor G n))
      atTop (𝓝 0) := by
  classical
  let r (z : (T).finitePoints) := Module.finrank E (F.stalk z).carrier
  let M := o.finite.toFinset.sup r
  let N := (o.terms.map rk).sum
  have hq : 1 < Q := by exact_mod_cast Finite.one_lt_card
  refine dot_rare (F := fun n ↦ measured F n - totalTor o.terms n) hg o.finite
    (fun n _ x hx ↦ sub_eq_zero.mpr (o.measure n x hx)) (a := (M : ℝ) + N)
    (by positivity) zero_le_one hq ?_
  intro n _ x
  rw [one_pow, mul_one, Pi.sub_apply]
  by_cases hx : place x ∈ o.bad
  · have hs : r (place x) ≤ M := Finset.le_sup (f := r) (o.finite.mem_toFinset.mpr hx)
    have hl := F.norm_map_traceFunction_le hw n (gmPoint K n x)
    rw [zero_div, Real.rpow_zero, one_pow, mul_one] at hl
    rw [map_sub]
    exact (norm_sub_le _ _).trans (add_le_add (hl.trans (Nat.cast_le.mpr hs))
      (total_bound _ o.good n x))
  rw [o.measure n x hx, sub_self, map_zero, norm_zero]
  positivity

theorem sparse_top (hd : SimplePure ι D) (hq : q % 4 = 1) (hg : SimplePure ι G) :
    Tendsto (fun n ↦ dot ι n (measured (part ι D 2) n) (tor G n)) atTop (𝓝 0) := by
  classical
  let F := part ι D 2
  let r (z : (T).finitePoints) := Module.finrank E (F.stalk z).carrier
  have hb : F.support.Finite := part_two hq hd.pure
  have hw : F.HasWeightsAtMost ι 1 := by
    have h := (raw_mixed hd.pure 2).hasWeightsAtMost
    norm_num at h
    exact h
  have hq' : 1 < Q := by exact_mod_cast Finite.one_lt_card
  let M := hb.toFinset.sup r
  refine dot_rare (F := measured F) hg hb (fun n _ x hx ↦ no_trace _ x hx)
    (a := M) (r := ρ) (by positivity) (by positivity)
    (Real.rpow_lt_self_of_one_lt hq' (by norm_num)) ?_
  intro n _ x
  by_cases hx : place x ∈ F.support
  · have hs : r (place x) ≤ M := Finset.le_sup (f := r) (hb.mem_toFinset.mpr hx)
    exact (F.norm_map_traceFunction_le hw n (gmPoint K n x)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) (by positivity))
  rw [measured, no_trace _ _ hx, map_zero, norm_zero]
  positivity

theorem act_eq (D : W) (ι : E →+* ℂ) {n : ℕ} (hn : n ≠ 0) :
    act ι D n = measured (part ι D 1) n - measured (part ι D 2) n := by
  ext x
  rw [act, Pi.sub_apply, measured, measured, part_trace _ _ hn,
    traceFunction_eq_zero_of_isZero _ (no_zero ι D), add_zero, add_sub_cancel_right]

theorem Factors.mean (o : Factors ι (part ι D 1))
    (hd : SimplePure ι D) (hq : q % 4 = 1) (hg : SimplePure ι G) {c : ℝ}
    (hc : Mean (fun n ↦ dot ι n (totalTor o.terms n) (tor G n)) c) :
    Mean (fun n ↦ dot ι n (act ι D n) (tor G n)) c := by
  have he := (sparse_measure o (part_one hd.pure).hasWeightsAtMost hg).sub (sparse_top hd hq hg)
  rw [sub_zero] at he
  refine mean_of_error hc he fun n hn ↦ ?_
  rw [act_eq _ _ hn, dot_sub, dot_sub]
  ring

theorem Output.mean (o : Output ι D) (hd : SimplePure ι D)
    (hq : q % 4 = 1) (hm : Marked D) (hg : SimplePure ι G) {c : ℝ}
    (hc : Mean (fun n ↦ dot ι n (totalTor o.terms n) (tor G n)) c) :
    Mean (fun n ↦ dot ι n (act ι D n) (tor G n)) c := by
  refine mean_of_error hc (dot_ends hd hg) fun n hn ↦ ?_
  rw [← dot_add]
  refine congrArg (fun f ↦ dot ι n f (tor G n)) ?_
  exact funext fun x ↦ sub_eq_iff_eq_add.mp (o.everywhere hq hd hm hn x.val x.ne_zero)

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
