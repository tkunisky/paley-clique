/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.QuartetSquareBounds
public import Paley.Arithmetic.OrdinaryReciprocity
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
import all Paley.Arithmetic.LegendreSymPower
import all Paley.Arithmetic.MellinConferenceSpectrum

/-!
Recover a sum of simple pure traces from its restriction off zero and one.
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

open Ordinary

namespace QuartetSquare

def Agree (l s : List W) : Prop :=
  ∀ {n : ℕ}, n ≠ 0 → ∀ t : L n, t ≠ 0 → t ≠ 1 → traceList l n t = traceList s n t

theorem Agree.matches {l s : List W} (h : Agree l s) (hl : ∀ A ∈ l, SimplePure ι A)
    (hs : ∀ A ∈ s, SimplePure ι A) (hg : G ∈ l) : ∃ A ∈ s, values A = values G := by
  by_contra! he
  obtain ⟨c, -, hp, hc⟩ := total_positive l hl (hl G hg)
  have hz := total_zero s G ι (fun A hA ↦ dot_distinct (hs A hA) (hl G hg) (he A hA))
  apply (hp hg).ne
  refine tendsto_nhds_unique hz (hc.of_diff ?_)
  obtain ⟨r, hr, hr'⟩ := list_bound l hl
  obtain ⟨t, ht, ht'⟩ := list_bound s hs
  obtain ⟨u, hu⟩ := uniform_values (hl G hg).pure
  have hq' : 1 < Q := by exact_mod_cast Finite.one_lt_card
  refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := t * u + r * u)).div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt hq'))
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [dot, dot, ← sub_div, ← Finset.sum_sub_distrib, Finset.sum_eq_single (1 : (L n)ˣ),
    norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ Q ^ n)]
  · refine div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) (by positivity)
    · exact (innerValue_bound _ _ _).trans
        (mul_le_mul (ht' n _) (hu n _) (norm_nonneg _) ht)
    exact (innerValue_bound _ _ _).trans (mul_le_mul (hr' n _) (hu n _) (norm_nonneg _) hr)
  · intro x _ hx
    rw [totalTor, totalTor, h hn.ne' x.val x.ne_zero (fun he ↦ hx (Units.ext he)), sub_self]
  simp

theorem Agree.all {l s : List W} (h : Agree l s) (hl : ∀ A ∈ l, SimplePure ι A)
    (hs : ∀ A ∈ s, SimplePure ι A) : traceList l = traceList s := by
  induction l generalizing s with
  | nil =>
    cases s with
    | nil => rfl
    | cons a s =>
      have hr : Agree (a :: s) [] := fun hn t ht hu ↦ (h hn t ht hu).symm
      obtain ⟨_, h', _⟩ := hr.matches hs hl List.mem_cons_self
      simp at h'
  | cons a l ih =>
    obtain ⟨u, hu, he⟩ := h.matches hl hs List.mem_cons_self
    obtain ⟨s, r, rfl⟩ := List.append_of_mem hu
    have hh (n : ℕ) (t : L n) : traceList (s ++ u :: r) n t =
        values a n t + traceList (s ++ r) n t := by
      simp only [traceList, List.map_append, List.map_cons, List.sum_append, List.sum_cons, he]
      abel
    have h' : Agree l (s ++ r) := by
      intro n hn t ht hu
      apply add_left_cancel (a := values a n t)
      rw [← hh, ← h hn t ht hu]
      simp [traceList]
    have hv := ih h' (fun _ ha ↦ hl _ (List.mem_cons_of_mem _ ha))
      (fun v hv ↦ hs v (by simp only [List.mem_append, List.mem_cons] at *; tauto))
    funext n t
    rw [hh, ← hv]
    simp [traceList]

end QuartetSquare

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
