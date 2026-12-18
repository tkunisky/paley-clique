/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.QuartetSquareOpposite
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
A single root of negative weight forces the three-mask input to have a single successor.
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

variable {x y : Vertex K ι} {a c d : K}

include hq in
theorem seed_root (h : x.Seed a c d) (ha : a ≠ c) (hd : a ≠ d) (hc : c ≠ d) :
    ∃ u : E, ‖ι u‖ = 1 ∧ oppositeRoots x.rep a = {u} := by
  obtain ⟨u,_,_,he⟩ := Third.opposite_seed hq h ha hd hc
  change oppositeRoots x.rep a = {u} at he
  have hr : lineRank (twistAt a x.rep) a = rk (twistAt a x.rep) := by
    have hh := h.size
    rw [rk_twistAt, Third.seed_opp_rank hq h ha hd hc]
    unfold size at hh
    omega
  have hl := no_low hq (x.pure.atRoot a) (x.marked.mask a) a hr
  have hb : ‖ι u‖ ≤ 1 := (x.pure.atRoot a).stalk_bound a _
    (NecklaceTwistedOrigin.eigen (show u ∈ oppositeRoots x.rep a by rw [he]; simp))
  refine ⟨u, le_antisymm hb (le_of_not_gt fun ht ↦ ?_), he⟩
  rw [← oppositeRoots, he] at hl
  exact ht.not_ge (by simpa [lower] using hl)

theorem seed_count (h : x.Seed a c d) (h0 : a ≠ 0)
    (ha : a ≠ c) (hd : a ≠ d) (hc : c ≠ d) :
    (slight K ι (stalkRoots (j hq x) a)).card = 1 := by
  classical
  obtain ⟨u, hu, he⟩ := seed_root hq h ha hd hc
  rw [slight, after_j hq x h0, he]
  simp [lower, hu, sign_norm h0 ι]

theorem seed_single (h : x.Seed a c d) (h0 : a ≠ 0)
    (ha : a ≠ c) (hd : a ≠ d) (hc : c ≠ d) : ∃ y, step hq x = [y] :=
  single_of_one hq h0 (seed_count hq h h0 ha hd hc)

theorem low_unique (v : V) (t : K)
    (hc : (slight K ι (stalkRoots (j hq v) t)).card = 1) :
    slight K ι (stalkRoots (j hq v) t) = (lowest hq v t).map (b * ·) := by
  have hn : 0 < (lowest hq v t).card :=
    Multiset.card_pos.mpr (fun e ↦ by simp [(zero_iff hq v t).mpr e] at hc)
  unfold lowest at *
  rw [slight, add_eq_left]
  apply Multiset.card_eq_zero.mp
  rw [slight, Multiset.card_add, Multiset.card_map] at hc
  omega

theorem opp_inj (hx : x.Seed a c d) (h0 : a ≠ 0) (ha : a ≠ c) (hb : a ≠ d) (hc : c ≠ d)
    (h : step hq y = step hq x) : oppositeRoots y.rep a = oppositeRoots x.rep a := by
  classical
  have he := (sum_lowest hq y h0).symm
  rw [h, sum_lowest hq x h0] at he
  have h₁ := seed_count hq hx h0 ha hb hc
  have h₂ : (slight K ι (stalkRoots (j hq y) a)).card = 1 := by rw [he, h₁]
  rw [low_unique hq y a h₂, low_unique hq x a h₁, lowest, lowest, after_j hq y h0,
    after_j hq x h0] at he
  have hχ : chi E a ≠ 0 := fun h ↦ by simpa [h] using sign_norm h0 ι
  have hb' := Multiset.map_injective (mul_right_injective₀ (Units.ne_zero (halfTwist K 2 ι)))
  exact Multiset.map_injective (mul_right_injective₀ hχ) (hb' (hb' he))

end QuartetSquare

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
