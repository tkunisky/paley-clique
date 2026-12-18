/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.JacobiCubeBounds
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
# The two roots acting at a nonzero point
Each opposite root gives two lower-weight roots, with the same signed phases at every mark.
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

namespace Cube

open LegendreSheaf
attribute [local instance] parameter_open parameter_qc torus_smooth
variable (hq : Fintype.card K % 4 = 1)

local notation "b" => (halfTwist K 2 ι : E)
local notation "A" n:max => algebraMap K (L n)
variable {s : Multiset E}

def pairRoots (ι : E →+* ℂ) :=
  rootsOf (stalkAt (Vertex.cubic hq ι).choose 1)

theorem card_pair (ι : E →+* ℂ) : (pairRoots hq ι).card = 2 :=
  (NecklaceTwistedOrigin.roots_card _).trans (Vertex.cubic hq ι).choose_spec.branch

theorem unit_pair (ι : E →+* ℂ) : UnitRoots ι (pairRoots hq ι) :=
  (Vertex.cubic hq ι).choose_spec.roots

theorem trace_pair (ι : E →+* ℂ) {n : ℕ} (hn : n ≠ 0) :
    psum (pairRoots hq ι) n = ((halfTwist K 2 ι : E) ^ n) ^ 2 * cubeSum E (1 : L n) := by
  rw [pairRoots, psum_roots, ← rational, map_one, (Vertex.cubic hq ι).choose_spec.val n hn]

open Classical in
def localRoots (ι : E →+* ℂ) (t : K) (s : Multiset E) :=
  (pairRoots hq ι).bind (fun a ↦
    s.map ((((halfTwist K 2 ι : E) * a) * chi E t) * ·))

theorem local_add (ι : E →+* ℂ) (t : K) (s u : Multiset E) :
    localRoots hq ι t (s + u) = localRoots hq ι t s + localRoots hq ι t u := by
  obtain ⟨a,c,h⟩ := Multiset.card_eq_two.mp (card_pair hq ι)
  simp [localRoots, h]

@[simp] theorem local_zero (ι : E →+* ℂ) (t : K) : localRoots hq ι t 0 = 0 := by
  obtain ⟨a,c,h⟩ := Multiset.card_eq_two.mp (card_pair hq ι)
  simp [localRoots, h]

theorem local_card (ι : E →+* ℂ) (t : K) (s : Multiset E) :
    (localRoots hq ι t s).card = 2 * s.card := by
  obtain ⟨a,c,h⟩ := Multiset.card_eq_two.mp (card_pair hq ι)
  simp [localRoots, h, two_mul]

open Classical in
theorem local_trace (ι : E →+* ℂ) (t : K) (s : Multiset E) {n : ℕ} (hn : n ≠ 0) :
    psum (localRoots hq ι t s) n =
      ((halfTwist K 2 ι : E) ^ n) ^ 3 * cubeSum E (1 : L n) * chi E t ^ n * psum s n := by
  obtain ⟨a,c,h⟩ := Multiset.card_eq_two.mp (card_pair hq ι)
  have he := trace_pair hq ι hn
  rw [h] at he
  simp [psum] at he
  simp [localRoots, h, psum_add, psum_mul, mul_pow]
  linear_combination ((halfTwist K 2 ι : E) ^ n) * chi E t ^ n * psum s n * he

omit [Fact (ringChar K ≠ 2)] [Fintype K] in
theorem scale_small {x : E} (h₀ : x ≠ 0) (hx : ‖ι x‖ < 1) (h : 0 ∉ s)
    (hs : ∀ y ∈ s, ‖ι y‖ ≤ 1) : SmallRoots ι (s.map (x * ·)) := by
  refine ⟨scaled_ne_zero h₀ h, fun a ha ↦ ?_⟩
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp ha
  rw [map_mul, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (hs y hy)).trans_lt hx

open Classical in
theorem local_small (hd : SimplePure ι D) {t : K} (ht : t ≠ 0) :
    SmallRoots ι (localRoots hq ι t (oppositeRoots D t)) := by
  obtain ⟨a,c,h⟩ := Multiset.card_eq_two.mp (card_pair hq ι)
  have hi (x : E) (hx : x ∈ pairRoots hq ι) :
      SmallRoots ι ((oppositeRoots D t).map ((b * x * chi E t) * ·)) := by
    have he : ‖ι (b * x * chi E t)‖ = ‖ι b‖ := by
      rw [map_mul, map_mul, norm_mul, norm_mul, norm_chi_eq_one ι ht, unit_pair hq ι x hx,
        mul_one, mul_one]
    have h₀ : b * x * chi E t ≠ 0 := by
      intro h'
      rw [h', map_zero, norm_zero] at he
      exact ((map_ne_zero ι).mpr (halfTwist K 2 ι).ne_zero) (norm_eq_zero.mp he.symm)
    exact scale_small h₀ (he.trans_lt (half_lt_one K ι)) (roots_nonzero _)
      (fun z hz ↦ (hd.atRoot t).stalk_bound t z (NecklaceTwistedOrigin.eigen hz))
  simpa [localRoots, h] using (hi a (by simp [h])).add (hi c (by simp [h]))

theorem values_roots (hd : SimplePure ι D) (hm : Marked D)
    {t : K} (ht : t ≠ 0) : ∃ s, UnitRoots ι s ∧ ∀ n : ℕ, n ≠ 0 →
      signedCube ι D n ((A n) t) =
        psum s n + psum (localRoots hq ι t (oppositeRoots D t)) n := by
  classical
  obtain ⟨G,P,R,h⟩ := (hm.mask t).triple hq hd
  refine ⟨_, unit_middle (h.last.left.atRoot t), fun n hn ↦ ?_⟩
  rw [local_trace hq ι t _ hn, oppositeRoots, psum_mul, psum_roots, psum_roots]
  exact h.formula hd ht hn

theorem values_list (hq : q % 4 = 1) (l : List W)
    (hs : ∀ D ∈ l, SimplePure ι D) (hm : ∀ D ∈ l, Marked D)
    {t : K} (ht : t ≠ 0) :
    let r := localRoots hq ι t (pool l (fun D ↦ oppositeRoots D t))
    SmallRoots ι r ∧ ∃ s, UnitRoots ι s ∧ ∀ n : ℕ, n ≠ 0 →
      (l.map fun D ↦ signedCube ι D n ((A n) t)).sum = psum s n + psum r n := by
  induction l with
  | nil =>
    simp only [pool_nil, local_zero, List.map_nil, List.sum_nil]
    exact ⟨by simp [SmallRoots], 0, by simp [UnitRoots], by simp [psum]⟩
  | cons D l ih =>
    have hd := hs D List.mem_cons_self
    obtain ⟨hr, s, h₁, he⟩ := ih (fun _ hx ↦ hs _ (List.mem_cons_of_mem _ hx))
      (fun _ hx ↦ hm _ (List.mem_cons_of_mem _ hx))
    obtain ⟨u, h₂, hf⟩ := values_roots hq hd (hm D List.mem_cons_self) ht
    simp only [pool_cons, local_add]
    refine ⟨(local_small hq hd ht).add hr, u + s, h₂.add h₁, fun n hn ↦ ?_⟩
    rw [List.map_cons, List.sum_cons, he n hn, hf n hn, psum_add, psum_add]
    abel

end Cube

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
