/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceInversion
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
Rank, rational invariant counts and parabolic dimensions of marked vertices.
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

abbrev Space := FrobeniusModule.{1} E
local notation "B" => Space

def size (x : V) : ℤ := rk x.rep
def fixedAt (x : V) (t : K) : ℤ := lineRank x.rep t
def z (x : V) := x.fixedAt 0
def i (x : V) : ℤ := infRank x.rep
def p (x : V) : ℤ := middleRank x.rep
def mass (x : V) := x.z + x.i + x.p
def defect (x : V) (t : K) := x.size - x.fixedAt t
def off (x : V) := x.mass - x.defect 1

theorem zero_tr (Z : B) : tr Z 0 = (Module.finrank E Z.carrier : E) := by
  rw [tr, pow_zero, LinearMap.trace_one]

theorem cast_near (x : V) : (x.z : E) = x.near 0 := by
  rw [near, zero_tr, z, fixedAt, Int.cast_natCast]
  rfl

theorem cast_far (x : V) : (x.i : E) = x.far 0 := by
  rw [far, zero_tr, i, Int.cast_natCast]
  rfl

theorem cast_center (x : V) : (x.p : E) = x.center 0 := by
  rw [center, zero_tr, p, Int.cast_natCast]
  rfl

omit [Fact (ringChar K ≠ 2)] in
theorem eq_count {X Y M : B}
    (h : ∀ n : ℕ, n ≠ 0 → tr X n = b ^ n * (tr Y n + tr M n)) :
    (Module.finrank E X.carrier : ℤ) = Module.finrank E Y.carrier + Module.finrank E M.carrier := by
  have he : rootsOf X = (rootsOf Y + rootsOf M).map (b * ·) := by
    apply psum_ext (roots_nonzero _) (scaled_ne_zero (Units.ne_zero _) _)
    · intro n hn
      rw [psum_mul, psum_add, psum_roots, psum_roots, psum_roots, h n hn]
    exact fun hx ↦ (Multiset.mem_add.mp hx).elim (roots_nonzero _) (roots_nonzero _)
  have h' := congrArg Multiset.card he
  rw [Multiset.card_map, Multiset.card_add, NecklaceTwistedOrigin.roots_card,
    NecklaceTwistedOrigin.roots_card, NecklaceTwistedOrigin.roots_card] at h'
  exact_mod_cast h'

theorem z_j (x : V) : (j hq x).z = x.p + x.z :=
  eq_count (X := stalkAt (j hq x).rep 0) (Y := middle x.rep) (M := stalkAt x.rep 0)
    (K := K) (ι := ι) (fun _ ↦ near_j hq x)

theorem i_ji (x : V) : (ji hq x).i = x.p + x.i :=
  eq_count (X := atInfinity (ji hq x).rep) (Y := middle x.rep) (M := atInfinity x.rep)
    (K := K) (ι := ι) (fun _ ↦ far_ji hq x)

theorem i_j (x : V) : (j hq x).i = x.i - (j hq x).p := by
  have h := i_ji hq (j hq x)
  rw [ji_j] at h
  omega

theorem z_ji (x : V) : (ji hq x).z = x.z - (ji hq x).p := by
  have h := z_j hq (ji hq x)
  rw [j_ji] at h
  omega

theorem mass_j (x : V) : (j hq x).mass = x.mass := by
  rw [mass, mass, z_j, i_j]
  ring

theorem mass_ji (x : V) : (ji hq x).mass = x.mass := by
  rw [mass, mass, z_ji, i_ji]
  ring

theorem sum_count {I : Type*} (l : List I) (f : I → B) (X Y : B)
    (h : ∀ n : ℕ, n ≠ 0 → (l.map fun a ↦ tr (f a) n).sum = tr X n + tr Y n) :
    (l.map fun a ↦ (Module.finrank E (f a).carrier : ℤ)).sum =
      Module.finrank E X.carrier + Module.finrank E Y.carrier := by
  have he : pool l (fun a ↦ rootsOf (f a)) = rootsOf X + rootsOf Y := by
    apply psum_ext (zero_not_pool _ _ fun _ _ ↦ roots_nonzero _)
    · exact fun hx ↦ (Multiset.mem_add.mp hx).elim (roots_nonzero _) (roots_nonzero _)
    intro n hn
    simp only [psum_add, psum_pool, psum_roots, h n hn]
  have hc := congrArg Multiset.card he
  simp only [card_pool, Multiset.card_add, NecklaceTwistedOrigin.roots_card] at hc
  simpa only [Nat.cast_list_sum, List.map_map, Function.comp_def, Nat.cast_add] using
    congrArg (Nat.cast : ℕ → ℤ) hc

theorem phase_count {I : Type*} (l : List I) (f : I → B) (X : B)
    (h : ∀ n : ℕ, n ≠ 0 → (l.map fun a ↦ tr (f a) n).sum = psum (phases K ι) n * tr X n) :
    (l.map fun a ↦ (Module.finrank E (f a).carrier : ℤ)).sum =
      2 * Module.finrank E X.carrier := by
  obtain ⟨u, v, he⟩ := Multiset.card_eq_two.mp (phases_card K ι)
  have hu : ‖ι u‖ = 1 := phases_unit (K := K) (by simp [he])
  have hv : ‖ι v‖ = 1 := phases_unit (K := K) (by simp [he])
  have h' : pool l (fun a ↦ rootsOf (f a)) = (rootsOf X).map (u * ·) +
      (rootsOf X).map (v * ·) := by
    apply psum_ext (zero_not_pool _ _ fun _ _ ↦ roots_nonzero _)
    · have u0 : u ≠ 0 := by intro e; simp [e] at hu
      have v0 : v ≠ 0 := by intro e; simp [e] at hv
      exact fun hf ↦ (Multiset.mem_add.mp hf).elim
        (scaled_ne_zero u0 (roots_nonzero _)) (scaled_ne_zero v0 (roots_nonzero _))
    intro n hn
    simp only [psum_add, psum_mul, psum_pool, psum_roots, h n hn, he]
    simp [psum, add_mul]
  have hc := congrArg Multiset.card h'
  simp only [card_pool, Multiset.card_add, Multiset.card_map,
    NecklaceTwistedOrigin.roots_card] at hc
  simpa only [Nat.cast_list_sum, List.map_map, Function.comp_def, Nat.cast_add, two_mul] using
    congrArg (Nat.cast : ℕ → ℤ) hc

theorem z_step (x : V) : ((step hq x).map z).sum =
    (j hq (j hq x)).z + (ji hq (ji hq x)).z :=
  sum_count (step hq x) (fun y ↦ stalkAt y.rep 0)
    (stalkAt (j hq (j hq x)).rep 0) (stalkAt (ji hq (ji hq x)).rep 0)
    (fun _ ↦ near_step hq x)

theorem i_step (x : V) : ((step hq x).map i).sum =
    (ji hq (ji hq x)).i + (j hq (j hq x)).i :=
  sum_count (step hq x) (fun y ↦ atInfinity y.rep)
    (atInfinity (ji hq (ji hq x)).rep) (atInfinity (j hq (j hq x)).rep)
    (fun _ ↦ far_step hq x)

theorem p_step (x : V) : ((step hq x).map p).sum =
    (ji hq (ji hq x)).p + (j hq (j hq x)).p :=
  sum_count (step hq x) (fun y ↦ middle y.rep)
    (middle (ji hq (ji hq x)).rep) (middle (j hq (j hq x)).rep)
    (fun _ ↦ center_step hq x)

theorem z_twist_step (x : V) : ((step hq x).map fun y ↦ y.twist.z).sum = 2 * x.twist.z :=
  phase_count (K := K) (ι := ι) (step hq x) (fun y ↦ stalkAt y.twist.rep 0)
    (stalkAt x.twist.rep 0) (fun _ ↦ start_trace hq x)

theorem i_twist_step (x : V) : ((step hq x).map fun y ↦ y.twist.i).sum = 2 * x.twist.i :=
  phase_count (K := K) (ι := ι) (step hq x) (fun y ↦ atInfinity y.twist.rep)
    (atInfinity x.twist.rep) (fun _ ↦ far_twist_step hq x)

theorem p_twist_step (x : V) : ((step hq x).map fun y ↦ y.twist.p).sum = 2 * x.twist.p :=
  phase_count (K := K) (ι := ι) (step hq x) (fun y ↦ middle y.twist.rep)
    (middle x.twist.rep) (fun _ ↦ center_twist_step hq x)

theorem mass_step (x : V) : ((step hq x).map mass).sum = 2 * x.mass := by
  change ((step hq x).map fun y ↦ y.z + y.i + y.p).sum = _
  rw [List.sum_map_add, List.sum_map_add, z_step, i_step, p_step]
  have hi := (mass_ji hq (ji hq x)).trans (mass_ji hq x)
  have hj := (mass_j hq (j hq x)).trans (mass_j hq x)
  unfold mass at *
  omega

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
