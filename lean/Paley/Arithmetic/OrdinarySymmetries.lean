/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.OrdinaryCounts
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
Multiplicity and coordinate changes for ordinary trace functions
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

open MellinConstituents
local notation "S" => StableVertex K ι

open Finset Paley.FreeProb.AmalgamatedCentering
local notation "U₀" n:max => (Finset.erase (Finset.univ.erase (0 : L n)) 1)

open MellinConstituents.Action

def oval (s : List S) (n : ℕ) (t : L n) := (s.map fun y ↦ values y.val.rep n t).sum

theorem ocount [BEq S] [LawfulBEq S] (s : List S) (x : S) :
    Mean (fun n ↦ (s.map fun z ↦ ocoeff x z 0 n).sum)
      (weight x.val * (s.count x : ℝ)) := by
  induction s with
  | nil => simp [Mean]
  | cons y s ih =>
    simp only [List.map_cons, List.sum_cons]
    by_cases h : y = x
    · subst y
      rw [List.count_cons_self, Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_comm]
      simpa only [point_self, Int.cast_one, mul_one] using mean_add (ocoeff_zero x x) ih
    rw [List.count_cons_of_ne h]
    simpa only [point_ne h, Int.cast_zero, mul_zero, zero_add] using mean_add (ocoeff_zero x y) ih

theorem perm_of_oval {l s : List S} (h : ∀ (n : ℕ), n ≠ 0 → ∀ t : L n, t ≠ 0 → t ≠ 1 →
    oval l n t = oval s n t) : l.Perm s := by
  classical
  apply List.perm_iff_count.mpr
  intro x
  apply Nat.cast_injective (R := ℝ)
  apply mul_left_cancel₀ (weight_pos x.val).ne'
  refine tendsto_nhds_unique (mean_eq (g := fun n ↦ (s.map fun z ↦ ocoeff x z 0 n).sum)
    (ocount l x) ?_) (ocount s x)
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [← ocoeff_list, ← ocoeff_list]
  simp only [oavg, LinearMap.coe_mk, AddHom.coe_mk]
  apply congrArg (· / Q ^ n)
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  obtain ⟨hu, ht⟩ := mem_erase.mp ht
  rw [Pi.mul_apply, Pi.mul_apply, otest_list, otest_list, ← oval, ← oval,
    h n hn.ne' _ (mem_erase.mp ht).1 hu]

omit [Fact (ringChar K ≠ 2)] in
theorem legTrace_inv (ι : E →+* ℂ) (n : ℕ) (t : L n) (ht : t ≠ 0) :
    legTrace ι n t⁻¹ = chi E t * legTrace ι n t := by
  have he : cubicSum (L n) t⁻¹ = chi E t * cubicSum (L n) t := by
    rw [cubicSum, cubicSum, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulRight₀ t ht) _ _ fun w ↦ ?_
    simp only [Equiv.mulRight₀_apply]
    have hp : w * t * (w * t - 1) * (w * t - t) =
        t ^ 2 * t * (w * (w - 1) * (w - t⁻¹)) := by field_simp
    rw [hp, chi_mul (x := t ^ 2 * t), chi_mul (x := t ^ 2), sq, chi_mul (x := t) (y := t),
      ← sq, chi_sq ht, one_mul, ← mul_assoc, ← sq, chi_sq ht, one_mul]
  rw [legTrace, legTrace, he, mul_left_comm]

omit [Fact (ringChar K ≠ 2)] in
include hq in
theorem legTrace_mirror (ι : E →+* ℂ) {n : ℕ} (hn : n ≠ 0) (t : L n) :
    legTrace ι n (1 - t) = legTrace ι n t := by
  rw [legTrace, legTrace, cubicSum, cubicSum]
  congr 1
  refine Fintype.sum_equiv (Equiv.subLeft 1) _ _ fun w ↦ ?_
  change _ = chi E ((1 - w) * (1 - w - 1) * (1 - w - t))
  rw [show (1 - w) * (1 - w - 1) * (1 - w - t) = -(w * (w - 1) * (w - (1 - t))) by ring,
    chi_neg (extension_card hq hn)]

def otwist (x : S) : S := ⟨x.val.twist, x.property.twist⟩
def orev (x : S) : S := ⟨x.val.rev, x.property.rev⟩
def omirror (x : S) : S := ⟨x.val.mirror, x.property.mirror⟩

theorem oval_step (x : S) {n : ℕ} (hn : n ≠ 0) {t : L n} (ht : t ≠ 0) (hu : t ≠ 1) :
    oval (ostep hq x) n t = legTrace ι n t * values x.val.rep n t :=
  ostep_trace hq x hn ht hu

theorem oval_twist (s : List S) {n : ℕ} (hn : n ≠ 0) {t : L n} (ht : t ≠ 0) :
    oval (s.map otwist) n t = chi E t * oval s n t := by
  simp only [oval, List.map_map, Function.comp_def, otwist, twist_value,
    values_twist _ hn ht, sum_scale]

theorem oval_rev (s : List S) (n : ℕ) {t : L n} (ht : t ≠ 0) :
    oval (s.map orev) n t = oval s n t⁻¹ := by
  simp only [oval, List.map_map, Function.comp_def, orev, rev_val _ n ht]

theorem oval_mirror (s : List S) (n : ℕ) (t : L n) :
    oval (s.map omirror) n t = oval s n (1 - t) := by
  rw [oval, oval, List.map_map]
  exact sum_congr fun y _ ↦ y.property.val_mirror _ _

theorem operm_twist (x : S) :
    ((ostep hq x).map otwist).Perm (ostep hq (otwist x)) := by
  refine perm_of_oval fun n hn t ht hu ↦ ?_
  rw [oval_twist _ hn ht, oval_step hq _ hn ht hu, oval_step hq _ hn ht hu, otwist,
    twist_value, values_twist _ hn ht, mul_left_comm]

theorem operm_rev (x : S) :
    ((ostep hq x).map orev).Perm (ostep hq (otwist (orev x))) := by
  refine perm_of_oval fun n hn t ht hu ↦ ?_
  rw [oval_rev _ _ ht, oval_step hq _ hn (inv_ne_zero ht) (inv_ne_one.mpr hu),
    oval_step hq _ hn ht hu, legTrace_inv _ _ _ ht, otwist, orev, twist_value,
    values_twist _ hn ht, rev_val _ _ ht]
  ring

theorem operm_mirror (x : S) :
    ((ostep hq x).map omirror).Perm (ostep hq (omirror x)) := by
  refine perm_of_oval fun n hn t ht hu ↦ ?_
  have h₀ : 1 - t ≠ 0 := sub_ne_zero.mpr hu.symm
  have h₁ : 1 - t ≠ 1 := fun h ↦ ht (sub_eq_self.mp h)
  rw [oval_mirror, oval_step hq _ hn h₀ h₁, oval_step hq _ hn ht hu, legTrace_mirror hq ι hn,
    omirror, x.property.val_mirror]

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
