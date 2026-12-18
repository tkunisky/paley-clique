/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.OrdinaryHeights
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
public import Paley.Arithmetic.MellinBlocksOrdinary

/-!
Every ordinary ray obeys the exact block rule for arbitrary dimension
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

open MellinBlocks
variable {x y : StableVertex K ι}

abbrev otip (x : S) := (ordinary hq).Endpoint x

def oray (x : S) (n : ℕ) := (ordinary hq).ray (ordinary_transient hq) x n

theorem oray_zero (x : S) : oray hq x 0 = x := rfl

theorem ostart (hx : otip hq x) : ostep hq x = [oray hq x 1] :=
  (ordinary hq).endpoint_step (ordinary_transient hq) hx

theorem oinside (x : S) (n : ℕ) :
    (ostep hq (oray hq x (n + 1))).Perm [oray hq x (n + 2), oray hq x n] := by
  unfold oray
  rw [MellinConstituents.Action.ray_succ _ _ _ (n + 1),
    MellinConstituents.Action.ray_succ _ _ _ n]
  exact (ordinary hq).step_up _ _

theorem ostart_at (hx : otip hq x) (f : S → ℤ) :
    ((ostep hq x).map f).sum = f (oray hq x 1) := by simp [ostart hq hx]

theorem oinside_at (x : S) (n : ℕ) (f : S → ℤ) :
    ((ostep hq (oray hq x (n + 1))).map f).sum =
      f (oray hq x (n + 2)) + f (oray hq x n) := by
  rw [((oinside hq x n).map f).sum_eq]
  simp

theorem oalong (hx : otip hq x) {f : S → ℤ}
    (h : ∀ v, ((ostep hq v).map f).sum = 2 * f v) (n : ℕ) :
    f (oray hq x n) = (n + 1 : ℤ) * f x := by
  induction n using Nat.twoStepInduction with
  | zero => simp [oray_zero]
  | one => rw [← ostart_at hq hx f, h]; norm_num
  | more n ih ih' =>
    have e := h (oray hq x (n + 1))
    rw [oinside_at, ih, ih'] at e
    push_cast at e ⊢
    linear_combination e

theorem off_oray (hx : otip hq x) (n : ℕ) :
    (oray hq x n).val.off = (n + 1 : ℤ) * x.val.off :=
  oalong hq hx (f := fun y ↦ y.val.off) (ooff hq) n

theorem size_oray (hx : otip hq x) (n : ℕ) :
    (oray hq x n).val.size = (n + 1 : ℤ) * x.val.size :=
  oalong hq hx (f := fun y ↦ y.val.size) (osize hq) n

theorem defect_oray (hx : otip hq x) (n : ℕ) {a : K} (ha : away a) :
    (oray hq x n).val.defect a = (n + 1 : ℤ) * x.val.defect a :=
  oalong hq hx (f := fun y ↦ y.val.defect a) (fun y ↦ odefect hq y ha) n

def oprofile (x : S) (m c : Fin 3) (z : ℤ) := x.val.profiles m c (foldZ z)

theorem oprofile_step (x : S) (m c : Fin 3) (z : ℤ) :
    ((ostep hq x).map fun y ↦ oprofile y m c z).sum =
      oprofile x m (oturn m 1 c) (z + 1) + oprofile x m (oturn m 1 c) (z - 1) := by
  unfold oprofile
  rcases three_cases m with rfl|rfl|rfl <;> rcases three_cases c with rfl|rfl|rfl <;>
    simp only [show oturn 0 1 = id by rfl, show oturn 1 1 = id by rfl,
      show oturn 2 1 0 = 1 by decide, show oturn 2 1 1 = 0 by decide,
      show oturn 2 1 2 = 2 by decide, id_eq,
      profile0, profile1, profile2, profile3, profile4, profile5, profile_other,
      ofirst, ofirst_twist, ocenter, oneg, olast, olast_twist, foldZ_step] <;> simp

theorem oprofile_ray (hx : otip hq x) (n : ℕ) (m c : Fin 3) (z : ℤ) :
    oprofile (oray hq x n) m (oturn m n c) z = wave n 1 (oprofile x m c) z := by
  refine (wave_unique (fun k ↦ oprofile (oray hq x k) m (oturn m k c)) 1 ?_ ?_ n z).trans
    (by rw [oray_zero, oturn_zero])
  · intro w
    have h := (ostart_at hq hx (fun y ↦ oprofile y m (oturn m 1 c) w)).symm.trans
      (oprofile_step hq x m (oturn m 1 c) w)
    simpa only [oturn_twice, oturn_zero, oray_zero] using h
  intro k w
  have h := (oinside_at hq x k (fun y ↦ oprofile y m (oturn m k c) w)).symm.trans
    (oprofile_step hq (oray hq x (k + 1)) m (oturn m k c) w)
  rw [oturn_succ m (k + 1), oturn_succ m k, oturn_twice]
  exact h

theorem data_oray (hx : otip hq x) (n : ℕ) :
    (oray hq x n).val.data = opOrdinary x.val.data (n + 1) := by
  apply MellinBlocks.ext
  · rw [extra_ordinary, data_extra, data_extra, off_oray hq hx, Nat.cast_add, Nat.cast_one]
  intro m c k
  rw [ordinary_high, data_high]
  simp only [data_high]
  have h := oprofile_ray hq hx n m (oturn m n c) k
  rw [oturn_twice, oprofile, foldZ_nat] at h
  exact h

theorem gap_oray (hx : otip hq x) (n : ℕ) (m : Fin 3) :
    (oray hq x n).val.gap m = (n + 1 : ℤ) * x.val.gap m := by
  rw [gap, size_oray hq hx, data_oray hq hx, rk_ordinary, gap, mul_sub, Nat.cast_add, Nat.cast_one]

theorem good_oray (hx : otip hq x) (n : ℕ) : (oray hq x n).val.Good ↔ x.val.Good := by
  have h : (0 : ℤ) < n + 1 := by positivity
  have he : 0 < (oray hq x n).val.off ↔ 0 < x.val.off := by
    rw [off_oray hq hx, mul_pos_iff_of_pos_left h]
  have hq' : (oray hq x n).val.Quadratic ↔ x.val.Quadratic := by
    simp only [Quadratic, gap_oray hq hx, mul_eq_zero, h.ne', false_or]
  exact ⟨fun hy ↦ ⟨x.property, hq'.mp hy.quad, he.mp hy.extra⟩,
    fun hy ↦ ⟨(oray hq x n).property, hq'.mpr hy.quad, he.mpr hy.extra⟩⟩

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
