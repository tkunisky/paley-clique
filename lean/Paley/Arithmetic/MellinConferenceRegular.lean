/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceDecay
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
import Mathlib.Tactic

/-!
Pure parabolic differences without rank assumptions on the output.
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

local notation "q" => Fintype.card K
variable {ι : E →+* ℂ}
open Filter Topology

open QuadraticGauss TameCurveBound

variable {D P : LisseOnDenseOpen K 2}

local notation "A" n:max => algebraMap K (galoisExtension K n)
local notation "b" => (halfTwist K 2 ι : E)

open Splitting Recurrence

def parabolicRoots (ι : E →+* ℂ) (D : W) (a : K) :=
  (rootsOf (middle (twistAt a D))).map ((halfTwist K 2 ι : E) * ·)

theorem rank_positive {K : Type} [Field K] [Finite K] [Fact (ringChar K ≠ 2)]
    (D : LisseOnDenseOpen K 2) (h : D.sheaf.IsIrreducibleLisse) : 0 < rk D := by
  obtain ⟨x, hx⟩ := D.sheaf.exists_nontrivial_stalk_of_not_isZero h.2.1
  rw [rk_eq D x]
  exact Module.finrank_pos

/-- The parabolic sum at a point with no opposite invariants.
No other rank drop is required. -/
theorem H_regular (hq : q % 4 = 1) (hd : SimplePure ι D)
    (a : K) (ha : oppositeRoots D a = 0) (n : ℕ) (hn : n ≠ 0) :
    H (b ^ n) (values D n) ((A n) a) = psum (parabolicRoots ι D a) n +
      b ^ n * tr (atInfinity D.kummerTwist) n := by
  classical
  have he : lineRank (twistAt a D) a = 0 := by rw [← opposite_card, ha, Multiset.card_zero]
  have hx : Drop (twistAt a D) a := by
    rw [Drop, he, rk_twistAt]
    exact rank_positive D hd.simple
  have hs := hx.sum (hd.atRoot a).simple hn
  have ht : values (twistAt a D) n ((A n) a) = 0 := by
    rw [rational]
    change tr (stalkAt (twistAt a D) a) n = 0
    rw [← psum_roots]
    change psum (oppositeRoots D a) n = _
    simp [ha, psum]
  have hm : (∑ x, values (twistAt a D) n x) =
      ∑ x, chi E ((A n) a - x) * values D n x := by
    rw [values_mask _ _ hn, ht]
    simp only [mask_zero, chi_sub (extension_card hq hn) ((A n) a)]
  rw [hm, hd.infinity] at hs
  rw [H, parabolicRoots, psum_mul, psum_roots]
  linear_combination -b ^ n * hs

/-- Sum of the parabolic formulas over an arithmetic decomposition. -/
theorem H_list (hq : q % 4 = 1) (l : List W) (hs : ∀ G ∈ l, SimplePure ι G)
    (a : K) (ha : pool l (fun G ↦ oppositeRoots G a) = 0) (n : ℕ) (hn : n ≠ 0) :
    H (b ^ n) (traceList l n) ((A n) a) = psum (pool l (fun G ↦ parabolicRoots ι G a)) n +
      (l.map fun G ↦ b ^ n * tr (atInfinity G.kummerTwist) n).sum := by
  have he (G : W) (hG : G ∈ l) : oppositeRoots G a = 0 := by
    apply Multiset.eq_zero_of_forall_notMem
    intro x hx
    have h := (mem_pool l (fun G ↦ oppositeRoots G a) x).mpr ⟨G, hG, hx⟩
    simp [ha] at h
  have hf : H (b ^ n) (traceList l n) ((A n) a) =
      (l.map fun G ↦ H (b ^ n) (values G n) ((A n) a)).sum := by
    simp only [traceList, H, sum_scale, sum_exchange]
  rw [hf, psum_pool, ← sum_add]
  exact sum_congr (fun G hG ↦ H_regular hq (hs G hG) a (he G hG) n hn)

theorem parabolic_unit (l : List W) (hs : ∀ G ∈ l, SimplePure ι G) (a : K) :
    UnitRoots ι (pool l (fun G ↦ parabolicRoots ι G a)) := by
  intro x hx
  obtain ⟨G, hG, he⟩ := (mem_pool _ _ _).mp hx
  exact unit_middle ((hs G hG).atRoot a) _ he

theorem J_diff_H {n : ℕ} (hn : n ≠ 0) (D : W) (x y : L n) (he : chi E x = chi E y) :
    J (b ^ n) (values D n) x - J (b ^ n) (values D n) y =
      H (b ^ n) (values (twistAt 0 D) n) x - H (b ^ n) (values (twistAt 0 D) n) y := by
  rw [values_mask _ _ hn, map_zero, H_mask _ _ _ _ x, H_mask _ _ _ _ y, sub_zero, sub_zero, he, J]
  ring

theorem J_signed_diff {n : ℕ} (hn : n ≠ 0) (hp : Pair ι (twistAt 0 D) P)
    (x y : L n) (hx : x ≠ 0) (hy : y ≠ 0) (he : chi E x = chi E y) :
    jacobi ι (signed ι D) n x - jacobi ι (signed ι D) n y = signed ι P n x - signed ι P n y := by
  have h := hp.forward n hn
  rw [values_mask _ _ hn, map_zero] at h
  obtain ⟨u, v, hv⟩ := C_shift (b ^ n) _ _ (fun t _ ↦ J_of_H _ _ _ _ _ h t)
  have eq : signed ι D n = C (b ^ n) (values D n) + fun _ ↦ -ends ι D n := by
    funext z
    rw [signed, Pi.add_apply, sub_eq_add_neg]
  have hq := extension_card hp.mod4 hn
  rw [jacobi, eq, J_shift hq _ _ _ hx, J_shift hq _ _ _ hy, J_C _ _ hx, J_C _ _ hy,
    hv x hx, hv y hy, he, signed, signed]
  ring

theorem J_list_cons (ι : E →+* ℂ) (D : W) (l : List W) :
    jacobi ι (traceList (D :: l)) = jacobi ι (values D) + jacobi ι (traceList l) := by
  funext n
  have he : mask 0 (traceList (D :: l) n) 0 =
      mask 0 (values D n) 0 + mask 0 (traceList l n) 0 := by
    funext t
    simp only [mask_zero, traceList, List.map_cons, List.sum_cons, Pi.add_apply, mul_add]
  rw [jacobi, J, he, H_add]
  rfl

@[simp] theorem J_list_nil (ι : E →+* ℂ) :
    jacobi (K := K) ι (traceList []) = 0 := by
  funext n x
  simp [jacobi, J, H, traceList]

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
