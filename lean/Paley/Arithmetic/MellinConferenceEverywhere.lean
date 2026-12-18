/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceDifferences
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
Exact signed convolution on the torus over every extension.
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

open Recurrence Splitting Extension

theorem affine_of_sign {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (F : K → E) (S : Finset K)
    (he : ∀ x ∉ S, x ≠ 0 → ∀ y ∉ S, y ≠ 0 → chi E x = chi E y → F x = F y) :
    ∃ u v : E, ∀ x ∉ S, x ≠ 0 → F x = u + chi E x * v := by
  classical
  have h (a : E) : ∃ u : E, ∀ x ∉ S, x ≠ 0 → chi E x = a → F x = u := by
    by_cases hx : ∃ x ∉ S, x ≠ 0 ∧ chi E x = a
    · obtain ⟨x, hx, hn, ha⟩ := hx
      exact ⟨F x, fun y hy hy' h ↦ he y hy hy' x hx hn (h.trans ha.symm)⟩
    exact ⟨0, fun x h e r ↦ False.elim (hx ⟨x, h, e, r⟩)⟩
  obtain ⟨u, hu⟩ := h 1
  obtain ⟨v, hv⟩ := h (-1)
  refine ⟨(u + v) / 2, (u - v) / 2, fun x hx hn ↦ ?_⟩
  rcases sq_eq_one_iff.mp (chi_sq (R := E) hn) with e | e
  · rw [hu _ hx hn e, e]; ring
  rw [hv _ hx hn e, e]; ring

theorem Output.eventual (o : Output ι D) (hq : q % 4 = 1) (hd : SimplePure ι D)
    (hm : Marked D) : ∀ᶠ n in atTop, ∀ x : L n, x ≠ 0 →
      signed ι D n x = traceList o.terms n x := by
  have ht : Marked (twistAt 0 D) := hm.move (RingHom.id K) fun _ h hx ↦ hx.mask h
  obtain ⟨P, hp⟩ := ht.protected.pair hq (hd.atRoot 0)
  obtain ⟨N, hN⟩ := points_above o.exceptions_finite
  obtain ⟨M, hM⟩ := points_above ((nonfull_finite P).union (irregular_finite o.terms))
  obtain ⟨d, hd'⟩ := pow_unbounded_of_one_lt ((2 * M + 3) * (N + 2))
    (show 1 < Nat.card K from Finite.one_lt_card)
  filter_upwards [eventually_ge_atTop d, eventually_gt_atTop 0] with n hdn hn
  obtain ⟨S, hs, es⟩ := hN n
  obtain ⟨T, ht, et⟩ := hM n
  have hgood (x : L n) (hx : x ∉ T) :
      fullAt P (locus x) ∧ RegularList o.terms (locus x) :=
    ⟨not_not.mp (fun e ↦ et x hx (.inl e)), not_not.mp (fun e ↦ et x hx (.inr e))⟩
  obtain ⟨u, v, he⟩ := affine_of_sign (jacobi ι o.residual n) T
    (fun x hx ax y hy ay e ↦ o.jacobi_regular hd hm hp hn.ne' x y ax ay e
      (hgood x hx).1 (hgood y hy).1 (hgood x hx).2 (hgood y hy).2)
  refine J_extend ι (extension_card hq hn.ne') (half_pow_sq ι hn.ne')
    (signed ι D n) (traceList o.terms n) S T u v ?_ ?_ ?_
  · exact fun x hx hx' ↦ sub_eq_zero.mp (o.residual_eq hn.ne' hx' (es x hx))
  · intro x hx hx'
    simpa only [jacobi, residual, J_sub, Pi.sub_apply] using he x hx hx'
  rw [← Nat.card_eq_fintype_card, nat_card_galoisExtension K n hn.ne']
  exact lt_of_le_of_lt (by gcongr) (hd'.trans_le (Nat.pow_le_pow_right Nat.card_pos hdn))

def listRoots (l : List W) {m : ℕ} (x : (L m)ˣ) :=
  pool l fun G ↦ spectrum (input G) x

theorem listRoots_power (l : List W) {m n : ℕ} (x : (L m)ˣ) (y : (L(m * n))ˣ)
    (he : locus y.val = locus x.val) :
    psum (listRoots l x) n = traceList l (m * n) y.val := by
  simp only [listRoots, psum_pool, spectrum_power _ x y he, input_trace, traceList]

theorem listRoots_nonzero (l : List W) {m : ℕ} (x : (L m)ˣ) : 0 ∉ listRoots l x :=
  zero_not_pool _ _ fun _ _ ↦ roots_dilate _ _

theorem Output.roots (o : Output ι D) (hq : q % 4 = 1) (hd : SimplePure ι D)
    (hm : Marked D) {m : ℕ} (hn : m ≠ 0) (x : (L m)ˣ) (f : Fiber ι D x.val) :
    listRoots o.terms x = f.top + f.rest := by
  refine tail_eq (listRoots_nonzero _ _)
    (fun h ↦ (Multiset.mem_add.mp h).elim f.pure.nonzero f.small.1) ?_
  have he : Tendsto (fun i ↦ m * i) atTop atTop :=
    tendsto_atTop_mono (fun i ↦ Nat.le_mul_of_pos_left i (Nat.pos_of_ne_zero hn)) tendsto_id
  filter_upwards [he.eventually (o.eventual hq hd hm), eventually_gt_atTop 0] with n ht h
  obtain ⟨u, hu, eu, ev⟩ := f.powers n h.ne'
  rw [listRoots_power _ x (Units.mk0 u hu) eu, psum_add]
  exact (ht u hu).symm.trans ev

theorem Output.everywhere (o : Output ι D) (hq : q % 4 = 1) (hd : SimplePure ι D)
    (hm : Marked D) {m : ℕ} (hn : m ≠ 0) (x : L m) (hx : x ≠ 0) :
    signed ι D m x = traceList o.terms m x := by
  let u := Units.mk0 x hx
  obtain ⟨f⟩ := fiber hq hd hm hn u.ne_zero
  have he := o.roots hq hd hm hn u f
  have ht (G : W) : psum (spectrum (input G) u) 1 = values G m x := by
    change _ = values G m u.val
    rw [spectrum, psum_dilate, mul_one, psum_roots, ← input_trace G m u, traceFunction_eq_trace]
    rfl
  rw [show signed ι D m x = _ from f.first, ← psum_add, ← he, listRoots, psum_pool]
  exact sum_congr (fun G _ ↦ ht G)

/-- Signed convolution on all nonzero coordinates of every extension.
No exceptional set enters the conclusion. -/
theorem decomposition (hq : q % 4 = 1) (hd : SimplePure ι D) (hm : Marked D) :
    ∃ l : List W, (∀ G ∈ l, SimplePure ι G) ∧
      ∀ (n : ℕ), n ≠ 0 → ∀ x : L n, x ≠ 0 → signed ι D n x = traceList l n x := by
  obtain ⟨o⟩ := output hq hd hm
  exact ⟨o.terms, o.simple, fun _ ↦ o.everywhere hq hd hm⟩

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
