/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceRegular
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
Pairs of the same quadratic sign after arbitrary field extension.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinByConference.Curve.Convolution

open AlgebraicGeometry CategoryTheory WeilSheaf FiniteField
open QuadraticKummer NecklaceMC NecklaceSealing FourierGeom MellinMultConv
open NecklaceTwistedOrigin MellinModTwoEuler
open Scheme.Hom

noncomputable section

local notation "E" => PadicAlgCl 2
local notation:max "pt" k:max => Spec (CommRingCat.of k)
local notation:max "pr" k:max L:max => Spec.map (CommRingCat.ofHom (algebraMap k L))

variable {k L : Type} [Field k] [Field L] [Algebra k L] [Fintype k] [Fintype L]
  [Fact (ringChar k ≠ 2)] [Fact (ringChar L ≠ 2)]

attribute [local instance] extensionFintype extensionDecidableEq

open Limits
local notation:max "proj" k:max L:max => AffineSpace.map PUnit (pr k L)
local notation:max "Y" k:max => affineLine k
local notation:max "W" k:max => LisseOnDenseOpen k 2
local notation:max "A" k:max n:max => galoisExtension k n

variable {D : LisseOnDenseOpen k 2} {ι : E →+* ℂ}

open Extension TameCurveBound

local notation "d" => Module.finrank k L
local notation "b" => (halfTwist k 2 ι : E)
local notation "b'" => (halfTwist L 2 ι : E)

open Recurrence Splitting
variable {a c : L}

omit [Fact (ringChar k ≠ 2)] [Fact (ringChar L ≠ 2)] in
theorem H_change {m n : ℕ} (w : Levels k L m n) (ι : E →+* ℂ)
    (F : A k m → E) (G : A L n → E) (he : ∀ x, F x = G (w.e x)) (x : A k m) :
    H ((halfTwist k 2 ι : E) ^ m) F x = H ((halfTwist L 2 ι : E) ^ n) G (w.e x) := by
  have hb : (halfTwist k 2 ι : E) ^ m = (halfTwist L 2 ι : E) ^ n := by
    rw [extension_half k L ι, ← pow_mul, w.size]
  rw [H, H, hb]
  congr 1
  refine Fintype.sum_equiv w.e.toEquiv _ _ fun y ↦ ?_
  change _ = chi E (w.e x - w.e y) * G (w.e y)
  have h : chi E (w.e (x - y)) = chi E (x - y) := sign_equiv _ _
  rw [← map_sub, h, he]

omit [Fact (ringChar k ≠ 2)] [Fact (ringChar L ≠ 2)] in
theorem mod4 (L : Type) [Field L] [Fintype L] [Algebra k L] (hq : Fintype.card k % 4 = 1) :
    Fintype.card L % 4 = 1 := by
  rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := k),
    Nat.card_eq_fintype_card, Nat.pow_mod, hq, one_pow]
  decide

variable [DecidableEq L]

omit [Fact (ringChar k ≠ 2)] [Fintype k] in
theorem sign_lift [Finite k] {m n : ℕ} (w : Levels k L m n) (hn : n ≠ 0) {x : A k m}
    (hx : w.e x = algebraMap L _ a) : chi E x = chi E a ^ n := by
  have h : chi E (w.e x) = chi E x := sign_equiv _ _
  rw [← h, hx, chi_base hn Fact.out]

omit [Fact (ringChar k ≠ 2)] [Fact (ringChar L ≠ 2)] [DecidableEq L] [Fintype k] [Fintype L] in
theorem ne_lift [Finite k] [Finite L] {m n : ℕ} (w : Levels k L m n) {x : A k m}
    (hx : w.e x = algebraMap L _ a) (ha : a ≠ 0) : x ≠ 0 :=
  fun h ↦ ((map_ne_zero (algebraMap L (A L n))).mpr ha) (hx.symm.trans (by rw [h, map_zero]))

theorem pure_jacobi (hq : Fintype.card k % 4 = 1) (hd : SimplePure ι D)
    (ha : fullAt (twistAt 0 D) (under k a)) (hc : fullAt (twistAt 0 D) (under k c))
    (he : chi E a = chi E c) :
    PureDifference ι a c (jacobi ι (values D)) := by
  obtain ⟨e⟩ := any_field L (hd.atRoot 0)
  have hu (t : L) := Killed.powers (p := fun z ↦ ‖ι z‖ = 1) (parabolic_unit e.terms e.simple t)
  refine ⟨_, (hu a).sub (hu c), fun w hn x y hx hy ↦ ?_⟩
  have hs : chi E x = chi E y := by rw [sign_lift w hn hx, sign_lift w hn hy, he]
  have h := H_change w ι _ (traceList e.terms _) (e.trace w)
  have hm := mul_ne_zero (show d ≠ 0 from Module.finrank_pos.ne') hn
  rw [← w.size] at hm
  rw [jacobi, J_diff_H hm _ _ _ hs, h x, h y, hx, hy, H_list (mod4 L hq) _ e.simple a
    (e.full_here a ha) _ hn, H_list (mod4 L hq) _ e.simple c (e.full_here c hc) _ hn,
    add_sub_add_right_eq_sub, Pi.sub_apply]

omit [DecidableEq L] in
theorem pure_signed (hq : Fintype.card k % 4 = 1) (hd : SimplePure ι D) (hm : Marked D)
    (ha : fullAt D (under k a)) (hc : fullAt D (under k c)) (ha' : a ≠ 0) (hc' : c ≠ 0) :
    PureDifference ι a c (signed ι D) := by
  obtain ⟨e⟩ := any_field L hd
  obtain ⟨_, s, hs, es⟩ := e.signed_here hq hd hm ha'
  obtain ⟨_, t, ht, et⟩ := e.signed_here hq hd hm hc'
  refine ⟨_, (Killed.powers hs).sub (Killed.powers ht), fun w hn x y hx hy ↦ ?_⟩
  rw [es w hn x hx, et w hn y hy, e.full_here a ha, e.full_here c hc, moving_zero, moving_zero,
    add_sub_add_right_eq_sub, Pi.sub_apply]

variable {P : LisseOnDenseOpen k 2}

theorem pure_J_signed (hd : Marked D) (hp : Pair ι (twistAt 0 D) P)
    (ha : fullAt P (under k a)) (hc : fullAt P (under k c)) (ha' : a ≠ 0) (hc' : c ≠ 0)
    (he : chi E a = chi E c) : PureDifference ι a c (jacobi ι (signed ι D)) := by
  have ht : Marked (twistAt 0 D) :=
    hd.move (RingHom.id k) fun _ h hx ↦ hx.mask h
  refine (pure_signed hp.mod4 hp.right (ht.forward hp) ha hc ha' hc').congr ?_
  intro m n w hn x y hx hy
  have hm : m ≠ 0 := w.size.symm ▸ mul_ne_zero Module.finrank_pos.ne' hn
  exact J_signed_diff hm hp x y (ne_lift w hx ha') (ne_lift w hy hc')
    (by rw [sign_lift w hn hx, sign_lift w hn hy, he])

def RegularList (l : List (W k)) (z : (Y k).finitePoints) : Prop :=
  ∀ G ∈ l, fullAt (twistAt 0 G) z

theorem pure_J_list (hq : Fintype.card k % 4 = 1) (l : List (W k))
    (hl : ∀ G ∈ l, SimplePure ι G) (ha : RegularList l (under k a))
    (hc : RegularList l (under k c)) (he : chi E a = chi E c) :
    PureDifference ι a c (jacobi ι (traceList l)) := by
  induction l with
  | nil => rw [J_list_nil]; exact .zero
  | cons G l ih =>
    rw [J_list_cons]
    exact (pure_jacobi hq (hl G List.mem_cons_self) (ha G List.mem_cons_self)
      (hc G List.mem_cons_self) he).add (ih
        (fun _ h ↦ hl _ (List.mem_cons_of_mem _ h))
        (fun _ h ↦ ha _ (List.mem_cons_of_mem _ h))
        (fun _ h ↦ hc _ (List.mem_cons_of_mem _ h)))

theorem Output.jacobi_equal (o : Output ι D) (hd : SimplePure ι D) (hm : Marked D)
    (hp : Pair ι (twistAt 0 D) P) (ha : fullAt P (under k a)) (hc : fullAt P (under k c))
    (ha' : a ≠ 0) (hc' : c ≠ 0) (he : chi E a = chi E c)
    (ra : RegularList o.terms (under k a)) (rc : RegularList o.terms (under k c))
    {m n : ℕ} (w : Levels k L m n) (hn : n ≠ 0) {x y : A k m}
    (hx : w.e x = algebraMap L _ a) (hy : w.e y = algebraMap L _ c) :
    jacobi ι o.residual m x = jacobi ι o.residual m y := by
  have h₁ := pure_J_signed hm hp ha hc ha' hc' he
  have h₂ := pure_J_list hp.mod4 o.terms o.simple ra rc he
  have h : PureDifference ι a c (jacobi ι o.residual) := by
    refine (h₁.sub h₂).congr ?_
    intro i j u _ r s _ _
    simp only [jacobi, residual, J_sub, Pi.sub_apply]
  exact h.eq_of_decay (o.decay hp.mod4 hd hm) ha' hc' w hn hx hy

theorem nonfull_finite (D : W k) :
    {z : (Y k).finitePoints | ¬ fullAt D z}.Finite := by
  have : SmoothOfRelativeDimension 1 (Y k ↘ pt k) := by
    simpa using AffineSpace.smoothOfRelativeDimension_over PUnit.{1} (pt k)
  have hu : Dense (D.j.opensRange : Set (Y k)) := D.j.denseRange
  exact (finite_setOf_notMem_of_dense (k₀ := k) D.j.opensRange.isOpen hu).subset
    fun z hz he ↦ hz (full_open _ _ he)

theorem irregular_finite (l : List (W k)) :
    {z : (Y k).finitePoints | ¬ RegularList l z}.Finite := by
  induction l with
  | nil => simp [RegularList]
  | cons G l ih =>
    apply ((nonfull_finite (twistAt 0 G)).union ih).subset
    intro z hz
    by_contra hn
    apply hz
    intro H h
    rcases List.mem_cons.mp h with rfl | h
    · exact not_not.mp fun he ↦ hn (.inl he)
    exact (not_not.mp fun he ↦ hn (.inr he) : RegularList l z) _ h

theorem Output.jacobi_regular (o : Output ι D) (hd : SimplePure ι D) (hm : Marked D)
    (hp : Pair ι (twistAt 0 D) P) {m : ℕ} (hn : m ≠ 0) (x y : A k m)
    (hx : x ≠ 0) (hy : y ≠ 0) (he : chi E x = chi E y)
    (ha : fullAt P (locus x)) (hc : fullAt P (locus y))
    (ra : RegularList o.terms (locus x)) (rc : RegularList o.terms (locus y)) :
    jacobi ι o.residual m x = jacobi ι o.residual m y := by
  let M := A k m
  have hr : Module.finrank k M = m := finrank_galoisExtension k m hn
  have : Fact (ringChar M ≠ 2) := ⟨by rw [← Algebra.ringChar_eq k]; exact Fact.out⟩
  obtain ⟨w⟩ := levels k M one_ne_zero (show m = _ from by rw [hr, mul_one])
  have h (x : A k m) (hx : x ≠ 0) : ∃ t : M, t ≠ 0 ∧ w.e x = algebraMap M _ t := by
    obtain ⟨t, ht⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp
      (finrank_galoisExtension M 1 one_ne_zero)).2 (w.e x)
    refine ⟨t, fun h ↦ hx ?_, ht.symm⟩
    rw [h, map_zero] at ht
    exact w.e.injective (ht.symm.trans (map_zero _).symm)
  obtain ⟨s, hs, es⟩ := h x hx
  obtain ⟨t, ht, et⟩ := h y hy
  have hu : locus x = under k s := point_under w x s es
  have hv : locus y = under k t := point_under w y t et
  rw [hu] at ha ra
  rw [hv] at hc rc
  rw [sign_lift w one_ne_zero es, sign_lift w one_ne_zero et, pow_one, pow_one] at he
  exact o.jacobi_equal hd hm hp ha hc hs ht he ra rc w one_ne_zero es et

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
