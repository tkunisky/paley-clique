/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceGeneric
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
Rigidity of power sums by successive first differences.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinByConference.Curve.Recurrence

noncomputable section

open AlgebraicGeometry Filter Topology

local notation "E" => PadicAlgCl 2

/-- A sequence killed by finitely many operators of the form shift minus a scalar. -/
inductive Killed (p : E → Prop) : (ℕ → E) → Prop
  | zero : Killed p 0
  | step {f : ℕ → E} (a : E) (ha : p a)
      (h : Killed p (fun n ↦ f (n+1) - a * f n)) : Killed p f

variable {p : E → Prop} {f g : ℕ → E} {s t : Multiset E} {ι : E →+* ℂ}

theorem Killed.diff (hf : Killed p f) (c : E) :
    Killed p (fun n ↦ f (n+1) - c * f n) := by
  induction hf with
  | zero => simp only [Pi.zero_apply, mul_zero, sub_self]; exact .zero
  | @step f a ha h ih =>
    refine .step a ha ?_
    convert ih using 1
    funext n
    ring

theorem Killed.add (hf : Killed p f) (hg : Killed p g) : Killed p (f + g) := by
  induction hf generalizing g with
  | zero => rwa [zero_add]
  | @step f a ha h ih =>
    refine .step a ha ?_
    convert ih (hg.diff a) using 1
    funext n
    simp only [Pi.add_apply]
    ring

theorem Killed.neg (hf : Killed p f) : Killed p (-f) := by
  induction hf with
  | zero => rw [neg_zero]; exact .zero
  | @step f a ha h ih =>
    refine .step a ha ?_
    convert ih using 1
    funext n
    simp only [Pi.neg_apply]
    ring

theorem Killed.sub (hf : Killed p f) (hg : Killed p g) : Killed p (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

theorem Killed.powers (h : ∀ a ∈ s, p a) : Killed p (psum s) := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [show psum 0 = 0 by ext; simp [psum]]
    exact .zero
  | @cons a s ih =>
    have ha : Killed p (fun n ↦ a ^ n) := by
      refine .step a (h a (Multiset.mem_cons_self _ _)) ?_
      simp only [pow_succ', sub_self]
      exact .zero
    have hs := ih (fun x hx ↦ h x (Multiset.mem_cons_of_mem hx))
    rw [show psum (a ::ₘ s) = (fun n ↦ a ^ n) + psum s by ext; simp [psum]]
    exact ha.add hs

theorem Killed.tail (hf : Killed (· ≠ 0) f) (hz : ∀ᶠ n in atTop, f n = 0) :
    ∀ n, f n = 0 := by
  induction hf with
  | zero => exact fun _ ↦ rfl
  | @step f a ha h ih =>
    have hd := ih (by
      filter_upwards [hz, (tendsto_add_atTop_nat 1).eventually hz] with n hn hn'
      simp [hn, hn'])
    intro n
    obtain ⟨m, hm, he⟩ := ((eventually_ge_atTop n).and hz).exists
    induction m, hm using Nat.le_induction with
    | base => exact he
    | succ m h ih =>
      apply ih
      have hm : f (m+1) - a * f m = 0 := hd m
      rw [he, zero_sub, neg_eq_zero, mul_eq_zero] at hm
      exact hm.resolve_left ha

theorem Killed.decay (hf : Killed (fun a ↦ ‖ι a‖ = 1) f)
    (hz : Tendsto (fun n ↦ ι (f n)) atTop (𝓝 0)) : ∀ n, f n = 0 := by
  induction hf with
  | zero => exact fun _ ↦ rfl
  | @step f a ha h ih =>
    have hd := ih (by
      simp only [map_sub, map_mul]
      simpa using (hz.comp (tendsto_add_atTop_nat 1)).sub (hz.const_mul (ι a)))
    have he (n : ℕ) : ‖ι (f n)‖ = ‖ι (f 0)‖ := by
      induction n with
      | zero => rfl
      | succ n ih => rw [sub_eq_zero.mp (hd n), map_mul, norm_mul, ha, one_mul, ih]
    have ht := tendsto_nhds_unique (hz.norm.congr' (Eventually.of_forall he) :
        Tendsto (fun _ : ℕ ↦ ‖ι (f 0)‖) atTop (𝓝 ‖(0 : ℂ)‖))
      tendsto_const_nhds
    intro n
    exact (map_eq_zero_iff ι ι.injective).mp (norm_eq_zero.mp ((he n).trans
      (ht.symm.trans norm_zero)))

theorem tail_eq (hs : 0 ∉ s) (ht : 0 ∉ t)
    (he : ∀ᶠ n in atTop, psum s n = psum t n) : s = t := by
  have h (u : Multiset E) (hu : 0 ∉ u) : Killed (· ≠ 0) (psum u) :=
    .powers (fun _ hx e ↦ hu (e ▸ hx))
  apply psum_ext hs ht
  exact fun n _ ↦ sub_eq_zero.mp (((h s hs).sub (h t ht)).tail
    (he.mono fun _ e ↦ sub_eq_zero.mpr e) n)

section Fields

open Extension FiniteField

variable {k L : Type} [Field k] [Field L] [Algebra k L] [Finite k] [Finite L]

local notation:max "A" k:max n:max => galoisExtension k n

def UniformDecay (ι : E →+* ℂ) (f : ∀ m : ℕ, A k m → E) : Prop :=
  ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 0) ∧
    ∀ m, m ≠ 0 → ∀ x, x ≠ 0 → ‖ι (f m x)‖ ≤ u m

/-- On taking all lifts of two points, the difference is a sequence of
weight-zero powers. No particular choice of the tower isomorphisms is required. -/
def PureDifference (ι : E →+* ℂ) (a c : L) (f : ∀ m : ℕ, A k m → E) : Prop :=
  ∃ p, Killed (fun z ↦ ‖ι z‖ = 1) p ∧
    ∀ {m n : ℕ} (w : Levels k L m n), n ≠ 0 → ∀ x y,
      w.e x = algebraMap L _ a → w.e y = algebraMap L _ c →
      f m x - f m y = p n

variable {a c : L} {F G : ∀ m : ℕ, galoisExtension k m → E}

theorem PureDifference.zero : PureDifference (k := k) ι a c 0 :=
  ⟨0, .zero, by intros; simp⟩

theorem PureDifference.sub (hf : PureDifference ι a c F) (hg : PureDifference ι a c G) :
    PureDifference ι a c (F - G) := by
  obtain ⟨p, hp, ep⟩ := hf
  obtain ⟨r, hr, er⟩ := hg
  refine ⟨_, hp.sub hr, fun w hn x y hx hy ↦ ?_⟩
  simp only [Pi.sub_apply]
  rw [← ep w hn x y hx hy, ← er w hn x y hx hy]
  abel

theorem PureDifference.add (hf : PureDifference ι a c F) (hg : PureDifference ι a c G) :
    PureDifference ι a c (F + G) := by
  obtain ⟨p, hp, ep⟩ := hf
  obtain ⟨r, hr, er⟩ := hg
  refine ⟨_, hp.add hr, fun w hn x y hx hy ↦ ?_⟩
  simp only [Pi.add_apply]
  rw [← ep w hn x y hx hy, ← er w hn x y hx hy]
  abel

theorem PureDifference.congr (hf : PureDifference ι a c F)
    (he : ∀ {m n : ℕ} (w : Levels k L m n), n ≠ 0 → ∀ x y,
      w.e x = algebraMap L _ a → w.e y = algebraMap L _ c →
      G m x - G m y = F m x - F m y) :
    PureDifference ι a c G := by
  obtain ⟨p, hp, ep⟩ := hf
  exact ⟨_, hp, fun w hn x y hx hy ↦ (he w hn x y hx hy).trans (ep w hn x y hx hy)⟩

theorem PureDifference.eq_of_decay (hf : PureDifference ι a c F) (hd : UniformDecay ι F)
    (ha : a ≠ 0) (hc : c ≠ 0) {m n : ℕ} (w : Levels k L m n) (hn : n ≠ 0)
    {x y : A k m} (hx : w.e x = algebraMap L _ a) (hy : w.e y = algebraMap L _ c) :
    F m x = F m y := by
  obtain ⟨p, hp, ep⟩ := hf
  obtain ⟨u, hu, h⟩ := hd
  rw [← sub_eq_zero, ep w hn x y hx hy]
  apply hp.decay _ n
  let e := Module.finrank k L
  have hd' : 0 < e := Module.finrank_pos
  have he : Tendsto (fun i ↦ e * i) atTop atTop :=
    tendsto_atTop_mono (fun i ↦ Nat.le_mul_of_pos_left i hd') tendsto_id
  have ht := hu.comp he
  refine squeeze_zero_norm' ?_ (show Tendsto (fun i ↦ u (e * i) + u (e * i)) atTop (𝓝 0)
    by simpa only [Function.comp_def, add_zero] using ht.add ht)
  filter_upwards [eventually_gt_atTop 0] with i hi
  obtain ⟨v⟩ := levels k L hi.ne' rfl
  let z (a : L) := v.e.symm (algebraMap L _ a)
  have hv (a : L) : v.e (z a) = algebraMap L _ a := v.e.apply_symm_apply _
  have hb (a : L) (ha : a ≠ 0) : ‖ι (F (e * i) (z a))‖ ≤ u (e * i) :=
    h _ (mul_ne_zero hd'.ne' hi.ne') _ ((map_ne_zero v.e.symm).mpr
      ((map_ne_zero (algebraMap L _)).mpr ha))
  rw [← ep v hi.ne' _ _ (hv a) (hv c), map_sub]
  exact (norm_sub_le _ _).trans (add_le_add (hb a ha) (hb c hc))

end Fields

end

end Paley.Arithmetic.MellinByConference.Curve.Recurrence
