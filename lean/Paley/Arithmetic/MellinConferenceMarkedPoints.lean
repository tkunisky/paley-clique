/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceLengths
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
Keep three rational rank drops outside the three fixed marks.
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

def away (a : K) := a ≠ 0 ∧ a ≠ 1

def Three (P : K → Prop) : Prop :=
  ∀ t, ∃ a c, away a ∧ away c ∧ a ≠ c ∧ a ≠ t ∧ c ≠ t ∧ P a ∧ P c

def Stable (x : V) := Three (Drop x.rep)

omit [Fintype K] [Fact (ringChar K ≠ 2)] in
theorem Three.mono {P Q' : K → Prop} (h : Three P) (hf : ∀ a, away a → P a → Q' a) :
    Three Q' := by
  intro t
  obtain ⟨a, c, ha, hc, hac, hat, hct, da, dc⟩ := h t
  exact ⟨a, c, ha, hc, hac, hat, hct, hf a ha da, hf c hc dc⟩

omit [Fintype K] [Fact (ringChar K ≠ 2)] in
theorem Three.move {P Q' : K → Prop} (h : Three P) (f : K → K) (hf : Function.Involutive f)
    (haway : ∀ a, away a → away (f a)) (ht : ∀ a, away a → P a → Q' (f a)) :
    Three Q' := by
  intro t
  obtain ⟨a, c, ha, hc, hac, hat, hct, da, dc⟩ := h (f t)
  exact ⟨_, _, haway a ha, haway c hc, hf.injective.ne hac,
    fun e ↦ hat (by rw [← e, hf a]), fun e ↦ hct (by rw [← e, hf c]), ht a ha da, ht c hc dc⟩

omit [Fintype K] [Fact (ringChar K ≠ 2)] in
theorem away_inv {a : K} (h : away a) : away a⁻¹ :=
  ⟨inv_ne_zero h.1, fun e ↦ h.2 (inv_eq_one.mp e)⟩

omit [Fintype K] [Fact (ringChar K ≠ 2)] in
theorem away_sub {a : K} (h : away a) : away (1 - a) :=
  ⟨sub_ne_zero.mpr h.2.symm, fun e ↦ h.1 (sub_eq_self.mp e)⟩

theorem Three.marked (h : Three (Drop D)) : Marked D := by
  intro t
  obtain ⟨a, c, ha, hc, hac, hat, hct, da, dc⟩ := h t
  exact ⟨a, c, ha.1, hc.1, hac, hat, hct, da, dc⟩

theorem stable_make (hd : SimplePure ι D) (hs : Three (Drop D)) :
    (make hd hs.marked).Stable :=
  hs.mono fun _ _ h ↦ iso_drop (rep_iso hd hs.marked).some.symm h

variable {x y : Vertex K ι}

theorem Stable.step (h : x.Stable) (hy : y ∈ step hq x) : y.Stable := by
  obtain ⟨G, hg, he⟩ := (mem_step hq).mp hy
  obtain ⟨e⟩ := values_iso y.pure ((out hq x).simple _ hg) he
  exact Three.mono h fun _ ha d ↦ iso_drop e.symm
    ((out hq x).drop x.pure hq x.marked hg ha.1 d)

theorem Stable.twist (h : x.Stable) : x.twist.Stable :=
  stable_make x.pure.twist (Three.mono h fun _ ha d ↦ d.twist ha.1)

theorem Stable.rev (h : x.Stable) : x.rev.Stable := by
  refine stable_make x.pure.inv (Three.move h Inv.inv inv_inv (fun _ ↦ away_inv) ?_)
  intro a ha hd
  rw [Drop, lineRank_invert (inv_ne_zero ha.1), rk_invert, inv_inv]
  exact hd

theorem Stable.conf (h : x.Stable) : (conf hq x).Stable :=
  Three.mono h fun _ _ ↦ (pair hq x).drops

theorem Stable.j (h : x.Stable) : (j hq x).Stable := h.twist.conf hq
theorem Stable.ji (h : x.Stable) : (ji hq x).Stable := (h.conf hq).twist

theorem Stable.reflected (h : x.Stable) : Three (Drop (reflect x.rep)) := by
  refine Three.move h (1 - ·) (fun t ↦ sub_sub_cancel 1 t) (fun _ ↦ away_sub) ?_
  intro a _ hd
  rw [Drop, lineRank_reflect, rk_reflect, sub_sub_cancel]
  exact hd

theorem pure_reflected (x : V) : SimplePure ι (reflect x.rep) :=
  ⟨x.pure.simple, x.pure.pure⟩

open Classical in
def mirror (x : V) : V :=
  if h : x.Stable then make x.pure_reflected h.reflected.marked else x

theorem Stable.mirror_eq (h : x.Stable) :
    x.mirror = make x.pure_reflected h.reflected.marked := by simp [mirror, h]

theorem Stable.mirror (h : x.Stable) : x.mirror.Stable := by
  rw [h.mirror_eq]
  exact stable_make _ h.reflected

theorem Stable.val_mirror (h : x.Stable) (n : ℕ) (t : L n) :
    values x.mirror.rep n t = values x.rep n (1 - t) := by
  rw [h.mirror_eq, rep_make, values_reflect]

theorem Stable.twice (h : x.Stable) : x.mirror.mirror = x := by
  refine ext_torus fun n _ t _ ↦ ?_
  rw [h.mirror.val_mirror, h.val_mirror, sub_sub_cancel]

theorem Stable.size_mirror (h : x.Stable) : x.mirror.size = x.size := by
  rw [h.mirror_eq, size_make, rk_reflect]
  rfl

theorem Stable.fixed_mirror (h : x.Stable) (a : K) :
    x.mirror.fixedAt a = x.fixedAt (1 - a) := by
  rw [h.mirror_eq, fixedAt_make, lineRank_reflect]
  rfl

theorem Stable.atZero_mirror (h : x.Stable) : x.mirror.atZero = x.atOne := by
  refine psum_ext (roots_nonzero _) (roots_nonzero _) fun n _ ↦ ?_
  rw [atZero, atOne, psum_roots, psum_roots, stalkAt, stalkAt,
    ← rational, ← rational, h.val_mirror, map_zero, sub_zero, map_one]

theorem Stable.atOne_mirror (h : x.Stable) : x.mirror.atOne = x.atZero := by
  rw [← h.mirror.atZero_mirror, h.twice]

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
