/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceRoots
public import Paley.Arithmetic.MellinConferenceJourney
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
Realize the three-root seed record by arithmetic simple columns on the whole line.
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
variable (hq : Fintype.card K % 4 = 1)

open MellinBlocks
open AppendixAAdmissible AppendixACofactor AppendixAPermTransport StabilizerStripping

open MonodromyRecord AppendixAPreparation AppendixAWeil AppendixAWeil.QuadraticVariation

variable {l : List K} {x : Vertex K ι}

theorem roots_congr (he : values D = values G) (a : K) :
    rootsOf (stalkAt D a) = rootsOf (stalkAt G a) := by
  refine psum_ext (roots_nonzero _) (roots_nonzero _) fun n _ ↦ ?_
  rw [psum_roots, psum_roots]
  change tr (D.directImage.stalk _) _ = tr (G.directImage.stalk _) _
  rw [← rational, ← rational, he]

theorem of_full (x : V) (t : K) (h : x.fixedAt t = x.size) :
    rootsOf (stalkAt (twistAt t x.rep) t) = 0 := by
  unfold size fixedAt at h
  exact full_opposite _ _ (by exact_mod_cast h)

theorem Cut.profiles (h : Cut ι D l 0 1) (hm : Marked D) (h0 : 0 ∉ l) (h1 : 1 ∉ l) :
    (make h.pure hm).profiles =
    ![![singletonRow, 0, 0], ![singletonRow, 0, 0], ![0, singletonRow, 0]] := by
  let x := make h.pure hm
  have hx : values x.rep = values D := rep_make _ _
  have ht := x.twist_value.trans x.pure.at_zero.1.symm
  have hf (t : K) (he : t ∉ l) : x.fixedAt t = x.size := by
    rw [fixedAt_make, size_make, h.rank, h.full _ he]
  have e₀ : x.first = singletonRow := by
    rw [first, atZero, roots_congr hx, h.unram _ h0]
  have e₀' : x.twist.first = 0 := by
    rw [first, atZero, roots_congr ht, of_full _ _ (hf _ h0), height_empty]
  have e₁ : x.atCenter = singletonRow := by
    rw [atCenter, atOne, roots_congr hx, h.unram _ h1]
  have e₁' : x.negative = 0 := by
    rw [negative, atMinus, of_full _ _ (hf _ h1), height_empty]
  have e₂ : x.last = 0 := by
    have he : x.atInf = 0 := by
      apply roots_empty
      intro n hn
      rw [eq_inf x.pure h.pure hx, h.limit _ hn]
    rw [last, he, height_empty]
  have e₂' : x.twist.last = singletonRow := by
    have he : x.twist.atInf = {1} := by
      apply roots_single _ one_ne_zero
      intro n hn
      rw [eq_inf x.twist.pure (x.pure.atRoot 0) ht, eq_inf (x.pure.atRoot 0) (h.pure.atRoot 0)
        (twistAt_congr x.pure h.pure hx 0), h.pure.infinity, h.flip _ hn, one_pow]
    rw [last, he, height_one]
  rw [Vertex.profiles, e₀, e₀', e₁, e₁', e₂, e₂']

theorem Cut.seed (h : Cut ι D l 0 1) (hm : Marked D) (hn : l.length = 3)
    (h0 : 0 ∉ l) (h1 : 1 ∉ l) : (make h.pure hm).data = seedRecord := by
  apply MellinBlocks.ext
  · rw [data_extra, off, mass, z, defect, size_make, fixedAt_make, fixedAt_make,
      h.full _ h0, h.full _ h1, h.rank, show seedRecord.eval Arithmetic.extra = 3 by decide]
    have hc := h.vertex_count hm
    rw [hn] at hc
    omega
  intro m c n
  rw [data_high, h.profiles hm h0 h1]
  fin_cases m <;> fin_cases c <;> cases n <;>
    simp [seedRecord, onePointKummer, eval_natMul, MellinBlocks.high, singletonRow]

structure Seed (x : V) (a c d : K) : Prop where
  good : x.Good
  data : x.data = seedRecord
  size : x.size = 1
  val : ∀ n, n ≠ 0 → ∀ t, values x.rep n t = characterProduct [a, c, d] n t
  unit : ∀ t ∈ [a, c, d], x.defect t = 1
  full : ∀ t ∉ [a, c, d], x.defect t = 0

omit [Fintype K] [Fact (ringChar K ≠ 2)] in
theorem three_pts {P : K → Prop} {a c d : K} (ha : away a) (hc : away c) (hd : away d)
    (hac : a ≠ c) (had : a ≠ d) (hcd : c ≠ d) (pa : P a) (pc : P c) (pd : P d) :
    Three P := by
  intro t
  by_cases h : a = t
  · subst t
    exact ⟨_, _, hc, hd, hcd, hac.symm, had.symm, pc, pd⟩
  by_cases h' : c = t
  · subst t
    exact ⟨_, _, ha, hd, had, hac, hcd.symm, pa, pd⟩
  exact ⟨_, _, ha, hc, hac, h, h', pa, pc⟩

include hq in
theorem exists_seed (ι : E →+* ℂ) {a c d : K} (ha : away a) (hc : away c) (hd : away d)
    (hac : a ≠ c) (had : a ≠ d) (hcd : c ≠ d) : ∃ x : Vertex K ι, x.Seed a c d := by
  obtain ⟨D, hD⟩ := exists_blank (K := K) ι
  have h := ((hD.cut hq d).cons (a := c) (by simp [hcd])).cons (a := a) (by simp [hac, had])
  have hs := three_pts ha hc hd hac had hcd (h.drop (a := a) (by simp))
    (h.drop (a := c) (by simp)) (h.drop (a := d) (by simp))
  have he := h.seed hs.marked rfl (by simp [Ne.symm ha.1, Ne.symm hc.1, Ne.symm hd.1])
    (by simp [Ne.symm ha.2, Ne.symm hc.2, Ne.symm hd.2])
  let x := make h.pure hs.marked
  have hr : x.size = 1 := by rw [size_make, h.rank, Nat.cast_one]
  have hg : x.Good := by
    refine ⟨stable_make _ hs, ?_, ?_⟩
    · intro m
      rw [gap, hr, he]
      have hu : ∀ i, Arithmetic.rk seedRecord i = 1 := by decide
      rw [hu, sub_self]
    rw [← data_extra, he]
    decide
  refine ⟨x, hg, he, hr, ?_, ?_, ?_⟩
  · intro n hn t
    rw [rep_make, h.val _ hn]
  · intro t ht
    rw [defect, hr, fixedAt_make, h.zero _ ht, Nat.cast_zero, sub_zero]
  intro t ht
  rw [defect, hr, fixedAt_make, h.full _ ht, Nat.cast_one, sub_self]

theorem Seed.cost {a c d : K} (h : x.Seed a c d) : x.cost = 4 := by
  rw [Vertex.cost, h.size, ← data_extra, h.data]
  decide

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
