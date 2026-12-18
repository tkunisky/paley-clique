/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceBlank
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
Rank-one quadratic columns with any nonempty list of distinct rational roots.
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

def characterProduct (l : List K) (n : ℕ) (t : L n) :=
  (l.map fun a ↦ chi E (t - algebraMap K (L n) a)).prod

def singletonRow : ℕ → ℤ
  | 0 => 1
  | _ + 1 => 0

theorem height_one (K : Type) [Field K] [Fintype K] (ι : E →+* ℂ) :
    height K ι {1} = singletonRow := by
  funext n
  cases n
  · simp [height, singletonRow]
  exact height_unit _ (by simp) _

theorem height_empty (K : Type) [Field K] [Fintype K] (ι : E →+* ℂ) :
    height K ι 0 = 0 := by
  funext n
  cases n <;> simp [height]

omit [Fintype K] in
theorem far_twice [Finite K] {D : LisseOnDenseOpen K 2} (hd : SimplePure ι D) (a : K) (n : ℕ) :
    tr (atInfinity (twistAt a D).kummerTwist) n = tr (atInfinity D) n := by
  rw [← (hd.atRoot a).infinity a, (hd.double a).2]

structure Cut (ι : E →+* ℂ) (D : W) (l : List K) (u v : E) : Prop where
  pure : SimplePure ι D
  rank : rk D = 1
  val : ∀ n, n ≠ 0 → ∀ t, values D n t = characterProduct l n t
  ne : l ≠ []
  zero : ∀ t ∈ l, lineRank D t = 0
  full : ∀ t ∉ l, lineRank D t = 1
  unram : ∀ t ∉ l, height K ι (rootsOf (stalkAt D t)) = singletonRow
  count : middleRank D + infRank D + 1 = l.length
  limit : ∀ n, n ≠ 0 → tr (atInfinity D) n = u
  flip : ∀ n, n ≠ 0 → tr (atInfinity D.kummerTwist) n = v

include hq in
theorem Blank.cut (h : Blank ι D) (a : K) : Cut ι (twistAt a D) [a] 0 1 := by
  refine ⟨h.pure.atRoot _, (rk_twistAt _ _).trans h.rank, ?_, by simp, ?_, ?_, ?_,
    by rw [h.euler hq]; rfl, h.quadratic_far _, ?_⟩
  · intro n hn t
    simp [characterProduct, h.column a hn t]
  · simpa using h.at_root a
  · intro t ht
    rw [lineRank_mask (by simpa using ht : t ≠ a), h.line]
  · intro t ht
    have he : rootsOf (stalkAt D t) = {1} := by
      apply roots_single _ one_ne_zero
      intro n hn
      change tr (D.directImage.stalk _) _ = _
      rw [← rational, h.val n hn, one_pow]
    rw [height_mask (D := D) (by simpa using ht : t ≠ a) rfl, he, height_one]
  intro n hn
  rw [far_twice h.pure, h.far _ hn]

variable {l : List K} {u₀ v₀ : E} {a : K}

theorem Cut.drop (h : Cut ι D l u₀ v₀) (ht : a ∈ l) : Drop D a := by
  rw [Drop, h.rank, h.zero _ ht]
  decide

theorem Cut.cons (h : Cut ι D l u₀ v₀) (ha : a ∉ l) : Cut ι (twistAt a D) (a :: l) v₀ u₀ := by
  have hz : lineRank (twistAt a D) a = 0 := by
    have he := lineRank_opposite D a
    rw [h.rank, h.full _ ha] at he
    omega
  refine ⟨h.pure.atRoot _, (rk_twistAt _ _).trans h.rank, ?_, by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn t
    rw [characterProduct, List.map_cons, List.prod_cons]
    by_cases ht : t = algebraMap K (L n) a
    · rw [ht, rational, sub_self, chi_zero, zero_mul]
      exact tr_of_rank_zero (stalkAt (twistAt a D) a) hz _
    rw [values_twistAt _ _ hn ht, h.val _ hn]; rfl
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact hz
    have hta : t ≠ a := by rintro rfl; contradiction
    rw [lineRank_mask hta, h.zero t ht]
  · intro t ht
    simp only [List.mem_cons, not_or] at ht
    rw [lineRank_mask ht.1, h.full _ ht.2]
  · intro t ht
    simp only [List.mem_cons, not_or] at ht
    rw [height_mask (D := D) ht.1 rfl, h.unram _ ht.2]
  · obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ h.ne
    have he := (h.drop ht).euler (show t ≠ a by rintro rfl; contradiction) h.pure.simple
    rw [hz, h.full _ ha] at he
    rw [List.length_cons, ← h.count]
    omega
  · intro n hn
    rw [h.pure.infinity, h.flip _ hn]
  intro n hn
  rw [far_twice h.pure, h.limit n hn]

theorem Cut.vertex_count (h : Cut ι D l u₀ v₀) (hm : Marked D) :
    (make h.pure hm).p + (make h.pure hm).i + 1 = l.length := by
  let x := make h.pure hm
  have hx : values x.rep = values D := rep_make _ _
  have hi : x.i = infRank D := by
    apply Int.cast_injective (α := E)
    rw [cast_far, far, eq_inf x.pure h.pure hx, zero_tr, Int.cast_natCast]
    rfl
  have hp : x.p = middleRank D := by
    have he : rootsOf (middle x.rep) = rootsOf (middle D) := by
      refine psum_ext (roots_nonzero _) (roots_nonzero _) fun n hn ↦ ?_
      rw [psum_roots, psum_roots]
      exact eq_mid x.pure h.pure hx x.marked.protected hm.protected hn
    have hf := congrArg Multiset.card he
    simp only [NecklaceTwistedOrigin.roots_card] at hf
    exact congrArg Nat.cast hf
  change x.p + x.i + 1 = _
  rw [hp, hi]
  exact_mod_cast h.count

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
