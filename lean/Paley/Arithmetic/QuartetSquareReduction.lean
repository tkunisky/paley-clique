/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.QuartetSquareIterate
public import Paley.Arithmetic.OrdinarySymmetries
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
import all Paley.Arithmetic.LegendreSymPower
import all Paley.Arithmetic.MellinConferenceSpectrum

/-!
The centered square as a sum of simple pure traces on the projective line.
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

namespace QuartetSquare

local notation "A" n:max => algebraMap K (L n)

structure Reduction (ι : E →+* ℂ) (D : W) (a : K) where
  terms : List W
  simple : ∀ G ∈ terms, SimplePure ι G
  drop : ∀ G ∈ terms, Drop G a
  trace : ∀ {n : ℕ}, n ≠ 0 → ∀ t : L n, t ≠ 0 → t ≠ 1 →
    traceList terms n t = (legTrace ι n t ^ 2 - 1) * values D n t
  mark : ∀ t : K, t = 0 ∨ t = 1 → ∀ n : ℕ, n ≠ 0 →
    (halfTwist K 2 ι : E) ^ n * traceList terms n ((A n) t) =
      psum (cubeExtraRoots K ι (rootsOf (stalkAt D t))) n

theorem psum_stalks (s : List W) (t : K) (n : ℕ) :
    psum (stalks s t) n = traceList s n ((A n) t) := by
  simp only [stalks, traceList, psum_pool, psum_roots, rational]

include hq in
theorem reduce {a : K} (ha : away a) (hd : SimplePure ι D) (hx : Drop D a) :
    Nonempty (Reduction ι D a) := by
  obtain ⟨s,hs,ds,ht,hm,G,hg,hv⟩ := twice hq ha hd hx
  obtain ⟨l, r, rfl⟩ := List.append_of_mem hg
  have he (n : ℕ) (t : L n) : traceList (l ++ G :: r) n t =
      values D n t + traceList (l ++ r) n t := by
    simp only [traceList, List.map_append, List.map_cons, List.sum_append, List.sum_cons, hv]
    abel
  have hh (H : W) (ha : H ∈ l ++ r) : H ∈ l ++ G :: r := by
    simp only [List.mem_append, List.mem_cons] at ha ⊢
    tauto
  refine ⟨l ++ r, fun _ ha ↦ hs _ (hh _ ha), fun _ ha ↦ ds _ (hh _ ha), ?_, ?_⟩
  · intro n hn t hu hy
    have h := ht hn t hu hy
    rw [he] at h
    linear_combination h
  intro t hu n hn
  have h := raise_twice (K := K) (rootsOf (stalkAt D t))
    (fun _ hz ↦ hd.stalk_bound t _ (NecklaceTwistedOrigin.eigen hz))
  rw [← hm t hu] at h
  have e := congrArg (fun s ↦ psum s n) h
  rw [psum_add, psum_mul, psum_mul, psum_stalks, psum_roots, he, rational D] at e
  linear_combination e

namespace Reduction

variable {a : K} (r : Reduction ι D a)

include hq r in
theorem infinite (ha : away a) (hd : SimplePure ι D) (hx : Drop D a)
    {n : ℕ} (hn : n ≠ 0) :
    b ^ n * (r.terms.map fun G ↦ tr (atInfinity G) n).sum =
      psum (cubeExtraRoots K ι (rootsOf (atInfinity D))) n := by
  have h' : Drop (invert D) a⁻¹ := by
    rw [Drop, rk_invert, lineRank_invert (inv_ne_zero ha.1), inv_inv]
    exact hx
  obtain ⟨p⟩ := reduce hq ⟨inv_ne_zero ha.1, by simpa using ha.2⟩ hd.inv h'
  have he : Agree p.terms (r.terms.map invert) := by
    intro m hm t ht hu
    rw [p.trace hm t ht hu, values_inv _ m ht]
    have hl : traceList (r.terms.map invert) m t = traceList r.terms m t⁻¹ := by
      simp only [traceList, List.map_map, Function.comp_def, values_inv _ _ ht]
    rw [hl, r.trace hm _ (inv_ne_zero ht) (by simpa using hu), legTrace_inv _ _ _ ht,
      mul_pow, chi_sq ht, one_mul]
  have hp := he.all p.simple (by
    intro G hG
    obtain ⟨F,hF,rfl⟩ := List.mem_map.mp hG
    exact (r.simple _ hF).inv)
  have hroot : rootsOf (stalkAt (invert D) 0) = rootsOf (atInfinity D) := by
    apply psum_ext (roots_nonzero _) (roots_nonzero _)
    intro m _
    rw [psum_roots, psum_roots, ← rational, map_zero, invert_zero]
  have h := p.mark 0 (.inl rfl) n hn
  rw [hp, hroot, map_zero] at h
  simpa only [traceList, List.map_map, Function.comp_def, invert_zero] using h

end Reduction

end QuartetSquare

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
