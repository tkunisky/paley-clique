/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row13JointLimit

import Mathlib.Tactic

/-!
The two-anchor chart in fixed projective coordinates.

The scalar mask, the adjacency and the signed kernel depend on the first two
anchors alone. The isometry that identifies them with operators on the squares
can use any third anchor of the clique.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.SignedLines

open Paley.FreeProb Paley.Quartet Paley.Spectral Paley.Tree
open CliqueFrameArithmeticBridge Row12TwoCopyOperatorBridge Row12FromOpenWordBridge
open Row12AndRows911BulkMomentsPush FiveFaceCliqueBridge
open Paley.Arithmetic Row5SineDiagonalization ChartToOpenPathComparison
open Filter Topology Matrix Finset
open scoped BigOperators

noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable {S : Finset (Option K)} {T : Option K × Option K × Option K}

open Row12IndependentMarkBridge Row12SpectralTailAndAnchorBridge AppendixAAdmissible

local notation "C" => projConfR K
local notation "U" => projU K

variable (hq : Fintype.card K % 4 = 1)
variable (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → projConfR K x y = 1)
variable (ht : T ∈ orderedTriples S)

open Row5DetAndAltOpenPaths Row5FiniteFieldChart

def qPair (i j z : Option K) : ℝ :=
  if i ≠ j ∧ C i z * C j z = 1 then 1 else 0

def pairProj (i j : Option K) := diagonal (qPair i j)

def pairAdj (i j : Option K) := pairProj i j * U * pairProj i j

def pairSigned (i j : Option K) : Matrix (Option K) (Option K) ℝ :=
  Matrix.of fun z x => qPair i j z * qPair i j x * C i z * C i x * U z x * quartetV K i j z x

def sqPoint (ht : T ∈ orderedTriples S) (a : squareSet K) :=
  point ht (sqToUnit a)

def pairEmb (ht : T ∈ orderedTriples S) : Matrix (Option K) (squareSet K) ℝ :=
  Matrix.of fun z a => if sqPoint ht a = z then C T.1 z else 0

theorem sqPoint_injective : Function.Injective (sqPoint ht) :=
  (point_injective ht).comp sqToUnit_injective

include hq hc in
theorem sqPoint_mask (a : squareSet K) : qPair T.1 T.2.1 (sqPoint ht a) = 1 := by
  have h := (torus_signs hq hc ht (sqToUnit a)).1
  rw [coe_sqToUnit, Row5FiniteFieldChart.quadraticChar_squareSet] at h
  exact ite_eq_left ⟨(anchors_mem ht).2.1, by simpa [sqPoint] using h.symm⟩

include hq hc in
theorem sqPoint_exists {z : Option K} (hz : qPair T.1 T.2.1 z ≠ 0) :
    ∃ a, sqPoint ht a = z := by
  have h : C T.1 z * C T.2.1 z = 1 := by
    unfold qPair at hz
    split at hz
    · exact ‹_ ∧ _›.2
    · contradiction
  have h0 : z ≠ T.1 := by
    rintro rfl
    simp [projConfR_diag hq] at h
  have h1 : z ≠ T.2.1 := by
    rintro rfl
    simp [projConfR_diag hq] at h
  obtain ⟨v, -, hve⟩ := mem_image.mp ((point_image ht).symm ▸
    (show z ∈ univ.filter (fun y => y ≠ T.1 ∧ y ≠ T.2.1) from
      mem_filter.mpr ⟨mem_univ _, h0, h1⟩) : z ∈ univ.image (point ht))
  have hv := (torus_signs hq hc ht v).1
  rw [hve, h] at hv
  have hm : (v : K) ∈ squareSet K :=
    mem_filter.mpr ⟨mem_univ _, by exact_mod_cast hv⟩
  exact ⟨⟨v, hm⟩, by rw [sqPoint, show sqToUnit ⟨(v : K), hm⟩ = v from Units.ext rfl, hve]⟩

include hq in
theorem pairEmb_isometry : (pairEmb ht)ᵀ * pairEmb ht = 1 := by
  ext a b
  simp only [pairEmb, Matrix.mul_apply, transpose_apply, of_apply, Matrix.one_apply, ite_mul,
    zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]
  by_cases e : a = b
  · subst b
    simp only [↓reduceIte]
    exact projConfR_sq_of_ne hq (Ne.symm (point_ne ht (sqToUnit a)).1)
  · simp [e, Ne.symm e, (sqPoint_injective ht).eq_iff]

include hq hc in
theorem pairEmb_range : pairEmb ht * (pairEmb ht)ᵀ = pairProj T.1 T.2.1 := by
  ext z x
  by_cases hz : qPair T.1 T.2.1 z = 0
  · have he : ∀ a, sqPoint ht a ≠ z := by
      rintro a rfl
      exact one_ne_zero ((sqPoint_mask hq hc ht a).symm.trans hz)
    simp [pairEmb, Matrix.mul_apply, pairProj, diagonal_apply, hz, he]
  obtain ⟨a,rfl⟩ := sqPoint_exists hq hc ht hz
  rw [Matrix.mul_apply, Finset.sum_eq_single a]
  · by_cases hx : sqPoint ht a = x
    · subst x
      simp only [pairEmb, of_apply, transpose_apply, ↓reduceIte, pairProj, diagonal_apply_eq,
        sqPoint_mask hq hc ht]
      exact projConfR_sq_of_ne hq (Ne.symm (point_ne ht (sqToUnit a)).1)
    · simp [pairEmb, pairProj, hx]
  · intro b _ hb
    simp [pairEmb, (sqPoint_injective ht).ne hb]
  · simp

include hq hc in
theorem torus_quartet (a b : Kˣ) :
    quartetV K none (some 0) (some a.val) (some b.val) =
      C T.1 (point ht a) * C T.1 (point ht b) *
        quartetV K T.1 T.2.1 (point ht a) (point ht b) := by
  obtain ⟨⟨h0,h1,h2⟩,e01,e02,e12⟩ := anchors_mem ht
  obtain ⟨g0,g1,g2⟩ := chartMap_spec ht
  let g := chartMap ht
  let e := Equiv.ofBijective (pgl2Act g) (pgl2Act_bijective g)
  unfold quartetV
  rw [← Equiv.sum_comp e, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine sum_congr rfl fun w _ => ?_
  change 1 / Real.sqrt (Fintype.card K : ℝ) * (C none (pgl2Act g w) *
    C (some 0) (pgl2Act g w) * C (some a.val) (pgl2Act g w) * C (some b.val) (pgl2Act g w)) = _
  by_cases hw : w = T.1
  · rw [hw, show pgl2Act g T.1 = none from g0, projConfR_diag hq, projConfR_diag hq]
    ring
  have hgw : pgl2Act g w ≠ none :=
    fun h => hw ((pgl2Act_bijective g).1 (h.trans g0.symm))
  obtain ⟨v,hv⟩ := Option.ne_none_iff_exists'.mp hgw
  have h0w : C none (pgl2Act g w) = 1 := by rw [hv, projConfR_none_some hq]
  have sw := fun u (hu : u ≠ T.1) =>
    projConfR_chart_switching hq g0 g1 g2 (hc _ h0 _ h1 e01) (hc _ h0 _ h2 e02)
      (hc _ h1 _ h2 e12) hu hw
  rw [h0w, ← g1, ← point_forward ht a, ← point_forward ht b, sw _ (Ne.symm e01),
    sw _ (point_ne ht a).1, sw _ (point_ne ht b).1, hc _ h0 _ h1 e01]
  linear_combination (1 / Real.sqrt (Fintype.card K : ℝ)) * C T.1 (point ht a) *
    C T.1 (point ht b) * C T.1 w * C T.2.1 w * C (point ht a) w * C (point ht b) w *
    projConfR_sq_of_ne hq (Ne.symm hw)

theorem pairEmb_entry (M : Matrix (Option K) (Option K) ℝ) (a b : squareSet K) :
    ((pairEmb ht)ᵀ * M * pairEmb ht) a b =
      C T.1 (sqPoint ht a) * C T.1 (sqPoint ht b) * M (sqPoint ht a) (sqPoint ht b) := by
  simp only [pairEmb, Matrix.mul_apply, of_apply, transpose_apply, mul_ite, mul_zero, ite_mul,
    zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]
  ring

theorem qPair_sq (i j z : Option K) : qPair i j z * qPair i j z = qPair i j z := by
  unfold qPair
  split <;> simp

theorem pairProj_sq (i j : Option K) : pairProj i j * pairProj i j = pairProj i j := by
  simp [pairProj, diagonal_mul_diagonal, qPair_sq]

include hq hc in
theorem pairAdj_transport :
    pairEmb ht * sqChartU K * (pairEmb ht)ᵀ = pairAdj T.1 T.2.1 := by
  have he : sqChartU K = (pairEmb ht)ᵀ * U * pairEmb ht := by
    ext a b
    rw [pairEmb_entry]
    exact torus_conf hq hc ht (sqToUnit a) (sqToUnit b)
  rw [he, pairAdj, ← pairEmb_range hq hc ht]
  simp only [Matrix.mul_assoc]

include hq hc in
theorem pairSigned_transport :
    pairEmb ht * ((4 : ℝ) • signedPairKernel K) * (pairEmb ht)ᵀ =
      pairSigned T.1 T.2.1 := by
  let M := Matrix.of fun z x =>
    C T.1 z * C T.1 x * U z x * quartetV K T.1 T.2.1 z x
  have he : (4 : ℝ) • signedPairKernel K = (pairEmb ht)ᵀ * M * pairEmb ht := by
    ext a b
    rw [pairEmb_entry, Matrix.smul_apply, signedPairKernel, of_apply, unsignedPairKernel,
      of_apply, smul_eq_mul]
    by_cases hab : a = b
    · subst b
      simp [M, projU, projConfR_diag hq]
    rw [ite_eq_right hab]
    have h := torus_conf hq hc ht (sqToUnit a) (sqToUnit b)
    change U (some a.val) (some b.val) =
      C T.1 (sqPoint ht a) * C T.1 (sqPoint ht b) * U (sqPoint ht a) (sqPoint ht b) at h
    have htq := torus_quartet hq hc ht (sqToUnit a) (sqToUnit b)
    change quartetV K none (some 0) (some a.val) (some b.val) =
      C T.1 (sqPoint ht a) * C T.1 (sqPoint ht b) *
        quartetV K T.1 T.2.1 (sqPoint ht a) (sqPoint ht b) at htq
    rw [htq]
    simp only [M, projU, Matrix.smul_apply, of_apply, smul_eq_mul] at h ⊢
    linear_combination C T.1 (sqPoint ht a) * C T.1 (sqPoint ht b) *
      quartetV K T.1 T.2.1 (sqPoint ht a) (sqPoint ht b) * h
  rw [he, ← Matrix.mul_assoc, ← Matrix.mul_assoc, pairEmb_range hq hc ht, Matrix.mul_assoc,
    pairEmb_range hq hc ht]
  ext z x
  simp [pairProj, pairSigned, M]
  ring

end

end Paley.Higher.SignedLines
