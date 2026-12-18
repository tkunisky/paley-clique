/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.OrdinaryProperTrace
public import Paley.Arithmetic.OrdinaryClosedTrace
import Mathlib.Tactic

/-!
A pure sequence has additive boundary spectra on a smooth proper curve
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.Ordinary

noncomputable section

open AlgebraicGeometry CategoryTheory Limits WeilSheaf
open NecklaceTwistedOrigin MellinByConference.Curve
open scoped ProEtale

variable {K : Type} [Field K] [Finite K] [Fact (ringChar K ≠ 2)]
  {U : Scheme} [U.Over (Spec (.of K))]
  [IsSeparated (U ↘ Spec (.of K))] [QuasiCompact (U ↘ Spec (.of K))]
  [LocallyOfFiniteType (U ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (U ↘ Spec (.of K))]

local notation "pt" => Spec (CommRingCat.of K)
local notation "E" => PadicAlgCl 2
variable {ι : E →+* ℂ}

open MellinModTwoEuler
variable {C : Scheme} [C.Over (Spec (.of K))]
  [IsProper (C ↘ Spec (.of K))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of K))]
  [GeometricallyConnected (C ↘ Spec (.of K))]
  (j : U ⟶ C) [IsOpenImmersion j] [IsDominant j] [QuasiCompact j]
  [j.IsOver (Spec (.of K))]

local notation "P" => (lowerStar (k₀ := K) (l := 2) j)

variable {F : WeilSheaf K 2 U}

open MellinByConference.Curve.Convolution

variable {A B : WeilSheaf K 2 U}

omit [IsSeparated (U ↘ Spec (.of K))] [QuasiCompact (U ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (U ↘ Spec (.of K))]
  [GeometricallyConnected (C ↘ Spec (.of K))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of K))]
  [IsDominant j] in
theorem le_of_mono (i : A ⟶ F) [Mono i] (z : C.finitePoints) :
    rootsOf (((P).obj F).stalk z) ≤ rootsOf (((P).obj A).stalk z) +
      rootsOf (((P).obj (cokernel i)).stalk z) := by
  obtain ⟨f, hf⟩ := embed_quotient P i
  rw [roots_short ((P).map i)]
  exact add_le_add le_rfl ((Multiset.le_add_right _ _).trans_eq (roots_short f z).symm)

omit [IsSeparated (U ↘ Spec (.of K))] [QuasiCompact (U ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (U ↘ Spec (.of K))]
  [GeometricallyConnected (C ↘ Spec (.of K))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of K))]
  [IsDominant j] in
theorem eq_inside (i : A ⟶ F) [Mono i] (z : C.finitePoints) (hz : z.val ∈ Set.range j.base) :
    rootsOf (((P).obj F).stalk z) = rootsOf (((P).obj A).stalk z) +
      rootsOf (((P).obj (cokernel i)).stalk z) := by
  obtain ⟨x, hx⟩ := hz
  have hx' : x ∈ U.finitePoints :=
    Scheme.Hom.mem_finitePoints_of_isOpenImmersion j (hx ▸ z.property)
  have he (G : WeilSheaf K 2 U) :
      rootsOf (((P).obj G).stalk z) = rootsOf (G.stalk ⟨x, hx'⟩) := by
    rw [← iso_roots (upperStarDirectImageIso j G), pull_roots,
      show j.mapFinitePoints ⟨x, hx'⟩ = z from Subtype.ext hx]
  rw [he, he, he, roots_short i]

omit [Finite K] [U.Over (Spec (.of K))] [Fact (ringChar K ≠ 2)]
  [IsSeparated (U ↘ Spec (.of K))] [QuasiCompact (U ↘ Spec (.of K))]
  [LocallyOfFiniteType (U ↘ Spec (.of K))] [SmoothOfRelativeDimension 1 (U ↘ Spec (.of K))]
  [GeometricallyConnected (C ↘ Spec (.of K))] [QuasiCompact j] [j.IsOver (Spec (.of K))] in
include K in
theorem finite_missed :
    {x : C.finitePoints | x.val ∉ Set.range j.base}.Finite := by
  have : IsNoetherian C := isNoetherian_of_locallyOfFiniteType (C ↘ pt)
  have hf : (Set.range j.base)ᶜ.Finite :=
    Dense.finite_compl_of_topologicalKrullDim_le_one (by exact_mod_cast
      topologicalKrullDim_le_of_smoothOfRelativeDimension (C ↘ pt) 1)
      j.isOpenEmbedding.isOpen_range j.denseRange
  exact hf.preimage Subtype.val_injective.injOn

theorem pure_additivity (i : A ⟶ F) [Mono i] (ha : A.IsLisse) (hf : F.IsLisse)
    (hb : (cokernel i).IsLisse) (wa : A.IsPunctuallyPureOfWeight ι 0)
    (wf : F.IsPunctuallyPureOfWeight ι 0) (wb : (cokernel i).IsPunctuallyPureOfWeight ι 0)
    (z : C.finitePoints) :
    rootsOf (((P).obj F).stalk z) = rootsOf (((P).obj A).stalk z) +
      rootsOf (((P).obj (cokernel i)).stalk z) := by
  classical
  let G := cokernel i
  let S := (finite_missed (K := K) j).toFinset
  let s (H : WeilSheaf K 2 U) (x) := rootsOf (((P).obj H).stalk x)
  have hs (x) : s F x ≤ s A x + s G x := le_of_mono j i x
  let r (x) := s A x + s G x - s F x
  have hr (x) : s A x + s G x = r x + s F x := (tsub_add_cancel_of_le (hs x)).symm
  have hz (x) (hx : x ∉ S) : r x = 0 := by
    have h : x.val ∈ Set.range j.base :=
      not_not.mp (fun h ↦ hx (Set.Finite.mem_toFinset _ |>.mpr h))
    exact tsub_eq_zero_of_le (eq_inside j i x h).symm.le
  have hsub (x) {y} (hy : y ∈ r x) : y ∈ s A x ∨ y ∈ s G x :=
    Multiset.mem_add.mp (Multiset.mem_of_le (tsub_le_self) hy)
  obtain ⟨ha₁, ha₂, ha₃⟩ := proper_weights j ha wa
  obtain ⟨hb₁, hb₂, hb₃⟩ := proper_weights j hb wb
  obtain ⟨hf₁, hf₂, hf₃⟩ := proper_weights j hf wf
  let Q := rootsOf (co j A 1) + rootsOf (co j G 1) + rootsOf (co j F 2)
  have hq : 0 ∉ Q := by
    simp only [Q, Multiset.mem_add, roots_nonzero, or_self, not_false_eq_true]
  suffices ∀ x ∈ S, r x = 0 by
    have h : r z = 0 := by
      by_cases h : z ∈ S
      · exact this z h
      exact hz z h
    exact ((hr z).trans ((congrArg (· + s F z) h).trans (zero_add _))).symm
  apply finite_defect ((ha₂.add hb₂).add hf₁) hq S (fun x ↦ (C ↘ pt).degreeOver x.val)
    (fun x ↦ (C ↘ pt).degreeOver_ne_zero x.property) r
    (fun x h ↦ (hsub x h).elim (roots_nonzero _) (roots_nonzero _))
    (fun x y hy ↦ (hsub x hy).elim (ha₃ x y) (hb₃ x y))
  intro n hn hd
  have h₀ : tr (A.cohomology 0) n + tr (G.cohomology 0) n = tr (F.cohomology 0) n :=
    pure_sections (ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel i)
      inferInstance inferInstance) ha wa wb n
  rw [closed_trace ((P).obj A) ((P).obj F) ((P).obj G) S r hz hr hn hd,
    trace_proper j ha, trace_proper j hf, trace_proper j hb, ← h₀]
  simp only [Q, G, psum_add, psum_roots]
  ring

end

end Paley.Arithmetic.Ordinary
