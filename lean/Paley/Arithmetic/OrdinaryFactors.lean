/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.OrdinaryPureAdditivity
public import Paley.Arithmetic.MellinConferenceSpectra
import all Paley.Arithmetic.NecklaceTwistedOrigin
import WeilConjectures.WeilSheaf.LisseFiltration
import Mathlib.Tactic

/-!
A pure sheaf on the open line as a list of simple factors, including its missing stalks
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

open MellinByConference.Curve.Convolution

local notation "Y" => affineLine K
local notation "W" => LisseOnDenseOpen K 2
variable (j : U ⟶ affineLine K) [IsOpenImmersion j] [IsDominant j] [QuasiCompact j]
  [j.IsOver (Spec (.of K))]

attribute [local instance] NecklaceTwistedOrigin.chart_dom
local notation "P" => (lowerStar (k₀ := K) (l := 2) j)
local notation "i∞" => ProjectiveLine.affineChart pt

omit [IsDominant j] in
theorem affine_additivity {C : Scheme} [C.Over (Spec (.of K))]
    [IsProper (C ↘ Spec (.of K))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of K))]
    [GeometricallyConnected (C ↘ Spec (.of K))]
    (a : affineLine K ⟶ C) [IsOpenImmersion a] [QuasiCompact a] [a.IsOver (Spec (.of K))]
    [IsDominant (j ≫ a)] {A F : WeilSheaf K 2 U} (i : A ⟶ F) [Mono i]
    (ha : A.IsLisse) (hf : F.IsLisse) (hb : (cokernel i).IsLisse)
    (wa : A.IsPunctuallyPureOfWeight ι 0) (wf : F.IsPunctuallyPureOfWeight ι 0)
    (wb : (cokernel i).IsPunctuallyPureOfWeight ι 0) (z : (Y).finitePoints) :
    rootsOf (((P).obj F).stalk z) = rootsOf (((P).obj A).stalk z) +
      rootsOf (((P).obj (cokernel i)).stalk z) := by
  have e (H : WeilSheaf K 2 U) :
      rootsOf ((((lowerStar (j ≫ a)).obj H)).stalk (a.mapFinitePoints z)) =
        rootsOf (((P).obj H).stalk z) := by
    rw [← pull_roots a, iso_roots (NecklaceTwistedOrigin.restrict j a H).some]
  rw [← e, ← e, ← e, pure_additivity (j ≫ a) i ha hf hb wa wf wb]

theorem line_additivity {A F : WeilSheaf K 2 U} (i : A ⟶ F) [Mono i]
    (ha : A.IsLisse) (hf : F.IsLisse) (hb : (cokernel i).IsLisse)
    (wa : A.IsPunctuallyPureOfWeight ι 0) (wf : F.IsPunctuallyPureOfWeight ι 0)
    (wb : (cokernel i).IsPunctuallyPureOfWeight ι 0) (z : (Y).finitePoints) :
    rootsOf (((P).obj F).stalk z) = rootsOf (((P).obj A).stalk z) +
      rootsOf (((P).obj (cokernel i)).stalk z) := by
  have : GeometricallyConnected (ProjectiveLine pt ↘ pt) :=
    GeometricallyConnected.of_geometricallyIrreducible _
  exact affine_additivity j i∞ i ha hf hb wa wf wb z

theorem split_pure {F : WeilSheaf K 2 U} (hl : F.IsLisse) (hw : F.IsPunctuallyPureOfWeight ι 0)
    (x : U.finitePoints) :
    ∃ l : List W, (∀ D ∈ l, SimplePure ι D) ∧
      (l.map MellinByConference.Curve.rk).sum = Module.finrank E (F.stalk x).carrier ∧
      ∀ z, rootsOf (((P).obj F).stalk z) = pool l fun D ↦ rootsOf (D.directImage.stalk z) := by
  have cr (M : FrobeniusModule.{1} E) : (rootsOf M).card = Module.finrank E M.carrier :=
    roots_card M
  have h := hl.filtrationClosure_isIrreducibleLisse
  clear hl
  suffices F.IsLisse ∧ ∃ l : List W, (∀ D ∈ l, SimplePure ι D) ∧
      (l.map MellinByConference.Curve.rk).sum = Module.finrank E (F.stalk x).carrier ∧
      ∀ z, rootsOf (((P).obj F).stalk z) = pool l fun D ↦ rootsOf (D.directImage.stalk z) from
    this.2
  induction h with
  | of_isZero h =>
    refine ⟨isLisse_of_isZero h, [], by simp, ?_, fun z ↦ zero_roots (Functor.map_isZero P h) z⟩
    rw [← cr, zero_roots h]
    rfl
  | @of_mono A F i _ _ hi ih =>
    obtain ⟨ha, l, hl, he, hr⟩ := ih (hw.of_mono i)
    have hf := IsLisse.of_mono_cokernel i ha hi.1
    have hc := hw.of_epi (cokernel.π i)
    let D : W := ⟨U, j, _, hi.1⟩
    refine ⟨hf, D :: l, ?_, ?_, fun z ↦ ?_⟩
    · intro B hB
      rcases List.mem_cons.mp hB with rfl | hB
      · exact ⟨hi, hc⟩
      exact hl _ hB
    · rw [List.map_cons, List.sum_cons, he, rk_eq D x, ← cr, ← cr,
        ← cr, roots_short i, Multiset.card_add, add_comm]
      rfl
    rw [line_additivity j i ha hf hi.1 (hw.of_mono i) hw hc, hr, pool_cons, add_comm]
    rfl

end

end Paley.Arithmetic.Ordinary
