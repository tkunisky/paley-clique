/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.OrdinaryFiniteDefect
public import Paley.Arithmetic.MellinModTwoEuler
import WeilConjectures.WeilSheaf.LSeries
import Mathlib.Tactic

/-!
Sum the defects in a sequence of stalks over its finite exceptional set
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.Ordinary

noncomputable section

open AlgebraicGeometry CategoryTheory WeilSheaf
open MellinByConference.Curve MellinModTwoEuler NecklaceTwistedOrigin
variable {K : Type} [Field K] [Finite K] [Fact (ringChar K ≠ 2)]
  {C : Scheme} [C.Over (Spec (.of K))] [IsSeparated (C ↘ Spec (.of K))]
  [LocallyOfFiniteType (C ↘ Spec (.of K))] [QuasiCompact (C ↘ Spec (.of K))]
local notation "E" => PadicAlgCl 2
local notation "π₀" => C ↘ Spec (CommRingCat.of K)

theorem closed_trace (A F B : WeilSheaf K 2 C) (s : Finset C.finitePoints)
    (r : C.finitePoints → Multiset E) (hz : ∀ x ∉ s, r x = 0)
    (hr : ∀ x, rootsOf (A.stalk x) + rootsOf (B.stalk x) = r x + rootsOf (F.stalk x))
    {n : ℕ} (hn : n ≠ 0) (hd : ∀ x ∈ s, (π₀).degreeOver x.val ∣ n) :
    (∑ x ∈ s, ((π₀).degreeOver x.val : E) * psum (r x) (n / (π₀).degreeOver x.val))
      = altTrace A n + altTrace B n - altTrace F n := by
  classical
  let T := ((π₀).finite_setOf_degreeOver_le n).toFinset
  have ht (x : C.finitePoints) (h : (π₀).degreeOver x.val ∣ n) : x ∈ T :=
    Set.Finite.mem_toFinset _ |>.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h)
  rw [altTrace_pos _ hn, altTrace_pos _ hn, altTrace_pos _ hn,
    sum_traceFunction_eq_sum A hn ht, sum_traceFunction_eq_sum B hn ht,
    sum_traceFunction_eq_sum F hn ht, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  let U := T.filter fun x ↦ (π₀).degreeOver x.val ∣ n
  have hsub : s ⊆ U := fun x hx ↦ Finset.mem_filter.mpr ⟨ht x (hd x hx), hd x hx⟩
  rw [Finset.sum_subset hsub (by
    intro x _ hx
    rw [hz x hx]
    simp [psum])]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have h := congrArg (fun v ↦ psum v (n / (π₀).degreeOver x.val)) (hr x)
  simp only [psum_add, psum_roots, tr] at h
  rw [← mul_add, ← mul_sub, h, add_sub_cancel_right]

end

end Paley.Arithmetic.Ordinary
