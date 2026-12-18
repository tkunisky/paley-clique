/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.Row5FromMellinOnlyOpenWord
public import Paley.Arithmetic.MellinConferenceAveraging
import Mathlib.Tactic

/-!
# Cancellation for all admissible Mellin-only open words

The sequence of letters in the comparison acts in chronological order.
Reversing a path gives this convention and leaves its complexity unchanged.
The constants here are deliberately loose and independent of the base field.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinByConference

open AppendixAAdmissible Curve.Convolution.Vertex
open Paley.FreeProb.Row5FromMellinOnlyOpenWord

noncomputable section

/-- The restriction of the open-word theorem needed in both Rows 5 and 6. -/
theorem mellinOnlyOpenWordCancellation : MellinOnlyOpenWordCancellationStmt := by
  refine ⟨41 * 32 ^ 7201, 32 ^ 1601, by positivity, one_le_pow₀ (by norm_num), ?_⟩
  intro w hw K _ _ _ hq hc
  have : Fact (ringChar K ≠ 2) := ⟨by omega⟩
  have ho : Only w.reverse := fun s hs ↦ hw.1 s (List.mem_reverse.mp hs)
  have he := (estimate hq ho ((admissibleChronological_reverse_iff w).mpr hw.2)).trans
    (budget_word w.reverse)
  rw [List.reverse_reverse, wordComplexity_reverse] at he
  exact (le_div_iff₀ (by positivity)).mpr he

end

end Paley.Arithmetic.MellinByConference
