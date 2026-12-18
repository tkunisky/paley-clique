/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Mellin.PureMellinLaw
import Paley.Arithmetic.MellinMarginalTrace
import Paley.Arithmetic.MellinSealing
import Mathlib.Tactic

/-!
# The polynomial Mellin marginal

Use the normalized trace estimate for positive total Mellin degree and
nonnegative Jacobi exponent. The earlier reduction supplies low degrees,
the opposite sign and the exceptional-character correction.
-/

public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinByConference

open MellinMultConv Curve.Convolution.Vertex

/-- Lemma 8.1 for all finite fields of cardinality one modulo four. -/
theorem mellinMarginal : Mellin.MellinMarginalStmt := by
  refine mellin_marginal_of_high_only (C := 582) (by norm_num) fun K _ _ _ hq ↦ ?_
  let : Fact (ringChar K ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  refine ⟨ι, ⟨fun m n l _ hl hm _ ↦ ?_⟩⟩
  exact ⟨MiddleWithError.ofNormLe ι (Marginal.cost hq ι (by omega : 0 < m + n) hl)⟩

end Paley.Arithmetic.MellinByConference

end
