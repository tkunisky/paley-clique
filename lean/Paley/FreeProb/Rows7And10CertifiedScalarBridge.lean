/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.Rows7And8And10SignModel
import Mathlib.Tactic

/-!
# Certified scalar comparisons for rows 7 and 10

The physical sign operators need only satisfy the certified scalar bounds.
The auxiliary edges give sufficient targets without requiring an identification
of the physical and auxiliary spectral laws.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.FreeProb.Rows7And10CertifiedScalarBridgePush

open Paley.Tree Rows6And8And10ChartBridge Row10AndRow7OpenWordBridge
open Rows7To12FromOpenWordCascadePush Rows7And8And10SignModelPush

abbrev Row7ScalarComparison :=
  SignComparison row7Params.1 row7Params.2.1 row7Params.2.2.1 row7Params.2.2.2 (Degree8.z : ℝ)

abbrev Row10ScalarComparison :=
  SignComparison row10B row10Lam row10Gam row10Eta row10Edge

private theorem signComparison_mono {b l g a e z : ℝ} (h : SignComparison b l g a e)
    (he : e ≤ z) : SignComparison b l g a z := by
  intro δ hd
  filter_upwards [h δ hd] with k hk
  refine hk.trans (pow_le_pow_left₀ ?_ ?_ k)
  · exact add_nonneg (signRadius_nonneg ..) (add_nonneg (le_max_left ..) hd.le)
  · exact add_le_add le_rfl (add_le_add (max_le_max le_rfl he) le_rfl)

theorem row7ScalarComparison_of_row7Comparison (h : Row7Comparison) : Row7ScalarComparison :=
  signComparison_mono h Realization.model_edges_unconditional.1

theorem row10ScalarComparison_of_row10Comparison (h : Row10Comparison) : Row10ScalarComparison :=
  signComparison_mono h
    (Realization.model_edges_unconditional.2.trans (by norm_num [Degree8.z, row10Edge]))

variable (ho : Rows6To23.OpenWordCancellationStmt)

theorem row7ScalarComparison_iff :
    Row7ScalarComparison ↔ (seventh ho).Upper Degree8.z :=
  (seventh ho).comparison_iff ho _

theorem row10ScalarComparison_iff :
    Row10ScalarComparison ↔ (tenth ho).Upper row10Edge :=
  (tenth ho).comparison_iff ho _

include ho in
theorem row7_of_scalar (h : Row7ScalarComparison) :
    paleyCliqueConst < ((66605 / 100000 : ℝ) : EReal) :=
  row7_of_openWord_and_upper ho ((row7ScalarComparison_iff ho).mp h)

include ho in
theorem row10_of_scalar (h : Row10ScalarComparison) :
    paleyCliqueConst < ((64180 / 100000 : ℝ) : EReal) :=
  row10_of_openWord_and_upper ho ((row10ScalarComparison_iff ho).mp h)

theorem row7_of_openWord_and_scalarUpper (hu : (seventh ho).Upper Degree8.z) :
    paleyCliqueConst < ((66605 / 100000 : ℝ) : EReal) :=
  row7_of_openWord_and_upper ho hu

theorem row10_of_openWord_and_scalarUpper (hu : (tenth ho).Upper row10Edge) :
    paleyCliqueConst < ((64180 / 100000 : ℝ) : EReal) :=
  row10_of_openWord_and_upper ho hu

end Paley.FreeProb.Rows7And10CertifiedScalarBridgePush

end
