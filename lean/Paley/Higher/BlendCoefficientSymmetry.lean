/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.BlendExchangeData

import Mathlib.Tactic

/-!
The shifts in the pencil preserve symmetry at every degree.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.WideCert.Blend

open Paley.Tree Paley.Tree.Cholesky PairCert.Blend
open FourAxis.BlendRule
open FourAxis.ProductRule (ledger scale)

noncomputable section

abbrev Sym (M : PairCert.Mat ℚ 12) := ∀ i j, M i j = M j i

private theorem symm_real {M : PairCert.Mat ℚ 12} (h : Sym M) : (realMat M).IsSymm := by
  refine Matrix.IsSymm.ext fun i j => ?_
  simp only [realMat, Matrix.map_apply, h j i]

set_option maxHeartbeats 0 in
-- Check symmetry of all 36 rational matrices in the kernel.
theorem symm_rat : ∀ k : Fin 9, Sym (rat.leading 7 k) ∧ Sym (rat.coupling 7 k) ∧
    Sym (supp.coupling 7 k) ∧ Sym (rat.charge 7 k) := by
  unfold Sym
  simp only [agree_iff]
  decide +kernel

theorem symm (k : Fin 9) :
    (spec.leading 7 k).IsSymm ∧ (spec.coupling 7 k).IsSymm ∧
    (supp.real.coupling 7 k).IsSymm ∧ (spec.charge 7 k).IsSymm := by
  obtain ⟨ha, hb, hc, hd⟩ := symm_rat k
  simp only [spec, Spec.real_leading, Spec.real_coupling, Spec.real_charge]
  exact ⟨symm_real ha, symm_real hb, symm_real hc, symm_real hd⟩

end

end Paley.Higher.WideCert.Blend
