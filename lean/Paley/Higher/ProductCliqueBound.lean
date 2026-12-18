/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Frozen.Defs.PaleyCliqueConst
import Paley.Higher.ProductJointLimits
import Mathlib.Tactic

/-!
# A strict improvement using the joint law of the signed pair operators

We use two clique columns in the identity for the third Jacobi convolution.
The residual tests can depend on both signed multipliers.
-/

public section

namespace Paley

theorem paleyCliqueConst_lt_c58485 :
    paleyCliqueConst < ((11697 / 20000 : ℝ) : EReal) :=
  Higher.ProductTree.product_bound

theorem strictImprovement_product :
    paleyCliqueConst < ((11697 / 20000 : ℝ) : EReal) ∧
      (11697 / 20000 : ℝ) < 59395 / 100000 :=
  ⟨paleyCliqueConst_lt_c58485, by norm_num⟩

theorem product_lt_hansonPetridis :
    paleyCliqueConst < ((11697 / 20000 : ℝ) : EReal) ∧
      (11697 / 20000 : ℝ) < 1 / Real.sqrt 2 := by
  refine ⟨paleyCliqueConst_lt_c58485, (lt_div_iff₀ (by positivity)).mpr ?_⟩
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

end Paley

end
