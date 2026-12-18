/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Paley.Frozen.Defs.IndepLocalization
public import Paley.Frozen.Defs.KestenMcKayDensity
public import Paley.Frozen.Defs.PaleyGraph

import Paley.Arithmetic.NecklaceSealingComplete

/-!
# `Paley.weak_spectral_pseudorandomness`

Implements Theorem 1.2 (`thm:weak`) via
`Paley.Arithmetic.NecklaceSealingComplete.weak_spectral_pseudorandomness_unconditional`.
-/

public section

namespace Paley

theorem weak_spectral_pseudorandomness :
    ∀ (a : ℕ) (ha : 1 ≤ a),
    ∀ (f : BoundedContinuousFunction ℝ ℝ) (ε : ℝ), 0 < ε →
    ∃ P₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1), P₀ ≤ p →
      let G := paleyGraph (ZMod p) (by simpa [ZMod.card] using hp4)
      ∀ (I : Finset (ZMod p)), G.IsNIndepSet a I →
        let V := {v : ZMod p // v ∉ I ∧ ∀ u ∈ I, ¬ G.Adj v u}
        letI : DecidablePred (fun v : ZMod p => v ∉ I ∧ ∀ u ∈ I, ¬ G.Adj v u) :=
          Classical.decPred _
        letI : DecidableRel (indepLocalization G I).Adj := Classical.decRel _
        let M : Matrix V V ℝ :=
          ((2 : ℝ) ^ (a + 1) / Real.sqrt (p : ℝ)) • (indepLocalization G I).adjMatrix ℝ
        have hM : M.IsHermitian := by
          simp [M, Matrix.IsHermitian]
        have hd : (2 : ℝ) ≤ (2 : ℝ) ^ a :=
          le_self_pow₀ (by norm_num) (Nat.one_le_iff_ne_zero.mp ha)
        Nonempty V ∧
          |(Fintype.card V : ℝ)⁻¹ * ∑ i : Fin (Fintype.card V), f (hM.eigenvalues₀ i) -
            ∫ x in (-2 * Real.sqrt ((2 : ℝ) ^ a - 1))..(2 * Real.sqrt ((2 : ℝ) ^ a - 1)),
              f x * kestenMcKayDensity ((2 : ℝ) ^ a) hd x| < ε :=
  Paley.Arithmetic.NecklaceSealingComplete.weak_spectral_pseudorandomness_unconditional

end Paley

end
