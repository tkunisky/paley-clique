/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceSpectra
import all Paley.Arithmetic.MellinPhaseAndMixed
import all Paley.Arithmetic.NecklaceLocalFourier
import all Paley.Arithmetic.NecklaceTwistedOrigin
import all Paley.Arithmetic.NecklaceKatzSealing
import all Paley.Arithmetic.MellinModTwoEuler
import all Paley.Arithmetic.FourierGeometricIrred
import WeilConjectures.WeilSheaf.ExtensionByZeroAdjunction
import WeilConjectures.WeilSheaf.StalkExtensionByZero
import all Paley.Arithmetic.MellinConferenceFourier
import all Paley.Arithmetic.MellinParityAndKatzMonodromy
import WeilConjectures.EtaleCohomology.Purity.RealSheaves.BoundaryStalkInvariantsUnconditional
import WeilConjectures.RepresentationTheory.WeilGroupBoundedExtension
import WeilConjectures.WeilSheaf.RealPurity
import WeilConjectures.WeilSheaf.BaseChangeField.Stalk
import WeilConjectures.WeilSheaf.BaseChangeField.Comparison
import WeilConjectures.WeilSheaf.FrobeniusTwistSubobject
import WeilConjectures.WeilSheaf.GeometricConstituentMono
import WeilConjectures.WeilSheaf.LisseFiltration
import WeilConjectures.WeilSheaf.CondensedModelWeil
import Mathlib.Tactic

/-!
Compare the endpoint corrections over all finite extensions.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinByConference.Curve.Splitting

open AlgebraicGeometry CategoryTheory WeilSheaf FiniteField
open QuadraticKummer NecklaceMC NecklaceSealing FourierGeom MellinMultConv
open NecklaceTwistedOrigin MellinModTwoEuler
open Scheme.Hom

noncomputable section

local notation "E" => PadicAlgCl 2
local notation:max "pt" k:max => Spec (CommRingCat.of k)
local notation:max "pr" k:max L:max => Spec.map (CommRingCat.ofHom (algebraMap k L))

variable {k L : Type} [Field k] [Field L] [Algebra k L] [Fintype k] [Fintype L]
  [Fact (ringChar k ≠ 2)] [Fact (ringChar L ≠ 2)]

attribute [local instance] extensionFintype extensionDecidableEq

open Limits
local notation:max "proj" k:max L:max => AffineSpace.map PUnit (pr k L)
local notation:max "Y" k:max => affineLine k
local notation:max "W" k:max => LisseOnDenseOpen k 2
local notation:max "A" k:max n:max => galoisExtension k n

variable {D : LisseOnDenseOpen k 2} {ι : E →+* ℂ}

open Extension TameCurveBound

local notation "d" => Module.finrank k L
local notation "b" => (halfTwist k 2 ι : E)
local notation "b'" => (halfTwist L 2 ι : E)

omit [Fact (ringChar k ≠ 2)] [Fact (ringChar L ≠ 2)] in
theorem extension_half (k L : Type) [Field k] [Field L] [Fintype k] [Fintype L]
    [Algebra k L] (ι : E →+* ℂ) :
    (halfTwist L 2 ι : E) = (halfTwist k 2 ι : E) ^ Module.finrank k L := by
  apply ι.injective
  rw [map_pow, map_halfTwist, map_halfTwist, inv_pow, ← Complex.ofReal_pow]
  congr 2
  apply (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).mp
  rw [pow_right_comm, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    ← Nat.cast_pow, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    ← Module.natCard_eq_pow_finrank]

theorem middle_big (h : SimplePure ι D) (x : E) (hx : x ∈ rootsOf (middle D)) : 1 < ‖ι x‖ := by
  rw [h.pure_middle _ (NecklaceTwistedOrigin.eigen hx), ← Real.sqrt_eq_rpow]
  exact (Real.lt_sqrt zero_le_one).mpr (by rw [one_pow]; exact_mod_cast Finite.one_lt_card)

theorem infinity_small {k : Type} [Field k] [Finite k] [Fact (ringChar k ≠ 2)]
    {D : LisseOnDenseOpen k 2} (h : SimplePure ι D) (x : E)
    (hx : x ∈ rootsOf (atInfinity D)) : ‖ι x‖ ≤ 1 := by
  simpa using weight_infinity h.pure x (NecklaceTwistedOrigin.eigen hx)

namespace Expansion

variable (e : Expansion ι L D)
include e

theorem stalk (a : k) (n : ℕ) (hn : n ≠ 0) :
    tr (stalkAt D a) (d * n) =
      (e.terms.map fun G ↦ tr (stalkAt G (algebraMap k L a)) n).sum := by
  obtain ⟨w⟩ := levels k L hn rfl
  have he := e.trace w (algebraMap k _ a)
  simp only [w.base, rational] at he
  exact he

theorem full_sum {n : ℕ} (hn : n ≠ 0) :
    ∑ x, values D (d * n) x =
      (e.terms.map fun G ↦ ∑ x, values G n x).sum := by
  obtain ⟨w⟩ := levels k L hn rfl
  rw [sum_exchange]
  refine Fintype.sum_equiv w.e.toEquiv _ _ fun x ↦ ?_
  exact e.trace w x

theorem infinity (hd : SimplePure ι D) {a : k} (hx : Drop D a) (n : ℕ) :
    tr (atInfinity D) (d * n) = (e.terms.map fun G ↦ tr (atInfinity G) n).sum := by
  refine separate (ι := ι) e.terms (atInfinity D) (middle D) atInfinity middle
    Module.finrank_pos.ne' (infinity_small hd) (middle_big hd)
    (fun G hG ↦ infinity_small (e.simple G hG)) (fun G hG ↦ middle_big (e.simple G hG)) ?_ n
  intro m hm
  have h₁ := hx.sum hd.simple (mul_ne_zero (show 0 < d from Module.finrank_pos).ne' hm)
  rw [e.full_sum hm] at h₁
  have h₂ (G : W L) (hG : G ∈ e.terms) :
      tr (atInfinity G) m + tr (middle G) m = (-1) * ∑ x, values G m x := by
    linear_combination (e.drop G hG a hx).sum (e.simple G hG).simple hm
  rw [sum_congr h₂, sum_scale]
  linear_combination h₁

theorem ends_eq (hd : SimplePure ι D) {a : k} (hx : Drop D a)
    {m n : ℕ} (hn : n ≠ 0) (w : Levels k L m n) :
    ends ι D m = (e.terms.map fun G ↦ ends ι G n).sum := by
  have hi := e.infinity hd hx
  have hz := e.stalk 0
  simp only [map_zero] at hz
  have hu := power_lower (ι := ι) e.terms (atInfinity D) atInfinity
    Module.finrank_pos.ne' (fun n _ ↦ hi n)
  have hv := power_lower (ι := ι) e.terms (stalkAt D 0) (fun G ↦ stalkAt G 0)
    Module.finrank_pos.ne' hz
  rw [w.size]
  simp only [ends, extra, sum_add, sum_scale, extension_half k L ι, hu n, hv n, hz n hn,
    hi n, ← pow_mul]

end Expansion

end

end Paley.Arithmetic.MellinByConference.Curve.Splitting
