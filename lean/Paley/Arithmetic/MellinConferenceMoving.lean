/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceEndpoints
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
The endpoint correction, signed convolution and marked points in each tower.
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

open LegendreSecondMoment

theorem kernel_change {k L : Type} [Field k] [Field L] [Finite k] [Finite L] {m n : ℕ}
    (e : A k m ≃+* A L n) (x : A k m) :
    MellinByConference.signed E (e x) = MellinByConference.signed E x := by
  rw [MellinByConference.signed, MellinByConference.signed, ← map_one e, ← map_sub]
  have he (y : A k m) : chi E (e y) = chi E y := sign_equiv e y
  rw [he, legendreTraceSum, legendreTraceSum, Int.cast_sum, Int.cast_sum]
  congr 1
  symm
  refine Fintype.sum_equiv e.toEquiv _ _ fun y ↦ ?_
  change chi E (y * (y - 1) * (y - x)) = chi E (e y * (e y - 1) * (e y - e x))
  rw [← he, map_mul, map_mul, map_sub, map_sub, map_one]

omit [Fact (ringChar k ≠ 2)] [Fact (ringChar L ≠ 2)] in
theorem C_change {m n : ℕ} (w : Levels k L m n) (ι : E →+* ℂ)
    (F : A k m → E) (G : A L n → E) (he : ∀ x, F x = G (w.e x)) (x : A k m) :
    C ((halfTwist k 2 ι : E) ^ m) F x = C ((halfTwist L 2 ι : E) ^ n) G (w.e x) := by
  have hb : (halfTwist k 2 ι : E) ^ m = (halfTwist L 2 ι : E) ^ n := by
    rw [extension_half k L ι, ← pow_mul, w.size]
  rw [C, C, hb, Finset.sum_erase_eq_sub (Finset.mem_univ _),
    Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  have hi (y : A k m) : MellinByConference.signed E (x / y) * F y =
      MellinByConference.signed E (w.e x / w.e y) * G (w.e y) := by
    rw [← map_div₀, kernel_change, he]
  congr 2
  · exact Fintype.sum_equiv w.e.toEquiv _ _ hi
  simpa only [map_zero] using hi 0

omit [Fact (ringChar k ≠ 2)] in
theorem C_sum {I : Type*} (l : List I) (f : I → k → E) [DecidableEq k] (v : E) (x : k) :
    C v (fun y ↦ (l.map fun i ↦ f i y).sum) x =
      (l.map fun i ↦ C v (f i) x).sum := by
  simp only [C, sum_scale, sum_exchange]

theorem Expansion.convolution (e : Expansion ι L D) (hd : SimplePure ι D)
    {a : k} (hx : Drop D a) {m n : ℕ} (w : Levels k L m n) (hn : n ≠ 0) (x : A k m) :
    signed ι D m x = (e.terms.map fun G ↦ signed ι G n (w.e x)).sum := by
  have hm := C_change w ι (values D m) (fun y ↦ (e.terms.map fun G ↦ values G n y).sum)
    (e.trace w) x
  rw [signed, hm, e.ends_eq hd hx hn w, C_sum]
  simp only [signed, sub_eq_add_neg, sum_add]
  congr 1
  simpa only [neg_one_mul] using
    (sum_scale e.terms (-1) (fun G ↦ ends ι G n)).symm

/-- At least two nonzero rational drops remain after deleting any one point. -/
def Marked (D : W k) : Prop :=
  ∀ t : k, ∃ x y : k, x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧ x ≠ t ∧ y ≠ t ∧ Drop D x ∧ Drop D y

theorem Marked.protected (h : Marked D) : Protected D := by
  obtain ⟨x, y, hx, hy, hxy, _, _, dx, dy⟩ := h 0
  exact ⟨x, y, hx, hy, hxy, dx, dy⟩

theorem Marked.mask (h : Marked D) (t : k) : Protected (twistAt t D) := by
  obtain ⟨x, y, hx, hy, hxy, hxt, hyt, dx, dy⟩ := h t
  exact ⟨x, y, hx, hy, hxy, dx.mask hxt, dy.mask hyt⟩

omit [Algebra k L] in
theorem Marked.move (h : Marked D) {G : W L} (f : k →+* L)
    (hf : ∀ x, x ≠ 0 → Drop D x → Drop G (f x)) : Marked G := by
  intro t
  obtain ⟨z, hz⟩ : ∃ z, ∀ x : k, x ≠ z → f x ≠ t := by
    by_cases he : ∃ z, f z = t
    · obtain ⟨u, rfl⟩ := he
      exact ⟨u, fun _ hu ↦ f.injective.ne hu⟩
    exact ⟨0, fun x _ h' ↦ he ⟨x, h'⟩⟩
  obtain ⟨x, y, hx, hy, hxy, hxt, hyt, dx, dy⟩ := h z
  exact ⟨f x, f y, by simpa using f.injective.ne hx, by simpa using f.injective.ne hy,
    f.injective.ne hxy, hz _ hxt, hz _ hyt, hf _ hx dx, hf _ hy dy⟩

theorem Expansion.marked (e : Expansion ι L D) (h : Marked D) {G : W L} (hG : G ∈ e.terms) :
    Marked G := h.move (algebraMap k L) (fun x _ ↦ e.drop G hG x)

theorem Marked.twist (h : Marked D) : Marked D.kummerTwist :=
  h.move (RingHom.id k) fun _ hx dx ↦ dx.twist hx

theorem Marked.forward (h : Marked D) {P : W k} (hp : Pair ι D P) : Marked P :=
  h.move (RingHom.id k) fun _ _ ↦ hp.drops

end

end Paley.Arithmetic.MellinByConference.Curve.Splitting
