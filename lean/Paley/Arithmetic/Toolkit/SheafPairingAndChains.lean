/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.Toolkit.TameFourierLisseness
import all Paley.Arithmetic.Toolkit.TameFourierLisseness
import all Paley.Arithmetic.NecklaceKatzSealing
import all Paley.Arithmetic.LegendreSeedFlatLines
import all Paley.Arithmetic.MellinModTwoEuler
import all Paley.Arithmetic.SymPowerRegularExpansion
import all Paley.Arithmetic.LegendreIrreducibility
import WeilConjectures.WeilSheaf.IhomLisse.Comp
import WeilConjectures.WeilSheaf.LisseDuality
import WeilConjectures.WeilSheaf.Bidual
import WeilConjectures.WeilSheaf.DualIrreducible
import WeilConjectures.EtaleCohomology.Purity.RealSheaves.SheafWeightOperations

/-!
# Pairing sheaves and iterating conference steps on the Legendre base

For two geometrically irreducible, punctually pure sheaves of weight zero, the product of
the real traces is the average of the real traces of two tensor products. Schur's lemma
kills their geometric coinvariants when neither geometric isomorphism occurs. If either
trace is real, one tensor product suffices.

For generated sheaves the paired expansion has a second component constant on the open.
This property survives products and weight-zero duals. Comparing the sum on the open with
the value at one rational point gives the Euler characteristic at exponent zero.
A regular expansion alone would not justify this step. For example, pushing forward the
constant sheaf along `y ↦ y^q - y` and restricting to the open gives a rank-`q` sheaf.
Its trace counts solutions, a regular expansion obtained by subtracting the quadratic
character of a square from one and summing. The source loses `2q` geometric points, so
its Euler characteristic is `1 - 2q`. This example is explanatory.

`ConferenceChain` records the partners of actual steps. `AdmissibleRankChain` tests ranks
only at inputs. The estimates follow for every presented chain and the rank test ensures
existence. The column estimate retains the initial approximation error. For error at most
`c / √q`, compose it with `chainTraceBound_le_div_sqrt`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.Arithmetic.AppendixATameFourier

open AlgebraicGeometry CategoryTheory WeilSheaf FiniteField
open TameCurveBound LegendreSheaf LegendreSymPower
open AppendixAAdmissible AppendixASheaf AppendixAS3 AppendixAL2 AppendixAColumnL2

local notation "E" => PadicAlgCl 2

section Geometry

variable {K : Type} [Field K] [Finite K] [Fact (ringChar K ≠ 2)]

local notation "Y" => legendreBase K

variable {F G : WeilSheaf K 2 (legendreBase K)} {r t s : ℕ} {ι : E →+* ℂ}

open ProEtale

attribute [local instance] Sheaf.symmetricCategory

/-- Distinct constant ranks preclude an isomorphism on the geometric fiber. -/
theorem not_geometric_iso_of_rank_ne
    (hr : ∀ x, Module.finrank E (F.stalk x).carrier = r)
    (ht : ∀ x, Module.finrank E (G.stalk x).carrier = t) (hne : r ≠ t) :
    ¬ Nonempty (F.obj.carrier ≅ G.obj.carrier) := by
  rintro ⟨e⟩
  let x := LegendreIrred.minusOne K
  let z := (Y ↘ Spec (.of K)).geometricFiberPointOfFinitePoint x
  exact hne ((hr x).symm.trans
    ((WeilCoefficients.linearEquivOfIso ((geometricStalkFunctor 2 z).mapIso e)).finrank_eq.trans
      (ht x)))

private lemma coinvariants_of_hom_dual (hF : F.IsLisse) (hG : G.IsLisse)
    (hh : Subsingleton (F.obj.carrier ⟶ (G.dual hG).obj.carrier)) :
    Subsingleton ((F.tensorObj G hF).geometricCoinvariants (hF.tensorObj hG)).carrier := by
  let A := AdicSheaf.unit 2 (Y ↘ Spec (.of K)).geometricFiber
  let D := (F.tensorObj G hF).dual (hF.tensorObj hG)
  have hl : IsAdicLisseSheaf F.obj.carrier := hF
  have hc : IsIso (Mod.ihomIhomComparison F.obj.carrier A G.obj.carrier A) :=
    hl.isIso_ihomIhomComparison A G.obj.carrier A
  let e : D.obj.carrier ≅ (Mod.ihom F.obj.carrier).obj (G.dual hG).obj.carrier :=
    @asIso _ _ _ _ _ hc ≪≫
      (Mod.ihom F.obj.carrier).mapIso
        ((Mod.ihomMapIso (Mod.ihomRegularIso.app G.obj.carrier)).symm.app A)
  let u : (A ⟶ D.obj.carrier) ≃ (F.obj.carrier ⟶ (G.dual hG).obj.carrier) :=
    (Iso.homCongr (Iso.refl A) e).trans
      (Mod.transposeEquiv.trans (Iso.homCongr (Iso.refl _) (Mod.ihomRegularIso.app _)))
  have : Subsingleton (A ⟶ D.obj.carrier) := u.injective.subsingleton
  have : Subsingleton D.globalSections.carrier :=
    (bijective_globalSectionOfModHom D.obj.carrier).surjective.subsingleton
  change Subsingleton (Module.Dual E D.globalSections.carrier)
  infer_instance

/-- Schur's lemma and biduality eliminate the top cohomology of the cross term. -/
theorem subsingleton_geometricCoinvariants_tensor_dual_of_not_iso
    (hF : F.IsGeometricallyIrreducible) (hG : G.IsGeometricallyIrreducible)
    (hne : ¬ Nonempty (F.obj.carrier ≅ G.obj.carrier)) :
    Subsingleton ((F.tensorObj (G.dual hG.1) hF.1).geometricCoinvariants
      ((show F.IsLisse from hF.1).tensorObj (show G.IsLisse from hG.1).dual)).carrier := by
  have := LegendreIrred.irreducible_base K
  have h : IsIrreducibleAdicLocalSystem F.obj.carrier := hF
  obtain ⟨d⟩ := nonempty_iso_dual_dual G hG.1
  have : Subsingleton (F.obj.carrier ⟶ G.obj.carrier) := by
    refine subsingleton_of_forall_eq 0 fun f ↦ ?_
    by_contra hf
    have := h.isIso_of_ne_zero hG f hf
    exact hne ⟨asIso f⟩
  let e : G.obj.carrier ≅ ((G.dual hG.1).dual (show G.IsLisse from hG.1).dual).obj.carrier :=
    (WeilSheaf.carrierFunctor K 2 Y).mapIso d
  exact coinvariants_of_hom_dual hF.1 (show G.IsLisse from hG.1).dual
    (Iso.homCongr (Iso.refl F.obj.carrier) e.symm).injective.subsingleton

/-- A nonzero bilinear pairing between simple local systems is perfect. -/
theorem subsingleton_geometricCoinvariants_tensor_of_not_iso_dual
    (hF : F.IsGeometricallyIrreducible) (hG : G.IsGeometricallyIrreducible)
    (hne : ¬ Nonempty (F.obj.carrier ≅ (G.dual hG.1).obj.carrier)) :
    Subsingleton ((F.tensorObj G hF.1).geometricCoinvariants
      ((show F.IsLisse from hF.1).tensorObj hG.1)).carrier := by
  have := LegendreIrred.irreducible_base K
  have h : IsIrreducibleAdicLocalSystem F.obj.carrier := hF
  have k : IsIrreducibleAdicLocalSystem G.obj.carrier := hG
  refine coinvariants_of_hom_dual hF.1 hG.1 (subsingleton_of_forall_eq 0 fun f ↦ ?_)
  by_contra hf
  have := h.mono_of_ne_zero (show G.IsLisse from hG.1).dual f hf
  have hm := k.mono_of_ne_zero (show F.IsLisse from hF.1).dual (Mod.transpose f)
    (mt (Mod.transpose_eq_zero_iff f).mp hf)
  have he := @IsAdicLisseSheaf.epi_transpose 2 _ _ _ _ _ k.1 h.1 (Mod.transpose f) hm
  have : Epi f := (Mod.transpose_transpose f) ▸ he
  have := isIso_of_mono_of_epi f
  exact hne ⟨asIso f⟩

end Geometry

variable {K : Type} [Field K] [Fintype K] [Fact (ringChar K ≠ 2)]
  {F G : WeilSheaf K 2 (legendreBase K)} {r t s : ℕ} {ι : E →+* ℂ} {ψ : AddChar K E}

local notation "Y" => legendreBase K

section Euler

open MellinModTwoEuler NecklaceSealing NecklaceMC

attribute [local instance] extensionFintype extensionDecidableEq

local notation "L" n:max => galoisExtension K n

/-- On the subfield whose images have conjugates in the image of `ι`, conjugation is
an involution. Extend it to the coefficient field, with no surjectivity assumption on `ι`. -/
private lemma conjugating_aut (ι : E →+* ℂ) :
    ∃ σ : E ≃+* E, ∀ x y, ι y = (starRingEnd ℂ) (ι x) → σ x = y := by
  let A := ι.fieldRange.comap ((starRingEnd ℂ).comp ι)
  have hex (x : A) : ∃ y : A, ι y = (starRingEnd ℂ) (ι x) := by
    obtain ⟨y, hy⟩ := RingHom.mem_fieldRange.mp (Subfield.mem_comap.mp x.property)
    change ι y = (starRingEnd ℂ) (ι x) at hy
    refine ⟨⟨y, ?_⟩, hy⟩
    exact Subfield.mem_comap.mpr (RingHom.mem_fieldRange.mpr
      ⟨x, by simp only [RingHom.comp_apply, hy, starRingEnd_apply, star_star]⟩)
  choose f hf using hex
  have hinv : Function.Involutive f := fun x ↦
    Subtype.ext (ι.injective (by rw [hf, hf]; simp))
  let τ : A ≃+* A :=
    { toEquiv := ⟨f, f, hinv, hinv⟩
      map_mul' := fun x y ↦ Subtype.ext (ι.injective (by
        change ι (f (x * y)) = ι ((f x : E) * (f y : E))
        rw [hf, Subfield.coe_mul, map_mul, map_mul, map_mul, hf, hf]))
      map_add' := fun x y ↦ Subtype.ext (ι.injective (by
        change ι (f (x + y)) = ι ((f x : E) + (f y : E))
        rw [hf, Subfield.coe_add, map_add, map_add, map_add, hf, hf])) }
  obtain ⟨σ, hσ⟩ := extend_aut τ
  refine ⟨σ, fun x y h ↦ ?_⟩
  let a : A := ⟨x, Subfield.mem_comap.mpr (RingHom.mem_fieldRange.mpr ⟨y, h⟩)⟩
  exact (hσ a).trans (ι.injective ((hf a).trans h.symm))

omit [Fintype K] [Fact (ringChar K ≠ 2)] in
private lemma map_reduction [Finite K] {f g : Family K} (h : Reduction f g) (σ : E ≃+* E) :
    Reduction (fun n x ↦ σ (f n x)) (fun n x ↦ σ (g n x)) := by
  induction h with
  | basic P =>
    exact (Reduction.basic P).congr (by intros; simp [atom, signAt])
      (by intros; simp [atom, signAt])
  | sub _ _ ih ik =>
    exact (ih.sub ik).congr (by intros; rw [map_sub]) (by intros; rw [map_sub])
  | scale hb _ ih =>
    exact (ih.scale (hb.map σ)).congr (by intros; rw [map_mul]) (by intros; rw [map_mul])
  | congr _ e e' ih =>
    exact ih.congr (fun n hn x ↦ by rw [e n hn x]) (fun n hn x ↦ by rw [e' n hn x])

omit [Fact (ringChar K ≠ 2)] in
private lemma map_uniform {f : Family K} (h : UniformOnY f) (σ : E ≃+* E) :
    UniformOnY fun n x ↦ σ (f n x) := by
  obtain ⟨g, a, h, ha⟩ := h
  exact ⟨_, fun n ↦ σ (a n), map_reduction h σ, fun n hn x hx ↦ congrArg σ (ha n hn x hx)⟩

omit [Fintype K] [Fact (ringChar K ≠ 2)] in
private lemma reduction_off [Finite K] (z : K) :
    Reduction (K := K) (fun n x ↦ if x = algebraMap K (L n) z then 0 else 1)
      (fun n x ↦ if x = algebraMap K (L n) z then 0 else 1) := by
  have h := reduction_shift z
  refine (h.mul h).congr ?_ ?_ <;> intro n _ x <;> split
  all_goals
    first
    | subst x; simp [NecklaceSealing.shift, NecklaceSealing.sign_zero]
    | rename_i hx
      have he : NecklaceSealing.shift z n x ^ 2 = 1 := sign_square _ (sub_ne_zero.mpr hx)
      simp only [← pow_two, he, one_pow]

open scoped Classical in
omit [Fintype K] [Fact (ringChar K ≠ 2)] in
private lemma reduction_open [Finite K] :
    Reduction (K := K) (fun _ x ↦ if Good (punctures K) x then 1 else 0)
      (fun _ x ↦ if Good (punctures K) x then 1 else 0) := by
  refine ((reduction_off (1 : K)).mul (reduction_off 0)).congr ?_ ?_ <;>
    intro n _ x <;> simp [Good, punctures, ite_not, ite_and]

omit [Fintype K] in
private lemma vanish_point [Finite K] {f g : Family K} (h : Reduction f g) (z : K) :
    Vanishes fun n ↦ f n (algebraMap K (L n) z) - g n (algebraMap K (L n) z) := by
  refine (((Reduction.one.sub (reduction_off z)).mul h).sum).congr fun n _ ↦ ?_
  simp [sub_ite, ite_mul]

open scoped Classical in
omit [Fintype K] in
private lemma sum_open [Finite K] {F : WeilSheaf K 2 Y} {n : ℕ} (hn : n ≠ 0) (f : L n → E)
    (he : ∀ y, F.traceFunction n y =
      f (puncturedAffineLinePointsEquiv K (punctures K) (L n) y).val) :
    altTrace F n = ∑ x, (if Good (punctures K) x then 1 else 0) * f x := by
  refine alt_sum hn _ (fun y ↦ ?_) fun x hx ↦ by rw [ite_eq_right hx, zero_mul]
  have hy : Good (punctures K) (puncturedAffineLinePointsEquiv K (punctures K) (L n) y).val :=
    (puncturedAffineLinePointsEquiv K _ _ y).property
  rw [he, ite_eq_left hy, one_mul]

/-- Evaluate the reduced sum on the open and at the rational point `-1`.
The common reduced value cancels before interpolation to degree zero. -/
private lemma euler_of_uniform (hF : F.IsLisse)
    (hr : ∀ x, Module.finrank E (F.stalk x).carrier = r)
    (hf : UniformTrace F) :
    compactlySupportedEulerChar F = -(r : ℤ) := by
  classical
  obtain ⟨f, ⟨g, a, h, ha⟩, he⟩ := hf
  let C := adicConstant K 2 Y
  have hs : Vanishes fun n ↦ altTrace F n - altTrace C n * a n := by
    refine (reduction_open.mul h).sum.congr fun n hn ↦ ?_
    rw [sum_open hn _ (he n hn), sum_open hn (fun _ ↦ 1)
      (fun y ↦ traceFunction_adicConstant _ _ _ _ _), Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun x _ ↦ by
      split
      next hx => rw [ha n hn x hx, one_mul, one_mul, one_mul]
      next => rw [zero_mul, zero_mul, zero_mul]
  let z := (-1 : K)
  have hz : z ∉ punctures K := (not_mem_punctures_iff z).mpr
    ⟨neg_ne_zero.mpr one_ne_zero, fun e ↦ Ring.two_ne_zero (Fact.out : ringChar K ≠ 2)
      (by rw [← one_add_one_eq_two, ← neg_eq_iff_add_eq_zero]; exact e)⟩
  let D := (puncturedDatum _ F hF).directImage
  let b := fun n ↦ D.affineLineTraceFunction n (algebraMap K (L n) z)
  have hb (n : ℕ) : Good (punctures K) (algebraMap K (L n) z) :=
    fun x hx e ↦ hz ((algebraMap K (L n)).injective e ▸ hx)
  have hp : Vanishes fun n ↦ b n - a n := by
    refine (vanish_point h z).congr fun n hn ↦ ?_
    let e := puncturedAffineLinePointsEquiv K (punctures K) (L n)
    let y := e.symm ⟨_, hb n⟩
    have hy := (direct_trace hF n y).trans (he n hn y)
    rw [show puncturedAffineLinePointsEquiv K _ _ y = _ from e.apply_symm_apply _] at hy
    exact congrArg₂ (· - ·) hy.symm (ha n hn _ (hb n))
  obtain ⟨v, hv, hv₀, hvn⟩ := hs.sub (hp.mul (geometric_series C))
  have hzero := ((geometric_series F).sub
    (mul_series (geometric_series C) (rational_series D z))).eq_zero hv
      (fun n hn ↦ by rw [hvn n hn]; dsimp only [b]; ring)
  have h₀ : b 0 = (r : E) := by
    let e := puncturedAffineLinePointsEquiv K (punctures K) (L 0)
    let y := e.symm ⟨_, hb 0⟩
    have hy := direct_trace hF 0 y
    rw [show puncturedAffineLinePointsEquiv K _ _ y = _ from e.apply_symm_apply _,
      traceFunction_eq_trace, Nat.zero_div, pow_zero, LinearMap.trace_one, hr] at hy
    exact hy
  have hc : altTrace C 0 = -1 := by
    rw [altTrace_zero, compactlySupportedEulerChar_adicConstant_puncturedAffineLine]
    norm_num [punctures]
  change altTrace F 0 - altTrace C 0 * b 0 = v 0 at hzero
  rw [hv₀, sub_eq_zero, hc, h₀, altTrace_zero, neg_one_mul] at hzero
  apply Int.cast_injective (α := E)
  simpa only [Int.cast_neg, Int.cast_natCast] using hzero

variable {φ : AddChar K E} {u : ℕ}

private lemma generated_uniform (h : Generated ψ s F) : UniformTrace F := by
  induction h with
  | sym => exact uniform_sym _
  | twist _ c ih => exact ih.twist c
  | mask _ Z hz ih => exact ih.mask Z hz
  | perm _ π ih => exact uniform_perm π ih
  | conv _ hp ho hi ih => exact (uniform_middle ih hp ho hi).twist _

omit [Fintype K] in
private lemma regularExpansion_tensor [Finite K] {F G : WeilSheaf K 2 Y}
    (hF : F.IsLisse) (hf : RegularExpansion (punctures K) F)
    (hg : RegularExpansion (punctures K) G) :
    RegularExpansion (punctures K) (F.tensorObj G hF) := by
  obtain ⟨_, f, e⟩ := hf
  obtain ⟨_, g, d⟩ := hg
  exact ⟨_, SymPowerRegularExpansion.expansion_mul g f,
    fun n hn y ↦ by rw [traceFunction_tensorObj, d n hn, e n hn]⟩

private lemma uniform_tensor (hF : F.IsLisse) (hf : UniformTrace F) (hg : UniformTrace G) :
    UniformTrace (F.tensorObj G hF) := by
  obtain ⟨_, f, e⟩ := hf
  obtain ⟨_, g, d⟩ := hg
  exact ⟨_, g.mul f, fun n hn y ↦ by rw [traceFunction_tensorObj, d n hn, e n hn]⟩

private lemma uniform_dual (hF : F.IsLisse) (w : F.IsPunctuallyPureOfWeight ι 0)
    (h : UniformTrace F) : UniformTrace (F.dual hF) := by
  obtain ⟨σ, hσ⟩ := conjugating_aut ι
  obtain ⟨f, hf, he⟩ := h
  refine ⟨_, map_uniform hf σ, fun n hn y ↦ ?_⟩
  rw [← he n hn y]
  exact (hσ _ _ (map_traceFunction_dual hF w n y)).symm

private lemma euler_tensor (hf : UniformTrace F) (hg : UniformTrace G)
    (hF : F.IsLisse) (hG : G.IsLisse)
    (hr : ∀ x, Module.finrank E (F.stalk x).carrier = r)
    (ht : ∀ x, Module.finrank E (G.stalk x).carrier = t) :
    compactlySupportedEulerChar (F.tensorObj G hF) = -((r : ℤ) * t) := by
  rw [← Nat.cast_mul]
  exact euler_of_uniform (hF.tensorObj hG)
    (fun x ↦ by rw [KatzMC.finrank_stalk_tensorObj, hr, ht]) (uniform_tensor hF hf hg)

/-- On the twice punctured line the Euler characteristic of the product is minus its rank.
The two seeds and the two additive characters can differ. -/
theorem eulerChar_tensor_generated (hf : Generated ψ s F) (hg : Generated φ u G)
    (hF : F.IsLisse) (hG : G.IsLisse)
    (hr : ∀ x, Module.finrank E (F.stalk x).carrier = r)
    (ht : ∀ x, Module.finrank E (G.stalk x).carrier = t) :
    compactlySupportedEulerChar (F.tensorObj G hF) = -((r : ℤ) * t) :=
  euler_tensor (generated_uniform hf) (generated_uniform hg) hF hG hr ht

/-- For weight zero the second factor may be dualized. -/
theorem eulerChar_tensor_dual_generated (hf : Generated ψ s F) (hg : Generated φ u G)
    (hF : F.IsLisse) (hG : G.IsLisse) (wg : G.IsPunctuallyPureOfWeight ι 0)
    (hr : ∀ x, Module.finrank E (F.stalk x).carrier = r)
    (ht : ∀ x, Module.finrank E (G.stalk x).carrier = t) :
    compactlySupportedEulerChar (F.tensorObj (G.dual hG) hF) = -((r : ℤ) * t) :=
  euler_tensor (generated_uniform hf) (uniform_dual hG wg (generated_uniform hg)) hF hG.dual
    hr (fun x ↦ (finrankStalk_dual hG x).trans (ht x))

/-- The same Euler formula with the first factor dualized. -/
theorem eulerChar_dual_tensor_generated (hf : Generated ψ s F) (hg : Generated φ u G)
    (hF : F.IsLisse) (hG : G.IsLisse) (wf : F.IsPunctuallyPureOfWeight ι 0)
    (hr : ∀ x, Module.finrank E (F.stalk x).carrier = r)
    (ht : ∀ x, Module.finrank E (G.stalk x).carrier = t) :
    compactlySupportedEulerChar ((F.dual hF).tensorObj G hF.dual) = -((r : ℤ) * t) :=
  euler_tensor (uniform_dual hF wf (generated_uniform hf)) (generated_uniform hg) hF.dual hG
    (fun x ↦ (finrankStalk_dual hF x).trans (hr x)) ht

/-- Both weight-zero factors may be dualized together. -/
theorem eulerChar_dual_tensor_dual_generated (hf : Generated ψ s F) (hg : Generated φ u G)
    (hF : F.IsLisse) (hG : G.IsLisse)
    (wf : F.IsPunctuallyPureOfWeight ι 0) (wg : G.IsPunctuallyPureOfWeight ι 0)
    (hr : ∀ x, Module.finrank E (F.stalk x).carrier = r)
    (ht : ∀ x, Module.finrank E (G.stalk x).carrier = t) :
    compactlySupportedEulerChar ((F.dual hF).tensorObj (G.dual hG) hF.dual) = -((r : ℤ) * t) :=
  euler_tensor (uniform_dual hF wf (generated_uniform hf))
    (uniform_dual hG wg (generated_uniform hg)) hF.dual hG.dual
    (fun x ↦ (finrankStalk_dual hF x).trans (hr x))
    (fun x ↦ (finrankStalk_dual hG x).trans (ht x))

end Euler

variable [DecidableEq K]

local notation "q" => (Fintype.card K : ℝ)
local notation "N" => (Fintype.card Kˣ : ℝ)

section Pairing

local notation "b₁" H:max =>
  (Module.finrank E (FrobeniusModule.carrier (WeilSheaf.compactlySupportedCohomology H 1)) : ℝ)

private lemma sum_realTrace_le (h : F.IsLisse) (w : F.IsPunctuallyPureOfWeight ι 0)
    (hc : Subsingleton (F.geometricCoinvariants h).carrier) :
    |∑ x, realTrace ι F x| ≤ b₁ F * Real.sqrt q := by
  unfold realTrace
  rw [← Complex.re_sum, sum_torusTrace, sum_puncturedAffineLine_eq]
  refine (Complex.abs_re_le_norm _).trans ?_
  simpa only [Nat.card_eq_fintype_card, Real.sqrt_eq_rpow, zero_add] using
    norm_sum_traceFunction_one_le_finrank_h1_of_isPunctuallyPureOfWeight h hc w

private lemma torus_tensor (hF : F.IsLisse) (G : WeilSheaf K 2 Y) (ι : E →+* ℂ) (x : Kˣ) :
    torusTrace ι (F.tensorObj G hF) x = torusTrace ι F x * torusTrace ι G x := by
  by_cases hx : (x : K) ∈ punctures K
  · simp only [torusTrace_of_mem ι _ hx, mul_zero]
  simp only [torusTrace_of_not_mem ι _ hx, traceFunction_tensorObj, map_mul, mul_comm]

private lemma torus_dual (hG : G.IsLisse) (wg : G.IsPunctuallyPureOfWeight ι 0) (x : Kˣ) :
    torusTrace ι (G.dual hG) x = (starRingEnd ℂ) (torusTrace ι G x) := by
  by_cases hx : (x : K) ∈ punctures K
  · simp only [torusTrace_of_mem ι _ hx, map_zero]
  simp only [torusTrace_of_not_mem ι _ hx, map_traceFunction_dual hG wg]

/-- The four products in the expansion of two real parts form two conjugate pairs. -/
theorem realTrace_mul_eq_half (hF : F.IsLisse) (hG : G.IsLisse)
    (wg : G.IsPunctuallyPureOfWeight ι 0) (x : Kˣ) :
    realTrace ι F x * realTrace ι G x =
      (realTrace ι (F.tensorObj G hF) x + realTrace ι (F.tensorObj (G.dual hG) hF) x) / 2 := by
  simp only [realTrace, torus_tensor, torus_dual hG wg, Complex.mul_re, Complex.conj_re,
    Complex.conj_im]
  ring

variable (hF : F.IsGeometricallyIrreducible) (hG : G.IsGeometricallyIrreducible)
  (wf : F.IsPunctuallyPureOfWeight ι 0) (wg : G.IsPunctuallyPureOfWeight ι 0)
  (hne : ¬ Nonempty (F.obj.carrier ≅ G.obj.carrier))
  (hdual : ¬ Nonempty (F.obj.carrier ≅ (G.dual hG.1).obj.carrier))

include hF hG wf wg hne in
private lemma sum_tensor_dual_le :
    |∑ x, realTrace ι (F.tensorObj (G.dual hG.1) hF.1) x| ≤
      b₁ (F.tensorObj (G.dual hG.1) hF.1) * Real.sqrt q := by
  have hl : G.IsLisse := hG.1
  exact sum_realTrace_le ((show F.IsLisse from hF.1).tensorObj hl.dual)
    (by simpa only [neg_zero, add_zero] using wf.tensorObj hF.1 (wg.dual hl))
    (subsingleton_geometricCoinvariants_tensor_dual_of_not_iso hF hG hne)

include hF hG wf wg hne hdual in
/-- Cancellation for arbitrary weight-zero simple sheaves, with the two Betti numbers. -/
theorem abs_npair_realTrace_le_finrank_h1 :
    |npair (realTrace ι F) (realTrace ι G)| ≤
      ((b₁ (F.tensorObj G hF.1) + b₁ (F.tensorObj (G.dual hG.1) hF.1)) / 2) *
        Real.sqrt q / N := by
  have h := sum_realTrace_le ((show F.IsLisse from hF.1).tensorObj hG.1)
    (show (F.tensorObj G hF.1).IsPunctuallyPureOfWeight ι 0 by
      simpa only [add_zero] using wf.tensorObj hF.1 wg)
    (subsingleton_geometricCoinvariants_tensor_of_not_iso_dual hF hG hdual)
  have k := sum_tensor_dual_le hF hG wf wg hne
  simp_rw [npair, realTrace_mul_eq_half hF.1 hG.1 wg]
  rw [← Finset.sum_div, Finset.sum_add_distrib, inv_mul_eq_div, abs_div,
    abs_of_nonneg (Nat.cast_nonneg _ : 0 ≤ N), abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [div_mul_eq_mul_div, add_mul]
  exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add h k)) (by norm_num)

include hF hG wf wg hne in
/-- A real trace on either factor removes the need to exclude a second isomorphism. -/
theorem abs_npair_realTrace_le_finrank_h1_of_real
    (hre : ∀ x, (torusTrace ι F x).im = 0 ∨ (torusTrace ι G x).im = 0) :
    |npair (realTrace ι F) (realTrace ι G)| ≤
      b₁ (F.tensorObj (G.dual hG.1) hF.1) * Real.sqrt q / N := by
  have h (x : Kˣ) : realTrace ι F x * realTrace ι G x =
      realTrace ι (F.tensorObj (G.dual hG.1) hF.1) x := by
    unfold realTrace
    rw [torus_tensor (F := F) hF.1 (G.dual hG.1) ι x, torus_dual hG.1 wg,
      Complex.mul_re, Complex.conj_re, Complex.conj_im]
    rcases hre x with e | e <;> simp [e]
  simp_rw [npair, h]
  rw [inv_mul_eq_div, abs_div, abs_of_nonneg (Nat.cast_nonneg _ : 0 ≤ N)]
  exact div_le_div_of_nonneg_right (sum_tensor_dual_le hF hG wf wg hne) (Nat.cast_nonneg _)

include hF hG wf wg hne in
/-- A Weil self-duality on the second factor suffices for the single Betti number bound. -/
theorem abs_npair_realTrace_le_finrank_h1_of_self_dual (e : G ≅ G.dual hG.1) :
    |npair (realTrace ι F) (realTrace ι G)| ≤
      b₁ (F.tensorObj (G.dual hG.1) hF.1) * Real.sqrt q / N := by
  refine abs_npair_realTrace_le_finrank_h1_of_real hF hG wf wg hne fun x ↦ Or.inr ?_
  have he : torusTrace ι G x = (starRingEnd ℂ) (torusTrace ι G x) := by
    rw [← torus_dual hG.1 wg]
    simp only [torusTrace, traceFunction_eq_of_iso e]
  have := congrArg Complex.im he
  rw [Complex.conj_im] at this
  linarith

omit [Fintype K] [DecidableEq K] in
private lemma betti_eq [Finite K] {H : WeilSheaf K 2 Y}
    (h : H.IsLisse) (hc : Subsingleton (H.geometricCoinvariants h).carrier)
    (he : compactlySupportedEulerChar H = -((r : ℤ) * t)) :
    b₁ H = (r : ℝ) * t := by
  have := subsingleton_compactlySupportedCohomology_two_of_subsingleton_coinvariants h hc
  rw [compactlySupportedEulerChar_curve h, Module.finrank_zero_of_subsingleton,
    Nat.cast_zero, zero_sub, neg_inj] at he
  exact_mod_cast he

include hF hG wf wg hne hdual in
/-- The two Euler identities give the rank product as the constant. -/
theorem abs_npair_realTrace_le_of_not_iso
    (he : compactlySupportedEulerChar (F.tensorObj G hF.1) = -((r : ℤ) * t))
    (hd : compactlySupportedEulerChar (F.tensorObj (G.dual hG.1) hF.1) = -((r : ℤ) * t)) :
    |npair (realTrace ι F) (realTrace ι G)| ≤ (r : ℝ) * t * Real.sqrt q / N := by
  have h := abs_npair_realTrace_le_finrank_h1 hF hG wf wg hne hdual
  rw [betti_eq _ (subsingleton_geometricCoinvariants_tensor_of_not_iso_dual hF hG hdual) he,
    betti_eq _ (subsingleton_geometricCoinvariants_tensor_dual_of_not_iso hF hG hne) hd,
    add_self_div_two] at h
  exact h

include hF hG wf wg hne in
/-- For real traces the Euler formula for the product with the dual suffices. -/
theorem abs_npair_realTrace_le_of_real
    (hre : ∀ x, (torusTrace ι F x).im = 0 ∨ (torusTrace ι G x).im = 0)
    (hd : compactlySupportedEulerChar (F.tensorObj (G.dual hG.1) hF.1) = -((r : ℤ) * t)) :
    |npair (realTrace ι F) (realTrace ι G)| ≤ (r : ℝ) * t * Real.sqrt q / N := by
  have h := abs_npair_realTrace_le_finrank_h1_of_real hF hG wf wg hne hre
  rwa [betti_eq _ (subsingleton_geometricCoinvariants_tensor_dual_of_not_iso hF hG hne) hd] at h

end Pairing

section GeneratedPairing

variable {φ : AddChar K E} {u : ℕ}

/-- The generated class needs no conductor or Betti number hypotheses. -/
theorem abs_npair_realTrace_generated_le (hf : Generated ψ s F) (hg : Generated φ u G)
    (hF : F.IsGeometricallyIrreducible) (hG : G.IsGeometricallyIrreducible)
    (wf : F.IsPunctuallyPureOfWeight ι 0) (wg : G.IsPunctuallyPureOfWeight ι 0)
    (hr : ∀ x, Module.finrank E (F.stalk x).carrier = r)
    (ht : ∀ x, Module.finrank E (G.stalk x).carrier = t)
    (hne : ¬ Nonempty (F.obj.carrier ≅ G.obj.carrier))
    (hdual : ¬ Nonempty (F.obj.carrier ≅ (G.dual hG.1).obj.carrier)) :
    |npair (realTrace ι F) (realTrace ι G)| ≤ (r : ℝ) * t * Real.sqrt q / N :=
  abs_npair_realTrace_le_of_not_iso hF hG wf wg hne hdual
    (eulerChar_tensor_generated hf hg hF.1 hG.1 hr ht)
    (eulerChar_tensor_dual_generated hf hg hF.1 hG.1 wg hr ht)

/-- Rank alone can rule out both geometric isomorphisms. -/
theorem abs_npair_realTrace_generated_le_of_rank_ne (hf : Generated ψ s F) (hg : Generated φ u G)
    (hF : F.IsGeometricallyIrreducible) (hG : G.IsGeometricallyIrreducible)
    (wf : F.IsPunctuallyPureOfWeight ι 0) (wg : G.IsPunctuallyPureOfWeight ι 0)
    (hr : ∀ x, Module.finrank E (F.stalk x).carrier = r)
    (ht : ∀ x, Module.finrank E (G.stalk x).carrier = t) (hne : r ≠ t) :
    |npair (realTrace ι F) (realTrace ι G)| ≤ (r : ℝ) * t * Real.sqrt q / N :=
  abs_npair_realTrace_generated_le hf hg hF hG wf wg hr ht
    (not_geometric_iso_of_rank_ne hr ht hne)
    (not_geometric_iso_of_rank_ne hr (fun x ↦ (finrankStalk_dual hG.1 x).trans (ht x)) hne)

omit [DecidableEq K] in
private lemma word_data (ι : E →+* ℂ) (s : ℕ) (g : List DetLetter) :
    let H := openMaskPermSheaf g (normSymPower (K := K) ι s)
    H.IsGeometricallyIrreducible ∧ H.IsPunctuallyPureOfWeight ι 0 ∧
      ∀ z, Module.finrank E (H.stalk z).carrier = s + 1 := by
  have hw : (normSymPower (K := K) ι s).IsPunctuallyPureOfWeight ι 0 :=
    (isPunctuallyPureOfWeight_legendreSymPower K 2 ι s).constantTwist_zero
      (norm_map_halfTwist_pow ι s)
  have hr : ∀ y, Module.finrank E ((normSymPower (K := K) ι s).stalk y).carrier = s + 1 :=
    fun y ↦ (finrank_stalk_constantTwist _ _ y).trans (finrank_stalk_legendreSymPower K 2 s y)
  exact ⟨isGeometricallyIrreducible_openMaskPermSheaf g
    (show (normSymPower (K := K) ι s).IsGeometricallyIrreducible from
      LegendreSymIrred.isGeometricallyIrreducible_legendreSymPower K 2 s),
    isPunctuallyPureOfWeight_openMaskPermSheaf g hw, finrank_stalk_openMaskPermSheaf g hr⟩

omit [Fintype K] [DecidableEq K] in
/-- Distinct symmetric powers stay geometrically distinct under words on either side
and under duality on the second side. -/
theorem legendreSymPower_word_not_iso_of_ne [Finite K] (hne : s ≠ t) (g h : List DetLetter) :
    let A := openMaskPermSheaf g (legendreSymPower K 2 s)
    let B := openMaskPermSheaf h (legendreSymPower K 2 t)
    let hB := isLisse_openMaskPermSheaf h (isLisse_legendreSymPower K 2 t)
    ¬ Nonempty (A.obj.carrier ≅ B.obj.carrier) ∧
      ¬ Nonempty (A.obj.carrier ≅ (B.dual hB).obj.carrier) := by
  have ha := finrank_stalk_openMaskPermSheaf g (finrank_stalk_legendreSymPower K 2 s)
  have hb := finrank_stalk_openMaskPermSheaf h (finrank_stalk_legendreSymPower K 2 t)
  have hl := isLisse_openMaskPermSheaf h (isLisse_legendreSymPower K 2 t)
  have hr := Nat.succ_ne_succ_iff.mpr hne
  exact ⟨not_geometric_iso_of_rank_ne ha hb hr, not_geometric_iso_of_rank_ne ha
    (fun x ↦ (finrankStalk_dual hl x).trans (hb x)) hr⟩

/-- Distinct normalized symmetric powers cancel after arbitrary masks and permutations on
either side. This also includes exponent zero and every odd field size. -/
theorem abs_npair_realTrace_word_normSymPower_le (ι : E →+* ℂ) (hne : s ≠ t)
    (g h : List DetLetter) :
    |npair (realTrace ι (openMaskPermSheaf g (normSymPower (K := K) ι s)))
      (realTrace ι (openMaskPermSheaf h (normSymPower ι t)))| ≤
        ((s : ℝ) + 1) * (t + 1) * Real.sqrt q / N := by
  obtain ⟨hf, wf, hr⟩ := word_data (K := K) ι s g
  obtain ⟨hg, wg, ht⟩ := word_data (K := K) ι t h
  simpa only [Nat.cast_add, Nat.cast_one] using abs_npair_realTrace_generated_le_of_rank_ne
    (generated_word_normSymPower (ψ := 1) ι s g) (generated_word_normSymPower (ψ := 1) ι t h)
    hf hg wf wg hr ht (Nat.succ_ne_succ_iff.mpr hne)

end GeneratedPairing

section Chains

open Matrix NecklaceMC FourierGeom QuadraticKummer

local notation "Y₀" => puncturedAffineLine K (insert 0 {1})

/-- The sheaves reached by the indicated Fourier partners, reading gaps from right to left.
The relation records neither rank bounds nor approximation estimates. -/
inductive ConferenceChain (ι : E →+* ℂ) {ψ : AddChar K E} (hψ : ψ ≠ 1)
    (F : WeilSheaf K 2 Y) : List (List DetLetter) → WeilSheaf K 2 Y → Prop
  | nil : ConferenceChain ι hψ F [] F
  | cons {gs : List (List DetLetter)} {g : List DetLetter} {H : WeilSheaf K 2 Y}
      {hl : (transportPunctures (punctures_eq K) (openMaskPermSheaf g H)).IsLisse}
      {P : LisseOnDenseOpen K 2} {out : WeilSheaf K 2 Y₀} {hout : out.IsLisse} :
      ConferenceChain ι hψ F gs H →
      (katzDatum (openMaskPermSheaf g H) hl).IsFourierPartner ψ P →
      (gmOpen K : Set _) ⊆ Set.range P.j.base →
      P.kummerTwist.IsFourierPartner ψ⁻¹ (puncturedDatum _ out hout) →
      ConferenceChain ι hψ F (g :: gs) (outputOnY ι hψ out)

/-- Each proper suffix ends at an input of rank at least two.
The last convolution may return rank one. -/
def AdmissibleRankChain (ι : E →+* ℂ) {ψ : AddChar K E} (hψ : ψ ≠ 1)
    (F : WeilSheaf K 2 Y) : List (List DetLetter) → Prop
  | [] => True
  | _ :: gs => AdmissibleRankChain ι hψ F gs ∧
      ∀ H, ConferenceChain ι hψ F gs H → ∀ a, 2 ≤ Module.finrank E (H.stalk a).carrier

variable {gs : List (List DetLetter)} {hψ : ψ ≠ 1} {v : Kˣ → ℝ} {ε : ℝ}

open LegendreSeedFlatLines in
private lemma generated_output (hf : Generated ψ s F) (ι : E →+* ℂ) (hψ : ψ ≠ 1)
    (hr : ∀ y, Module.finrank E (F.stalk y).carrier = r)
    {hl : (transportPunctures (punctures_eq K) F).IsLisse}
    {P : LisseOnDenseOpen K 2} {out : WeilSheaf K 2 Y₀} {hout : out.IsLisse}
    (hp : (katzDatum F hl).IsFourierPartner ψ P)
    (ho : (gmOpen K : Set _) ⊆ Set.range P.j.base)
    (hi : P.kummerTwist.IsFourierPartner ψ⁻¹ (puncturedDatum _ out hout)) :
    Generated ψ s (outputOnY ι hψ out) ∧ correctionRank P ≤ 2 * r ∧
      ∃ t ≤ 2 * r, ∀ y, Module.finrank E (out.stalk y).carrier = t := by
  suffices ∀ (T : Finset K) (e : punctures K = T) (hl' : (transportPunctures e F).IsLisse)
      (B : WeilSheaf K 2 (puncturedAffineLine K T)) (hB : B.IsLisse),
      (maskedDatum T ∅ (Finset.empty_subset _) _ hl').IsFourierPartner ψ P →
      P.kummerTwist.IsFourierPartner ψ⁻¹ (puncturedDatum _ B hB) →
      Generated ψ s (transportPunctures e.symm
        ((B.constantTwist (cyclotomicUnit K 2)).constantTwist (phaseUnit ι hψ))) ∧
      correctionRank P ≤ 2 * r ∧
        ∃ t ≤ 2 * r, ∀ y, Module.finrank E (B.stalk y).carrier = t from
    this _ (punctures_eq K) hl out hout hp hi
  rintro T rfl hl' B hB h₁ h₂
  have hm := hf.mask ∅ (Finset.empty_subset _)
  obtain ⟨_, _, i⟩ := hm.data hψ
  have hrm : ∀ z, Module.finrank E
      ((maskTwistOnPunctured _ ∅ (Finset.empty_subset _) F).stalk z).carrier = r :=
    fun z ↦ (finrank_stalk_maskTwistOnPunctured _ _ _ _ z).trans (hr z)
  have hb := bounds_of_regular hψ i.exp i.rank hrm h₁ ho h₂
  have hg := hm.conv h₁ ho h₂
  obtain ⟨_, t, ht, -⟩ := hg.rank_eulerChar hψ
  have he : ∀ y, Module.finrank E (B.stalk y).carrier = t :=
    fun y ↦ (finrank_stalk_constantTwist _ _ y).symm.trans (ht y)
  let a := LegendreIrred.minusOne K
  exact ⟨hg.twist _, hb.2.1, t, (he a).symm.trans_le (hb.2.2 a), he⟩

/-- Geometric sum of the one-step errors, with separate denominators for the boundary
point and the Fourier estimate. -/
def chainError (K : Type) [Field K] [Fintype K] [DecidableEq K] (m r : ℕ) : ℝ :=
  ((2 : ℝ) ^ m - 1) * r *
    (4 / Real.sqrt (Fintype.card K) + 2 / Real.sqrt (Fintype.card Kˣ))

omit [Fact (ringChar K ≠ 2)] in
private lemma chainError_nonneg (m r : ℕ) : 0 ≤ chainError K m r := by
  have : 0 ≤ (2 : ℝ) ^ m - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  unfold chainError
  positivity

omit [Fact (ringChar K ≠ 2)] in
private lemma chainError_step {m a b : ℕ} (ha : a ≤ 2 ^ m * r) (hb : b ≤ 2 * a) :
    ε + chainError K m r + 4 * a / Real.sqrt q + b / Real.sqrt N ≤
      ε + chainError K (m + 1) r := by
  have ha' : (a : ℝ) ≤ 2 ^ m * r := by exact_mod_cast ha
  have hb' : (b : ℝ) ≤ 2 * (2 ^ m * r) := by
    exact_mod_cast hb.trans (Nat.mul_le_mul_left 2 ha)
  calc
    _ ≤ ε + chainError K m r + 4 * (2 ^ m * r) / Real.sqrt q +
        2 * (2 ^ m * r) / Real.sqrt N := by gcongr
    _ = _ := by unfold chainError; rw [pow_succ]; ring

/-- Every presented chain has the estimate, even if some rank-one input has partners. -/
theorem ConferenceChain.stage (c : ConferenceChain ι hψ F gs G)
    (hq : Fintype.card K % 4 = 1) (hgs : ∀ g ∈ gs, IsMaskPermWord g)
    (hf : Generated ψ s F) (p : L2Stage ι F 0 r v ε) :
    Generated ψ s G ∧ ∃ t ≤ 2 ^ gs.length * r,
      L2Stage ι G 0 t (evalOpenPath K hq (chainPath gs) *ᵥ v)
        (ε + chainError K gs.length r) := by
  induction c with
  | nil => exact ⟨hf, r, by simp, by simpa [chainPath, evalOpenPath, chainError] using p⟩
  | @cons gs g H hl P out hout _ hp ho hi ih =>
    obtain ⟨hH, a, ha, pH⟩ := ih fun g' hg' ↦ hgs g' (List.mem_cons_of_mem _ hg')
    have w := pH.word hq g (hgs g List.mem_cons_self)
    obtain ⟨hG, hc, b, hb, hr⟩ := generated_output (hH.word g) ι hψ w.rank hp ho hi
    refine ⟨hG, b, ?_, ?_⟩
    · rw [List.length_cons, pow_succ', mul_assoc]
      exact hb.trans (Nat.mul_le_mul_left _ ha)
    rw [evalOpenPath_chainPath_cons, List.length_cons]
    exact (w.conf hq hψ hp hi hc
      (mcOutputOnY_of_presented ι w.pure w.geom hψ hout ⟨P, hp, hi⟩ hr)).mono
        (chainError_step ha hb)

/-- Each input of rank at least two has another step. -/
private lemma exists_conferenceChain (hq : Fintype.card K % 4 = 1) (hψ : ψ ≠ 1)
    (hf : Generated ψ s F) (p : L2Stage ι F 0 r v ε) (hgs : ∀ g ∈ gs, IsMaskPermWord g)
    (ha : AdmissibleRankChain ι hψ F gs) : ∃ G, ConferenceChain ι hψ F gs G := by
  induction gs with
  | nil => exact ⟨F, .nil⟩
  | cons g gs ih =>
    have htail := fun g' hg' ↦ hgs g' (List.mem_cons_of_mem g hg')
    obtain ⟨H, c⟩ := ih htail ha.1
    obtain ⟨hH, a, -, pH⟩ := c.stage hq htail hf p
    have h₂ : 2 ≤ a := (ha.2 H c (LegendreIrred.minusOne K)).trans_eq (pH.rank _)
    have w := pH.word hq g (hgs g List.mem_cons_self)
    obtain ⟨_, _, ⟨_, hp, hi⟩, -⟩ := exists_katzPartner_of_l2Stage w h₂ hψ
    obtain ⟨_, _, _, hp', ho, hi', -⟩ := (hH.word g).present ι hψ w.rank hp hi
    exact ⟨_, c.cons hp' ho hi'⟩

/-- A chain of length `m` has rank at most `2^m r`. The rank test is imposed only
before a convolution. The endpoint is one of the actual presented outputs. -/
theorem _root_.Paley.Arithmetic.AppendixAL2.L2Stage.chain_generated_of_rank_ge_two
    (p : L2Stage ι F 0 r v ε) (hq : Fintype.card K % 4 = 1) (hψ : ψ ≠ 1)
    (hf : Generated ψ s F) (hgs : ∀ g ∈ gs, IsMaskPermWord g)
    (ha : AdmissibleRankChain ι hψ F gs) :
    ∃ (G : WeilSheaf K 2 Y) (t : ℕ), ConferenceChain ι hψ F gs G ∧ Generated ψ s G ∧
      t ≤ 2 ^ gs.length * r ∧
      L2Stage ι G 0 t (evalOpenPath K hq (chainPath gs) *ᵥ v)
        (ε + chainError K gs.length r) := by
  obtain ⟨G, c⟩ := exists_conferenceChain hq hψ hf p hgs ha
  obtain ⟨hg, t, ht, pg⟩ := c.stage hq hgs hf p
  exact ⟨G, t, c, hg, ht, pg⟩

end Chains

section Columns

open Matrix AppendixAMellinStep

variable {Q : Matrix Kˣ Kˣ ℝ} {δ ε₀ : ℝ} {gs : List (List DetLetter)}

private lemma normBound_chainPath (gs : List (List DetLetter)) :
    openPathNormBound (chainPath gs) = 1 := by
  induction gs with
  | nil => simp [chainPath, openPathNormBound]
  | cons g gs ih =>
    have h := openPathNormBound_map_det g
    simp only [openPathNormBound, chainPath, List.map_cons, List.map_append, List.prod_cons,
      List.prod_append, openLetterNormBound] at h ih ⊢
    rw [h, ih, mul_one, one_mul]

/-- Trace bound for `m` steps from rank `r`, with `b` exceptional columns and Gram defect `δ`. -/
def chainTraceBound (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (m r b : ℕ) (δ ε₀ : ℝ) : ℝ :=
  (b + δ) / (Fintype.card Kˣ : ℝ) + ε₀ + (1 + ε₀) * (ε₀ + chainError K m r) +
    (2 : ℝ) ^ m * r * r * Real.sqrt (Fintype.card K) / Fintype.card Kˣ

/-- One presented chain per good column suffices. For a real initial trace only the
isomorphism with the initial sheaf must be excluded. -/
theorem abs_openPathNormTrace_of_conferenceChain (ι : E →+* ℂ)
    (hq : Fintype.card K % 4 = 1) (hψ : ψ ≠ 1) (hgs : ∀ g ∈ gs, IsMaskPermWord g)
    (hQ : GramDefect Q δ) (Bad : Finset Kˣ) (F : Kˣ → WeilSheaf K 2 Y) (r : ℕ)
    (hε : 0 ≤ ε₀) (hf : ∀ y ∉ Bad, ∃ s, Generated ψ s (F y))
    (pF : ∀ y ∉ Bad, L2Stage ι (F y) 0 r (prepCol Q y) ε₀)
    (hc : ∀ y, ∀ hy : y ∉ Bad, ∃ G, ConferenceChain ι hψ (F y) gs G ∧
      ¬ Nonempty (G.obj.carrier ≅ (F y).obj.carrier) ∧
      ((∀ x, (torusTrace ι (F y) x).im = 0) ∨
        ¬ Nonempty (G.obj.carrier ≅ ((F y).dual (pF y hy).lisse).obj.carrier))) :
    |openPathNormTrace K hq (chainPath gs)| ≤ chainTraceBound K gs.length r Bad.card δ ε₀ := by
  let β := (2 : ℝ) ^ gs.length * r * r * Real.sqrt q / N
  let ε₁ := ε₀ + chainError K gs.length r
  have hex : ∀ y, ∃ (G : WeilSheaf K 2 Y) (t : ℕ), y ∉ Bad →
      L2Stage ι G 0 t (evalOpenPath K hq (chainPath gs) *ᵥ prepCol Q y) ε₁ ∧
        |npair (realTrace ι (F y)) (realTrace ι G)| ≤ β := by
    intro y
    by_cases hy : y ∈ Bad
    · exact ⟨F y, 0, fun h ↦ absurd hy h⟩
    obtain ⟨s, hF⟩ := hf y hy
    obtain ⟨G, c, hne, hd⟩ := hc y hy
    have p := pF y hy
    obtain ⟨hG, t, ht, u⟩ := c.stage hq hgs hF p
    refine ⟨G, t, fun _ ↦ ⟨u, ?_⟩⟩
    rw [npair_comm]
    have ht' : (t : ℝ) ≤ 2 ^ gs.length * r := by exact_mod_cast ht
    refine le_trans (b := (t : ℝ) * r * Real.sqrt q / N) ?_ (by unfold β; gcongr)
    rcases hd with hre | hd
    · exact abs_npair_realTrace_le_of_real u.geom p.geom u.pure p.pure hne
        (fun x ↦ Or.inr (hre x))
        (eulerChar_tensor_dual_generated hG hF u.lisse p.lisse p.pure u.rank p.rank)
    exact abs_npair_realTrace_generated_le hG hF u.geom p.geom u.pure p.pure u.rank p.rank hne hd
  choose G t ht using hex
  have hε₁ : 0 ≤ ε₁ := add_nonneg hε (chainError_nonneg _ _)
  have hβ : 0 ≤ β := by unfold β; positivity
  have h := abs_openPathNormTrace_le_of_l2Stage_columns ι hq (chainPath gs) hQ Bad F G
    (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ r) t hε hε₁ hβ pF
    (fun y hy ↦ (ht y hy).1) (fun y hy ↦ (ht y hy).2)
  rw [normBound_chainPath, ← card_units_real hq] at h
  exact h.trans_eq (by unfold chainTraceBound β ε₁; ring)

/-- Rank tests on proper suffixes supply the chain. Only actual endpoints are tested
for geometric isomorphisms. -/
theorem abs_openPathNormTrace_chainPath_generated_le (ι : E →+* ℂ)
    (hq : Fintype.card K % 4 = 1) (hψ : ψ ≠ 1) (hgs : ∀ g ∈ gs, IsMaskPermWord g)
    (hQ : GramDefect Q δ) (Bad : Finset Kˣ) (F : Kˣ → WeilSheaf K 2 Y) (r : ℕ)
    (hε : 0 ≤ ε₀) (hf : ∀ y ∉ Bad, ∃ s, Generated ψ s (F y))
    (pF : ∀ y ∉ Bad, L2Stage ι (F y) 0 r (prepCol Q y) ε₀)
    (ha : ∀ y ∉ Bad, AdmissibleRankChain ι hψ (F y) gs)
    (hne : ∀ y, ∀ hy : y ∉ Bad, ∀ G, ConferenceChain ι hψ (F y) gs G →
      ¬ Nonempty (G.obj.carrier ≅ (F y).obj.carrier) ∧
      ¬ Nonempty (G.obj.carrier ≅ ((F y).dual (pF y hy).lisse).obj.carrier)) :
    |openPathNormTrace K hq (chainPath gs)| ≤ chainTraceBound K gs.length r Bad.card δ ε₀ := by
  refine abs_openPathNormTrace_of_conferenceChain ι hq hψ hgs hQ Bad F r hε hf pF fun y hy ↦ ?_
  obtain ⟨_, h⟩ := hf y hy
  obtain ⟨G, _, c, -⟩ :=
    (pF y hy).chain_generated_of_rank_ge_two hq hψ h hgs (ha y hy)
  exact ⟨G, c, (hne y hy G c).1, Or.inr (hne y hy G c).2⟩

/-- Every normalized symmetric power still has real torus trace after a word. -/
theorem torusTrace_word_normSymPower_im (ι : E →+* ℂ) (hq : Fintype.card K % 4 = 1)
    (s : ℕ) (g : List DetLetter) (x : Kˣ) :
    (torusTrace ι (openMaskPermSheaf g (normSymPower ι s)) x).im = 0 := by
  by_cases hx : (x : K) ∈ punctures K
  · rw [torusTrace_of_mem ι _ hx, Complex.zero_im]
  obtain ⟨a, b, e⟩ := symPowerTrace_word hq s (MellinMultConv.halfTwist K 2 ι ^ s) g
  rw [torusTrace_of_not_mem ι _ hx, normSymPower, e 1 one_ne_zero,
    map_traceFunction_openMaskSheaf hq, traceFunction_constantTwist, pow_one, map_mul,
    ← legendreBasePoint_eq hx, map_traceFunction_legendreSymPower_signed ι s (x : K),
    Units.val_pow_eq_pow_val, map_pow, MellinMultConv.map_halfTwist, ← Complex.ofReal_inv,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_im]

/-- A positive symmetric power has a step for every gap. Since the initial trace is
real, the only geometric exclusion is a return to the initial sheaf. -/
theorem abs_openPathNormTrace_gapConf_symPower_le (ι : E →+* ℂ)
    (hq : Fintype.card K % 4 = 1) (hψ : ψ ≠ 1) (hs : 1 ≤ s)
    (g : List DetLetter) (hg : IsMaskPermWord g)
    (hQ : GramDefect Q δ) (Bad : Finset Kˣ) (g₀ : Kˣ → List DetLetter)
    (hε : 0 ≤ ε₀) (hF : ∀ y ∉ Bad, torusL2
      (realTrace ι (openMaskPermSheaf (g₀ y) (normSymPower ι s)) - prepCol Q y) ≤ ε₀)
    (hne : ∀ y ∉ Bad, ∀ G,
      ConferenceChain ι hψ (openMaskPermSheaf (g₀ y) (normSymPower ι s)) [g] G →
      ¬ Nonempty (G.obj.carrier ≅ (openMaskPermSheaf (g₀ y) (normSymPower ι s)).obj.carrier)) :
    |openPathNormTrace K hq (chainPath [g])| ≤ chainTraceBound K 1 (s + 1) Bad.card δ ε₀ := by
  let F := fun y ↦ openMaskPermSheaf (g₀ y) (normSymPower (K := K) ι s)
  have hgs : ∀ a ∈ [g], IsMaskPermWord a := by simpa using hg
  have hf (y) : Generated ψ s (F y) := generated_word_normSymPower ι s (g₀ y)
  have pF : ∀ y ∉ Bad, L2Stage ι (F y) 0 (s + 1) (prepCol Q y) ε₀ := by
    intro y hy
    obtain ⟨hi, hw, hr⟩ := word_data (K := K) ι s (g₀ y)
    exact ⟨hi.1, hw, hi, hr, hF y hy⟩
  refine abs_openPathNormTrace_of_conferenceChain ι hq hψ hgs hQ Bad F (s + 1) hε
    (fun y _ ↦ ⟨s, hf y⟩) pF fun y hy ↦ ?_
  have ha : AdmissibleRankChain ι hψ (F y) [g] := by
    refine ⟨trivial, fun H c a ↦ ?_⟩
    cases c
    rw [(pF y hy).rank a]
    omega
  obtain ⟨G, c⟩ := exists_conferenceChain hq hψ (hf y) (pF y hy) hgs ha
  exact ⟨G, c, hne y hy G c, Or.inl (torusTrace_word_normSymPower_im ι hq s (g₀ y))⟩

/-- A change of rank at even one stalk rules out a return, without a separate
non-isomorphism assumption. -/
theorem abs_openPathNormTrace_gapConf_symPower_le_of_rank_ne (ι : E →+* ℂ)
    (hq : Fintype.card K % 4 = 1) (hψ : ψ ≠ 1) (hs : 1 ≤ s)
    (g : List DetLetter) (hg : IsMaskPermWord g)
    (hQ : GramDefect Q δ) (Bad : Finset Kˣ) (g₀ : Kˣ → List DetLetter)
    (hε : 0 ≤ ε₀) (hF : ∀ y ∉ Bad, torusL2
      (realTrace ι (openMaskPermSheaf (g₀ y) (normSymPower ι s)) - prepCol Q y) ≤ ε₀)
    (hr : ∀ y ∉ Bad, ∀ G,
      ConferenceChain ι hψ (openMaskPermSheaf (g₀ y) (normSymPower ι s)) [g] G →
      ∃ x, Module.finrank E (G.stalk x).carrier ≠ s + 1) :
    |openPathNormTrace K hq (chainPath [g])| ≤ chainTraceBound K 1 (s + 1) Bad.card δ ε₀ := by
  refine abs_openPathNormTrace_gapConf_symPower_le ι hq hψ hs g hg hQ Bad g₀ hε hF ?_
  rintro y hy G c ⟨e⟩
  obtain ⟨x, hx⟩ := hr y hy G c
  let z := (Y ↘ Spec (.of K)).geometricFiberPointOfFinitePoint x
  exact hx ((WeilCoefficients.linearEquivOfIso
    ((ProEtale.geometricStalkFunctor 2 z).mapIso e)).finrank_eq.trans
      ((word_data (K := K) ι s (g₀ y)).2.2 x))

omit [Fact (ringChar K ≠ 2)] in
/-- A uniform square root estimate when the initial column error is on the same scale.
For exact columns take `c = 0`. -/
theorem chainTraceBound_le_div_sqrt (hq : Fintype.card K % 4 = 1)
    (m r b : ℕ) (δ : ℝ) {c : ℝ} (hε : 0 ≤ ε₀) (he : ε₀ ≤ c / Real.sqrt q) :
    chainTraceBound K m r b δ ε₀ ≤
      (2 * (b + |δ|) + c + (1 + c) * (c + 7 * (2 ^ m - 1) * r) +
        2 * 2 ^ m * r * r) / Real.sqrt q := by
  have hq' := five_le_card hq
  have hN : 0 < N := card_units_real_pos
  have hs : 1 ≤ Real.sqrt q := Real.one_le_sqrt.mpr (by linarith)
  have hp : 0 < Real.sqrt q := zero_lt_one.trans_le hs
  have hc : ε₀ ≤ c :=
    (le_mul_of_one_le_right hε hs).trans ((le_div_iff₀ hp).mp he)
  have hratio : Real.sqrt q / N ≤ 2 / Real.sqrt q := by
    rw [div_le_div_iff₀ hN hp, Real.mul_self_sqrt (by positivity), card_units_real hq]
    linarith
  have hmain (a : ℝ) (ha : 0 ≤ a) : a * Real.sqrt q / N ≤ 2 * a / Real.sqrt q := by
    rw [mul_div_assoc, mul_comm 2 a, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hratio ha
  have hb : (b + δ) / N ≤ 2 * (b + |δ|) / Real.sqrt q := by
    refine le_trans ?_ (hmain _ (by positivity))
    exact div_le_div_of_nonneg_right ((add_le_add_right (le_abs_self δ) _).trans
      (le_mul_of_one_le_right (by positivity) hs)) hN.le
  have hpow : 0 ≤ (2 : ℝ) ^ m - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  have herr : chainError K m r ≤ 7 * (2 ^ m - 1) * r / Real.sqrt q := by
    unfold chainError
    refine (mul_le_mul_of_nonneg_left
      (add_le_add_right (AppendixAMellinMulti.two_div_sqrt_card_units_le hq)
        (4 / Real.sqrt q)) (by positivity : 0 ≤ ((2 : ℝ) ^ m - 1) * r)).trans_eq ?_
    ring
  have hlast := hmain (2 ^ m * r * r) (by positivity)
  unfold chainTraceBound
  rw [add_div (_ + c + _), add_div (_ + c), add_div (2 * _), mul_div_assoc (1 + c),
    add_div c, mul_assoc 2 (2 ^ m : ℝ), mul_assoc 2]
  exact add_le_add (add_le_add (add_le_add hb he)
    (mul_le_mul (add_le_add_right hc 1) (add_le_add he herr)
      (add_nonneg hε (chainError_nonneg _ _)) (by linarith))) hlast

end Columns

end Paley.Arithmetic.AppendixATameFourier
