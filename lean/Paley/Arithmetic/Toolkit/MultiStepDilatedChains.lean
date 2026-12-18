/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.Toolkit.DilatedLegendreChains
public import Paley.Arithmetic.Row5MellinCommutationCollapse
import all Paley.Arithmetic.Row5TwoUShiftedLegendre
import all Paley.Arithmetic.Toolkit.DilatedLegendreChains
import all Paley.Arithmetic.Toolkit.TameFourierLisseness
import all Paley.Arithmetic.Toolkit.SheafPairingAndChains
import all Paley.Arithmetic.NecklaceKatzSealing
import all Paley.Arithmetic.NecklaceLocalFourier
import all Paley.Arithmetic.NecklaceSealingComplete
import all Paley.Arithmetic.NecklaceMiddleConvStep
import all Paley.Arithmetic.FourierGeometricIrred
import all Paley.Arithmetic.MellinModTwoEuler
import all Paley.Arithmetic.LegendreSeedFlatLines
import all Paley.Arithmetic.Toolkit.SymOnePresentedPartner

/-!
# Conference chains with a moving puncture

The column parameter moves under the permutation part of a gap. On the smaller open
we keep a pair of expansions, one for the trace and one constant off the deleted points.
This allows the next Fourier transform to be presented on the full multiplicative group.
A proper suffix reaching rank below two is the only stopping case in the construction.

For the two three-cycles, reflection reduces the kernel to the inversion kernel with
one missing term. Commuting a Mellin letter through a conference step exchanges its
two indices and gives cancellation for every nonidentity middle permutation.
The separated witness retains a mask between the two Mellin letters.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.Arithmetic.AppendixAColumnL2

open AlgebraicGeometry CategoryTheory WeilSheaf FiniteField Matrix
open TameCurveBound LegendreSheaf LegendreSymPower QuadraticGauss QuadraticKummer
open AppendixAAdmissible AppendixASheaf AppendixAS3 AppendixAL2 AppendixATameFourier
open NecklaceMC NecklaceLocalFourier NecklaceSealing FourierGeom MellinModTwoEuler

local notation "E" => PadicAlgCl 2
variable {K : Type} [Field K] [Fintype K]
local notation "L" n:max => galoisExtension K n
local notation "q" => (Fintype.card K : ℝ)
local notation "N" => (Fintype.card Kˣ : ℝ)
local notation "U" => confTorusOp K
local notation "Q" => confTorusOp K * maskMat K true false * confTorusOp K
local notation "Y" => legendreBase K

attribute [local instance] extensionFintype extensionDecidableEq

section Expansions

variable {S : Finset K}

private def Uniform (S : Finset K) (f : Family K) : Prop :=
  ∃ (g : Family K) (a : ℕ → E), Reduction f g ∧
    ∀ n, n ≠ 0 → ∀ x, Good S x → g n x = a n

private lemma Uniform.one : Uniform S fun _ _ ↦ 1 :=
  ⟨_, fun _ ↦ 1, .one, fun _ _ _ _ ↦ rfl⟩

private lemma Uniform.sub {f g : Family K} (hf : Uniform S f) (hg : Uniform S g) :
    Uniform S fun n x ↦ f n x - g n x := by
  obtain ⟨_, a, h, e⟩ := hf
  obtain ⟨_, b, k, t⟩ := hg
  exact ⟨_, fun n ↦ a n - b n, h.sub k, fun n hn x hx ↦ by rw [e n hn x hx, t n hn x hx]⟩

private lemma Uniform.mul {f g : Family K} (hf : Uniform S f) (hg : Uniform S g) :
    Uniform S fun n x ↦ f n x * g n x := by
  obtain ⟨_, a, h, e⟩ := hf
  obtain ⟨_, b, k, t⟩ := hg
  exact ⟨_, fun n ↦ a n * b n, h.mul k, fun n hn x hx ↦ by rw [e n hn x hx, t n hn x hx]⟩

private lemma Uniform.scale {f : Family K} (hf : Uniform S f) {b : ℕ → E}
    (hb : Series ⊤ b) : Uniform S fun n x ↦ b n * f n x := by
  obtain ⟨_, a, h, e⟩ := hf
  exact ⟨_, fun n ↦ b n * a n, h.scale hb, fun n hn x hx ↦ by rw [e n hn x hx]⟩

private lemma Uniform.congr {f g : Family K} (hf : Uniform S f)
    (he : ∀ n, n ≠ 0 → ∀ x, f n x = g n x) : Uniform S g := by
  obtain ⟨g', a, h, e⟩ := hf
  exact ⟨g', a, h.congr he (fun _ _ _ ↦ rfl), e⟩

private lemma Uniform.patch {f g : Family K} (h : Uniform S f) {Z : Finset K}
    (hZ : Z ⊆ S) (hs : ∀ a, Series ⊤ fun n ↦ g n (algebraMap K (L n) a)) :
    Uniform S fun n x ↦ if ∃ a ∈ Z, x = algebraMap K (L n) a then g n x else f n x := by
  classical
  induction Z using Finset.induction_on with
  | empty => simpa using h
  | @insert a Z ha ih =>
    obtain ⟨ha', hz'⟩ := Finset.insert_subset_iff.mp hZ
    have u : Uniform S (NecklaceSealing.shift a) :=
      ⟨_, fun _ ↦ 1, reduction_shift a, fun _ _ _ hx ↦ sign_square _ (sub_ne_zero.mpr (hx a ha'))⟩
    have t := u.mul u
    have w := (t.mul (ih hz')).sub ((t.sub Uniform.one).scale (hs a))
    refine w.congr fun n _ x ↦ ?_
    by_cases hx : x = algebraMap K (L n) a
    · subst x
      simp [NecklaceSealing.shift, NecklaceSealing.sign_zero]
    have he : NecklaceSealing.shift a n x ^ 2 = 1 := sign_square _ (sub_ne_zero.mpr hx)
    simp [← pow_two, he, hx]

variable [Fact (ringChar K ≠ 2)] {ψ : AddChar K E}

private def Paired (F : WeilSheaf K 2 (puncturedAffineLine K S)) : Prop :=
  ∃ f : Family K, Uniform S f ∧ ∀ n, n ≠ 0 → ∀ y, F.traceFunction n y =
    f n (puncturedAffineLinePointsEquiv K S (L n) y).val

private lemma Paired.direct {F : WeilSheaf K 2 (puncturedAffineLine K S)} (h : Paired F)
    (hl : F.IsLisse) :
    Uniform S (puncturedDatum _ F hl).directImage.affineLineTraceFunction := by
  obtain ⟨_, hf, he⟩ := h
  let D := puncturedDatum _ F hl
  refine (hf.patch (g := D.directImage.affineLineTraceFunction) (Finset.Subset.refl _)
    (rational_series D.directImage)).congr fun n hn x ↦ ?_
  split
  · rfl
  next hx =>
    let y := (puncturedAffineLinePointsEquiv K S (L n)).symm
      ⟨x, fun a ha e ↦ hx ⟨a, ha, e⟩⟩
    have e := (direct_trace hl n y).trans (he n hn y)
    rw [show puncturedAffineLinePointsEquiv K _ _ y = _ from Equiv.apply_symm_apply _ _] at e
    exact e.symm

open MvPolynomial

omit [Fact (ringChar K ≠ 2)] in
private lemma Uniform.convolution {f : Family K} (h : Uniform S f) :
    Uniform S (conv f) := by
  obtain ⟨g, a, hr, ha⟩ := h
  let R : MvPolynomial (Option Unit) K := X none - X (some ())
  have e : kernel R f = conv f := by
    funext n x
    simp [kernel, R, consPoint, conv]
  refine ⟨_, fun n ↦ (∑ t, g n t) - a n, e ▸ hr.applyKernel R, fun n hn x hx ↦ ?_⟩
  rw [kernel_sq R g n x x (fun t ↦ by simp [R, consPoint, sub_eq_zero, eq_comm]), ha n hn x hx]

omit [Fact (ringChar K ≠ 2)] in
private lemma uniform_mult {Z : Finset K} (hz : Z ⊆ S) :
    Uniform S (mult Z) := by
  classical
  induction Z using Finset.induction_on with
  | empty => exact Uniform.one.congr fun _ _ _ ↦ by simp [mult]
  | @insert a Z ha ih =>
    obtain ⟨ha', hz'⟩ := Finset.insert_subset_iff.mp hz
    have h : Uniform S (NecklaceSealing.shift a) :=
      ⟨_, fun _ ↦ 1, reduction_shift a, fun _ _ _ hx ↦ sign_square _ (sub_ne_zero.mpr (hx a ha'))⟩
    exact (h.mul (ih hz')).congr fun _ _ _ ↦ by rw [mult, mult, Finset.prod_insert ha]

private lemma Paired.mask {F : WeilSheaf K 2 (puncturedAffineLine K S)} (h : Paired F)
    (Z : Finset K) (hz : Z ⊆ S) :
    Paired (maskTwistOnPunctured _ Z hz F) := by
  obtain ⟨_, hf, he⟩ := h
  refine ⟨_, (uniform_mult hz).mul hf, fun n hn y ↦ ?_⟩
  rw [maskTwistOnPunctured, KatzMC.traceFunction_kummerTwist, he n hn]
  exact congrArg (· * _) (QuadraticGauss.traceFunction_maskKummerOnPunctured_extension
    K 2 _ _ hz hn y)

private lemma Paired.twist {F : WeilSheaf K 2 (puncturedAffineLine K S)} (h : Paired F) (c : Eˣ) :
    Paired (F.constantTwist c) := by
  obtain ⟨_, hf, he⟩ := h
  exact ⟨_, hf.scale (Series.term 1 c.ne_zero trivial), fun n hn y ↦ by
    rw [traceFunction_constantTwist, he n hn, one_mul]⟩

private lemma Paired.middle {F G : WeilSheaf K 2 (puncturedAffineLine K S)}
    {hF : F.IsLisse} {hG : G.IsLisse}
    {P : LisseOnDenseOpen K 2} (h : Paired F)
    (hp : (puncturedDatum _ F hF).IsFourierPartner ψ P)
    (ho : (gmOpen K : Set _) ⊆ Set.range P.j.base)
    (hi : P.kummerTwist.IsFourierPartner ψ⁻¹ (puncturedDatum _ G hG)) :
    Paired G := by
  obtain ⟨_, hg, he⟩ := gauss_series ψ
  have hs : Series ⊤ fun n ↦ P.kummerTwist.directImage.affineLineTraceFunction n 0 := by
    simpa only [map_zero] using rational_series P.kummerTwist.directImage 0
  have hu := ((h.direct hF).convolution.scale hg).sub (Uniform.one.scale hs)
  refine ⟨_, hu, fun n hn y ↦ ?_⟩
  rw [← direct_trace hG, he n hn, mul_one,
    KatzMC.affineLineTraceFunction_middleConvolution_eq_sub hp hi hn,
    QuadraticGauss.fourierTransform_mul_quadraticChar_fourierTransform_galoisExtension Fact.out,
    gm_correction ho _ hn]
  rfl

/-! ## Chains with arbitrary changes of the three marks -/

private lemma Paired.regular {F : WeilSheaf K 2 (puncturedAffineLine K S)} (h : Paired F) :
    RegularExpansion S F := by
  obtain ⟨_, ⟨_, _, h, -⟩, he⟩ := h
  exact ⟨_, h.expansion, he⟩

omit [Fintype K] [Fact (ringChar K ≠ 2)] in
private lemma graph_pair [Finite K] {f g : Family K} (h : Reduction f g)
    (R : MvPolynomial (Option Unit) K) :
    ∃ f' g', Reduction f' g' ∧ ∀ n (x y : L n),
      (∀ t, aeval (consPoint x (fun _ ↦ t)) R = 0 ↔ t = y) →
      f' n x = f n y ∧ g' n x = g n y := by
  let := Fintype.ofFinite K
  refine ⟨_, _, (h.applyKernel 1).sub (h.applyKernel (R ^ 2)), fun n x y he ↦ ?_⟩
  have h1 (w : Family K) : kernel 1 w n x = ∑ t, w n t := by simp [kernel, signAt]
  rw [one_pow, h1, h1, kernel_sq R f n x y he,
    kernel_sq (R ^ 2) g n x y (fun t ↦ by rw [map_pow, sq_eq_zero_iff, he]),
    sub_sub_cancel, sub_sub_cancel]
  exact ⟨rfl, rfl⟩

private def PullsPair (φ : Y ⟶ Y) [φ.IsOver (Spec (.of K))] : Prop :=
  ∀ f g : Family K, Reduction f g → ∃ f' g', Reduction f' g' ∧ ∀ n z,
    f' n (baseCoord (L n) z) = f n (baseCoord (L n) (φ.mapFieldPoints (L n) z)) ∧
    g' n (baseCoord (L n) z) = g n (baseCoord (L n) (φ.mapFieldPoints (L n) z))

omit [Fact (ringChar K ≠ 2)] in
private lemma PullsPair.comp {φ τ : Y ⟶ Y} [φ.IsOver (Spec (.of K))]
    [τ.IsOver (Spec (.of K))] (h : PullsPair φ) (k : PullsPair τ) :
    PullsPair (φ ≫ τ) := by
  intro f g p
  obtain ⟨_, _, r, hr⟩ := k f g p
  obtain ⟨_, _, s, hs⟩ := h _ _ r
  refine ⟨_, _, s, fun n z ↦ ?_⟩
  have e : (φ ≫ τ).mapFieldPoints (L n) z =
      τ.mapFieldPoints (L n) (φ.mapFieldPoints (L n) z) := Subtype.ext (Category.assoc _ _ _).symm
  rw [e, (hs n z).1, (hs n z).2]
  exact hr _ _

omit [Fact (ringChar K ≠ 2)] in
private lemma pulls_perm (π : Equiv.Perm (Fin 3)) :
    PullsPair (mobiusPerm K π).asIso.hom := by
  have h : PullsPair (mobiusOneSub K) := by
    intro f g p
    obtain ⟨_, _, r, hr⟩ := graph_pair p (X (some ()) - (1 - X none))
    refine ⟨_, _, r, fun n z ↦ hr n _ _ fun t ↦ ?_⟩
    rw [baseCoord_mobiusOneSub, map_sub, aeval_X, map_sub, map_one, aeval_X, sub_eq_zero]
    rfl
  have k : PullsPair (mobiusInv K) := by
    intro f g p
    obtain ⟨_, _, r, hr⟩ := graph_pair p (X (some ()) * X none - 1)
    refine ⟨_, _, r, fun n z ↦ hr n _ _ fun t ↦ ?_⟩
    rw [baseCoord_mobiusInv, map_sub, map_mul, aeval_X, aeval_X, map_one, sub_eq_zero]
    change t * baseCoord (L n) z = 1 ↔ t = (baseCoord (L n) z)⁻¹
    rw [← one_div, eq_div_iff (show baseCoord (L n) z ≠ 0 from
      AppendixASymOne.coord_ne_zero z)]
  have hw (a : S3Word) [(wordAut K a).asIso.hom.IsOver (Spec (.of K))] :
      PullsPair (wordAut K a).asIso.hom := by
    cases a
    · intro f g p
      refine ⟨_, _, p, fun n z ↦ ?_⟩
      have e : (wordAut K .e).asIso.hom.mapFieldPoints (L n) z = z :=
        Subtype.ext (Category.comp_id _)
      rw [e]
      exact ⟨rfl, rfl⟩
    · exact h
    · exact k
    · change PullsPair (mobiusOneSub K ≫ mobiusInv K)
      exact h.comp k
    · change PullsPair (mobiusInv K ≫ mobiusOneSub K)
      exact k.comp h
    · change PullsPair ((mobiusInv K ≫ mobiusOneSub K) ≫ mobiusInv K)
      exact (k.comp h).comp k
  exact @hw (S3Word.equivPerm.symm π) (inferInstanceAs
    ((mobiusPerm K π).asIso.hom.IsOver (Spec (.of K))))

variable [DecidableEq K] (ι : E →+* ℂ)

private lemma paired_seed (y : Kˣ) : Paired (markedLegendreSheaf ι y) := by
  let F := (normSymPower (K := K) ι 1).constantTwist (columnSign y)
  let hl : F.IsLisse := isLisse_constantTwist.mpr (dilatedLegendreDatum ι y 1).lisse
  let D := puncturedDatum (punctures K) F hl
  have hu : UniformTrace F := ((uniform_sym 1).twist _).twist _
  obtain ⟨g, a, p, ha⟩ := hu.direct hl
  obtain ⟨f', g', r, hr⟩ := graph_pair p (X (some ()) - X none * C y.val⁻¹)
  have he (n : ℕ) (x : L n) := hr n x (x / algebraMap K _ y.val) (fun t ↦ by
    rw [map_sub, map_mul, aeval_X, aeval_X, aeval_C, map_inv₀, sub_eq_zero, div_eq_mul_inv]
    rfl)
  refine ⟨_, ⟨_, a, r, fun n hn x hx ↦ ?_⟩, fun n _ z ↦ ?_⟩
  · have hy : algebraMap K (L n) y.val ≠ 0 := (map_ne_zero _).mpr y.ne_zero
    rw [(he n x).2]
    apply ha n hn
    intro b hb
    rw [ne_eq, div_eq_iff hy]
    rw [mem_punctures_iff] at hb
    rcases hb with rfl | rfl
    · simpa using hx 0 (by simp)
    · simpa using hx y (by simp)
  · rw [markedLegendreSheaf, column_all, (he _ _).1]
    have hy : algebraMap K (L n) y.val ≠ 0 := (map_ne_zero _).mpr y.ne_zero
    symm
    exact (dilateDatum_trace y D n (_ / algebraMap K _ y.val)).symm.trans
      (by rw [mul_div_cancel₀ _ hy]; rfl)

end Expansions

variable [Fact (ringChar K ≠ 2)] [DecidableEq K] (ι : E →+* ℂ)

/-- Stalk and Euler data for a tame stage on a punctured line. -/
structure MovingProfile {S : Finset K} (F : WeilSheaf K 2 (puncturedAffineLine K S))
    (r : ℕ) : Prop where
  geom : F.IsGeometricallyIrreducible
  pure : F.IsPunctuallyPureOfWeight ι 0
  rank : ∀ z, Module.finrank E (F.stalk z).carrier = r
  euler : compactlySupportedEulerChar F = (1 - (S.card : ℤ)) * r

section Transport

local notation "A" s:max => puncturedAffineLine K s
local notation "j₀" => puncturedAffineLineIncl K (punctures K)
local notation "pt" => puncturedAffineLinePoint K (punctures K)

omit [Fintype K] [Fact (ringChar K ≠ 2)] in
private lemma mark_inclusion [Finite K] (a : K) (ha : a ∉ punctures K) :
    ∃ j : A ({0, 1, a} : Finset K) ⟶ Y, IsOpenImmersion j ∧ j.IsOver (Spec (.of K)) ∧
      j ≫ j₀ = puncturedAffineLineIncl K {0, 1, a} ∧
      Set.range j = ({(pt a ha).val default} : Set Y)ᶜ := by
  rw [show ({0, 1, a} : Finset K) = insert a (punctures K) by
    ext; simp [punctures]; tauto]
  obtain ⟨j, i, hj, _, ho, hov, _, _, hi⟩ := exists_puncturedAffineLine_insert K ha
  refine ⟨j, ho, hov, hj, ?_⟩
  have hn : (pt a ha).val default ∉ Set.range j := by
    rintro ⟨z, hz⟩
    have hm : ((j₀).mapFieldPoints (L 1) (pt a ha)).val default ∈
        puncturedAffineLineOpen K (insert a (punctures K)) := by
      change j₀ ((pt a ha).val default) ∈ _
      rw [← hz, ← Scheme.Hom.comp_apply, hj]
      exact (range_puncturedAffineLineIncl K _).le (Set.mem_range_self z)
    exact (mem_puncturedAffineLineOpen_iff _ _ _ _).mp hm a (by simp)
      (fieldPointsEquiv_puncturedAffineLinePoint _ _ _ _)
  have hm : (pt a ha).val default ∈ Set.range i := by rw [hi]; exact hn
  obtain ⟨x, hx⟩ := hm
  have e : Set.range i = {(pt a ha).val default} := by
    rw [← hx]
    ext z
    exact ⟨fun ⟨y, hy⟩ ↦ hy.symm.trans (congrArg i (Subsingleton.elim y x)),
      fun h ↦ ⟨x, (Set.mem_singleton_iff.mp h).symm⟩⟩
  rw [← e, hi, compl_compl]

omit [Fintype K] [Fact (ringChar K ≠ 2)] in
/-- The inverse Möbius map restricts to an isomorphism of the two moving opens.
The commuting diagram specifies the map on all extension points. -/
theorem movingPermIso [Finite K] (π : Equiv.Perm (Fin 3)) {a b : K}
    (ha : a ∉ punctures K) (hb : b ∉ punctures K)
    (hab : Spectral.pgl2Act (Quartet.permPGL π) (some a) = some b) :
    ∃ (e : A ({0, 1, b} : Finset K) ≅ A ({0, 1, a} : Finset K))
      (i : A ({0, 1, b} : Finset K) ⟶ Y) (j : A ({0, 1, a} : Finset K) ⟶ Y),
      e.hom.IsOver (Spec (.of K)) ∧ i.IsOver (Spec (.of K)) ∧ j.IsOver (Spec (.of K)) ∧
      i ≫ j₀ = puncturedAffineLineIncl K {0, 1, b} ∧
      j ≫ j₀ = puncturedAffineLineIncl K {0, 1, a} ∧
      e.hom ≫ j = i ≫ (mobiusPerm K π⁻¹).asIso.hom := by
  obtain ⟨i, hi, oi, ci, ri⟩ := mark_inclusion b hb
  obtain ⟨j, hj, oj, cj, rj⟩ := mark_inclusion a ha
  let f := (mobiusPerm K π⁻¹).asIso.hom
  have hf : Function.Bijective f := f.homeomorph.bijective
  have hp : f ((pt b hb).val default) = (pt a ha).val default :=
    congrArg (fun t : Spec (.of (L 1)) ⟶ Y ↦ t default)
      (movesAs_mobiusPerm π⁻¹ b hb a ha ((pgl2Act_permPGL_inv_iff π _ _).mpr hab))
  have hr : Set.range (i ≫ f) = Set.range j := by
    change Set.range (f ∘ i) = _
    rw [Set.range_comp, ri, rj, Set.image_compl_eq hf, Set.image_singleton, hp]
  let e := IsOpenImmersion.isoOfRangeEq _ _ hr
  have he : e.hom ≫ j = i ≫ f := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  refine ⟨e, i, j, ⟨?_⟩, oi, oj, ci, cj, he⟩
  rw [← comp_over j (Spec (.of K)), ← Category.assoc, he, comp_over]

omit [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)] in
private lemma coord_incl {S : Finset K} {i : A S ⟶ Y} [i.IsOver (Spec (.of K))]
    (ci : i ≫ j₀ = puncturedAffineLineIncl K S) (M : Type) [Field M] [Algebra K M]
    (z : (A S ↘ Spec (.of K)).fieldPoints M) :
    baseCoord M (i.mapFieldPoints M z) = (puncturedAffineLinePointsEquiv K S M z).val := by
  exact congrArg (AffineSpace.fieldPointsEquiv K M)
    (show (j₀).mapFieldPoints M (i.mapFieldPoints M z) =
      (puncturedAffineLineIncl K S).mapFieldPoints M z from
        Subtype.ext ((Category.assoc _ _ _).trans (congrArg (z.val ≫ ·) ci)))

local notation "T" a:max => ({0, 1, a} : Finset K)
local notation "X" a:max => puncturedAffineLine K (T a)

omit [Fintype K] [Fact (ringChar K ≠ 2)] in
private lemma card_marks {a : K} (ha : a ∉ punctures K) : (T a).card = 3 := by
  obtain ⟨h, k⟩ := (not_mem_punctures_iff _).mp ha
  simp [Finset.card_insert_of_notMem, h.symm, k.symm]

variable {ι} {a b : K} {r : ℕ}

private lemma permuted {F : WeilSheaf K 2 (X a)} (π : Equiv.Perm (Fin 3)) (ha : a ∉ punctures K)
    (hb : b ∉ punctures K) (hab : Spectral.pgl2Act (Quartet.permPGL π) (some a) = some b)
    (p : MovingProfile ι F r) (u : Paired F) :
    ∃ G : WeilSheaf K 2 (X b), MovingProfile ι G r ∧ Paired G ∧
      ∀ x : Kˣ, (x : K) ≠ 1 →
        movingTrace ι G x = (permTorusMat K π *ᵥ movingTrace ι F) x := by
  obtain ⟨e, i, j, oe, oi, oj, ci, cj, ce⟩ := movingPermIso π ha hb hab
  let G := (upperStar e.hom).obj F
  let φ := (mobiusPerm K π⁻¹).asIso.hom
  have hc (n : ℕ) (z : (X b ↘ Spec (.of K)).fieldPoints (L n)) :
      baseCoord (L n) (φ.mapFieldPoints _ (i.mapFieldPoints _ z)) =
        (puncturedAffineLinePointsEquiv K _ _ (e.hom.mapFieldPoints _ z)).val := by
    rw [← coord_incl cj]
    exact congrArg (baseCoord (L n)) (Subtype.ext (by
      simp only [Scheme.Hom.mapFieldPoints_coe, Category.assoc, ce, φ]))
  refine ⟨G, ⟨isGeometricallyIrreducible_upperStar_of_inv e.hom e.inv e.hom_inv_id
    e.inv_hom_id p.geom, p.pure.upperStar _, finrank_stalk_upperStar_of_const _ p.rank,
    ?_⟩, ?_, ?_⟩
  · exact (compactlySupportedEulerChar_upperStar_of_isIso e.hom F).trans
      (p.euler.trans (by rw [card_marks ha, card_marks hb]))
  · obtain ⟨f, ⟨g, c, h, hconst⟩, hf⟩ := u
    obtain ⟨f', g', h', he⟩ := pulls_perm π⁻¹ f g h
    have hv (n : ℕ) (z : (X b ↘ Spec (.of K)).fieldPoints (L n)) := he n (i.mapFieldPoints _ z)
    simp_rw [coord_incl ci, show (mobiusPerm K π⁻¹).asIso.hom = φ from rfl, hc] at hv
    refine ⟨_, ⟨_, c, h', fun n hn x hx ↦ ?_⟩, fun n hn z ↦ ?_⟩
    · let z := (puncturedAffineLinePointsEquiv K (T b) (L n)).symm ⟨x, hx⟩
      have ht := (hv n z).2
      rw [show puncturedAffineLinePointsEquiv K _ _ z = _ from Equiv.apply_symm_apply _ _] at ht
      exact ht.trans (hconst n hn _ (puncturedAffineLinePointsEquiv K _ _ _).property)
    · unfold G
      rw [traceFunction_upperStar, hf n hn, (hv n z).1]
  · intro x hx
    have hx' := not_mem_punctures_of_ne_one hx
    obtain ⟨y, hy, he⟩ := exists_pgl2Act_some π⁻¹ hx'
    have hxy := (pgl2Act_permPGL_inv_iff π _ _).mp he
    rw [mulVec, dotProduct, Finset.sum_eq_single (torusUnit hy) (fun z _ hz ↦ ?_) (by simp),
      permTorusMat_apply, torusUnit_val, ite_eq_left hxy, one_mul]
    · have hyb : (x : K) = b ↔ y = a := by
        rw [← Option.some_inj, ← hxy, ← hab, (Spectral.pgl2Act_bijective _).injective.eq_iff,
          Option.some_inj]
      by_cases h : (x : K) = b
      · simp [movingTrace, h_raw, h, (hyb.mp h), torusUnit_val]
      have h1 : (x : K) ∉ T b := by simp [hx, h]
      have h2 : y ∉ T a := by
        obtain ⟨hy₀, hy₁⟩ := (not_mem_punctures_iff _).mp hy
        simp [hy₀, hy₁, mt hyb.mpr h]
      let z := puncturedAffineLinePoint K (T b) x h1
      have hz : i.mapFieldPoints (L 1) z = pt x hx' := by
        apply baseCoord_injective
        rw [coord_incl ci, baseCoord_puncturedAffineLinePoint]
        exact fieldPointsEquiv_puncturedAffineLinePoint _ _ _ _
      have ht : e.hom.mapFieldPoints (L 1) z = puncturedAffineLinePoint K (T a) y h2 := by
        apply (puncturedAffineLinePointsEquiv K _ _).injective
        apply Subtype.ext
        rw [← hc, hz, mobiusPerm_mapFieldPoints π⁻¹ _ hx' _ hy he,
          baseCoord_puncturedAffineLinePoint]
        exact (fieldPointsEquiv_puncturedAffineLinePoint _ _ _ _).symm
      unfold G
      rw [movingTrace, movingTrace, h_raw, h_raw, dite_eq_left h1,
        dite_eq_left (show (torusUnit hy : K) ∉ T a from h2), traceFunction_upperStar]
      exact congrArg (fun v ↦ (1 * ι (F.traceFunction 1 v)).re) ht
    · have hn : Spectral.pgl2Act (Quartet.permPGL π) (some (z : K)) ≠ some (x : K) :=
        fun e ↦ hz (Units.ext (Option.some_inj.mp
          ((Spectral.pgl2Act_bijective _).injective (e.trans hxy.symm))))
      simp [permTorusMat_apply, hn]

omit [Fact (ringChar K ≠ 2)] in
private lemma gap_one (hq : Fintype.card K % 4 = 1) {v : Kˣ → ℝ} (hv : v 1 = 0)
    {g : List DetLetter} (hg : IsMaskPermWord g) :
    (evalOpenPath K hq (g.map .det) *ᵥ v) 1 = 0 := by
  induction g with
  | nil => simpa [evalOpenPath] using hv
  | cons l g ih =>
    have h := ih fun m hm ↦ hg m (List.mem_cons_of_mem _ hm)
    rw [List.map_cons, evalOpenPath, ← mulVec_mulVec]
    cases l with
    | confStep => exact absurd rfl (hg _ List.mem_cons_self)
    | mask c d => simp [evalOpenLetter, evalDetLetter, maskMat, mulVec_diagonal, h]
    | perm π =>
      apply Finset.sum_eq_zero
      intro z _
      by_cases hz : z = 1
      · exact mul_eq_zero_of_right _ (hz.symm ▸ h)
      have ht := not_isMark_some (not_mem_punctures_of_ne_one
        (show (z : K) ≠ 1 from fun e ↦ hz (Units.ext e)))
      have hn : Spectral.pgl2Act (Quartet.permPGL π) (some (z : K)) ≠ some 1 :=
        fun e ↦ ht ((isMark_pgl2Act_iff π _).mp ⟨2, e⟩)
      simp [evalOpenLetter, evalDetLetter, permTorusMat_apply, hn]

omit [Fact (ringChar K ≠ 2)] in
private lemma gap_row (hq : Fintype.card K % 4 = 1) {g : List DetLetter}
    (hg : IsMaskPermWord g) :
    ∃ c d, RowForm (evalOpenPath K hq (g.map .det)) (AppendixAMellinMulti.gapPerm g) c d := by
  induction g with
  | nil => exact ⟨_, _, rowForm_one⟩
  | cons l g ih =>
    obtain ⟨_, _, h⟩ := ih fun m hm ↦ hg m (List.mem_cons_of_mem _ hm)
    rw [List.map_cons, evalOpenPath]
    cases l with
    | confStep => exact absurd rfl (hg _ List.mem_cons_self)
    | mask c d =>
      obtain ⟨_, _, hv⟩ := rowForm_mul hq (rowForm_maskMat c d) h
      rw [one_mul] at hv
      exact ⟨_, _, hv⟩
    | perm π => exact rowForm_mul hq (rowForm_permTorusMat π) h

private lemma gap_data {F : WeilSheaf K 2 (X a)} (hq : Fintype.card K % 4 = 1)
    (ha : a ∉ punctures K)
    (p : MovingProfile ι F r) (u : Paired F) {g : List DetLetter} (hg : IsMaskPermWord g) :
    ∃ (b : K) (G : WeilSheaf K 2 (X b)), b ∉ punctures K ∧
      Spectral.pgl2Act (Quartet.permPGL (AppendixAMellinMulti.gapPerm g)) (some a) = some b ∧
      MovingProfile ι G r ∧ Paired G ∧
      movingTrace ι G = evalOpenPath K hq (g.map .det) *ᵥ movingTrace ι F := by
  let π := AppendixAMellinMulti.gapPerm g
  obtain ⟨c, d, hm⟩ := gap_row hq hg
  obtain ⟨b, hb, hab⟩ := exists_pgl2Act_some π ha
  obtain ⟨H, v, w, he⟩ := permuted π ha hb hab p u
  have hs : maskSet c d ⊆ T b := (maskSet_subset c d).trans (by simp [punctures])
  refine ⟨b, _, hb, hab, ⟨isGeometricallyIrreducible_maskTwistOnPunctured _ _ hs v.geom,
    isPunctuallyPureOfWeight_maskTwistOnPunctured _ _ hs v.pure,
    fun z ↦ (finrank_stalk_maskTwistOnPunctured _ _ hs H z).trans (v.rank z),
    (w.regular.masked hs).2.trans v.euler⟩, w.mask _ hs, ?_⟩
  funext x
  by_cases hx : (x : K) = 1
  · rw [show x = 1 from Units.ext hx, gap_one hq (by simp [movingTrace, h_raw]) hg]
    simp [movingTrace, h_raw]
  have ht : movingTrace ι (maskTwistOnPunctured _ _ hs H) x =
      maskVal K c d x * movingTrace ι H x := by
    rw [show maskVal K c d x = mask (maskSet c d) (x : K) from
      (prod_maskSet_eq_maskVal hq c d x).symm]
    simp only [movingTrace, h_raw]
    split_ifs <;> simp [map_traceFunction_maskTwistOnPunctured]
  rw [ht, he x hx, mulVec, mulVec, dotProduct, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ ↦ by rw [hm x y hx, mul_assoc]

end Transport

section Convolution

variable {ψ : AddChar K E} {B : Finset K}
local notation "Z" => insert (0 : K) B

/-- Normalize the inverse partner and absorb the Gauss phase. -/
def movingOutput (hψ : ψ ≠ 1) {S : Finset K} (G : WeilSheaf K 2 (puncturedAffineLine K S)) :=
  (G.constantTwist (cyclotomicUnit K 2)).constantTwist (phaseUnit ι hψ)

/-- The partners used at a step. The empty twist lets the step use the general
conference estimate after all masks and permutations have already acted. -/
structure MovingStep (hψ : ψ ≠ 1) (B : Finset K) (r t R : ℕ) where
  input : WeilSheaf K 2 (puncturedAffineLine K (insert 0 B))
  profile : MovingProfile ι input r
  forward : LisseOnDenseOpen K 2
  raw : WeilSheaf K 2 (puncturedAffineLine K (insert 0 B))
  lisse : raw.IsLisse
  ft : (maskedDatum _ ∅ (Finset.empty_subset _) input profile.geom.1).IsFourierPartner ψ forward
  full : (gmOpen K : Set _) ⊆ Set.range forward.j.base
  inv : forward.kummerTwist.IsFourierPartner ψ⁻¹ (puncturedDatum _ raw lisse)
  bound : r ≤ R
  correction : correctionRank forward ≤ 2 * R
  output : MovingProfile ι (movingOutput ι hψ raw) t

variable {ι} {r t R : ℕ} {hψ : ψ ≠ 1}

/-- Comparison with the full normalized trace, before zero extension. -/
theorem MovingStep.full_error (s : MovingStep ι hψ B r t R) (hq : Fintype.card K % 4 = 1) :
    torusL2 (U *ᵥ movingTrace ι s.input - fun x : Kˣ ↦
      h_mc ι ψ (puncturedDatum _ s.raw s.lisse) x) ≤
        (B.card + 3 : ℝ) * R / Real.sqrt q := by
  obtain ⟨z, hz⟩ := (puncturedAffineLine K (Z) ↘ Spec (.of K)).exists_mem_finitePoints
  apply torusL2_le_of_abs_le
  intro x
  change |∑ y : Kˣ, U x y * h_raw ι s.input y -
    h_mc ι ψ (puncturedDatum _ s.raw s.lisse) x| ≤ _
  rw [sum_confTorusOp_h_raw hq (Finset.mem_insert_self 0 B)]
  have h := regular_step_bound_of_partners (z := 1) hψ s.profile.pure s.ft s.inv
    ((s.profile.rank ⟨z, hz⟩).le.trans s.bound) s.correction (by simp) x
  simpa [mask] using h

/-- Cost of a conference step with a zero-extended output. -/
def movingStepError (K : Type) [Field K] [Fintype K] [DecidableEq K] (b R t : ℕ) : ℝ :=
  (b + 3 : ℝ) * R / Real.sqrt (Fintype.card K) +
    Real.sqrt b * t / Real.sqrt (Fintype.card Kˣ)

theorem MovingStep.error (s : MovingStep ι hψ B r t R) (hq : Fintype.card K % 4 = 1) :
    torusL2 (movingTrace ι (movingOutput ι hψ s.raw) - U *ᵥ movingTrace ι s.input) ≤
      movingStepError K B.card R t := by
  let W := puncturedDatum _ s.raw s.lisse
  let M := B.preimage (fun x : Kˣ ↦ x.val) (Units.val_injective.injOn)
  have hm : M.card ≤ B.card := by
    classical
    unfold M
    rw [Finset.card_preimage]
    exact Finset.card_filter_le _ _
  have hg := isGeometricallyIrreducible_maskTwistOnPunctured _ ∅ (Finset.empty_subset _)
    s.profile.geom
  have hw := isPunctuallyPureOfWeight_maskTwistOnPunctured _ ∅ (Finset.empty_subset _)
    s.profile.pure
  have hn := normalized_pure (D := maskedDatum _ ∅ (Finset.empty_subset _)
    s.input s.profile.geom.1) ι hψ hg hw s.ft s.inv
  obtain ⟨z, hz⟩ := (puncturedAffineLine K (Z) ↘ Spec (.of K)).exists_mem_finitePoints
  refine (torusL2_restore_sub_le M (s := fun x : Kˣ ↦ h_mc ι ψ W x)
    (s' := movingTrace ι (movingOutput ι hψ s.raw)) (v := U *ᵥ movingTrace ι s.input)
    (Nat.cast_nonneg t) ?_ ?_).trans (add_le_add ?_ ?_)
  · intro x hx
    have hx' : (x : K) ∉ Z := by simpa [M] using hx
    rw [movingTrace, movingOutput, h_mc_eq_normalize, h_raw, dite_eq_left hx',
      traceFunction_constantTwist, pow_one, map_mul, map_phaseUnit,
      ← lineValue_puncturedDatum (s.lisse.constantTwist (b := cyclotomicUnit K 2)) _ hx']
    simp only [one_mul]
    rfl
  · intro x hx
    have hx' : (x : K) ∈ Z := Finset.mem_insert_of_mem (Finset.mem_preimage.mp hx)
    rw [movingTrace, h_raw, dite_eq_right (not_not.mpr hx'), zero_sub, abs_neg]
    exact (abs_h_mc_le hψ hn ⟨z, hz⟩ x).trans_eq (congrArg Nat.cast
      ((finrank_stalk_constantTwist (s.raw.constantTwist (cyclotomicUnit K 2))
        (phaseUnit ι hψ) ⟨z, hz⟩).symm.trans
        (s.output.rank ⟨z, hz⟩)))
  · rw [torusL2_sub_comm]
    exact s.full_error hq
  · gcongr

private lemma paired_partner {S : Finset K} {F : WeilSheaf K 2 (puncturedAffineLine K S)}
    (hψ : ψ ≠ 1) (p : MovingProfile ι F r) (u : Paired F) (hr : 2 ≤ r) (hs : S.card = 3) :
    ∃ (P : LisseOnDenseOpen K 2) (G : WeilSheaf K 2 (puncturedAffineLine K S)) (hG : G.IsLisse)
      (t : ℕ), (puncturedDatum S F p.geom.1).IsFourierPartner ψ P ∧
      (gmOpen K : Set _) ⊆ Set.range P.j.base ∧
      P.kummerTwist.IsFourierPartner ψ⁻¹ (puncturedDatum S G hG) ∧
      t + correctionRank P ≤ 3 * r ∧ MovingProfile ι (movingOutput ι hψ G) t ∧
      Paired (movingOutput ι hψ G) := by
  let D := puncturedDatum S F p.geom.1
  obtain ⟨z, hz⟩ := (puncturedAffineLine K S ↘ Spec (.of K)).exists_mem_finitePoints
  let v := (⟨z, hz⟩ : (puncturedAffineLine K S).finitePoints)
  have hl := hr.trans_eq (p.rank v).symm
  obtain ⟨R, _, hp, -⟩ := exists_middleConvolution_geometricallyIrreducible
    (D := D) hψ p.geom hl p.pure
  obtain ⟨a, ha⟩ := (R.U ↘ Spec (.of K)).exists_mem_finitePoints
  obtain ⟨_, _, red, hred⟩ := u.direct p.geom.1
  obtain ⟨P, ho, ⟨e⟩⟩ := exists_presentation_of_full_rank R (gmOpen K) ⟨a, ha⟩
    (fun x hx ↦ full_of_flat hp (red.flat hψ _ hred) x hx _)
  have hq := change_partner hp e
  obtain ⟨W, hi⟩ := exists_inverseFourierPartner_of_two_le_finrank (D := D)
    hψ p.geom hl p.pure hq
  obtain ⟨G, hG, hI⟩ := exists_punctured_partner hi S
    (NecklaceSealingComplete.full_output hψ u.regular hq hi ho)
  let t := Module.finrank E (G.stalk v).carrier
  have hb (w : (puncturedAffineLine K S).finitePoints) :
      Module.finrank E (G.stalk w).carrier + correctionRank P =
        r + Module.finrank E (P.directImage.stalk (affineLine.origin K)).carrier := by
    rw [correctionRank_eq_finrank_origin ho, ← p.rank w]
    exact NecklaceSealing.rank_open u.regular hψ hq hI ho w
  have hm : KatzMC.IsMiddleConvolutionPartner ψ D (puncturedDatum S G hG) := ⟨P, hq, hI⟩
  refine ⟨P, G, hG, t, hq, ho, hI, ?_, ⟨(isGeometricallyIrreducible_middleConvolution
    (D := D) hψ p.geom hm).2, ?_, ?_, ?_⟩, ((u.middle hq ho hI).twist _).twist _⟩
  · have he := compactlySupportedEulerChar_puncturedAffineLine F
    change _ = compactlySupportedEulerChar D.directImage - _ at he
    rw [p.euler, hs, eulerChar_directImage_fourierPartner hq] at he
    have hn : 0 ≤ ∑ a ∈ S,
        (rationalStalkRank ((lowerStar (puncturedAffineLineIncl K S)).obj F) a : ℤ) :=
      Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    unfold t
    rw [hb]
    norm_num at he
    omega
  · have hw := normalized_pure (D := D) ι hψ p.geom p.pure hq hI
    have ht := hw.constantTwist (b := phaseUnit ι hψ) (c := 0) (by
      rw [norm_map_phaseUnit, Real.logb_one, mul_zero])
    rw [add_zero] at ht
    exact ht
  · intro w
    rw [movingOutput, finrank_stalk_constantTwist, finrank_stalk_constantTwist]
    exact Nat.add_right_cancel ((hb w).trans (hb v).symm)
  · exact (TameEulerChar.eulerChar_constantTwist (G.constantTwist (cyclotomicUnit K 2))
      (phaseUnit ι hψ)).trans ((TameEulerChar.eulerChar_constantTwist G _).trans
        (propagate_euler u.regular hψ hq hI ho v (by rw [p.rank, p.euler])))

private lemma extend_gap (hq : Fintype.card K % 4 = 1) (hψ : ψ ≠ 1)
    {a : K} (ha : a ∉ punctures K) {F : WeilSheaf K 2 (puncturedAffineLine K {0, 1, a})}
    (p : MovingProfile ι F r) (u : Paired F) (hr : 2 ≤ r)
    {g : List DetLetter} (hg : IsMaskPermWord g) :
    ∃ (b : K) (t : ℕ) (s : MovingStep ι hψ {1, b} r t ((3 * r + 1) / 2)),
      b ∉ punctures K ∧ t + correctionRank s.forward ≤ 3 * r ∧
      Spectral.pgl2Act (Quartet.permPGL (AppendixAMellinMulti.gapPerm g)) (some a) = some b ∧
      movingTrace ι s.input = evalOpenPath K hq (g.map .det) *ᵥ movingTrace ι F ∧
      Paired (movingOutput ι hψ s.raw) := by
  obtain ⟨b, H, hb, hab, v, w, he⟩ := gap_data hq ha p u hg
  have hm : ∅ ⊆ ({0, 1, b} : Finset K) := Finset.empty_subset _
  have k : MovingProfile ι (maskTwistOnPunctured _ _ hm H) r :=
    ⟨isGeometricallyIrreducible_maskTwistOnPunctured _ _ hm v.geom,
      isPunctuallyPureOfWeight_maskTwistOnPunctured _ _ hm v.pure,
      fun z ↦ (finrank_stalk_maskTwistOnPunctured _ _ hm H z).trans (v.rank z),
      (w.regular.masked hm).2.trans v.euler⟩
  obtain ⟨P, G, hl, t, hp, ho, hi, ht, pg, ug⟩ :=
    paired_partner hψ k (w.mask _ hm) hr (card_marks hb)
  exact ⟨b, t, ⟨H, v, P, G, hl, hp, ho, hi, by omega, by omega, pg⟩, hb, ht, hab, he, ug⟩

end Convolution

section Chains

variable {ψ : AddChar K E}

/-- The suffix acts first. Each transition identifies the gap trace exactly and
records the Fourier partners, the punctures, the new rank and the accumulated cost.
The initial open may be any punctured line contained in the domain of the datum. -/
inductive MovingConferenceChain (ι : E →+* ℂ) (hq : Fintype.card K % 4 = 1)
    {ψ : AddChar K E} (hψ : ψ ≠ 1) (D : LisseOnDenseOpen K 2) (S₀ : Finset K)
    (h₀ : Set.range (puncturedAffineLineIncl K S₀) ⊆ Set.range D.j) (r₀ : ℕ) :
    List (List DetLetter) → (S : Finset K) → WeilSheaf K 2 (puncturedAffineLine K S) →
      ℕ → ℝ → Prop
  | nil : MovingProfile ι (columnSheaf D S₀ h₀) r₀ →
      MovingConferenceChain ι hq hψ D S₀ h₀ r₀ [] S₀ (columnSheaf D S₀ h₀) r₀ 0
  | cons {gs : List (List DetLetter)} {g : List DetLetter} {S B : Finset K}
      {F : WeilSheaf K 2 (puncturedAffineLine K S)} {r t R : ℕ} {δ : ℝ}
      (s : MovingStep ι hψ B r t R) :
      MovingConferenceChain ι hq hψ D S₀ h₀ r₀ gs S F r δ → IsMaskPermWord g →
      movingTrace ι s.input = evalOpenPath K hq (g.map .det) *ᵥ movingTrace ι F →
      MovingConferenceChain ι hq hψ D S₀ h₀ r₀ (g :: gs) (insert 0 B)
        (movingOutput ι hψ s.raw) t (δ + movingStepError K B.card R t)

variable {ι} {hq : Fintype.card K % 4 = 1} {hψ : ψ ≠ 1} {D : LisseOnDenseOpen K 2}
  {S₀ S : Finset K} {h₀ : Set.range (puncturedAffineLineIncl K S₀) ⊆ Set.range D.j}
  {r₀ r : ℕ} {gs : List (List DetLetter)} {F : WeilSheaf K 2 (puncturedAffineLine K S)}
  {δ : ℝ}

theorem MovingConferenceChain.profile
    (c : MovingConferenceChain ι hq hψ D S₀ h₀ r₀ gs S F r δ) :
    MovingProfile ι F r := by
  cases c with
  | nil p => exact p
  | cons s _ _ _ => exact s.output

/-- Errors add because every gap and every conference operator is a contraction. -/
theorem MovingConferenceChain.l2_error_le
    (c : MovingConferenceChain ι hq hψ D S₀ h₀ r₀ gs S F r δ)
    {v : Kˣ → ℝ} {ε : ℝ} (h : torusL2 (movingTrace ι (columnSheaf D S₀ h₀) - v) ≤ ε) :
    torusL2 (movingTrace ι F - evalOpenPath K hq (chainPath gs) *ᵥ v) ≤ ε + δ := by
  induction c with
  | nil => simpa [chainPath, evalOpenPath] using h
  | @cons gs g S B F r t R δ s c _ he ih =>
    rw [evalOpenPath_chainPath_cons, ← add_assoc, add_comm _ (movingStepError _ _ _ _)]
    refine (torusL2_step_sub_le (matOpNormLe_confTorusOp hq) (movingTrace ι s.input) _ _).trans
      (add_le_add (s.error hq) ?_)
    rw [one_mul, he, ← mulVec_sub]
    exact (torusL2_evalOpenPath_det_mulVec_le hq g _).trans ih

end Chains

section Signed

variable {ψ : AddChar K E} (hq : Fintype.card K % 4 = 1) (hψ : ψ ≠ 1)
  (y : Kˣ) (hy : y ≠ 1)

/-- Start on the marked open so that every subsequent gap acts exactly. -/
abbrev SignedMovingChain (gs : List (List DetLetter)) :=
  MovingConferenceChain ι hq hψ (signedLegendreDatum ι y) {0, 1, (y : K)}
    (signedLegendreDatum_covers ι y (by simp)) 2 gs

include hq in
theorem markedColumn_error :
    torusL2 (movingTrace ι (markedLegendreSheaf ι y) - prepCol (Q) y) ≤
      2 / Real.sqrt N + 3 / q := by
  rw [← sub_add_sub_cancel _ (dilatedLegendreSheafTrace ι y)]
  exact (torusL2_add_le _ _).trans (add_le_add (marked_error ι y)
    (torusL2_dilatedLegendreSheafTrace_sub_le_div_card ι hq y))

include hy in
/-- Every first gap has a partner on a three-punctured line. Its output and correction
ranks sum to at most six. The same presentation supports every second gap if the output
has rank at least two. Gaps are listed in matrix order. -/
theorem signedLegendreDatum_moving_steps {g : List DetLetter} (hg : IsMaskPermWord g) :
    ∃ (b : K) (t : ℕ) (s : MovingStep ι hψ {1, b} 2 t 3),
      b ∉ punctures K ∧ t + correctionRank s.forward ≤ 6 ∧
      Spectral.pgl2Act (Quartet.permPGL (AppendixAMellinMulti.gapPerm g)) (some y.val) = some b ∧
      movingTrace ι s.input =
        evalOpenPath K hq (g.map .det) *ᵥ movingTrace ι (markedLegendreSheaf ι y) ∧
      SignedMovingChain ι hq hψ y [g] {0, 1, b} (movingOutput ι hψ s.raw) t
        (movingStepError K 2 3 t) ∧
      torusL2 (U *ᵥ (evalOpenPath K hq (g.map .det) *ᵥ prepCol (Q) y) -
        fun x : Kˣ ↦ h_mc ι ψ (puncturedDatum _ s.raw s.lisse) x) ≤
          2 / Real.sqrt N + 3 / q + 15 / Real.sqrt q ∧
      (2 ≤ t → ∀ g' : List DetLetter, IsMaskPermWord g' →
        ∃ (c : K) (w : ℕ) (s' : MovingStep ι hψ {1, c} t w ((3 * t + 1) / 2)),
          c ∉ punctures K ∧ w + correctionRank s'.forward ≤ 3 * t ∧
          Spectral.pgl2Act (Quartet.permPGL (AppendixAMellinMulti.gapPerm g')) (some b) = some c ∧
          SignedMovingChain ι hq hψ y [g', g] {0, 1, c} (movingOutput ι hψ s'.raw) w
            (movingStepError K 2 3 t + movingStepError K 2 ((3 * t + 1) / 2) w)) := by
  have ha := not_mem_punctures_of_ne_one (show (y : K) ≠ 1 from fun e ↦ hy (Units.ext e))
  obtain ⟨h, k, l⟩ := markedLegendreSheaf_properties ι y
  have p : MovingProfile ι (markedLegendreSheaf ι y) 2 :=
    ⟨h, k, l, by rw [marked_euler, ite_eq_right hy, card_marks ha]; norm_num⟩
  obtain ⟨b, t, s, hb, ht, hab, he, hu⟩ := extend_gap hq hψ ha p (paired_seed ι y) le_rfl hg
  have hc (x : K) (hx : x ∉ punctures K) : ({1, x} : Finset K).card = 2 := by
    simp [((not_mem_punctures_iff _).mp hx).2.symm]
  have h₀ : SignedMovingChain ι hq hψ y [] {0, 1, (y : K)} (markedLegendreSheaf ι y) 2 0 :=
    .nil p
  have h₁ := MovingConferenceChain.cons s h₀ hg he
  rw [zero_add, hc b hb] at h₁
  refine ⟨b, t, s, hb, ht, hab, he, h₁, ?_, ?_⟩
  · rw [← sub_add_sub_cancel _ (U *ᵥ movingTrace ι s.input)]
    refine (torusL2_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [← mulVec_sub, he, ← mulVec_sub]
      refine (torusL2_mulVec_le (matOpNormLe_confTorusOp hq) _).trans ?_
      rw [one_mul]
      refine (torusL2_evalOpenPath_det_mulVec_le hq g _).trans ?_
      rw [torusL2_sub_comm]
      exact markedColumn_error ι hq y
    · have hv := s.full_error hq
      rw [hc b hb] at hv
      norm_num at hv
      exact hv
  · intro hr g' hg'
    obtain ⟨c, w, s', hd, hw, hbc, he', -⟩ := extend_gap hq hψ hb s.output hu hr hg'
    refine ⟨c, w, s', hd, hw, hbc, ?_⟩
    have h₂ := MovingConferenceChain.cons s' h₁ hg' he'
    rw [hc c hd] at h₂
    exact h₂

/-- Uniform cost for a signed column. After `n` steps the rank is at most
`2 * 3 ^ n`. This budget includes zero extension at both nonzero punctures. -/
def movingChainError (K : Type) [Field K] [Fintype K] [DecidableEq K] : ℕ → ℝ
  | 0 => 0
  | n + 1 => movingChainError K n + movingStepError K 2 (3 * 3 ^ n) (6 * 3 ^ n)

include hy in
private lemma signed_suffix (gs : List (List DetLetter)) (hg : ∀ g ∈ gs, IsMaskPermWord g) :
    ∃ (pre rest : List (List DetLetter)) (a : K)
      (F : WeilSheaf K 2 (puncturedAffineLine K {0, 1, a})) (r : ℕ) (δ : ℝ),
      gs = pre ++ rest ∧ a ∉ punctures K ∧ Paired F ∧
      SignedMovingChain ι hq hψ y rest {0, 1, a} F r δ ∧ r ≤ 2 * 3 ^ rest.length ∧
      δ ≤ movingChainError K rest.length ∧ (pre = [] ∨ r < 2) := by
  induction gs with
  | nil =>
    have ha := not_mem_punctures_of_ne_one (show (y : K) ≠ 1 from fun e ↦ hy (Units.ext e))
    obtain ⟨h, k, l⟩ := markedLegendreSheaf_properties ι y
    have p : MovingProfile ι (markedLegendreSheaf ι y) 2 :=
      ⟨h, k, l, by rw [marked_euler, ite_eq_right hy, card_marks ha]; norm_num⟩
    exact ⟨[], [], y, _, 2, 0, rfl, ha, paired_seed ι y, .nil p, by simp, le_rfl, .inl rfl⟩
  | cons g gs ih =>
    obtain ⟨pre, rest, a, F, r, δ, he, ha, u, c, hr, hd, hp⟩ :=
      ih fun f hf ↦ hg f (List.mem_cons_of_mem _ hf)
    by_cases h : 2 ≤ r
    · obtain rfl := hp.resolve_right (not_lt.mpr h)
      change gs = rest at he
      subst rest
      have h₁ := hg g List.mem_cons_self
      obtain ⟨b, t, s, hb, ht, _, hv, hw⟩ := extend_gap hq hψ ha c.profile u h h₁
      have hk : ({1, b} : Finset K).card = 2 := by
        simp [((not_mem_punctures_iff _).mp hb).2.symm]
      have hc := MovingConferenceChain.cons s c h₁ hv
      rw [hk] at hc
      refine ⟨[], g :: gs, b, _, t, _, rfl, hb, hw, hc, ?_, ?_, .inl rfl⟩
      · rw [List.length_cons, pow_succ]
        omega
      · rw [List.length_cons, movingChainError]
        refine add_le_add hd ?_
        unfold movingStepError
        gcongr <;> omega
    · exact ⟨g :: pre, rest, a, F, r, δ, congrArg (g :: ·) he, ha, u, c, hr, hd,
        .inr (lt_of_not_ge h)⟩

include hy in
/-- Unconditional alternative for every length. Either all steps are present, or
a proper suffix has already reached rank below two. The cost bound holds in both cases. -/
theorem signedLegendreDatum_chain_or_rank_drop (gs : List (List DetLetter))
    (hg : ∀ g ∈ gs, IsMaskPermWord g) :
    ∃ (pre rest : List (List DetLetter)) (a : K)
      (F : WeilSheaf K 2 (puncturedAffineLine K {0, 1, a})) (r : ℕ) (δ : ℝ),
      gs = pre ++ rest ∧ a ∉ punctures K ∧
      SignedMovingChain ι hq hψ y rest {0, 1, a} F r δ ∧ r ≤ 2 * 3 ^ rest.length ∧
      δ ≤ movingChainError K rest.length ∧ (pre = [] ∨ r < 2) ∧
      torusL2 (movingTrace ι F - evalOpenPath K hq (chainPath rest) *ᵥ prepCol (Q) y) ≤
        2 / Real.sqrt N + 3 / q + movingChainError K rest.length := by
  obtain ⟨pre, rest, a, F, r, δ, he, ha, _, c, hr, hd, hp⟩ :=
    signed_suffix ι hq hψ y hy gs hg
  exact ⟨pre, rest, a, F, r, δ, he, ha, c, hr, hd, hp,
    (c.l2_error_le (markedColumn_error ι hq y)).trans (add_le_add le_rfl hd)⟩

end Signed

section Pairing

variable {S T : Finset K} {F : WeilSheaf K 2 (puncturedAffineLine K S)}
  {G : WeilSheaf K 2 (puncturedAffineLine K T)}

omit [DecidableEq K] in
theorem covers_cut (hF : F.IsLisse) (h : S ⊆ T) :
    Set.range (puncturedAffineLineIncl K T) ⊆ Set.range (puncturedDatum S F hF).j := by
  change _ ⊆ Set.range (puncturedAffineLineIncl K S)
  rw [range_puncturedAffineLineIncl, range_puncturedAffineLineIncl]
  exact puncturedAffineLineOpen_antitone _ _ _ h

/-- Restriction to a common open for the terminal comparison. -/
def cutColumn (F : WeilSheaf K 2 (puncturedAffineLine K S)) (hF : F.IsLisse) (h : S ⊆ T) :=
  columnSheaf (puncturedDatum _ F hF) T (covers_cut hF h)

private lemma cut_value (hF : F.IsLisse) (h : S ⊆ T) (x : Kˣ) (hx : (x : K) ∉ T) :
    movingTrace ι (cutColumn F hF h) x = movingTrace ι F x := by
  have he : (x : K) ∉ S := fun e ↦ hx (h e)
  rw [movingTrace, movingTrace, h_raw, h_raw, dite_eq_left hx, dite_eq_left he,
    cutColumn, columnSheaf_trace, lineValue_puncturedDatum _ _ he]

/-- Zero extension means that passing to the common open costs nothing in the pairing. -/
theorem npair_cutColumn (hF : F.IsLisse) (hG : G.IsLisse) :
    npair (movingTrace ι (cutColumn F hF (show _ ⊆ _ ∪ T from Finset.subset_union_left)))
      (movingTrace ι (cutColumn G hG (show _ ⊆ S ∪ _ from Finset.subset_union_right))) =
        npair (movingTrace ι F) (movingTrace ι G) := by
  unfold npair
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases h : (x : K) ∈ S ∪ T
  · rw [movingTrace, h_raw, dite_eq_right (not_not.mpr h), zero_mul]
    rcases Finset.mem_union.mp h with h | h <;> simp [movingTrace, h_raw, h]
  rw [cut_value ι _ _ _ h, cut_value ι _ _ _ h]

variable {ψ : AddChar K E} {gs : List (List DetLetter)}

/-- Each good column can have a different terminal open, rank and cost. The two
geometric exclusions and the mean Betti bound are tested on the common open. -/
theorem abs_openPathNormTrace_of_movingChain (hq : Fintype.card K % 4 = 1) (hψ : ψ ≠ 1)
    {Δ C : ℝ} (hΔ : 0 ≤ Δ) (hC : 0 ≤ C)
    (hc : ∀ y : Kˣ, y ≠ 1 → ∃ (S : Finset K) (G : WeilSheaf K 2 (puncturedAffineLine K S))
      (r : ℕ) (δ : ℝ) (c : SignedMovingChain ι hq hψ y gs S G r δ),
      let A := cutColumn (initialColumn ι y) (initialColumn_stage ι hq y).geom.1
        (show _ ⊆ _ ∪ S from Finset.subset_union_left)
      let H := cutColumn G c.profile.geom.1
        (show _ ⊆ ({0, (y : K)} : Finset K) ∪ _ from Finset.subset_union_right)
      δ ≤ Δ ∧ ∃ (hA : A.IsLisse) (hH : H.IsLisse),
        ¬ Nonempty (A.obj.carrier ≅ H.obj.carrier) ∧
        ¬ Nonempty (A.obj.carrier ≅ (H.dual hH).obj.carrier) ∧ movingBetti A H hA hH ≤ C) :
    |openPathNormTrace K hq (chainPath gs)| ≤
      1 / (q - 1) + (3 / q + (1 + 3 / q) * (2 / Real.sqrt N + 3 / q + Δ) +
        C * Real.sqrt q / N) + 5 / (q - 1) := by
  let w := chainPath gs
  let ε := 2 / Real.sqrt N + 3 / q + Δ
  let β := C * Real.sqrt q / N
  have hex : ∀ y : Kˣ, ∃ v : Kˣ → ℝ, y ≠ 1 →
      torusL2 (evalOpenPath K hq w *ᵥ prepCol (Q) y - v) ≤ ε ∧
      |npair (movingTrace ι (initialColumn ι y)) v| ≤ β := by
    intro y
    by_cases hy : y = 1
    · exact ⟨0, fun h ↦ absurd hy h⟩
    obtain ⟨S, G, r, δ, c, hd, _, _, hn, hu, hb⟩ := hc y hy
    have p := initialColumn_stage ι hq y
    have v := c.profile
    refine ⟨movingTrace ι G, fun _ ↦ ⟨?_, ?_⟩⟩
    · rw [torusL2_sub_comm]
      exact (c.l2_error_le (markedColumn_error ι hq y)).trans (add_le_add le_rfl hd)
    · rw [← npair_cutColumn ι p.geom.1 v.geom.1]
      obtain ⟨g₁, w₁, -⟩ := columnSheaf_properties _ _
        (covers_cut p.geom.1 (show _ ⊆ _ ∪ S from Finset.subset_union_left)) p.geom p.pure p.rank
      obtain ⟨g₂, w₂, -⟩ := columnSheaf_properties _ _
        (covers_cut v.geom.1
          (show _ ⊆ ({0, (y : K)} : Finset K) ∪ _ from Finset.subset_union_right))
        v.geom v.pure v.rank
      refine (abs_npair_movingTrace_le (by simp) g₁ g₂ w₁ w₂ hn hu).trans ?_
      unfold β
      gcongr
      exact hb
  choose f hf using hex
  have h := abs_openPathNormTrace_le_of_sheaf_columns hq w (gramDefect_conf_mask_conf hq)
    {1} (fun y ↦ movingTrace ι (initialColumn ι y)) f
    (by positivity : 0 ≤ 3 / q) (by unfold ε; positivity : 0 ≤ ε)
    (by unfold β; positivity : 0 ≤ β)
    (fun y _ ↦ by rw [torusL2_sub_comm]; exact (initialColumn_stage ι hq y).approx)
    (fun y hy ↦ (hf y (by simpa using hy)).1) (fun y hy ↦ (hf y (by simpa using hy)).2)
  simpa only [w, ε, β, normBound_chainPath, Finset.card_singleton, Nat.cast_one, one_mul] using h

end Pairing

section Cycles

open Row5ExactFrozen Row5TwoUShiftedLegendre Row5TwoUCollapse
open Row5EvenInversionAndPureCovariantClosure Row5MellinCommutationCollapsePush
open Paley.FreeProb.Row5PunctureAndRuleCombinatorics (quadraticChar_inv_real)
open AppendixAMellinMulti (sum_units_eq_sub)

variable {k : Type} [Field k] [Fintype k] [DecidableEq k]
local notation "χ" => fun z : k ↦ (quadraticChar k z : ℝ)
local notation "V" => confTorusOp k
local notation "J" => permTorusMat k permRj
local notation "R" => permTorusMat k permRr
local notation "m" => (Fintype.card k : ℝ)

variable (hq : Fintype.card k % 4 = 1)

private lemma cycle_matrix : permTorusMat k (permRr * permRj) = R * J := by
  ext x y
  rw [mul_permRj_apply, permTorusMat_apply, permTorusMat_apply,
    pgl2Act_permPGL_mul, pgl2Act_permPGL_permRj y.ne_zero, Units.val_inv_eq_inv_val]

include hq in
private lemma cycle_sum (x y : kˣ) :
    (V * R * J * V) x y =
      m⁻¹ * ((∑ z : kˣ, χ ((x : k) - (1 - (z : k)⁻¹)) * χ ((z : k) - y)) -
        χ x * χ (1 - (y : k))) := by
  rw [Matrix.mul_apply, ← Finset.sum_erase_add _ _ (Finset.mem_univ (1 : kˣ)),
    ← Finset.sum_erase_add _ (fun z : kˣ ↦
      χ ((x : k) - (1 - (z : k)⁻¹)) * χ ((z : k) - y)) (Finset.mem_univ 1)]
  simp only [mul_permRj_apply, inv_one, Units.val_one, sub_self, sub_zero, add_sub_cancel_right,
    Finset.mul_sum]
  have hz : (V * R) x 1 = 0 := by
    rw [Matrix.mul_apply, sum_mul_permTorusMat_of_ne _ _ pgl2Act_permRr_one_ne]
  rw [hz, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hn : z⁻¹ ≠ 1 := inv_ne_one.mpr (Finset.mem_erase.mp hz).1
  rw [Matrix.mul_apply, sum_mul_permTorusMat_of_eq _ _ (pgl2Act_permRr_unit hn),
    confTorusOp_apply hq, confTorusOp_apply hq, val_unitOneSub, Units.val_inv_eq_inv_val,
    show m⁻¹ = (Real.sqrt m)⁻¹ ^ 2 by rw [inv_pow, Real.sq_sqrt (by positivity)]]
  ring

/-- The full product kernel at the reflected row, with the missing torus point removed.
At the exceptional row the quadratic sum is exactly minus one. -/
def cycleKernel (x y : kˣ) : ℝ :=
  m⁻¹ * ((if (x : k) = 1 then -1 else
    χ ((1 - (x : k)) * y) * cubic (((1 - (x : k)) * y)⁻¹)) - χ x * χ (1 - (y : k)))

include hq in
theorem U_Rr_Rj_U_apply (x y : kˣ) :
    (V * permTorusMat k (permRr * permRj) * V) x y = cycleKernel x y := by
  rw [cycle_matrix, ← Matrix.mul_assoc, cycle_sum hq, cycleKernel]
  by_cases hx : (x : k) = 1
  · rw [ite_eq_left hx]
    congr 2
    have h := sum_units_eq_sub (fun z : k ↦ χ (z * (z - y)))
    rw [sum_quadraticChar_mul_sub hq y.ne_zero, zero_mul] at h
    dsimp only at h
    rw [show (quadraticChar k 0 : ℝ) = 0 by simp, sub_zero] at h
    refine Eq.trans (Finset.sum_congr rfl fun z _ ↦ ?_) h
    dsimp only
    rw [hx, sub_sub_cancel, quadraticChar_inv_real _ z.ne_zero, map_mul, Int.cast_mul]
  · rw [ite_eq_right hx, mul_sub, mul_sub]
    have hu : x ≠ 1 := fun e ↦ hx (congrArg Units.val e)
    have h := U_Rj_U_apply hq (unitOneSub hu) y
    rw [val_unitOneSub, mul_assoc m⁻¹] at h
    rw [← h, Matrix.mul_apply, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [mul_permRj_apply, confTorusOp_apply hq, confTorusOp_apply hq, val_unitOneSub,
      Units.val_inv_eq_inv_val, Basic.quadraticChar_sub_comm hq (1 - (x : k)),
      show (z : k)⁻¹ - (1 - (x : k)) = x - (1 - (z : k)⁻¹) by ring,
      show m⁻¹ = (Real.sqrt m)⁻¹ ^ 2 by rw [inv_pow, Real.sq_sqrt (by positivity)]]
    ring

include hq in
theorem U_Rj_Rr_U_apply (x y : kˣ) :
    (V * permTorusMat k (permRj * permRr) * V) x y = cycleKernel y x := by
  rw [← U_Rr_Rj_U_apply hq]
  change (V * permTorusMat k (permRj * permRr) * V)ᵀ y x = _
  rw [Matrix.transpose_mul,
    Matrix.transpose_mul, permTorusMat_transpose, confTorusOp_transpose hq,
    show (permRj * permRr)⁻¹ = permRr * permRj by decide, Matrix.mul_assoc]

include hq in
theorem abs_cycleKernel_le (x y : kˣ) :
    |cycleKernel x y| ≤ 2 / Real.sqrt m + 1 / m := by
  have h : 1 ≤ Real.sqrt m := Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos)
  have hp : 0 < Real.sqrt m := by positivity
  have he : 2 / Real.sqrt m + 1 / m = m⁻¹ * (2 * Real.sqrt m + 1) := by
    rw [← Real.sq_sqrt (by positivity : 0 ≤ m)]
    rw [Real.sqrt_sq hp.le]
    field_simp
  rw [cycleKernel, abs_mul, abs_of_pos (by positivity : 0 < m⁻¹), he]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · split
    · norm_num
      linarith
    next hx =>
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_quadraticChar_le_one _)).trans
        (abs_cubic hq (inv_ne_zero
           (mul_ne_zero (sub_ne_zero.mpr (Ne.symm hx)) y.ne_zero)))
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_quadraticChar_le_one _)).trans
      (abs_quadraticChar_le_one _)

open AppendixAMellinStep AppendixAMellinMulti MellinOnlyPathClassification

/-- A conference step swaps the two axes of a Mellin letter. -/
theorem conf_mul_mellinOp (a b : ℕ) :
    V * mellinOp k hq a b = mellinOp k hq b a * V := by
  have he : V = maskMat k true false * convMat (fun t ↦ V 1 t) := by
    ext x y
    rw [maskMat, Matrix.diagonal_mul, convMat_apply, confTorusOp_apply hq,
      confTorusOp_apply hq, Units.val_one, Units.val_mul, Units.val_inv_eq_inv_val]
    simp only [maskVal, ite_true, Bool.false_eq_true, ite_false, mul_one]
    rw [mul_left_comm, ← Int.cast_mul, ← map_mul,
      show (x : k) * (1 - y * (x : k)⁻¹) = x - y by field_simp]
  have hc (f : kˣ → ℝ) : convMat f * mellinOp k hq a b = mellinOp k hq a b * convMat f := by
    rw [mellinOp_eq_convMat_mellinKernel, convMat_mul, convMat_mul, mconv_comm]
  rw [he, Matrix.mul_assoc, hc, ← Matrix.mul_assoc, mask_d0_mul_mellinMat, Matrix.mul_assoc]

/-- Rotating the last conference step to the front now puts the two steps together.
This covers either three-cycle and every nonidentity permutation. -/
theorem abs_openPathNormTrace_mellin_U_perm_U (a b : ℕ) (π : Equiv.Perm (Fin 3))
    (hπ : π ≠ 1) :
    |openPathNormTrace k hq [.mellin a b, .det .confStep, .det (.perm π), .det .confStep]| ≤
      3 * ((b + 1 : ℝ) * (a + 1 : ℝ)) / (m - 1) +
        2 * ((b + 1 : ℝ) * (a + 1 : ℝ)) / Real.sqrt (Fintype.card kˣ) := by
  have he : openPathNormTrace k hq
      [.mellin a b, .det .confStep, .det (.perm π), .det .confStep] =
      openPathNormTrace k hq [.mellin b a, .det .confStep, .det .confStep, .det (.perm π)] := by
    rw [show [OpenLetter.mellin a b, .det .confStep, .det (.perm π), .det .confStep] =
      [.mellin a b, .det .confStep, .det (.perm π)] ++ [.det .confStep] from rfl,
      openPathNormTrace_append_comm]
    simp only [openPathNormTrace, List.cons_append, List.nil_append, evalOpenPath, evalOpenLetter,
      evalDetLetter, Matrix.mul_one, ← Matrix.mul_assoc, conf_mul_mellinOp]
  rw [he]
  have h := abs_openPathNormTrace_drop_conf_sq_le hq [.mellin b a] [.det (.perm π)]
  have h' := abs_openPathNormTrace_mellin_maskPerm_le hq [] [.perm π] b a
    (by simp [IsMaskPermList]) (by simpa [gapPerm] using hπ)
  apply abs_le.mpr
  simp [openPathNormBound, openLetterNormBound] at h
  simp at h'
  constructor <;> linarith [abs_le.mp h, abs_le.mp h']

/-- The surviving path reduces to a separated pair of Mellin letters followed by
the inversion kernel and a reflection. The reflection omits the column at one. -/
theorem cycleWitnessPath_trace :
    openPathNormTrace k hq cycleWitnessPath =
      (∑ x : kˣ, if x ≠ 1 then
        ∑ z : kˣ, (mellinOp k hq 1 0 * maskMat k false true * mellinOp k hq 0 1) x z *
          (m⁻¹ * χ ((z : k) * (1 - (x : k))) * cubic (((z : k) * (1 - (x : k)))⁻¹))
        else 0) / (Fintype.card kˣ : ℝ) := by
  let A := mellinOp k hq 1 0 * maskMat k false true * mellinOp k hq 0 1
  have he : evalOpenPath k hq cycleWitnessPath = A * (V * J * V) * R := by
    simp only [evalOpenPath, evalOpenLetter, evalDetLetter, Matrix.mul_one]
    rw [← Matrix.mul_assoc J, ← mellinMat_mul_invPerm, ← Matrix.mul_assoc V,
      ← Matrix.mul_assoc V, conf_mul_mellinOp]
    simp only [A, Matrix.mul_assoc]
  rw [openPathNormTrace, he, Matrix.trace]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  split_ifs with hx
  · rw [sum_mul_permTorusMat_of_eq _ _ (pgl2Act_permRr_unit hx), Matrix.mul_apply]
    simp only [U_Rj_U_apply hq, val_unitOneSub, A]
  · obtain rfl := not_ne_iff.mp hx
    exact sum_mul_permTorusMat_of_ne _ _ pgl2Act_permRr_one_ne

end Cycles

end Paley.Arithmetic.AppendixAColumnL2
