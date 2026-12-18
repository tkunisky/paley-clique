/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.Toolkit.SheafOperators
public import Paley.Arithmetic.TameRiemannHurwitz
public import Paley.Arithmetic.NecklaceLocalFourier

/-!
# Appendix C: the `S₃` of Möbius automorphisms, mask-and-permutation words, and the
conference step

This module continues `AppendixASheafOperators` toward `thm:open` (`paper.tex`, Appendix C,
) on the Legendre base `Y = 𝔸¹ \ {0, 1}`.

1. **The full `S₃` action (`mobiusPerm`).** A group homomorphism
 `Equiv.Perm (Fin 3) →* Aut Y`, built from `x ↦ 1 - x` (`permRr`) and `x ↦ 1 / x` (`permRj`)
 through the presentation `r² = j² = 1`, `rjr = jrj` (`mobius_braid`). Every `mobiusPerm K π`
 is a morphism over `K` and moves the rational points of `Y` by the Möbius map
 `Spectral.pgl2Act (Quartet.permPGL π)` (`movesAs_mobiusPerm`), which permutes the marks
 `{∞, 0, 1}` (`isMark_pgl2Act_iff`). The sheaf operator `openPermSheaf π` (pullback along
 `mobiusPerm K π⁻¹`) preserves lissity, constant rank, punctual purity and geometric
 irreducibility, and its trace is the action of `permTorusMat K π` on the torus trace for all
 six `π` (`map_traceFunction_openPermSheaf`); the operators compose as the permutations
 (`traceFunction_openPermSheaf_mul`). Masks are transported by every `π` (`maskCov`,
 `exists_traceFunction_openPermSheaf_openMaskSheaf`).
2. **Mask-and-permutation words.** On the rows over `K \ {0, 1}` the torus matrix of a word
 without conference steps is one mark permutation followed by one Klein mask, with row sums
 at most one (`exists_rowForm_evalOpenPath`). The sheaf operator `openMaskPermSheaf g` matches
 `evalOpenPath (g.map .det)` on traces, and with an ordinary insertion it matches
 `evalOpenPath (g.map .det ++ [.ordinary (k + 1)])` up to `(-1)^k q^{k/2}`
 (`map_traceFunction_openMaskPermSheaf_ordinary`).
3. **Twisted Sato–Tate (`abs_sum_chebyshev_maskFun_le`).** For `k ≥ 1` and every Klein mask,
 `|∑_{a ∈ K \ {0,1}} U_k(V(a)/2) χ(a)^{b₀} χ(1 - a)^{b₁}| ≤ (k + 1)√q`, unconditionally: the
 Kummer twists of `Sym^k` are geometrically irreducible, and their Euler characteristics are
 those of the Mellin sheaves `mellinLegendreSymPower` (compared through the traces over all
 extensions, `TameRH.eulerChar_galois_congr`). The pointwise Hasse bound
 `|U_k(V(a)/2)| ≤ k + 1` comes from purity (`abs_chebyshev_legendreV_le`).
4. **Unconditional multi-letter `thm:open` bound
 (`abs_openPathNormTrace_conj_ordinary_le`, `..._le_inv_sqrt`).** For every `k ≥ 1` and all
 mask-and-permutation words `g₁, g₂`,
 `|openPathNormTrace K hq (g₁.map .det ++ [.ordinary (k + 1)] ++ g₂.map .det)| ≤
 (k + 1)(3 + √q)/(q - 1) ≤ 4(k + 1)/√q`. If the net permutation of `g₂ g₁` is not the identity,
 only its at most two fixed points and the puncture contribute (`sum_permTorusMat_diag_le`).
 Deterministic words alone: `[d₀]` has trace `0`, `[d₁]` and `[d₀ d₁]` have trace
 `-1/(q - 1)` (`openPathNormTrace_mask`), and every mask-and-permutation word is either the
 identity on the rows over `Y` or has `|trace| ≤ 3/(q - 1)`
 (`abs_openPathNormTrace_maskPerm_le_or`).
5. **The conference step.** The conference kernel vanishes on the diagonal, so any word with one
 conference step and otherwise masks and ordinary insertions has trace exactly `0`
 (`openPathNormTrace_diag_confStep_diag`; e.g. `[.det .confStep, .ordinary d]` and
 `[.ordinary d₁, .det .confStep, .ordinary d₂]`). On the torus the conference kernel applied
 to a zero-extended trace is exactly the convolution `convOp` feeding Katz's `MC_χ`
 (`sum_confTorusOp_re_torusTrace`), and with a middle-convolution partner `E` it is within
 `(|B| + 3) r / √q` of the normalized trace of `MC_χ(F)` (`abs_sum_confTorusOp_sub_h_mc_le`,
 and `4r/√q` on `Y`: `abs_sum_confTorusOp_re_torusTrace_sub_h_mc_le`).

Not done here: the existence of the middle-convolution partner and its correction-rank bound are
hypotheses of the conference-step comparison (as in `NecklaceMiddleConvStep`); words with a
conference step between non-diagonal letters, or several insertions separated by conference
steps, are not bounded; the mask transport under `S₃` is stated on traces, not as a sheaf
isomorphism.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory

namespace Paley.Arithmetic.AppendixAS3

open TameCurveBound LegendreSheaf LegendreSymPower AppendixAAdmissible AppendixASheaf

/-! ## Section 1: the six elements of `S₃` -/

/-- The six elements of `S₃` as reduced words in `r = permRr` and `j = permRj`. -/
inductive S3Word
  | e | r | j | jr | rj | jrj
  deriving DecidableEq, Fintype

namespace S3Word

/-- The mark permutation named by a word. -/
def toPerm : S3Word → Equiv.Perm (Fin 3)
  | e => 1
  | r => permRr
  | j => permRj
  | jr => permRj * permRr
  | rj => permRr * permRj
  | jrj => permRj * permRr * permRj

/-- Multiplication of reduced words. -/
def mul : S3Word → S3Word → S3Word
  | e, b => b
  | a, e => a
  | r, r => e | r, j => rj | r, jr => jrj | r, rj => j | r, jrj => jr
  | j, r => jr | j, j => e | j, jr => r | j, rj => jrj | j, jrj => rj
  | jr, r => j | jr, j => jrj | jr, jr => rj | jr, rj => e | jr, jrj => r
  | rj, r => jrj | rj, j => r | rj, jr => e | rj, rj => jr | rj, jrj => j
  | jrj, r => rj | jrj, j => jr | jrj, jr => j | jrj, rj => r | jrj, jrj => e

theorem toPerm_mul (a b : S3Word) : toPerm (mul a b) = toPerm a * toPerm b := by
  cases a <;> cases b <;> decide

theorem toPerm_injective : Function.Injective toPerm := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

theorem toPerm_bijective : Function.Bijective toPerm := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨toPerm_injective, by rw [Fintype.card_perm]; rfl⟩

/-- Reduced words are the permutations of the three marks. -/
def equivPerm : S3Word ≃ Equiv.Perm (Fin 3) := Equiv.ofBijective toPerm toPerm_bijective

@[simp]
theorem equivPerm_apply (a : S3Word) : equivPerm a = toPerm a := rfl

@[simp]
theorem equivPerm_symm_toPerm (a : S3Word) : equivPerm.symm (toPerm a) = a :=
  equivPerm.symm_apply_apply a

end S3Word

/-! ## Section 2: the `S₃` of Möbius automorphisms of `Y = 𝔸¹ \ {0, 1}` -/

section Group

variable (K : Type u) [Field K]

/-- `x ↦ 1 - x` as an element of `Aut Y`. -/
def autOneSub : Aut (legendreBase K) := .of (mobiusOneSubIso K)

/-- `x ↦ 1 / x` as an element of `Aut Y`. -/
def autInv : Aut (legendreBase K) := .of (mobiusInvIso K)

@[simp]
theorem autOneSub_hom : (autOneSub K).asIso.hom = mobiusOneSub K := rfl

@[simp]
theorem autInv_hom : (autInv K).asIso.hom = mobiusInv K := rfl

theorem autOneSub_mul_self : autOneSub K * autOneSub K = 1 := by
  ext1
  apply Iso.ext
  simp [mobiusOneSub_comp_self]

theorem autInv_mul_self : autInv K * autInv K = 1 := by
  ext1
  apply Iso.ext
  simp [mobiusInv_comp_self]

/-- The braid relation `(x ↦ 1 - x)(x ↦ 1/x)(x ↦ 1 - x) = (x ↦ 1/x)(x ↦ 1 - x)(x ↦ 1/x)`, both
sides being `x ↦ x / (x - 1)`. -/
theorem mobius_braid :
    mobiusOneSub K ≫ mobiusInv K ≫ mobiusOneSub K =
      mobiusInv K ≫ mobiusOneSub K ≫ mobiusInv K := by
  refine base_ext K (by simp only [comp_over]) ?_
  simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, mobiusOneSub_parameter,
    mobiusInv_parameter, map_sub, map_one]
  set A := (mobiusOneSub K).appTop (invParam K)
  have h3 := invParam_mul K
  have h1 : A * (1 - parameter K) = 1 := by
    have h := congrArg (mobiusOneSub K).appTop.hom h3
    rwa [map_mul, map_one, mobiusOneSub_parameter] at h
  have h2 : (mobiusInv K).appTop A * (1 - invParam K) = 1 := by
    have h := congrArg (mobiusInv K).appTop.hom h1
    rwa [map_mul, map_one, map_sub, map_one, mobiusInv_parameter] at h
  set B := (mobiusInv K).appTop A
  linear_combination (-(1 - A)) * h2 + B * invParam K * h1 + B * A * h3

theorem autBraid :
    autOneSub K * (autInv K * autOneSub K) = autInv K * (autOneSub K * autInv K) := by
  ext1
  apply Iso.ext
  simpa [Category.assoc] using mobius_braid K

theorem autOneSub_mul_self' (x : Aut (legendreBase K)) :
    autOneSub K * (autOneSub K * x) = x := by
  rw [← mul_assoc, autOneSub_mul_self, one_mul]

theorem autInv_mul_self' (x : Aut (legendreBase K)) : autInv K * (autInv K * x) = x := by
  rw [← mul_assoc, autInv_mul_self, one_mul]

theorem autBraid' (x : Aut (legendreBase K)) :
    autOneSub K * (autInv K * (autOneSub K * x)) = autInv K * (autOneSub K * (autInv K * x)) := by
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, mul_assoc (autOneSub K), autBraid,
    ← mul_assoc]

/-- The Möbius automorphism named by a reduced word: `r ↦ (x ↦ 1 - x)`, `j ↦ (x ↦ 1/x)`. -/
def wordAut : S3Word → Aut (legendreBase K)
  | .e => 1
  | .r => autOneSub K
  | .j => autInv K
  | .jr => autInv K * autOneSub K
  | .rj => autOneSub K * autInv K
  | .jrj => autInv K * (autOneSub K * autInv K)

theorem wordAut_mul (a b : S3Word) : wordAut K (a.mul b) = wordAut K a * wordAut K b := by
  cases a <;> cases b <;>
    simp only [S3Word.mul, wordAut, mul_one, one_mul, mul_assoc, autOneSub_mul_self,
      autInv_mul_self, autOneSub_mul_self', autInv_mul_self', autBraid, autBraid']

/-- **The `S₃` action on `Y`.** The mark permutation `π` acts by the Möbius automorphism that
moves the marks `(∞, 0, 1)` as `π` does; `mobiusPerm K permRr` is `x ↦ 1 - x` and
`mobiusPerm K permRj` is `x ↦ 1 / x`. -/
def mobiusPerm : Equiv.Perm (Fin 3) →* Aut (legendreBase K) where
  toFun π := wordAut K (S3Word.equivPerm.symm π)
  map_one' := by
    rw [show (1 : Equiv.Perm (Fin 3)) = S3Word.equivPerm .e from rfl, Equiv.symm_apply_apply]
    rfl
  map_mul' π₁ π₂ := by
    obtain ⟨a, rfl⟩ := S3Word.equivPerm.surjective π₁
    obtain ⟨b, rfl⟩ := S3Word.equivPerm.surjective π₂
    rw [S3Word.equivPerm_apply, S3Word.equivPerm_apply, ← S3Word.toPerm_mul,
      S3Word.equivPerm_symm_toPerm, S3Word.equivPerm_symm_toPerm, S3Word.equivPerm_symm_toPerm,
      wordAut_mul]

/-- The convention: `mobiusPerm` is a homomorphism into `Aut Y`, whose multiplication is
composition of functions, so `π₁ π₂` acts by the morphism `φ_{π₂} ≫ φ_{π₁}`. -/
theorem mobiusPerm_mul_hom (π₁ π₂ : Equiv.Perm (Fin 3)) :
    (mobiusPerm K (π₁ * π₂)).asIso.hom =
      (mobiusPerm K π₂).asIso.hom ≫ (mobiusPerm K π₁).asIso.hom := by
  rw [map_mul]
  rfl

theorem mobiusPerm_toPerm (a : S3Word) : mobiusPerm K a.toPerm = wordAut K a := by
  change wordAut K (S3Word.equivPerm.symm a.toPerm) = _
  rw [S3Word.equivPerm_symm_toPerm]

theorem mobiusPerm_permRr : mobiusPerm K permRr = autOneSub K := mobiusPerm_toPerm K .r

theorem mobiusPerm_permRj : mobiusPerm K permRj = autInv K := mobiusPerm_toPerm K .j

theorem mobiusPerm_hom_over (π : Equiv.Perm (Fin 3)) :
    (mobiusPerm K π).asIso.hom ≫ legendreBase K ↘ Spec (.of K) =
      legendreBase K ↘ Spec (.of K) := by
  obtain ⟨a, rfl⟩ := S3Word.equivPerm.surjective π
  rw [S3Word.equivPerm_apply, mobiusPerm_toPerm]
  cases a <;> simp [wordAut]

instance (π : Equiv.Perm (Fin 3)) : (mobiusPerm K π).asIso.hom.IsOver (Spec (.of K)) :=
  ⟨mobiusPerm_hom_over K π⟩

end Group

/-! ## Section 3: marks and the projective action -/

section Marks

variable {K : Type u} [Field K]

/-- The three marks `∞, 0, 1` of `ℙ¹(K) = Option K`. -/
def IsMark (w : Option K) : Prop := ∃ i, w = Quartet.refMark i

theorem isMark_pgl2Act_iff (π : Equiv.Perm (Fin 3)) (w : Option K) :
    IsMark (Spectral.pgl2Act (Quartet.permPGL π) w) ↔ IsMark w := by
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨π⁻¹ i, (Spectral.pgl2Act_bijective (Quartet.permPGL π)).1 ?_⟩
    rw [hi, Quartet.pgl2Act_permPGL]
    simp
  · rintro ⟨i, rfl⟩
    exact ⟨π i, Quartet.pgl2Act_permPGL π i⟩

theorem not_isMark_some {x : K} (hx : x ∉ punctures K) : ¬ IsMark (some x) := by
  rintro ⟨i, hi⟩
  rw [not_mem_punctures_iff] at hx
  fin_cases i <;> simp_all [Quartet.refMark]

theorem isMark_some_iff_mem_punctures (x : K) : IsMark (some x) ↔ x ∈ punctures K := by
  refine ⟨fun h ↦ by_contra fun hx ↦ not_isMark_some hx h, fun h ↦ ?_⟩
  rcases (mem_punctures_iff x).mp h with rfl | rfl
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩

/-- The Möbius map of a mark permutation maps `Y(K) = K \ {0, 1}` to itself. -/
theorem exists_pgl2Act_some (π : Equiv.Perm (Fin 3)) {x : K} (hx : x ∉ punctures K) :
    ∃ y : K, y ∉ punctures K ∧ Spectral.pgl2Act (Quartet.permPGL π) (some x) = some y := by
  have h := (isMark_pgl2Act_iff π (some x)).not.mpr (not_isMark_some hx)
  cases hw : Spectral.pgl2Act (Quartet.permPGL π) (some x) with
  | none => exact absurd ⟨0, by rw [hw]; rfl⟩ h
  | some y =>
    rw [hw] at h
    exact ⟨y, fun hy ↦ h ((isMark_some_iff_mem_punctures y).mpr hy), rfl⟩

theorem pgl2Act_permPGL_inv_iff (π : Equiv.Perm (Fin 3)) (v w : Option K) :
    Spectral.pgl2Act (Quartet.permPGL π⁻¹) v = w ↔ Spectral.pgl2Act (Quartet.permPGL π) w = v := by
  rw [Quartet.permPGL_inv]
  constructor
  · rintro rfl
    rw [← Spectral.pgl2Act_mul, mul_inv_cancel, Spectral.pgl2Act_one]
  · rintro rfl
    rw [← Spectral.pgl2Act_mul, inv_mul_cancel, Spectral.pgl2Act_one]

theorem pgl2Act_permPGL_mul (π₁ π₂ : Equiv.Perm (Fin 3)) (w : Option K) :
    Spectral.pgl2Act (Quartet.permPGL (π₁ * π₂)) w =
      Spectral.pgl2Act (Quartet.permPGL π₁) (Spectral.pgl2Act (Quartet.permPGL π₂) w) := by
  rw [Quartet.permPGL_mul, Spectral.pgl2Act_mul]

theorem pgl2Act_permPGL_one (w : Option K) :
    Spectral.pgl2Act (Quartet.permPGL (1 : Equiv.Perm (Fin 3))) w = w := by
  rw [Quartet.permPGL_one, Spectral.pgl2Act_one]

theorem pgl2Act_permPGL_permRr (y : K) :
    Spectral.pgl2Act (Quartet.permPGL permRr) (some y) = some (1 - y) := by
  rw [permPGL_permRr, pgl2Act_oneSubGL]

theorem pgl2Act_permPGL_permRj {y : K} (hy : y ≠ 0) :
    Spectral.pgl2Act (Quartet.permPGL permRj) (some y) = some y⁻¹ := by
  rw [permPGL_permRj, pgl2Act_invGL hy]

end Marks

/-! ## Section 4: the action on rational points and the pulled-back sheaves -/

section PointAction

variable {K : Type u} [Field K] [Finite K]

local notation "L₁" => FiniteField.galoisExtension K 1
local notation "pt" => puncturedAffineLinePoint K (punctures K)

/-- `φ` moves the rational points of `Y` by the Möbius map of the mark permutation `π`. -/
def MovesAs (φ : legendreBase K ⟶ legendreBase K) (π : Equiv.Perm (Fin 3)) : Prop :=
  ∀ (x : K) (hx : x ∉ punctures K) (y : K) (hy : y ∉ punctures K),
    Spectral.pgl2Act (Quartet.permPGL π) (some x) = some y → (pt x hx).val ≫ φ = (pt y hy).val

theorem movesAs_id : MovesAs (𝟙 (legendreBase K)) 1 := by
  intro x hx y hy h
  rw [pgl2Act_permPGL_one, Option.some_inj] at h
  subst h
  exact Category.comp_id _

theorem movesAs_comp {f g : legendreBase K ⟶ legendreBase K} {πf πg : Equiv.Perm (Fin 3)}
    (hf : MovesAs f πf) (hg : MovesAs g πg) : MovesAs (f ≫ g) (πg * πf) := by
  intro x hx y hy h
  obtain ⟨z, hz, hxz⟩ := exists_pgl2Act_some πf hx
  rw [pgl2Act_permPGL_mul, hxz] at h
  rw [← Category.assoc, hf x hx z hz hxz, hg z hz y hy h]

theorem movesAs_mobiusOneSub : MovesAs (mobiusOneSub K) permRr := by
  intro x hx y hy h
  rw [pgl2Act_permPGL_permRr, Option.some_inj] at h
  subst h
  exact congrArg Subtype.val (mobiusOneSub_mapFieldPoints x hx)

theorem movesAs_mobiusInv : MovesAs (mobiusInv K) permRj := by
  intro x hx y hy h
  rw [pgl2Act_permPGL_permRj (ne_zero_of_not_mem_punctures hx), Option.some_inj] at h
  subst h
  exact congrArg Subtype.val (mobiusInv_mapFieldPoints x hx)

theorem movesAs_wordAut (a : S3Word) : MovesAs (wordAut K a).asIso.hom a.toPerm := by
  cases a
  · exact movesAs_id
  · exact movesAs_mobiusOneSub
  · exact movesAs_mobiusInv
  · exact movesAs_comp movesAs_mobiusOneSub movesAs_mobiusInv
  · exact movesAs_comp movesAs_mobiusInv movesAs_mobiusOneSub
  · change MovesAs ((mobiusInv K ≫ mobiusOneSub K) ≫ mobiusInv K) (permRj * permRr * permRj)
    rw [mul_assoc]
    exact movesAs_comp (movesAs_comp movesAs_mobiusInv movesAs_mobiusOneSub) movesAs_mobiusInv

/-- **Point action of the `S₃`.** `mobiusPerm K π` moves the rational points of `Y` by the Möbius
map `Spectral.pgl2Act (Quartet.permPGL π)` that permutes the marks `(∞, 0, 1)` by `π`. -/
theorem movesAs_mobiusPerm (π : Equiv.Perm (Fin 3)) :
    MovesAs (mobiusPerm K π).asIso.hom π := by
  obtain ⟨a, rfl⟩ := S3Word.equivPerm.surjective π
  rw [S3Word.equivPerm_apply, mobiusPerm_toPerm]
  exact movesAs_wordAut a

theorem mobiusPerm_mapFieldPoints (π : Equiv.Perm (Fin 3)) (x : K) (hx : x ∉ punctures K)
    (y : K) (hy : y ∉ punctures K)
    (h : Spectral.pgl2Act (Quartet.permPGL π) (some x) = some y) :
    (mobiusPerm K π).asIso.hom.mapFieldPoints L₁ (pt x hx) = pt y hy :=
  Subtype.ext (movesAs_mobiusPerm π x hx y hy h)

variable {l : ℕ} [Fact l.Prime] [Fact (ringChar K ≠ l)] {F : WeilSheaf K l (legendreBase K)}

/-- The sheaf operator of the mark permutation `π`: pullback along the Möbius automorphism of
`π⁻¹`, so that its trace at `x` is the trace of `F` at the preimage of `x` under `π`. -/
def openPermSheaf (π : Equiv.Perm (Fin 3)) (F : WeilSheaf K l (legendreBase K)) :
    WeilSheaf K l (legendreBase K) :=
  (WeilSheaf.upperStar (mobiusPerm K π⁻¹).asIso.hom).obj F

theorem isLisse_openPermSheaf (π : Equiv.Perm (Fin 3)) (hF : F.IsLisse) :
    (openPermSheaf π F).IsLisse :=
  hF.upperStar _

theorem isPunctuallyPureOfWeight_openPermSheaf (π : Equiv.Perm (Fin 3)) {ι : PadicAlgCl l →+* ℂ}
    {w : ℝ} (hF : F.IsPunctuallyPureOfWeight ι w) :
    (openPermSheaf π F).IsPunctuallyPureOfWeight ι w :=
  hF.upperStar _

theorem finrank_stalk_openPermSheaf (π : Equiv.Perm (Fin 3)) {r : ℕ}
    (hr : ∀ y, Module.finrank (PadicAlgCl l) (F.stalk y).carrier = r)
    (x : (legendreBase K).finitePoints) :
    Module.finrank (PadicAlgCl l) ((openPermSheaf π F).stalk x).carrier = r :=
  finrank_stalk_upperStar_of_const _ hr x

theorem isGeometricallyIrreducible_openPermSheaf (π : Equiv.Perm (Fin 3))
    (hF : F.IsGeometricallyIrreducible) : (openPermSheaf π F).IsGeometricallyIrreducible :=
  isGeometricallyIrreducible_upperStar_of_inv _ (mobiusPerm K π⁻¹).asIso.inv
    (mobiusPerm K π⁻¹).asIso.hom_inv_id (mobiusPerm K π⁻¹).asIso.inv_hom_id hF

/-- Exact trace of the permutation operator: the trace of `F` at the point `y` with
`π(y) = x`. -/
theorem traceFunction_openPermSheaf (π : Equiv.Perm (Fin 3)) (F : WeilSheaf K l (legendreBase K))
    (x : K) (hx : x ∉ punctures K) (y : K) (hy : y ∉ punctures K)
    (h : Spectral.pgl2Act (Quartet.permPGL π) (some y) = some x) :
    (openPermSheaf π F).traceFunction 1 (pt x hx) = F.traceFunction 1 (pt y hy) := by
  rw [openPermSheaf, WeilSheaf.traceFunction_upperStar,
    mobiusPerm_mapFieldPoints π⁻¹ x hx y hy ((pgl2Act_permPGL_inv_iff π _ _).mpr h)]

/-- The permutation operators compose as the permutations, on traces. -/
theorem traceFunction_openPermSheaf_mul (π₁ π₂ : Equiv.Perm (Fin 3))
    (F : WeilSheaf K l (legendreBase K)) (x : K) (hx : x ∉ punctures K) :
    (openPermSheaf π₁ (openPermSheaf π₂ F)).traceFunction 1 (pt x hx) =
      (openPermSheaf (π₁ * π₂) F).traceFunction 1 (pt x hx) := by
  obtain ⟨z, hz, hxz⟩ := exists_pgl2Act_some π₁⁻¹ hx
  obtain ⟨y, hy, hzy⟩ := exists_pgl2Act_some π₂⁻¹ hz
  rw [pgl2Act_permPGL_inv_iff] at hxz hzy
  rw [traceFunction_openPermSheaf π₁ _ x hx z hz hxz,
    traceFunction_openPermSheaf π₂ _ z hz y hy hzy,
    traceFunction_openPermSheaf (π₁ * π₂) _ x hx y hy (by rw [pgl2Act_permPGL_mul, hzy, hxz])]

/-- `openPermSheaf permRr` and `openOneSubSheaf` have the same trace function on `Y(K)`. -/
theorem traceFunction_openPermSheaf_permRr (F : WeilSheaf K l (legendreBase K)) (x : K)
    (hx : x ∉ punctures K) :
    (openPermSheaf permRr F).traceFunction 1 (pt x hx) =
      (openOneSubSheaf F).traceFunction 1 (pt x hx) := by
  rw [traceFunction_openOneSubSheaf, traceFunction_openPermSheaf permRr F x hx (1 - x)
    (one_sub_not_mem_punctures hx) (by rw [pgl2Act_permPGL_permRr, sub_sub_cancel])]

/-- `openPermSheaf permRj` and `openInvSheaf` have the same trace function on `Y(K)`. -/
theorem traceFunction_openPermSheaf_permRj (F : WeilSheaf K l (legendreBase K)) (x : K)
    (hx : x ∉ punctures K) :
    (openPermSheaf permRj F).traceFunction 1 (pt x hx) =
      (openInvSheaf F).traceFunction 1 (pt x hx) := by
  rw [traceFunction_openInvSheaf, traceFunction_openPermSheaf permRj F x hx x⁻¹
    (inv_not_mem_punctures hx)
    (by rw [pgl2Act_permPGL_permRj (inv_ne_zero (ne_zero_of_not_mem_punctures hx)), inv_inv])]

end PointAction

section PermMatch

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K] {l : ℕ} [Fact l.Prime]
  [Fact (ringChar K ≠ l)]

local notation "pt" => puncturedAffineLinePoint K (punctures K)

theorem permTorusMat_apply (π : Equiv.Perm (Fin 3)) (x y : Kˣ) :
    permTorusMat K π x y =
      if Spectral.pgl2Act (Quartet.permPGL π) (some (y : K)) = some (x : K) then 1 else 0 :=
  rfl

/-- **Permutation trace identity for all of `S₃`.** For every mark permutation `π` and every
`x ∈ K \ {0, 1}`, the trace of `openPermSheaf π F` at `x` is the matrix action of
`permTorusMat K π` on the trace of `F` extended by zero to the torus. -/
theorem map_traceFunction_openPermSheaf (ι : PadicAlgCl l →+* ℂ) (π : Equiv.Perm (Fin 3))
    (F : WeilSheaf K l (legendreBase K)) (x : K) (hx : x ∉ punctures K) :
    ι ((openPermSheaf π F).traceFunction 1 (pt x hx)) =
      ∑ y : Kˣ, (permTorusMat K π (torusUnit hx) y : ℂ) * torusTrace ι F y := by
  obtain ⟨y, hy, hxy⟩ := exists_pgl2Act_some π⁻¹ hx
  rw [pgl2Act_permPGL_inv_iff] at hxy
  rw [traceFunction_openPermSheaf π F x hx y hy hxy,
    Finset.sum_eq_single (torusUnit hy) (fun z _ hz ↦ ?_) (by simp), torusTrace_torusUnit,
    permTorusMat_apply, torusUnit_val, torusUnit_val]
  · simp [hxy]
  · have hne : Spectral.pgl2Act (Quartet.permPGL π) (some (z : K)) ≠ some x := by
      intro h
      refine hz (Units.ext ?_)
      have h' := (Spectral.pgl2Act_bijective (Quartet.permPGL π)).1 (h.trans hxy.symm)
      exact Option.some_inj.mp h'
    simp [permTorusMat_apply, hne]

end PermMatch

/-! ## Section 5: masks under the mark permutations -/

section MaskCov

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K]

/-- The Klein mask `χ(x)^{b₀} χ(1 - x)^{b₁}` as a function on `K`. -/
def maskFun (b₀ b₁ : Bool) (x : K) : ℝ :=
  (if b₀ then (quadraticChar K x : ℝ) else 1) * (if b₁ then (quadraticChar K (1 - x) : ℝ) else 1)

theorem maskVal_eq_maskFun (b₀ b₁ : Bool) (x : Kˣ) : maskVal K b₀ b₁ x = maskFun b₀ b₁ (x : K) :=
  rfl

theorem abs_maskFun_le (b₀ b₁ : Bool) (x : K) : |maskFun b₀ b₁ x| ≤ 1 := by
  have h₀ : |(if b₀ then (quadraticChar K x : ℝ) else 1)| ≤ 1 := by
    split_ifs
    exacts [abs_quadraticChar_le_one _, by simp]
  have h₁ : |(if b₁ then (quadraticChar K (1 - x) : ℝ) else 1)| ≤ 1 := by
    split_ifs
    exacts [abs_quadraticChar_le_one _, by simp]
  rw [maskFun, abs_mul]
  nlinarith [abs_nonneg (if b₀ then (quadraticChar K x : ℝ) else 1),
    abs_nonneg (if b₁ then (quadraticChar K (1 - x) : ℝ) else 1)]

private theorem ite_mul_ite_xor (a : ℝ) (ha : a * a = 1) (b c : Bool) :
    (if b then a else 1) * (if c then a else 1) = if xor b c then a else 1 := by
  cases b <;> cases c <;> simp [ha]

private theorem quadraticChar_mul_self {x : K} (hx : x ≠ 0) :
    (quadraticChar K x : ℝ) * (quadraticChar K x : ℝ) = 1 := by
  rw [← Int.cast_mul, ← map_mul, ← sq, quadraticChar_sq_one' hx, Int.cast_one]

/-- On `K \ {0, 1}` masks multiply by `xor`. -/
theorem maskFun_mul {x : K} (h₀ : x ≠ 0) (h₁ : x ≠ 1) (b₀ b₁ c₀ c₁ : Bool) :
    maskFun b₀ b₁ x * maskFun c₀ c₁ x = maskFun (xor b₀ c₀) (xor b₁ c₁) x := by
  rw [maskFun, maskFun, maskFun, mul_mul_mul_comm,
    ite_mul_ite_xor _ (quadraticChar_mul_self h₀),
    ite_mul_ite_xor _ (quadraticChar_mul_self (sub_ne_zero.mpr h₁.symm))]

/-- `π` transports masks: every mask at a point `z ∈ Y` equals a mask at its image under `π`. -/
def MaskCov (π : Equiv.Perm (Fin 3)) : Prop :=
  ∀ b₀ b₁ : Bool, ∃ c₀ c₁ : Bool, ∀ z x : K, z ∉ punctures K →
    Spectral.pgl2Act (Quartet.permPGL π) (some z) = some x → maskFun b₀ b₁ z = maskFun c₀ c₁ x

theorem maskCov_one : MaskCov (K := K) 1 := by
  intro b₀ b₁
  refine ⟨b₀, b₁, fun z x _ h ↦ ?_⟩
  rw [pgl2Act_permPGL_one, Option.some_inj] at h
  rw [h]

theorem maskCov_mul {π₁ π₂ : Equiv.Perm (Fin 3)} (h₁ : MaskCov (K := K) π₁)
    (h₂ : MaskCov (K := K) π₂) : MaskCov (K := K) (π₁ * π₂) := by
  intro b₀ b₁
  obtain ⟨c₀, c₁, hc⟩ := h₂ b₀ b₁
  obtain ⟨d₀, d₁, hd⟩ := h₁ c₀ c₁
  refine ⟨d₀, d₁, fun z x hz h ↦ ?_⟩
  obtain ⟨w, hw, hzw⟩ := exists_pgl2Act_some π₂ hz
  rw [pgl2Act_permPGL_mul, hzw] at h
  rw [hc z w hz hzw, hd w x hw h]

theorem maskCov_permRr : MaskCov (K := K) permRr := by
  intro b₀ b₁
  refine ⟨b₁, b₀, fun z x _ h ↦ ?_⟩
  rw [pgl2Act_permPGL_permRr, Option.some_inj] at h
  subst h
  cases b₀ <;> cases b₁ <;> simp [maskFun, mul_comm]

/-- The mask at `z⁻¹`: `χ(z⁻¹) = χ(z)` and `χ(1 - z⁻¹) = χ(z) χ(1 - z)` (using `χ(-1) = 1`). -/
theorem maskFun_inv (hq : Fintype.card K % 4 = 1) {z : K} (hz : z ∉ punctures K)
    (b₀ b₁ : Bool) : maskFun b₀ b₁ z = maskFun (xor b₀ b₁) b₁ z⁻¹ := by
  have h₀ := ne_zero_of_not_mem_punctures hz
  have hinv : (quadraticChar K z⁻¹ : ℝ) = quadraticChar K z := by
    have hm : (quadraticChar K z⁻¹ : ℝ) * quadraticChar K z = 1 := by
      rw [← Int.cast_mul, ← map_mul, inv_mul_cancel₀ h₀, map_one, Int.cast_one]
    calc (quadraticChar K z⁻¹ : ℝ)
        = (quadraticChar K z⁻¹ : ℝ) * (quadraticChar K z * quadraticChar K z) := by
          rw [quadraticChar_mul_self h₀, mul_one]
      _ = _ := by rw [← mul_assoc, hm, one_mul]
  have hsub : (quadraticChar K (1 - z⁻¹) : ℝ) = quadraticChar K z * quadraticChar K (1 - z) := by
    have he : 1 - z⁻¹ = (-1) * (1 - z) * z⁻¹ := by field_simp; ring
    rw [he, map_mul, map_mul, Basic.quadraticChar_neg_one_of_card_mod_four hq, one_mul,
      Int.cast_mul, hinv, mul_comm]
  have hz2 := quadraticChar_mul_self h₀
  cases b₀ <;> cases b₁ <;> simp only [maskFun, hinv, hsub, ↓reduceIte, Bool.xor_true,
    Bool.xor_false, Bool.not_true, Bool.not_false, mul_one, one_mul, Bool.false_eq_true]
  · linear_combination (-(quadraticChar K (1 - z) : ℝ)) * hz2

theorem maskCov_permRj (hq : Fintype.card K % 4 = 1) : MaskCov (K := K) permRj := by
  intro b₀ b₁
  refine ⟨xor b₀ b₁, b₁, fun z x hz h ↦ ?_⟩
  rw [pgl2Act_permPGL_permRj (ne_zero_of_not_mem_punctures hz), Option.some_inj] at h
  subst h
  exact maskFun_inv hq hz b₀ b₁

theorem maskCov_toPerm (hq : Fintype.card K % 4 = 1) (a : S3Word) :
    MaskCov (K := K) a.toPerm := by
  cases a
  · exact maskCov_one
  · exact maskCov_permRr
  · exact maskCov_permRj hq
  · exact maskCov_mul (maskCov_permRj hq) maskCov_permRr
  · exact maskCov_mul maskCov_permRr (maskCov_permRj hq)
  · exact maskCov_mul (maskCov_mul (maskCov_permRj hq) maskCov_permRr) (maskCov_permRj hq)

/-- **Masks are transported by all of `S₃`.** -/
theorem maskCov (hq : Fintype.card K % 4 = 1) (π : Equiv.Perm (Fin 3)) : MaskCov (K := K) π := by
  obtain ⟨a, rfl⟩ := S3Word.equivPerm.surjective π
  exact maskCov_toPerm hq a

end MaskCov

/-! ## Section 6: products of mask and permutation letters on the torus -/

section RowForm

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K]

/-- On every row `x ∈ K \ {0, 1}` of the torus, `M` is the mark permutation `π` followed by the
Klein mask `(b₀, b₁)`: `M x y = maskVal b x · [π(y) = x]`. -/
def RowForm (M : Matrix Kˣ Kˣ ℝ) (π : Equiv.Perm (Fin 3)) (b₀ b₁ : Bool) : Prop :=
  ∀ x y : Kˣ, (x : K) ≠ 1 → M x y = maskVal K b₀ b₁ x * permTorusMat K π x y

/-- Every row of `M` has absolute sum at most one. -/
def RowBound (M : Matrix Kˣ Kˣ ℝ) : Prop := ∀ x, ∑ y, |M x y| ≤ 1

omit [Fintype K] [DecidableEq K] in
theorem not_mem_punctures_of_ne_one {x : Kˣ} (hx : (x : K) ≠ 1) : (x : K) ∉ punctures K :=
  (not_mem_punctures_iff _).mpr ⟨x.ne_zero, hx⟩

theorem permTorusMat_one_eq : permTorusMat K 1 = 1 := by
  ext x y
  rw [permTorusMat_apply, Matrix.one_apply]
  simp only [pgl2Act_permPGL_one, Option.some_inj]
  by_cases h : x = y
  · subst h
    simp
  · have h' : ¬ (y : K) = x := fun e ↦ h (Units.ext e.symm)
    simp [h, h']

theorem rowForm_one : RowForm (1 : Matrix Kˣ Kˣ ℝ) 1 false false := by
  intro x y _
  rw [permTorusMat_one_eq]
  simp [maskVal]

theorem rowForm_maskMat (b₀ b₁ : Bool) : RowForm (maskMat K b₀ b₁) 1 b₀ b₁ := by
  intro x y _
  rw [permTorusMat_one_eq, maskMat, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs <;> simp_all

theorem rowForm_permTorusMat (π : Equiv.Perm (Fin 3)) :
    RowForm (permTorusMat K π) π false false := by
  intro x y _hx
  simp [maskVal]

theorem permTorusMat_mul_apply_of_pgl2Act (π₁ π₂ : Equiv.Perm (Fin 3)) {x z : Kˣ}
    (hz : Spectral.pgl2Act (Quartet.permPGL π₁) (some (z : K)) = some (x : K)) (y : Kˣ) :
    permTorusMat K π₂ z y = permTorusMat K (π₁ * π₂) x y := by
  rw [permTorusMat_apply, permTorusMat_apply, pgl2Act_permPGL_mul]
  congr 1
  apply propext
  constructor
  · intro h
    rw [h, hz]
  · intro h
    exact (Spectral.pgl2Act_bijective (Quartet.permPGL π₁)).1 (h.trans hz.symm)

theorem rowForm_mul {A B : Matrix Kˣ Kˣ ℝ} {π₁ π₂ : Equiv.Perm (Fin 3)} {b₀ b₁ c₀ c₁ : Bool}
    (hq : Fintype.card K % 4 = 1) (hA : RowForm A π₁ b₀ b₁) (hB : RowForm B π₂ c₀ c₁) :
    ∃ d₀ d₁ : Bool, RowForm (A * B) (π₁ * π₂) d₀ d₁ := by
  obtain ⟨e₀, e₁, he⟩ := maskCov (K := K) hq π₁ c₀ c₁
  refine ⟨xor b₀ e₀, xor b₁ e₁, fun x y hx ↦ ?_⟩
  have hxY := not_mem_punctures_of_ne_one hx
  obtain ⟨z, hz, hxz⟩ := exists_pgl2Act_some π₁⁻¹ hxY
  rw [pgl2Act_permPGL_inv_iff] at hxz
  have hzx : ((torusUnit hz : Kˣ) : K) = z := rfl
  rw [Matrix.mul_apply, Finset.sum_eq_single (torusUnit hz)]
  · rw [hA x _ hx, hB _ y (ne_one_of_not_mem_punctures hz), permTorusMat_apply, hzx,
      ite_eq_left hxz, maskVal_eq_maskFun, maskVal_eq_maskFun,
      maskVal_eq_maskFun, hzx, he z x hz hxz,
      ← permTorusMat_mul_apply_of_pgl2Act π₁ π₂ (z := torusUnit hz) hxz y, mul_one,
      ← mul_assoc, maskFun_mul x.ne_zero hx]
  · intro w _ hw
    have hne : Spectral.pgl2Act (Quartet.permPGL π₁) (some (w : K)) ≠ some (x : K) := by
      intro h
      exact hw (Units.ext (Option.some_inj.mp
        ((Spectral.pgl2Act_bijective (Quartet.permPGL π₁)).1 (h.trans hxz.symm))))
    rw [hA x w hx, permTorusMat_apply, ite_eq_right_of_eq_false _ _ (eq_false hne), mul_zero,
      zero_mul]
  · simp

theorem rowBound_permTorusMat (π : Equiv.Perm (Fin 3)) : RowBound (permTorusMat K π) := by
  intro x
  have h : ∀ y, |permTorusMat K π x y| =
      if Spectral.pgl2Act (Quartet.permPGL π) (some (y : K)) = some (x : K) then 1 else 0 := by
    intro y
    rw [permTorusMat_apply]
    split_ifs <;> simp
  simp_rw [h]
  rw [Finset.sum_boole, Nat.cast_le_one]
  refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
  rw [Finset.mem_filter] at ha hb
  exact Units.ext (Option.some_inj.mp
    ((Spectral.pgl2Act_bijective (Quartet.permPGL π)).1 (ha.2.trans hb.2.symm)))

theorem rowBound_maskMat (b₀ b₁ : Bool) : RowBound (maskMat K b₀ b₁) := by
  intro x
  rw [maskMat, Finset.sum_eq_single x (fun y _ hy ↦ by simp [Matrix.diagonal_apply_ne _ hy.symm])
    (by simp), Matrix.diagonal_apply_eq, maskVal_eq_maskFun]
  exact abs_maskFun_le _ _ _

theorem rowBound_one : RowBound (1 : Matrix Kˣ Kˣ ℝ) := by
  intro x
  rw [Finset.sum_eq_single x (fun y _ hy ↦ by simp [Matrix.one_apply_ne hy.symm]) (by simp)]
  simp

theorem rowBound_mul {A B : Matrix Kˣ Kˣ ℝ} (hA : RowBound A) (hB : RowBound B) :
    RowBound (A * B) := by
  intro x
  calc ∑ y, |(A * B) x y| ≤ ∑ y, ∑ z, |A x z| * |B z y| := by
        refine Finset.sum_le_sum fun y _ ↦ ?_
        rw [Matrix.mul_apply]
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
        simp_rw [abs_mul]
    _ = ∑ z, |A x z| * ∑ y, |B z y| := by
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum]
    _ ≤ ∑ z, |A x z| * 1 :=
        Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (hB z) (abs_nonneg _)
    _ ≤ 1 := by simpa using hA x

/-- A word of mask and permutation letters only (no conference step). -/
def IsMaskPermWord (g : List DetLetter) : Prop := ∀ l ∈ g, l ≠ .confStep

/-- **Structure of mask-and-permutation words.** The torus matrix of a word without conference
steps acts on the rows over `K \ {0, 1}` as a single mark permutation followed by a single Klein
mask, and all its rows have absolute sum at most one. -/
theorem exists_rowForm_evalOpenPath (hq : Fintype.card K % 4 = 1) :
    ∀ g : List DetLetter, IsMaskPermWord g →
      ∃ (π : Equiv.Perm (Fin 3)) (b₀ b₁ : Bool),
        RowForm (evalOpenPath K hq (g.map .det)) π b₀ b₁ ∧
          RowBound (evalOpenPath K hq (g.map .det))
  | [], _ => ⟨1, false, false, rowForm_one, rowBound_one⟩
  | l :: g, hg => by
    obtain ⟨π, b₀, b₁, hF, hB⟩ :=
      exists_rowForm_evalOpenPath hq g fun l' hl' ↦ hg l' (List.mem_cons_of_mem _ hl')
    have hl : l ≠ .confStep := hg l List.mem_cons_self
    rw [List.map_cons, evalOpenPath]
    cases l with
    | mask c₀ c₁ =>
      obtain ⟨d₀, d₁, h⟩ := rowForm_mul hq (rowForm_maskMat c₀ c₁) hF
      exact ⟨_, d₀, d₁, h, rowBound_mul (rowBound_maskMat c₀ c₁) hB⟩
    | perm σ =>
      obtain ⟨d₀, d₁, h⟩ := rowForm_mul hq (rowForm_permTorusMat σ) hF
      exact ⟨_, d₀, d₁, h, rowBound_mul (rowBound_permTorusMat σ) hB⟩
    | confStep => exact absurd rfl hl

end RowForm

/-! ## Section 7: pointwise and twisted Sato–Tate bounds for the Legendre family -/

section Analytic

open Polynomial Chebyshev QuadraticKummer MellinSheaf

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]

local notation "pt" => puncturedAffineLinePoint K (punctures K)
local notation "q" => (Fintype.card K : ℝ)

omit [DecidableEq K] [Fact (ringChar K ≠ 2)] in
private lemma filter_not_mem_punctures' [DecidableEq K] :
    Finset.univ.filter (· ∉ punctures K) = (Finset.univ.erase (0 : K)).erase 1 := by
  ext a
  simp [punctures, and_comm]

/-- **Hasse bound from purity.** For `a ∈ K \ {0, 1}`, `|U_k(V(a) / 2)| ≤ k + 1`; this is the
punctual purity of `Sym^k` of the Legendre sheaf at the rational point `a`. -/
theorem abs_chebyshev_legendreV_le (k : ℕ) {a : K} (h₀ : a ≠ 0) (h₁ : a ≠ 1) :
    |(U ℝ k).eval (legendreV K a / 2)| ≤ k + 1 := by
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  have hw := (isPunctuallyPureOfWeight_legendreSymPower K 2 ι k).hasWeightsAtMost
  have h := WeilSheaf.norm_map_traceFunction_le hw 1 (legendreBasePoint K a h₀ h₁)
  rw [map_traceFunction_legendreSymPower_signed ι k a, finrank_stalk_legendreSymPower, pow_one,
    Complex.norm_real, Real.norm_eq_abs, Nat.card_eq_fintype_card] at h
  set Q := q ^ ((k : ℝ) / 2)
  have hQ : 0 < Q := Real.rpow_pos_of_pos (by exact_mod_cast Fintype.card_pos) _
  rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hQ] at h
  push_cast at h
  nlinarith

/-- Every diagonal entry of an ordinary insertion is at most `k + 1` in absolute value. -/
theorem abs_chebyshev_torus_le (k : ℕ) (x : Kˣ) :
    |(U ℝ k).eval (legendreV K x / 2)| ≤ k + 1 := by
  by_cases hx : (x : K) = 1
  · rw [hx, legendreV_one, div_div]
    have hq1 : (1 : ℝ) < q := by exact_mod_cast Fintype.one_lt_card
    have hsq : 1 ≤ Real.sqrt q := Real.one_le_sqrt.mpr hq1.le
    have ht : |(-1 / (Real.sqrt q * 2))| ≤ 1 := by
      rw [abs_div, abs_neg, abs_one, abs_of_pos (by positivity), div_le_one (by positivity)]
      linarith
    have h := abs_chebyshev_U_eval_le k ht
    push_cast at h
    exact h
  · exact abs_chebyshev_legendreV_le k x.ne_zero hx

omit [Fact (ringChar K ≠ 2)] in
/-- The Legendre potential is invariant under `x ↦ 1 - x` when `q ≡ 1 (mod 4)`. -/
theorem legendreV_one_sub (hq : Fintype.card K % 4 = 1) (a : K) :
    legendreV K (1 - a) = legendreV K a := by
  rw [legendreV, legendreV]
  congr 1
  refine Fintype.sum_equiv (Equiv.subLeft 1) _ _ fun t ↦ ?_
  change _ = (quadraticChar K ((1 - t) * (1 - t - 1) * (1 - t - a)) : ℝ)
  rw [show (1 - t) * (1 - t - 1) * (1 - t - a) = (-1) * (t * (t - 1) * (t - (1 - a))) by ring,
    map_mul (quadraticChar K) (-1), Basic.quadraticChar_neg_one_of_card_mod_four hq, one_mul]

omit [Fact (ringChar K ≠ 2)] in
/-- Reindexing a sum over `K \ {0, 1}` by `x ↦ 1 - x`. -/
theorem sum_punctured_one_sub {M : Type*} [AddCommMonoid M] (f : K → M) :
    ∑ a ∈ (Finset.univ.erase (0 : K)).erase 1, f (1 - a) =
      ∑ a ∈ (Finset.univ.erase (0 : K)).erase 1, f a := by
  refine Finset.sum_nbij' (fun a ↦ 1 - a) (fun a ↦ 1 - a) ?_ ?_ (fun a _ ↦ by ring)
    (fun a _ ↦ by ring) (fun _ _ ↦ rfl)
  all_goals
    intro a ha
    rw [Finset.mem_erase, Finset.mem_erase] at ha
    rw [Finset.mem_erase, Finset.mem_erase]
    exact ⟨fun h ↦ ha.2.1 (by linear_combination -h), fun h ↦ ha.1 (by linear_combination -h),
      Finset.mem_univ _⟩

end Analytic

section TwistSheaves

open QuadraticKummer MellinSheaf

variable {K : Type u} [Field K] [Finite K] [Fact (ringChar K ≠ 2)]

/-- The sheaf `ℒ_χ(1 - x) ⊗ Sym^k` on `Y`, realizing the mask `d₁`. -/
def twistOne (k : ℕ) : WeilSheaf K 2 (legendreBase K) :=
  KatzMC.kummerTwist (complementMap K) (legendreSymPower K 2 k)

/-- The sheaf `ℒ_χ(x) ⊗ ℒ_χ(1 - x) ⊗ Sym^k` on `Y`, realizing the mask `d₀ d₁`. -/
def twistBoth (k : ℕ) : WeilSheaf K 2 (legendreBase K) :=
  KatzMC.kummerTwist (parameterMap K) (twistOne k)

theorem isLisse_twistOne (k : ℕ) : (twistOne (K := K) k).IsLisse :=
  KatzMC.isLisse_kummerTwist _ (isLisse_legendreSymPower K 2 k)

theorem isLisse_twistBoth (k : ℕ) : (twistBoth (K := K) k).IsLisse :=
  KatzMC.isLisse_kummerTwist _ (isLisse_twistOne k)

theorem isGeometricallyIrreducible_twistOne (k : ℕ) :
    (twistOne (K := K) k).IsGeometricallyIrreducible :=
  NecklaceMC.isGeometricallyIrreducible_kummerTwist _
    (LegendreSymIrred.isGeometricallyIrreducible_legendreSymPower K 2 k)

theorem isGeometricallyIrreducible_twistBoth (k : ℕ) :
    (twistBoth (K := K) k).IsGeometricallyIrreducible :=
  NecklaceMC.isGeometricallyIrreducible_kummerTwist _ (isGeometricallyIrreducible_twistOne k)

theorem finrank_stalk_twistOne (k : ℕ) (x : (legendreBase K).finitePoints) :
    Module.finrank (PadicAlgCl 2) ((twistOne (K := K) k).stalk x).carrier = k + 1 := by
  rw [twistOne, KatzMC.finrank_stalk_kummerTwist, finrank_stalk_legendreSymPower]

theorem finrank_stalk_twistBoth (k : ℕ) (x : (legendreBase K).finitePoints) :
    Module.finrank (PadicAlgCl 2) ((twistBoth (K := K) k).stalk x).carrier = k + 1 := by
  rw [twistBoth, KatzMC.finrank_stalk_kummerTwist, finrank_stalk_twistOne]

theorem isPunctuallyPureOfWeight_twistOne (k : ℕ) (ι : PadicAlgCl 2 →+* ℂ) :
    (twistOne (K := K) k).IsPunctuallyPureOfWeight ι k :=
  KatzMC.isPunctuallyPureOfWeight_kummerTwist _ (isPunctuallyPureOfWeight_legendreSymPower K 2 ι k)

theorem isPunctuallyPureOfWeight_twistBoth (k : ℕ) (ι : PadicAlgCl 2 →+* ℂ) :
    (twistBoth (K := K) k).IsPunctuallyPureOfWeight ι k :=
  KatzMC.isPunctuallyPureOfWeight_kummerTwist _ (isPunctuallyPureOfWeight_twistOne k ι)

/-- The Euler characteristic of `ℒ_χ(1 - x) ⊗ Sym^k`, compared with the untwisted Mellin
sheaf `mellinLegendreSymPower K 2 1 k` through the Frobenius traces over every extension. -/
theorem eulerChar_twistOne (k : ℕ) :
    compactlySupportedEulerChar (twistOne (K := K) k) = -((k : ℤ) + 1) := by
  obtain ⟨e⟩ := nonempty_iso_kummerSheaf_one K 2
  refine Eq.trans ?_ (LegendreSymEuler.eulerChar_mellinLegendreSymPower_two K 1 k)
  refine TameRH.eulerChar_galois_congr _ _ (RingEquiv.refl _) fun n _ x ↦ ?_
  rw [RingEquiv.refl_apply, LegendreSymEuler.mellinLegendreSymPower,
    WeilSheaf.traceFunction_tensorObj, parameterLine, WeilSheaf.traceFunction_upperStar,
    WeilSheaf.traceFunction_eq_of_iso e, WeilSheaf.traceFunction_adicConstant, mul_one]
  rfl

/-- The Euler characteristic of `ℒ_χ(x) ⊗ ℒ_χ(1 - x) ⊗ Sym^k`, compared with the quadratic
Mellin sheaf `mellinLegendreSymPower K 2 χ k`. -/
theorem eulerChar_twistBoth (k : ℕ) :
    compactlySupportedEulerChar (twistBoth (K := K) k) = -((k : ℤ) + 1) := by
  classical
  let _ := Fintype.ofFinite K
  obtain ⟨e⟩ := nonempty_iso_kummerSheaf_quadratic (K := K) 2
  refine Eq.trans ?_ (LegendreSymEuler.eulerChar_mellinLegendreSymPower_two K
    (MulChar.ringHomComp (quadraticChar K) (Int.castRingHom (PadicAlgCl 2))) k)
  refine TameRH.eulerChar_galois_congr _ _ (RingEquiv.refl _) fun n _ x ↦ ?_
  rw [RingEquiv.refl_apply, LegendreSymEuler.mellinLegendreSymPower,
    WeilSheaf.traceFunction_tensorObj, parameterLine, WeilSheaf.traceFunction_upperStar,
    WeilSheaf.traceFunction_eq_of_iso e, twistBoth, KatzMC.traceFunction_kummerTwist,
    quadraticKummerPullback, WeilSheaf.traceFunction_upperStar, mul_comm]
  rfl

end TwistSheaves

/-! ## Section 8: the twisted Sato–Tate sums -/

section TwistedSatoTate

open Polynomial Chebyshev QuadraticKummer MellinSheaf

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]

local notation "pt" => puncturedAffineLinePoint K (punctures K)
local notation "q" => (Fintype.card K : ℝ)

/-- A geometrically irreducible lisse sheaf on `Y` of rank `k + 1 ≥ 2`, punctually pure of weight
`k`, with Euler characteristic `-(k + 1)`, has `|∑_{x ∈ Y(K)} t(x)| ≤ (k + 1) q^{k/2} √q`. -/
theorem norm_sum_trace_le_of_eulerChar {G : WeilSheaf K 2 (legendreBase K)} (k : ℕ) (hk : 1 ≤ k)
    (hL : G.IsLisse) (hi : G.IsGeometricallyIrreducible)
    (hr : ∀ x, Module.finrank (PadicAlgCl 2) (G.stalk x).carrier = k + 1)
    (ι : PadicAlgCl 2 →+* ℂ) (hw : G.IsPunctuallyPureOfWeight ι k)
    (he : compactlySupportedEulerChar G = -((k : ℤ) + 1)) :
    ‖∑ x ∈ Finset.univ.filter (· ∉ punctures K),
      if hx : x ∉ punctures K then ι (G.traceFunction 1 (pt x hx)) else 0‖ ≤
      (k + 1 : ℝ) * (q ^ ((k : ℝ) / 2) * Real.sqrt q) := by
  have : IrreducibleSpace (legendreBase K ↘ Spec (.of K)).geometricFiber :=
    (NecklaceMC.puncturedDatum _ _ hL).irreducibleSpace_geometricFiber
  let x := parameterPoint (-1 : K) (neg_ne_zero.mpr one_ne_zero) (fun h ↦
    Ring.two_ne_zero (Fact.out : ringChar K ≠ 2)
      (by rw [← one_add_one_eq_two, ← neg_eq_iff_add_eq_zero]; exact h))
  have hr2 : 2 ≤ Module.finrank (PadicAlgCl 2) (G.stalk x).carrier := by rw [hr]; omega
  have hc :=
    NecklaceMC.subsingleton_geometricCoinvariants_of_geometricallyIrreducible_of_two_le_finrank
    hi hr2
  have he' := finrank_h1_eq_of_eulerChar (b := 3) (r := k + 1) hL hc (by decide) (by
    rw [he]
    push_cast
    ring)
  have hp : (punctures K).card = 2 := by rw [punctures_eq]; simp
  have hs := norm_sum_puncturedAffineLine_le_of_finrank_le («S» := punctures K) (r := k + 1)
    hL hc hw (by rw [he', hp])
  refine hs.trans (le_of_eq ?_)
  rw [hp, Nat.card_eq_fintype_card, show ((k : ℝ) + 1) / 2 = (k : ℝ) / 2 + 1 / 2 by ring,
    Real.rpow_add (by exact_mod_cast Fintype.card_pos), ← Real.sqrt_eq_rpow]
  push_cast
  ring

/-- From a sheaf bound to a bound on the real trace sum. -/
theorem abs_sum_le_of_trace {G : WeilSheaf K 2 (legendreBase K)} (k : ℕ)
    (ι : PadicAlgCl 2 →+* ℂ) (f : K → ℝ)
    (htr : ∀ (x : K) (hx : x ∉ punctures K), ι (G.traceFunction 1 (pt x hx)) =
      (((-1 : ℝ) ^ k * q ^ ((k : ℝ) / 2) * f x : ℝ) : ℂ))
    (hb : ‖∑ x ∈ Finset.univ.filter (· ∉ punctures K),
      if hx : x ∉ punctures K then ι (G.traceFunction 1 (pt x hx)) else 0‖ ≤
      (k + 1 : ℝ) * (q ^ ((k : ℝ) / 2) * Real.sqrt q)) :
    |∑ a ∈ (Finset.univ.erase (0 : K)).erase 1, f a| ≤ (k + 1 : ℝ) * Real.sqrt q := by
  set Q := q ^ ((k : ℝ) / 2)
  have hQ : 0 < Q := Real.rpow_pos_of_pos (by exact_mod_cast Fintype.card_pos) _
  have hsum : (∑ x ∈ Finset.univ.filter (· ∉ punctures K),
      if hx : x ∉ punctures K then ι (G.traceFunction 1 (pt x hx)) else 0) =
      (((-1 : ℝ) ^ k * Q * ∑ a ∈ (Finset.univ.erase (0 : K)).erase 1, f a : ℝ) : ℂ) := by
    rw [filter_not_mem_punctures', Finset.mul_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hne : a ∉ punctures K := by
      rw [← filter_not_mem_punctures'] at ha
      exact (Finset.mem_filter.mp ha).2
    rw [dite_eq_left hne, htr]
  rw [hsum, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul, abs_of_pos hQ] at hb
  nlinarith

theorem map_traceFunction_twistOne (ι : PadicAlgCl 2 →+* ℂ) (k : ℕ) (x : K)
    (hx : x ∉ punctures K) :
    ι ((twistOne (K := K) k).traceFunction 1 (pt x hx)) =
      (((-1 : ℝ) ^ k * q ^ ((k : ℝ) / 2) *
        ((U ℝ k).eval (legendreV K x / 2) * maskFun false true x) : ℝ) : ℂ) := by
  rw [twistOne, KatzMC.traceFunction_kummerTwist, ← legendreBasePoint_eq hx, map_mul,
    map_traceFunction_legendreSymPower_signed ι k x, quadraticKummerPullback,
    WeilSheaf.traceFunction_upperStar, complementMap_point, traceFunction_quadraticKummerSheaf_one,
    Units.val_mk0, map_intCast]
  simp only [maskFun, Bool.false_eq_true, ↓reduceIte, one_mul]
  push_cast
  ring

theorem map_traceFunction_twistBoth (ι : PadicAlgCl 2 →+* ℂ) (k : ℕ) (x : K)
    (hx : x ∉ punctures K) :
    ι ((twistBoth (K := K) k).traceFunction 1 (pt x hx)) =
      (((-1 : ℝ) ^ k * q ^ ((k : ℝ) / 2) *
        ((U ℝ k).eval (legendreV K x / 2) * maskFun true true x) : ℝ) : ℂ) := by
  rw [twistBoth, KatzMC.traceFunction_kummerTwist, map_mul, map_traceFunction_twistOne ι k x hx,
    ← legendreBasePoint_eq hx, quadraticKummerPullback, WeilSheaf.traceFunction_upperStar,
    parameterMap_point, traceFunction_quadraticKummerSheaf_one, Units.val_mk0, map_intCast]
  simp only [maskFun, Bool.false_eq_true, ↓reduceIte, one_mul]
  push_cast
  ring

/-- **Twisted Sato–Tate cancellation for every Klein mask.** For `k ≥ 1` and every mask
`(b₀, b₁)`, `|∑_{a ∈ K \ {0, 1}} U_k(V(a) / 2) χ(a)^{b₀} χ(1 - a)^{b₁}| ≤ (k + 1) √q`.
The untwisted case is the unconditional Sato–Tate bound; the masks `d₁` and `d₀ d₁` use the
geometrically irreducible Kummer twists of `Sym^k`, whose Euler characteristics are those of the
Mellin sheaves; the mask `d₀` reduces to `d₁` by `x ↦ 1 - x`. -/
theorem abs_sum_chebyshev_maskFun_le (hq : Fintype.card K % 4 = 1) (k : ℕ) (hk : 1 ≤ k)
    (b₀ b₁ : Bool) :
    |∑ a ∈ (Finset.univ.erase (0 : K)).erase 1,
      (U ℝ k).eval (legendreV K a / 2) * maskFun b₀ b₁ a| ≤ (k + 1 : ℝ) * Real.sqrt q := by
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  have h01 : |∑ a ∈ (Finset.univ.erase (0 : K)).erase 1,
      (U ℝ k).eval (legendreV K a / 2) * maskFun false true a| ≤ (k + 1 : ℝ) * Real.sqrt q :=
    abs_sum_le_of_trace k ι _ (map_traceFunction_twistOne ι k)
      (norm_sum_trace_le_of_eulerChar k hk (isLisse_twistOne k)
        (isGeometricallyIrreducible_twistOne k) (finrank_stalk_twistOne k) ι
        (isPunctuallyPureOfWeight_twistOne k ι) (eulerChar_twistOne k))
  cases b₀ <;> cases b₁
  · simpa [maskFun] using LegendreSatoTate.norm_sum_legendreV_le K k hk
  · exact h01
  · rw [← sum_punctured_one_sub]
    convert h01 using 3 with a _
    rw [legendreV_one_sub hq]
    simp [maskFun]
  · exact abs_sum_le_of_trace k ι _ (map_traceFunction_twistBoth ι k)
      (norm_sum_trace_le_of_eulerChar k hk (isLisse_twistBoth k)
        (isGeometricallyIrreducible_twistBoth k) (finrank_stalk_twistBoth k) ι
        (isPunctuallyPureOfWeight_twistBoth k ι) (eulerChar_twistBoth k))

end TwistedSatoTate

/-! ## Section 9: unconditional `thm:open` bounds for an ordinary insertion between mask and
permutation words -/

section OpenBound

open Polynomial Chebyshev

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K]

local notation "q" => (Fintype.card K : ℝ)

/-- A sum over the torus without the puncture `x = 1` is a sum over `K \ {0, 1}`. -/
theorem sum_units_erase_one (f : K → ℝ) :
    ∑ x ∈ (Finset.univ : Finset Kˣ).erase 1, f x =
      ∑ a ∈ (Finset.univ.erase (0 : K)).erase 1, f a := by
  have h1 := sum_units_eq_one_add f
  rw [← Finset.add_sum_erase (Finset.univ : Finset Kˣ) (fun x : Kˣ ↦ f x) (Finset.mem_univ 1),
    Units.val_one] at h1
  exact add_left_cancel h1

/-- **Fixed points.** A non-identity mark permutation fixes at most two points of the torus. -/
theorem sum_permTorusMat_diag_le (π : Equiv.Perm (Fin 3)) (hπ : π ≠ 1) :
    ∑ x : Kˣ, permTorusMat K π x x ≤ 2 := by
  have h : ∑ x : Kˣ, permTorusMat K π x x = ((Finset.univ.filter fun x : Kˣ ↦
      Spectral.pgl2Act (Quartet.permPGL π) (some (x : K)) = some (x : K)).card : ℝ) := by
    simp_rw [permTorusMat_apply]
    rw [Finset.sum_boole]
  rw [h]
  norm_cast
  by_contra hc
  rw [not_le] at hc
  obtain ⟨a, ha, b, hb, c, hc', hab, hac, hbc⟩ := Finset.two_lt_card.mp hc
  rw [Finset.mem_filter] at ha hb hc'
  have hne : ∀ {u v : Kˣ}, u ≠ v → (some (u : K) : Option K) ≠ some (v : K) :=
    fun huv h ↦ huv (Units.ext (Option.some_inj.mp h))
  have hg : Quartet.permPGL (K := K) π = 1 :=
    Spectral.pgl2Act_eq_of_eq_three (hne hab) (hne hac) (hne hbc)
      (by rw [ha.2, Spectral.pgl2Act_one]) (by rw [hb.2, Spectral.pgl2Act_one])
      (by rw [hc'.2, Spectral.pgl2Act_one])
  refine hπ (Equiv.ext fun i ↦ ?_)
  have hi := Quartet.pgl2Act_permPGL (K := K) π i
  rw [hg, Spectral.pgl2Act_one] at hi
  simpa using (Quartet.refMark_injective (K := K) hi).symm

/-- The trace of `g₁ · O_{k+1} · g₂` is the diagonal pairing of the ordinary insertion with the
cyclically rotated deterministic word `g₂ g₁`. -/
theorem trace_evalOpenPath_conj_ordinary (hq : Fintype.card K % 4 = 1) (g₁ g₂ : List DetLetter)
    (k : ℕ) :
    (evalOpenPath K hq (g₁.map .det ++ [.ordinary (k + 1)] ++ g₂.map .det)).trace =
      ∑ x : Kˣ, (U ℝ k).eval (legendreV K x / 2) *
        evalOpenPath K hq ((g₂ ++ g₁).map .det) x x := by
  rw [evalOpenPath_append, evalOpenPath_append, List.map_append, evalOpenPath_append K hq,
    Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [evalOpenPath, evalOpenLetter, Matrix.mul_one]
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Matrix.diag_apply, ordinaryOp, Matrix.diagonal_mul, Nat.add_sub_cancel,
    torusVertexV_eq_legendreV hq]

variable [Fact (ringChar K ≠ 2)]

/-- **Unconditional multi-letter `thm:open` bound (trace form).** For `k ≥ 1` and any two words
`g₁, g₂` of mask and permutation letters, `|Tr(g₁ · O_{k+1} · g₂)| ≤ (k + 1)(3 + √q)` on the
full torus. If the net mark permutation of `g₂ g₁` is not the identity, the trace sees at most
two fixed points and the puncture; otherwise it is the twisted Sato–Tate sum of the net Klein
mask plus the puncture. -/
theorem abs_trace_evalOpenPath_conj_ordinary_le (hq : Fintype.card K % 4 = 1)
    {g₁ g₂ : List DetLetter} (h₁ : IsMaskPermWord g₁) (h₂ : IsMaskPermWord g₂) (k : ℕ)
    (hk : 1 ≤ k) :
    |(evalOpenPath K hq (g₁.map .det ++ [.ordinary (k + 1)] ++ g₂.map .det)).trace| ≤
      (k + 1 : ℝ) * (3 + Real.sqrt q) := by
  have hg : IsMaskPermWord (g₂ ++ g₁) := fun l hl ↦ (List.mem_append.mp hl).elim (h₂ l) (h₁ l)
  obtain ⟨π, b₀, b₁, hF, hB⟩ := exists_rowForm_evalOpenPath hq _ hg
  set M := evalOpenPath K hq ((g₂ ++ g₁).map .det)
  have hd : ∀ x : Kˣ, |(U ℝ k).eval (legendreV K x / 2)| ≤ k + 1 := abs_chebyshev_torus_le k
  have hs : 0 ≤ Real.sqrt q := Real.sqrt_nonneg _
  rw [trace_evalOpenPath_conj_ordinary hq, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Kˣ))]
  have hM1 : |M 1 1| ≤ 1 :=
    (Finset.single_le_sum (fun y _ ↦ abs_nonneg (M 1 y)) (Finset.mem_univ 1)).trans (hB 1)
  have h1 : |(U ℝ k).eval (legendreV K ((1 : Kˣ) : K) / 2) * M 1 1| ≤ k + 1 := by
    rw [abs_mul]
    nlinarith [abs_nonneg ((U ℝ k).eval (legendreV K ((1 : Kˣ) : K) / 2)),
      abs_nonneg (M 1 1), hd 1]
  have hne : ∀ x ∈ (Finset.univ : Finset Kˣ).erase 1, (x : K) ≠ 1 := fun x hx h ↦
    (Finset.mem_erase.mp hx).1 (Units.ext (h.trans Units.val_one.symm))
  refine (abs_add_le _ _).trans ?_
  by_cases hπ : π = 1
  · subst hπ
    have hsum : ∑ x ∈ (Finset.univ : Finset Kˣ).erase 1,
        (U ℝ k).eval (legendreV K x / 2) * M x x =
        ∑ a ∈ (Finset.univ.erase (0 : K)).erase 1,
          (U ℝ k).eval (legendreV K a / 2) * maskFun b₀ b₁ a := by
      rw [← sum_units_erase_one]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [hF x x (hne x hx), permTorusMat_one_eq, Matrix.one_apply_eq, mul_one,
        maskVal_eq_maskFun]
    rw [hsum]
    have h2 := abs_sum_chebyshev_maskFun_le hq k hk b₀ b₁
    nlinarith
  · have h2 : |∑ x ∈ (Finset.univ : Finset Kˣ).erase 1,
        (U ℝ k).eval (legendreV K x / 2) * M x x| ≤ (k + 1) * 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ x ∈ (Finset.univ : Finset Kˣ).erase 1, |(U ℝ k).eval (legendreV K x / 2) * M x x|
          ≤ ∑ x ∈ (Finset.univ : Finset Kˣ).erase 1, (k + 1 : ℝ) * permTorusMat K π x x := by
            refine Finset.sum_le_sum fun x hx ↦ ?_
            rw [hF x x (hne x hx), abs_mul, abs_mul, maskVal_eq_maskFun]
            have hP : |permTorusMat K π x x| = permTorusMat K π x x := by
              rw [permTorusMat_apply]
              split_ifs <;> simp
            rw [hP]
            have hP0 : 0 ≤ permTorusMat K π x x := hP ▸ abs_nonneg _
            have h := mul_le_mul (hd x) (mul_le_mul_of_nonneg_right
              (abs_maskFun_le b₀ b₁ (x : K)) hP0)
              (mul_nonneg (abs_nonneg _) hP0) (by positivity)
            rwa [one_mul] at h
        _ ≤ ∑ x : Kˣ, (k + 1 : ℝ) * permTorusMat K π x x := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) ?_
            intro x _ _
            refine mul_nonneg (by positivity) ?_
            rw [permTorusMat_apply]
            split_ifs <;> norm_num
        _ ≤ (k + 1) * 2 := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (sum_permTorusMat_diag_le π hπ) (by positivity)
    nlinarith

/-- **Unconditional multi-letter `thm:open` bound.** For every `k ≥ 1` and all words `g₁, g₂` of
mask and permutation letters, the normalized full-torus trace of `g₁ · O_{k+1} · g₂` is at most
`(k + 1)(3 + √q) / (q - 1)`. -/
theorem abs_openPathNormTrace_conj_ordinary_le (hq : Fintype.card K % 4 = 1)
    {g₁ g₂ : List DetLetter} (h₁ : IsMaskPermWord g₁) (h₂ : IsMaskPermWord g₂) (k : ℕ)
    (hk : 1 ≤ k) :
    |openPathNormTrace K hq (g₁.map .det ++ [.ordinary (k + 1)] ++ g₂.map .det)| ≤
      (k + 1 : ℝ) * (3 + Real.sqrt q) / (q - 1) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast Fintype.one_lt_card
  have hcard : (Fintype.card Kˣ : ℝ) = q - 1 := by
    rw [Fintype.card_units, Nat.cast_sub Fintype.one_lt_card.le, Nat.cast_one]
  rw [openPathNormTrace, abs_div, hcard, abs_of_pos (show (0 : ℝ) < q - 1 by linarith)]
  exact div_le_div_of_nonneg_right (abs_trace_evalOpenPath_conj_ordinary_le hq h₁ h₂ k hk)
    (by linarith)

/-- The same bound in the form `C(k) / √q`: `|·| ≤ 4(k + 1) / √q`, with a constant linear in
`k + 1` and independent of `q`. -/
theorem abs_openPathNormTrace_conj_ordinary_le_inv_sqrt (hq : Fintype.card K % 4 = 1)
    {g₁ g₂ : List DetLetter} (h₁ : IsMaskPermWord g₁) (h₂ : IsMaskPermWord g₂) (k : ℕ)
    (hk : 1 ≤ k) :
    |openPathNormTrace K hq (g₁.map .det ++ [.ordinary (k + 1)] ++ g₂.map .det)| ≤
      4 * (k + 1 : ℝ) / Real.sqrt q := by
  refine (abs_openPathNormTrace_conj_ordinary_le hq h₁ h₂ k hk).trans ?_
  have hq5 : (5 : ℝ) ≤ q := by
    have h1 := Fintype.one_lt_card (α := K)
    have : 5 ≤ Fintype.card K := by omega
    exact_mod_cast this
  set s := Real.sqrt q
  have hs2 : s * s = q := Real.mul_self_sqrt (by linarith)
  have hs : 2 ≤ s := by nlinarith [Real.sqrt_nonneg q]
  rw [div_le_div_iff₀ (by nlinarith) (by linarith)]
  have hk0 : (0 : ℝ) ≤ k + 1 := by positivity
  nlinarith [mul_nonneg hk0 (by nlinarith : (0 : ℝ) ≤ 3 * s * s - 3 * s - 4)]

end OpenBound

/-! ## Section 10: words of masks and permutations alone -/

section DetWords

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K]

local notation "q" => (Fintype.card K : ℝ)

omit [DecidableEq K] in
/-- Reindexing a sum over `K \ {0, 1}` by `x ↦ 1 / x`. -/
theorem sum_punctured_inv [DecidableEq K] {M : Type*} [AddCommMonoid M] (f : K → M) :
    ∑ a ∈ (Finset.univ.erase (0 : K)).erase 1, f a⁻¹ =
      ∑ a ∈ (Finset.univ.erase (0 : K)).erase 1, f a := by
  refine Finset.sum_nbij' (fun a ↦ a⁻¹) (fun a ↦ a⁻¹) ?_ ?_ (fun a _ ↦ inv_inv a)
    (fun a _ ↦ inv_inv a) (fun _ _ ↦ rfl)
  all_goals
    intro a ha
    rw [Finset.mem_erase, Finset.mem_erase] at ha
    rw [Finset.mem_erase, Finset.mem_erase]
    exact ⟨fun h ↦ ha.1 (inv_eq_one.mp h), inv_ne_zero ha.2.1, Finset.mem_univ _⟩

variable [Fact (ringChar K ≠ 2)]

theorem sum_punctured_quadraticChar :
    ∑ a ∈ (Finset.univ.erase (0 : K)).erase 1, (quadraticChar K a : ℝ) = -1 := by
  have h : ∑ a : K, (quadraticChar K a : ℝ) = 0 := by
    exact_mod_cast quadraticChar_sum_zero (Fact.out : ringChar K ≠ 2)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K)),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ (1 : K)⟩),
    quadraticChar_zero, map_one] at h
  push_cast at h
  linarith

/-- For every nontrivial Klein mask the mask sum over `K \ {0, 1}` is exactly `-1`. -/
theorem sum_punctured_maskFun (hq : Fintype.card K % 4 = 1) (b₀ b₁ : Bool)
    (hb : b₀ = true ∨ b₁ = true) :
    ∑ a ∈ (Finset.univ.erase (0 : K)).erase 1, maskFun b₀ b₁ a = -1 := by
  have h01 : ∑ a ∈ (Finset.univ.erase (0 : K)).erase 1, maskFun false true a = -1 := by
    simp only [maskFun, Bool.false_eq_true, ↓reduceIte, one_mul]
    rw [sum_punctured_one_sub (fun a ↦ (quadraticChar K a : ℝ)), sum_punctured_quadraticChar]
  cases b₀ <;> cases b₁
  · simp at hb
  · exact h01
  · simpa [maskFun] using sum_punctured_quadraticChar (K := K)
  · rw [← h01, ← sum_punctured_inv (fun a ↦ maskFun false true a)]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase] at ha
    exact maskFun_inv hq ((not_mem_punctures_iff a).mpr ⟨ha.2.1, ha.1⟩) true true

/-- **The one-letter mask words.** `[d₀]` has normalized trace `0`, while `[d₁]` and `[d₀ d₁]`
have normalized trace `-1 / (q - 1)`. -/
theorem openPathNormTrace_mask (hq : Fintype.card K % 4 = 1) (b₀ b₁ : Bool)
    (hb : b₀ = true ∨ b₁ = true) :
    openPathNormTrace K hq [.det (.mask b₀ b₁)] = (if b₁ then -1 else 0) / (q - 1) := by
  have hcard : (Fintype.card Kˣ : ℝ) = q - 1 := by
    rw [Fintype.card_units, Nat.cast_sub Fintype.one_lt_card.le, Nat.cast_one]
  rw [openPathNormTrace, hcard]
  congr 1
  simp only [evalOpenPath, evalOpenLetter, evalDetLetter, Matrix.mul_one, maskMat,
    Matrix.trace_diagonal, maskVal_eq_maskFun]
  rw [sum_units_eq_one_add (fun a : K ↦ maskFun b₀ b₁ a), sum_punctured_maskFun hq b₀ b₁ hb]
  cases b₀ <;> cases b₁ <;> simp [maskFun]

/-- **Dichotomy for deterministic mask-and-permutation words.** Either the word acts as the
identity on every row over `K \ {0, 1}`, or its normalized full-torus trace is at most
`3 / (q - 1)`. -/
theorem abs_openPathNormTrace_maskPerm_le_or (hq : Fintype.card K % 4 = 1) {g : List DetLetter}
    (hg : IsMaskPermWord g) :
    |openPathNormTrace K hq (g.map .det)| ≤ 3 / (q - 1) ∨
      RowForm (evalOpenPath K hq (g.map .det)) 1 false false := by
  obtain ⟨π, b₀, b₁, hF, hB⟩ := exists_rowForm_evalOpenPath hq g hg
  set M := evalOpenPath K hq (g.map .det)
  have hq1 : (1 : ℝ) < q := by exact_mod_cast Fintype.one_lt_card
  have hcard : (Fintype.card Kˣ : ℝ) = q - 1 := by
    rw [Fintype.card_units, Nat.cast_sub Fintype.one_lt_card.le, Nat.cast_one]
  have hM1 : |M 1 1| ≤ 1 :=
    (Finset.single_le_sum (fun y _ ↦ abs_nonneg (M 1 y)) (Finset.mem_univ 1)).trans (hB 1)
  have hne : ∀ x ∈ (Finset.univ : Finset Kˣ).erase 1, (x : K) ≠ 1 := fun x hx h ↦
    (Finset.mem_erase.mp hx).1 (Units.ext (h.trans Units.val_one.symm))
  have hdiv : ∀ t : ℝ, |t| ≤ 3 → |t / (Fintype.card Kˣ : ℝ)| ≤ 3 / (q - 1) := fun t ht ↦ by
    rw [abs_div, hcard, abs_of_pos (show (0 : ℝ) < q - 1 by linarith)]
    exact div_le_div_of_nonneg_right ht (by linarith)
  have htr : M.trace = M 1 1 + ∑ x ∈ (Finset.univ : Finset Kˣ).erase 1, M x x := by
    rw [Matrix.trace, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Kˣ))]
    rfl
  by_cases hπ : π = 1
  · subst hπ
    by_cases hb : b₀ = true ∨ b₁ = true
    · left
      refine hdiv _ ?_
      have hs : ∑ x ∈ (Finset.univ : Finset Kˣ).erase 1, M x x = -1 := by
        rw [← sum_punctured_maskFun hq b₀ b₁ hb, ← sum_units_erase_one]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [hF x x (hne x hx), permTorusMat_one_eq, Matrix.one_apply_eq, mul_one,
          maskVal_eq_maskFun]
      rw [htr, hs]
      refine (abs_add_le _ _).trans ?_
      norm_num
      linarith
    · right
      simp only [not_or, Bool.not_eq_true] at hb
      rw [hb.1, hb.2] at hF
      exact hF
  · left
    refine hdiv _ ?_
    have hs : |∑ x ∈ (Finset.univ : Finset Kˣ).erase 1, M x x| ≤ 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ x ∈ (Finset.univ : Finset Kˣ).erase 1, |M x x|
          ≤ ∑ x ∈ (Finset.univ : Finset Kˣ).erase 1, permTorusMat K π x x := by
            refine Finset.sum_le_sum fun x hx ↦ ?_
            have hP : |permTorusMat K π x x| = permTorusMat K π x x := by
              rw [permTorusMat_apply]
              split_ifs <;> simp
            rw [hF x x (hne x hx), abs_mul, hP, maskVal_eq_maskFun]
            have hP0 : 0 ≤ permTorusMat K π x x := hP ▸ abs_nonneg _
            have h := mul_le_mul_of_nonneg_right (abs_maskFun_le b₀ b₁ (x : K)) hP0
            rwa [one_mul] at h
        _ ≤ ∑ x : Kˣ, permTorusMat K π x x := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) ?_
            intro x _ _
            rw [permTorusMat_apply]
            split_ifs <;> norm_num
        _ ≤ 2 := sum_permTorusMat_diag_le π hπ
    rw [htr]
    refine (abs_add_le _ _).trans ?_
    linarith

end DetWords

/-! ## Section 11: the conference step -/

section Conference

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K]

/-- The conference kernel vanishes on the diagonal (`χ(0) = 0`). -/
theorem confTorusOp_apply_self (hq : Fintype.card K % 4 = 1) (x : Kˣ) : confTorusOp K x x = 0 := by
  rw [confTorusOp_apply hq, sub_self, quadraticChar_zero, Int.cast_zero, mul_zero]

/-- Letters whose torus matrices are diagonal: masks and ordinary insertions. -/
def IsDiagLetter : OpenLetter → Prop
  | .det (.mask _ _) => True
  | .ordinary _ => True
  | _ => False

theorem exists_diagonal_evalOpenPath (hq : Fintype.card K % 4 = 1) :
    ∀ u : OpenPath, (∀ s ∈ u, IsDiagLetter s) →
      ∃ d : Kˣ → ℝ, evalOpenPath K hq u = Matrix.diagonal d
  | [], _ => ⟨fun _ ↦ 1, Matrix.diagonal_one.symm⟩
  | s :: u, hu => by
    obtain ⟨d, hd⟩ := exists_diagonal_evalOpenPath hq u fun s' hs' ↦
      hu s' (List.mem_cons_of_mem _ hs')
    have hs := hu s List.mem_cons_self
    rw [evalOpenPath, hd]
    match s, hs with
    | .det (.mask b₀ b₁), _ => exact ⟨_, Matrix.diagonal_mul_diagonal _ _⟩
    | .ordinary e, _ => exact ⟨_, Matrix.diagonal_mul_diagonal _ _⟩

/-- **Exact vanishing with one conference step.** If a word consists of one conference step
between words of masks and ordinary insertions, its normalized full-torus trace is exactly `0`:
all the other letters are diagonal and the conference kernel vanishes on the diagonal. -/
theorem openPathNormTrace_diag_confStep_diag (hq : Fintype.card K % 4 = 1) (u v : OpenPath)
    (hu : ∀ s ∈ u, IsDiagLetter s) (hv : ∀ s ∈ v, IsDiagLetter s) :
    openPathNormTrace K hq (u ++ [.det .confStep] ++ v) = 0 := by
  obtain ⟨d, hd⟩ := exists_diagonal_evalOpenPath hq (v ++ u) fun s hs ↦
    (List.mem_append.mp hs).elim (hv s) (hu s)
  have htr : (evalOpenPath K hq (u ++ [.det .confStep] ++ v)).trace = 0 := by
    rw [evalOpenPath_append, evalOpenPath_append, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      ← evalOpenPath_append, hd, Matrix.trace]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    simp [evalOpenPath, evalOpenLetter, evalDetLetter, confTorusOp_apply_self hq]
  rw [openPathNormTrace, htr, zero_div]

theorem openPathNormTrace_confStep_ordinary (hq : Fintype.card K % 4 = 1) (d : ℕ) :
    openPathNormTrace K hq [.det .confStep, .ordinary d] = 0 :=
  openPathNormTrace_diag_confStep_diag hq [] [.ordinary d] (by simp)
    (by simp [IsDiagLetter])

theorem openPathNormTrace_ordinary_confStep_ordinary (hq : Fintype.card K % 4 = 1)
    (d₁ d₂ : ℕ) :
    openPathNormTrace K hq [.ordinary d₁, .det .confStep, .ordinary d₂] = 0 :=
  openPathNormTrace_diag_confStep_diag hq [.ordinary d₁] [.ordinary d₂]
    (by simp [IsDiagLetter]) (by simp [IsDiagLetter])

/-- A sum over `K` is its value at `0` plus a sum over the torus. -/
theorem sum_eq_zero_add_sum_units {M : Type*} [AddCommMonoid M] (f : K → M) :
    ∑ t : K, f t = f 0 + ∑ y : Kˣ, f y := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K))]
  congr 1
  refine (Finset.sum_bij (fun (x : Kˣ) _ ↦ (x : K))
    (fun x _ ↦ Finset.mem_erase.mpr ⟨Units.ne_zero x, Finset.mem_univ _⟩)
    (fun x₁ _ x₂ _ h ↦ Units.ext h)
    (fun a ha ↦ ⟨Units.mk0 a (Finset.mem_erase.mp ha).1, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)).symm

variable {l : ℕ} [Fact l.Prime] [Fact (ringChar K ≠ l)]

/-- **Conference step as Katz's convolution operator.** On any punctured line `𝔸¹ \ S` with
`0 ∈ S`, the conference kernel on the torus applied to the (real) trace of `F` extended by zero is
exactly the additive `χ`-convolution `convOp` that feeds the Katz middle convolution `MC_χ`; the
column `y = 0` drops out because `0 ∈ S`. -/
theorem sum_confTorusOp_h_raw (hq : Fintype.card K % 4 = 1) {S : Finset K} (h0 : (0 : K) ∈ S)
    (ι : PadicAlgCl l →+* ℂ) (F : WeilSheaf K l (puncturedAffineLine K S)) (x : Kˣ) :
    ∑ y : Kˣ, confTorusOp K x y * NecklaceMC.h_raw ι F y =
      convOp (fun t ↦ NecklaceMC.h_raw ι F t) x := by
  have hz : NecklaceMC.h_raw ι F 0 = 0 := by
    simp [NecklaceMC.h_raw, h0]
  rw [convOp, sum_eq_zero_add_sum_units (K := K)
    (fun t ↦ (quadraticChar K ((x : K) - t) : ℝ) * NecklaceMC.h_raw ι F t), hz, mul_zero,
    zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [confTorusOp_apply hq, one_div, mul_assoc]

/-- On `Y`, the real part of the torus trace is the zero-extended trace `h_raw`. -/
theorem re_torusTrace (ι : PadicAlgCl l →+* ℂ) (F : WeilSheaf K l (legendreBase K)) (y : Kˣ) :
    (torusTrace ι F y).re = NecklaceMC.h_raw ι F y := by
  rw [torusTrace, NecklaceMC.h_raw]
  split_ifs <;> simp

/-- **Exact conference-step trace identity on `Y`.** For a sheaf `F` on `Y = 𝔸¹ \ {0, 1}`,
`(confTorusOp · Re torusTrace F)(x) = convOp (h_raw F)(x)` at every `x ∈ Kˣ`: the `y = 1` column
is killed by the extension by zero and the `y = 0` column is outside the torus. -/
theorem sum_confTorusOp_re_torusTrace (hq : Fintype.card K % 4 = 1) (ι : PadicAlgCl l →+* ℂ)
    (F : WeilSheaf K l (legendreBase K)) (x : Kˣ) :
    ∑ y : Kˣ, confTorusOp K x y * (torusTrace ι F y).re =
      convOp (fun t ↦ NecklaceMC.h_raw ι F t) x := by
  simp_rw [re_torusTrace]
  exact sum_confTorusOp_h_raw hq ((mem_punctures_iff 0).mpr (Or.inl rfl)) ι F x

variable [Fact (ringChar K ≠ 2)]

/-- **Conference step versus `MC_χ`, with explicit puncture error.** Let `F` be a lisse sheaf on
`𝔸¹ \ ({0} ∪ B)`, punctually pure of weight `0`, of stalk rank at most `r`, and let `E` be a Katz
middle-convolution partner of `F` (with the correction rank of its Fourier partner at most `2r`).
Then at every `x ∈ Kˣ` the conference kernel applied to the zero-extended trace of `F` differs from
the normalized trace `h_mc` of `MC_χ(F)` by at most `(|B| + 3) r / √q`. -/
theorem abs_sum_confTorusOp_sub_h_mc_le (hq : Fintype.card K % 4 = 1) {B : Finset K}
    {F : WeilSheaf K l (puncturedAffineLine K (insert 0 B))} {hF : F.IsLisse}
    {ι : PadicAlgCl l →+* ℂ} {ψ : AddChar K (PadicAlgCl l)} {E : WeilSheaf.LisseOnDenseOpen K l}
    {r : ℕ} (hψ : ψ ≠ 1) (hw : F.IsPunctuallyPureOfWeight ι 0)
    (hP : KatzMC.IsMiddleConvolutionPartner ψ
      (NecklaceMC.maskedDatum _ ∅ (Finset.empty_subset _) F hF) E)
    {a : (puncturedAffineLine K (insert 0 B)).finitePoints}
    (hr : Module.finrank (PadicAlgCl l) (F.stalk a).carrier ≤ r)
    (hc : NecklaceMC.correctionRank hP.choose ≤ 2 * r) (x : Kˣ) :
    |∑ y : Kˣ, confTorusOp K x y * NecklaceMC.h_raw ι F y - NecklaceMC.h_mc ι ψ E x| ≤
      ((B.card + 3 : ℝ) * r) / Real.sqrt (Fintype.card K) := by
  have h := NecklaceMC.regular_step_bound_of_mcPartner (z := 1) hψ hw hP hr hc (by simp) x
  rw [sum_confTorusOp_h_raw hq (Finset.mem_insert_self 0 B)]
  simpa [mask] using h

/-- Transport of a sheaf on `𝔸¹ \ S` along an equality of puncture sets. -/
def transportPunctures {S S' : Finset K} (e : S = S')
    (F : WeilSheaf K l (puncturedAffineLine K S)) : WeilSheaf K l (puncturedAffineLine K S') :=
  e ▸ F

omit [Fact (ringChar K ≠ 2)] in
theorem h_raw_transportPunctures (ι : PadicAlgCl l →+* ℂ) {S S' : Finset K} (e : S = S')
    (F : WeilSheaf K l (puncturedAffineLine K S)) (t : K) :
    NecklaceMC.h_raw ι (transportPunctures e F) t = NecklaceMC.h_raw ι F t := by
  subst e
  rfl

/-- **Conference step versus `MC_χ` on `Y = 𝔸¹ \ {0, 1}`.** The case `B = {1}` of
`abs_sum_confTorusOp_sub_h_mc_le`, stated for the real torus trace of a sheaf on `Y`; the Katz
data are those of `F` viewed on `𝔸¹ \ insert 0 {1}`. The puncture error is `4r / √q`. -/
theorem abs_sum_confTorusOp_re_torusTrace_sub_h_mc_le (hq : Fintype.card K % 4 = 1)
    {F : WeilSheaf K l (legendreBase K)}
    {hF : (transportPunctures (punctures_eq K) F).IsLisse} {ι : PadicAlgCl l →+* ℂ}
    {ψ : AddChar K (PadicAlgCl l)} {E : WeilSheaf.LisseOnDenseOpen K l} {r : ℕ} (hψ : ψ ≠ 1)
    (hw : (transportPunctures (punctures_eq K) F).IsPunctuallyPureOfWeight ι 0)
    (hP : KatzMC.IsMiddleConvolutionPartner ψ
      (NecklaceMC.maskedDatum _ ∅ (Finset.empty_subset _)
        (transportPunctures (punctures_eq K) F) hF) E)
    {a : (puncturedAffineLine K (insert 0 {1})).finitePoints}
    (hr : Module.finrank (PadicAlgCl l)
      ((transportPunctures (punctures_eq K) F).stalk a).carrier ≤ r)
    (hc : NecklaceMC.correctionRank hP.choose ≤ 2 * r) (x : Kˣ) :
    |∑ y : Kˣ, confTorusOp K x y * (torusTrace ι F y).re - NecklaceMC.h_mc ι ψ E x| ≤
      (4 * r) / Real.sqrt (Fintype.card K) := by
  have h := abs_sum_confTorusOp_sub_h_mc_le hq hψ hw hP hr hc x
  simp_rw [h_raw_transportPunctures] at h
  simp_rw [re_torusTrace]
  refine h.trans (le_of_eq ?_)
  norm_num

end Conference

/-! ## Section 12: masks under permutations, and mask-and-permutation words on sheaves -/

section SheafWordsDef

variable {K : Type u} [Field K] [Finite K] [Fact (ringChar K ≠ 2)]
  {l : ℕ} [Fact l.Prime] [Fact (ringChar K ≠ l)]

/-- The sheaf operator of a word of mask and permutation letters (letters applied right to left,
as in `evalOpenPath`; a conference letter, excluded by `IsMaskPermWord`, acts trivially). -/
def openMaskPermSheaf : List DetLetter → WeilSheaf K l (legendreBase K) →
    WeilSheaf K l (legendreBase K)
  | [], F => F
  | .mask b₀ b₁ :: g, F => openMaskSheaf b₀ b₁ (openMaskPermSheaf g F)
  | .perm π :: g, F => openPermSheaf π (openMaskPermSheaf g F)
  | .confStep :: g, F => openMaskPermSheaf g F

variable {F : WeilSheaf K l (legendreBase K)}

theorem isLisse_openMaskPermSheaf (g : List DetLetter) (hF : F.IsLisse) :
    (openMaskPermSheaf g F).IsLisse := by
  induction g with
  | nil => exact hF
  | cons l g ih =>
    cases l with
    | mask b₀ b₁ => exact isLisse_openMaskSheaf b₀ b₁ ih
    | perm π => exact isLisse_openPermSheaf π ih
    | confStep => exact ih

theorem isPunctuallyPureOfWeight_openMaskPermSheaf (g : List DetLetter)
    {ι : PadicAlgCl l →+* ℂ} {w : ℝ} (hF : F.IsPunctuallyPureOfWeight ι w) :
    (openMaskPermSheaf g F).IsPunctuallyPureOfWeight ι w := by
  induction g with
  | nil => exact hF
  | cons l g ih =>
    cases l with
    | mask b₀ b₁ => exact isPunctuallyPureOfWeight_openMaskSheaf b₀ b₁ ih
    | perm π => exact isPunctuallyPureOfWeight_openPermSheaf π ih
    | confStep => exact ih

theorem finrank_stalk_openMaskPermSheaf (g : List DetLetter) {r : ℕ}
    (hr : ∀ y, Module.finrank (PadicAlgCl l) (F.stalk y).carrier = r)
    (x : (legendreBase K).finitePoints) :
    Module.finrank (PadicAlgCl l) ((openMaskPermSheaf g F).stalk x).carrier = r := by
  induction g generalizing x with
  | nil => exact hr x
  | cons l g ih =>
    cases l with
    | mask b₀ b₁ => rw [openMaskPermSheaf, finrank_stalk_openMaskSheaf, ih]
    | perm π => exact finrank_stalk_openPermSheaf π ih x
    | confStep => exact ih x

theorem isGeometricallyIrreducible_openMaskPermSheaf (g : List DetLetter)
    (hF : F.IsGeometricallyIrreducible) :
    (openMaskPermSheaf g F).IsGeometricallyIrreducible := by
  induction g with
  | nil => exact hF
  | cons l g ih =>
    cases l with
    | mask b₀ b₁ => exact isGeometricallyIrreducible_openMaskSheaf b₀ b₁ ih
    | perm π => exact isGeometricallyIrreducible_openPermSheaf π ih
    | confStep => exact ih

/-- The mask-and-permutation word applied to an ordinary insertion: lisse, of stalk rank
`(k + 1) r`, and punctually pure of weight `k + w`. -/
theorem isLisse_openMaskPermSheaf_ordinary (g : List DetLetter) (k : ℕ) (hF : F.IsLisse) :
    (openMaskPermSheaf g (openOrdinarySheaf k F)).IsLisse :=
  isLisse_openMaskPermSheaf g (isLisse_openOrdinarySheaf k hF)

theorem finrank_stalk_openMaskPermSheaf_ordinary (g : List DetLetter) (k : ℕ) {r : ℕ}
    (hr : ∀ y, Module.finrank (PadicAlgCl l) (F.stalk y).carrier = r)
    (x : (legendreBase K).finitePoints) :
    Module.finrank (PadicAlgCl l)
      ((openMaskPermSheaf g (openOrdinarySheaf k F)).stalk x).carrier = (k + 1) * r :=
  finrank_stalk_openMaskPermSheaf g (fun y ↦ by rw [finrank_stalk_openOrdinarySheaf, hr]) x

theorem isPunctuallyPureOfWeight_openMaskPermSheaf_ordinary (g : List DetLetter) (k : ℕ)
    {ι : PadicAlgCl l →+* ℂ} {w : ℝ} (hF : F.IsPunctuallyPureOfWeight ι w) :
    (openMaskPermSheaf g (openOrdinarySheaf k F)).IsPunctuallyPureOfWeight ι (k + w) :=
  isPunctuallyPureOfWeight_openMaskPermSheaf g (isPunctuallyPureOfWeight_openOrdinarySheaf k hF)

end SheafWordsDef

section SheafWords

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
  {l : ℕ} [Fact l.Prime] [Fact (ringChar K ≠ l)]

local notation "pt" => puncturedAffineLinePoint K (punctures K)

omit [DecidableEq K] in
/-- **Masks under the `S₃` action on traces.** For every mark permutation `π` and mask
`(b₀, b₁)` there is a mask `(c₀, c₁)` with
`Tr(openPermSheaf π (openMaskSheaf b₀ b₁ F)) = Tr(openMaskSheaf c₀ c₁ (openPermSheaf π F))` at
every point of `Y(K)`, for every sheaf `F`. -/
theorem exists_traceFunction_openPermSheaf_openMaskSheaf (hq : Fintype.card K % 4 = 1)
    (π : Equiv.Perm (Fin 3)) (b₀ b₁ : Bool) :
    ∃ c₀ c₁ : Bool, ∀ (ι : PadicAlgCl l →+* ℂ) (F : WeilSheaf K l (legendreBase K)) (x : K)
      (hx : x ∉ punctures K),
      ι ((openPermSheaf π (openMaskSheaf b₀ b₁ F)).traceFunction 1 (pt x hx)) =
        ι ((openMaskSheaf c₀ c₁ (openPermSheaf π F)).traceFunction 1 (pt x hx)) := by
  classical
  obtain ⟨c₀, c₁, hc⟩ := maskCov (K := K) hq π b₀ b₁
  refine ⟨c₀, c₁, fun ι F x hx ↦ ?_⟩
  obtain ⟨y, hy, hxy⟩ := exists_pgl2Act_some π⁻¹ hx
  rw [pgl2Act_permPGL_inv_iff] at hxy
  rw [traceFunction_openPermSheaf π _ x hx y hy hxy, map_traceFunction_openMaskSheaf hq,
    map_traceFunction_openMaskSheaf hq, traceFunction_openPermSheaf π _ x hx y hy hxy,
    maskVal_eq_maskFun, maskVal_eq_maskFun, torusUnit_val, torusUnit_val, hc y x hy hxy]

/-- **Trace identity for mask-and-permutation words.** At every `x ∈ K \ {0, 1}`, the trace of
`openMaskPermSheaf g G` is the matrix action of `evalOpenPath K hq (g.map .det)` on the torus
trace of `G`. -/
theorem map_traceFunction_openMaskPermSheaf (hq : Fintype.card K % 4 = 1)
    (ι : PadicAlgCl l →+* ℂ) (G : WeilSheaf K l (legendreBase K)) :
    ∀ g : List DetLetter, IsMaskPermWord g → ∀ (x : K) (hx : x ∉ punctures K),
      ι ((openMaskPermSheaf g G).traceFunction 1 (pt x hx)) =
        ∑ y : Kˣ, (evalOpenPath K hq (g.map .det) (torusUnit hx) y : ℂ) * torusTrace ι G y
  | [], _, x, hx => by
    rw [openMaskPermSheaf, List.map_nil, evalOpenPath_nil,
      Finset.sum_eq_single (torusUnit hx) (fun y _ hy ↦ by
        rw [Matrix.one_apply_ne (Ne.symm hy), Complex.ofReal_zero, zero_mul]) (by simp),
      Matrix.one_apply_eq, Complex.ofReal_one, one_mul, torusTrace_torusUnit]
  | l :: g, hg, x, hx => by
    have ih := map_traceFunction_openMaskPermSheaf hq ι G g
      (fun l' hl' ↦ hg l' (List.mem_cons_of_mem _ hl'))
    have hl : l ≠ .confStep := hg l List.mem_cons_self
    cases l with
    | mask b₀ b₁ =>
      rw [openMaskPermSheaf, map_traceFunction_openMaskSheaf hq, ih x hx, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [List.map_cons, evalOpenPath, evalOpenLetter, evalDetLetter, maskMat,
        Matrix.diagonal_mul]
      push_cast
      ring
    | perm π =>
      rw [openMaskPermSheaf, map_traceFunction_openPermSheaf, List.map_cons, evalOpenPath,
        evalOpenLetter, evalDetLetter]
      simp_rw [Matrix.mul_apply, Complex.ofReal_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      by_cases hz : Spectral.pgl2Act (Quartet.permPGL π) (some (z : K)) = some x
      · have hzY : (z : K) ∉ punctures K := fun hm ↦ not_isMark_some hx
          (hz ▸ (isMark_pgl2Act_iff π _).mpr ((isMark_some_iff_mem_punctures _).mpr hm))
        have hzu : torusUnit hzY = z := Units.ext rfl
        have ht := torusTrace_torusUnit ι (openMaskPermSheaf g G) hzY
        rw [hzu] at ht
        rw [ht, ih z hzY, hzu, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        push_cast
        ring
      · have h0 : permTorusMat K π (torusUnit hx) z = 0 := by
          rw [permTorusMat_apply, torusUnit_val]
          exact ite_eq_right_of_eq_false _ _ (eq_false hz)
        simp [h0]
    | confStep => exact absurd rfl hl

/-- **Ordinary insertion under a mask-and-permutation word, on traces.** At every
`x ∈ K \ {0, 1}`, the trace of `openMaskPermSheaf g (openOrdinarySheaf k F)` is
`(-1)^k q^{k/2}` times the matrix action of `evalOpenPath K hq (g.map .det ++ [.ordinary (k + 1)])`
on the torus trace of `F`. -/
theorem map_traceFunction_openMaskPermSheaf_ordinary (hq : Fintype.card K % 4 = 1)
    (ι : PadicAlgCl l →+* ℂ) (g : List DetLetter) (hg : IsMaskPermWord g) (k : ℕ)
    (F : WeilSheaf K l (legendreBase K)) (x : K) (hx : x ∉ punctures K) :
    ι ((openMaskPermSheaf g (openOrdinarySheaf k F)).traceFunction 1 (pt x hx)) =
      (((-1 : ℝ) ^ k * (Fintype.card K : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ) *
        ∑ y : Kˣ, (evalOpenPath K hq (g.map .det ++ [.ordinary (k + 1)]) (torusUnit hx) y : ℂ) *
          torusTrace ι F y := by
  rw [map_traceFunction_openMaskPermSheaf hq ι _ g hg x hx, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [evalOpenPath_append]
  simp only [evalOpenPath, evalOpenLetter, Matrix.mul_one, ordinaryOp, Matrix.mul_diagonal]
  by_cases hy : (y : K) ∉ punctures K
  · have hyu : torusUnit hy = y := Units.ext rfl
    have ht := torusTrace_torusUnit ι (openOrdinarySheaf k F) hy
    have ht' := torusTrace_torusUnit ι F hy
    rw [hyu] at ht ht'
    rw [ht, map_traceFunction_openOrdinarySheaf hq, ← ht', hyu, ordinaryOp_succ_apply_self]
    simp only [Nat.add_sub_cancel]
    push_cast
    ring
  · have h1 : torusTrace ι (openOrdinarySheaf k F) y = 0 := dite_eq_right_of_eq_false
      (eq_false hy) ..
    have h2 : torusTrace ι F y = 0 := dite_eq_right_of_eq_false (eq_false hy) ..
    rw [h1, h2]
    simp

end SheafWords

end Paley.Arithmetic.AppendixAS3
