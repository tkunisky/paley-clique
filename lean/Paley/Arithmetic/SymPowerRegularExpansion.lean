/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.NecklaceLocalFourier
public import Paley.Arithmetic.LegendreSymPowerEuler
import all Paley.Arithmetic.NecklaceKatzSealing
import all Paley.Arithmetic.NecklaceLocalFourier
import all Paley.Arithmetic.MellinModTwoEuler
import all Paley.Arithmetic.LegendreSymPowerEuler
import all Paley.Arithmetic.NecklaceSealingComplete

/-!
# Character sum expansions of the Legendre symmetric powers

Over every finite extension the trace of `Sym^s` of the Legendre sheaf is the symmetric
power recurrence in the Legendre trace `-∑ₜ χ(t (t - 1) (t - x))` and the determinant
`q^n`. Products of quadratic character sum expansions are expansions, with the summation
variables of the factors kept apart. Hence `Sym^s` has a regular expansion on
`Y = 𝔸¹ \ {0, 1}` for every `s`, and so do its quadratic mask twists, whose Euler
characteristic is `-(s + 1)`.

The expansion alone does not give forward lisseness on the multiplicative group. That
step uses the flatness of the Fourier coefficients along lines, which a convolution step
produces for its normalized output but which a symmetric power need not inherit from the
Legendre sheaf. `SymPowerChain` therefore starts from `Sym^s` together with one forward
partner lisse on the multiplicative group. From there every forward partner of a sheaf in
the chain or a mask twist of it is lisse on the multiplicative group, every inverse
transform is lisse on `Y`, the origin rank is at most the rank `r`, the correction rank and
the output rank are at most `2 r`, and the normalized output is again in the chain.

Without that start hypothesis, `exists_output_maskTwist_legendreSymPower`,
`rank_bounds_maskTwist_legendreSymPower` and `nonempty_necklaceKatzStep_legendreSymPower`
give the same conclusions for one step from a mask twist of `Sym^s`, given a forward
partner lisse on the multiplicative group.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

open AlgebraicGeometry CategoryTheory Limits WeilSheaf

universe u

namespace Paley.Arithmetic.SymPowerRegularExpansion

open TameCurveBound QuadraticGauss QuadraticKummer NecklaceMC FourierGeom
open MellinModTwoEuler NecklaceSealing NecklaceLocalFourier LegendreSheaf LegendreSymPower

local notation "E" => PadicAlgCl 2

attribute [local instance] extensionFintype extensionDecidableEq

section Products

open MvPolynomial

variable {k : Type u} [Field k] [Finite k]

local notation "L" n:max => FiniteField.galoisExtension k n

private lemma expansion_zero : Expansion (k := k) (fun _ _ ↦ 0) :=
  (Expansion.one.sub Expansion.one).congr fun _ _ _ ↦ sub_self _

private lemma expansion_neg {f : Family k} (hf : Expansion f) :
    Expansion (fun n x ↦ -f n x) :=
  (expansion_zero.sub hf).congr fun _ _ _ ↦ zero_sub _

private lemma atom_mul_atom {ι κ : Type u} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (P : MvPolynomial (Option ι) k) (Q : MvPolynomial (Option κ) k) :
    Expansion (fun n x ↦ atom P n x * atom Q n x) := by
  classical
  let P' : MvPolynomial (Option (ι ⊕ κ)) k := rename (Option.map Sum.inl) P
  let Q' : MvPolynomial (Option (ι ⊕ κ)) k := rename (Option.map Sum.inr) Q
  refine (Expansion.basic (P' * Q')).congr ?_
  intro n _ x
  unfold atom
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type',
    ← (Equiv.sumArrowEquivProdArrow ι κ (L n)).sum_comp]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [map_mul, NecklaceSealing.sign_mul]
  congr 2
  · rw [aeval_rename]
    refine congrArg (fun v ↦ aeval v P) (funext fun i ↦ ?_)
    cases i <;> rfl
  · rw [aeval_rename]
    refine congrArg (fun v ↦ aeval v Q) (funext fun i ↦ ?_)
    cases i <;> rfl

private lemma expansion_atom_mul {ι : Type u} [Fintype ι] [DecidableEq ι]
    (P : MvPolynomial (Option ι) k) {g : Family k} (hg : Expansion g) :
    Expansion (fun n x ↦ atom P n x * g n x) := by
  induction hg with
  | basic Q => exact atom_mul_atom P Q
  | sub _ _ ih ig => exact (ih.sub ig).congr fun _ _ _ ↦ (mul_sub _ _ _).symm
  | scale hb _ ih => exact (ih.scale hb).congr fun _ _ _ ↦ mul_left_comm _ _ _
  | congr _ he ih => exact ih.congr fun n hn x ↦ by rw [he n hn x]

/-- Products of character sum expansions are expansions: the summation
variables of the two factors are kept apart. -/
private lemma expansion_mul {f g : Family k} (hf : Expansion f) (hg : Expansion g) :
    Expansion (fun n x ↦ f n x * g n x) := by
  induction hf with
  | basic P => exact expansion_atom_mul P hg
  | sub _ _ ih ig => exact (ih.sub ig).congr fun _ _ _ ↦ (sub_mul _ _ _).symm
  | scale hb _ ih => exact (ih.scale hb).congr fun _ _ _ ↦ (mul_assoc _ _ _).symm
  | congr _ he ih => exact ih.congr fun n hn x ↦ by rw [he n hn x]

/-- The symmetric power recurrence preserves expansions when the determinant
is a power sum. -/
private lemma expansion_symTrace {a : Family k} (ha : Expansion a) {d : ℕ → E}
    (hd : Series ⊤ d) (s : ℕ) :
    Expansion (fun n x ↦ symTrace (a n x) (d n) s) := by
  induction s using Nat.twoStepInduction with
  | zero => exact Expansion.one.congr fun _ _ _ ↦ rfl
  | one => exact ha.congr fun _ _ _ ↦ rfl
  | more s h₀ h₁ =>
    exact ((expansion_mul ha h₁).sub (h₀.scale hd)).congr fun _ _ _ ↦ rfl

end Products

section Legendre

open MvPolynomial

variable {k : Type u} [Field k] [Finite k]

local notation "L" n:max => FiniteField.galoisExtension k n

/-- The cubic `t (t - 1) (t - x)`, with `x` the coordinate `none`. -/
private def cubicPoly : MvPolynomial (Option PUnit.{u + 1}) k :=
  X (some PUnit.unit) * (X (some PUnit.unit) - 1) * (X (some PUnit.unit) - X none)

/-- The Legendre trace `-∑ₜ χ(t (t - 1) (t - x))` over every extension. -/
private def legendreTrace : Family k := fun n x ↦ -atom cubicPoly n x

private lemma expansion_legendreTrace : Expansion (legendreTrace (k := k)) :=
  expansion_neg (Expansion.basic _)

private lemma legendreTrace_eq (n : ℕ) (a : L n) :
    legendreTrace n a = -(LegendreSymEuler.legSum a : E) := by
  unfold legendreTrace atom LegendreSymEuler.legSum
  rw [Int.cast_sum, ← (Equiv.funUnique PUnit.{u + 1} (L n)).symm.sum_comp]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp [cubicPoly, consPoint, signAt, LegendreSymEuler.cubic]

/-- The trace family of the `s`-th symmetric power. -/
private def symFamily (s : ℕ) : Family k :=
  fun n x ↦ symTrace (legendreTrace n x) ((Nat.card k : E) ^ n) s

private lemma expansion_symFamily (s : ℕ) : Expansion (symFamily (k := k) s) := by
  have hq : (Nat.card k : E) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hs : Series ⊤ fun n ↦ (Nat.card k : E) ^ n := by
    simpa only [one_mul] using Series.term (R := ⊤) 1 hq (Subring.mem_top _)
  exact expansion_symTrace expansion_legendreTrace hs s

variable [Fact (ringChar k ≠ 2)]

private lemma regular_legendreSymPower (s : ℕ) :
    RegularExpansion (punctures k) (legendreSymPower k 2 s) := by
  let := Fintype.ofFinite k
  refine ⟨_, expansion_symFamily s, fun n hn y ↦ ?_⟩
  let e := puncturedAffineLinePointsEquiv k (punctures k) (L n)
  obtain ⟨⟨a, ha⟩, rfl⟩ := e.symm.surjective y
  rw [Equiv.apply_symm_apply, LegendreSymEuler.trace_sym k s hn a ha, symFamily,
    legendreTrace_eq, LegendreSymEuler.card_extension k hn, Nat.cast_pow,
    Nat.card_eq_fintype_card]

end Legendre


section Masks

variable {k : Type u} [Field k] [Finite k] [Fact (ringChar k ≠ 2)]

/-- Every quadratic mask twist of `Sym^s` of the Legendre sheaf has the Euler
characteristic of a tame rank `s + 1` sheaf with two punctures. -/
theorem eulerChar_maskTwist_legendreSymPower (s : ℕ) (Z : Finset k) (hZ : Z ⊆ punctures k) :
    compactlySupportedEulerChar (maskTwistOnPunctured _ Z hZ (legendreSymPower k 2 s)) =
      -((s : ℤ) + 1) :=
  ((regular_legendreSymPower s).masked hZ).2.trans
    (LegendreSymEuler.eulerChar_legendreSymPower_two k s)

end Masks

section Chain

variable {K : Type u} [Field K] [Fintype K] [Fact (ringChar K ≠ 2)] {ψ : AddChar K E}

local notation "Y" => puncturedAffineLine K (punctures K)

/-- The sheaves on `Y` reached from a Legendre symmetric power by quadratic masks at
`0` and `1` and normalized middle convolutions. The start requires one forward
Fourier partner of `Sym^s` that is lisse on the multiplicative group. Each
convolution step is given by a forward partner lisse on the multiplicative group
and an inverse partner presented on `Y`. -/
inductive SymPowerChain (ψ : AddChar K E) : (F : WeilSheaf K 2 Y) → F.IsLisse → Prop
  | sym (s : ℕ) (h : ∃ P : LisseOnDenseOpen K 2, (gmOpen K : Set _) ⊆ Set.range P.j.base ∧
      (puncturedDatum _ _ (isLisse_legendreSymPower K 2 s)).IsFourierPartner ψ P) :
      SymPowerChain ψ (legendreSymPower K 2 s) (isLisse_legendreSymPower K 2 s)
  | mask {F : WeilSheaf K 2 Y} {hF : F.IsLisse} (Z : Finset K) (hZ : Z ⊆ punctures K) :
      SymPowerChain ψ F hF →
      SymPowerChain ψ (maskTwistOnPunctured _ Z hZ F) (isLisse_maskTwistOnPunctured _ Z hZ hF)
  | conv {F : WeilSheaf K 2 Y} {hF : F.IsLisse} {P : LisseOnDenseOpen K 2}
      {G : WeilSheaf K 2 Y} {hG : G.IsLisse} :
      SymPowerChain ψ F hF → (puncturedDatum _ F hF).IsFourierPartner ψ P →
      (gmOpen K : Set _) ⊆ Set.range P.j.base →
      P.kummerTwist.IsFourierPartner ψ⁻¹ (puncturedDatum _ G hG) →
      SymPowerChain ψ (G.constantTwist (cyclotomicUnit K 2)) hG.constantTwist

private structure Invariant (ψ : AddChar K E) (F : WeilSheaf K 2 Y) (hF : F.IsLisse) :
    Prop where
  exp : RegularExpansion (punctures K) F
  flat : flatLines ψ (puncturedDatum _ F hF).directImage.affineLineTraceFunction
  rank : ∃ r : ℕ, (∀ z, Module.finrank E (F.stalk z).carrier = r) ∧
    compactlySupportedEulerChar F = -(r : ℤ)

omit [Fintype K] [Fact (ringChar K ≠ 2)] in
private lemma card_punctures : (punctures K).card = 2 := by
  simp [punctures]

private lemma invariant_sym (s : ℕ) {P : LisseOnDenseOpen K 2}
    (ho : (gmOpen K : Set _) ⊆ Set.range P.j.base)
    (hp : (puncturedDatum _ _ (isLisse_legendreSymPower K 2 s)).IsFourierPartner ψ P) :
    Invariant ψ (legendreSymPower K 2 s) (isLisse_legendreSymPower K 2 s) :=
  ⟨regular_legendreSymPower s, flat_of_open hp ho,
    ⟨s + 1, fun z ↦ finrank_stalk_legendreSymPower K 2 s z, by
      rw [LegendreSymEuler.eulerChar_legendreSymPower_two K s]
      push_cast
      ring⟩⟩

private lemma invariant_mask (hψ : ψ ≠ 1) {F : WeilSheaf K 2 Y} {hF : F.IsLisse}
    (h : Invariant ψ F hF) (Z : Finset K) (hZ : Z ⊆ punctures K) :
    Invariant ψ (maskTwistOnPunctured _ Z hZ F) (isLisse_maskTwistOnPunctured _ Z hZ hF) := by
  obtain ⟨he, hc⟩ := h.exp.masked hZ
  obtain ⟨r, hr, hχ⟩ := h.rank
  exact ⟨he, flat_masked hψ hZ hF h.exp h.flat,
    ⟨r, fun z ↦ (finrank_stalk_maskTwistOnPunctured _ _ _ _ z).trans (hr z), hc.trans hχ⟩⟩

private lemma invariant_conv (hψ : ψ ≠ 1) {F : WeilSheaf K 2 Y} {hF : F.IsLisse}
    (h : Invariant ψ F hF) {P : LisseOnDenseOpen K 2} {G : WeilSheaf K 2 Y}
    {hG : G.IsLisse} (hp : (puncturedDatum _ F hF).IsFourierPartner ψ P)
    (ho : (gmOpen K : Set _) ⊆ Set.range P.j.base)
    (hi : P.kummerTwist.IsFourierPartner ψ⁻¹ (puncturedDatum _ G hG)) :
    Invariant ψ (G.constantTwist (cyclotomicUnit K 2)) hG.constantTwist := by
  obtain ⟨r, hr, hχ⟩ := h.rank
  have hg : RegularExpansion (punctures K) G :=
    RegularExpansion.of_direct hG ((h.exp.direct hF).middle hp hi ho)
  obtain ⟨z₀, hz₀⟩ := (Y ↘ Spec (.of K)).exists_mem_finitePoints
  have hb (z : (puncturedAffineLine K (punctures K)).finitePoints) := rank_open h.exp hψ hp hi ho z
  refine ⟨hg.normalize _, flat_next hψ hG.constantTwist hi ho (Iso.refl _),
    ⟨Module.finrank E (G.stalk ⟨z₀, hz₀⟩).carrier, fun z ↦ ?_, ?_⟩⟩
  · rw [normalized_rank (Iso.refl _) z]
    have h₁ := hb z
    have h₂ := hb ⟨z₀, hz₀⟩
    rw [hr] at h₁ h₂
    omega
  · have he := propagate_euler h.exp hψ hp hi ho ⟨z₀, hz₀⟩
      (by rw [hχ, hr, card_punctures]; ring)
    rw [card_punctures] at he
    refine (TameEulerChar.eulerChar_constantTwist _ _).trans (he.trans ?_)
    ring

private lemma SymPowerChain.invariant (hψ : ψ ≠ 1) {F : WeilSheaf K 2 Y} {hF : F.IsLisse}
    (h : SymPowerChain ψ F hF) : Invariant ψ F hF := by
  induction h with
  | sym s h =>
    obtain ⟨P, ho, hp⟩ := h
    exact invariant_sym s ho hp
  | mask Z hZ _ ih => exact invariant_mask hψ ih Z hZ
  | conv _ hp ho hi ih => exact invariant_conv hψ ih hp ho hi

end Chain

section Consequences

variable {K : Type u} [Field K] [Fintype K] [Fact (ringChar K ≠ 2)] {ψ : AddChar K E}
  {F : WeilSheaf K 2 (puncturedAffineLine K (punctures K))} {hF : F.IsLisse}

local notation "Y" => puncturedAffineLine K (punctures K)

private lemma bounds_of_regular (hψ : ψ ≠ 1) (hv : RegularExpansion (punctures K) F)
    (hc : ∃ r : ℕ, (∀ z, Module.finrank E (F.stalk z).carrier = r) ∧
      compactlySupportedEulerChar F = -(r : ℤ)) {r : ℕ}
    (hr : ∀ z, Module.finrank E (F.stalk z).carrier = r) {P : LisseOnDenseOpen K 2}
    {G : WeilSheaf K 2 Y} {hG : G.IsLisse}
    (hp : (puncturedDatum _ F hF).IsFourierPartner ψ P)
    (ho : (gmOpen K : Set _) ⊆ Set.range P.j.base)
    (hi : P.kummerTwist.IsFourierPartner ψ⁻¹ (puncturedDatum _ G hG)) :
    Module.finrank E (P.directImage.stalk (affineLine.origin K)).carrier ≤ r ∧
      correctionRank P ≤ 2 * r ∧ ∀ z, Module.finrank E (G.stalk z).carrier ≤ 2 * r := by
  obtain ⟨r', hr', hχ⟩ := hc
  obtain ⟨z₀, hz₀⟩ := (Y ↘ Spec (.of K)).exists_mem_finitePoints
  have hrr : r' = r := (hr' ⟨z₀, hz₀⟩).symm.trans (hr ⟨z₀, hz₀⟩)
  subst hrr
  have he := compactlySupportedEulerChar_puncturedAffineLine F
  have hd := eulerChar_directImage_fourierPartner hp
  have hs : 0 ≤ ∑ a ∈ punctures K,
      (rationalStalkRank ((lowerStar (puncturedAffineLineIncl K (punctures K))).obj F) a : ℤ) :=
    Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have h₀ : Module.finrank E (P.directImage.stalk (affineLine.origin K)).carrier ≤ r' := by
    change compactlySupportedEulerChar (puncturedDatum _ F hF).directImage = _ at hd
    change _ = compactlySupportedEulerChar (puncturedDatum _ F hF).directImage - _ at he
    omega
  have hb (z : (puncturedAffineLine K (punctures K)).finitePoints) :=
    rank_open hv hψ hp hi ho z
  refine ⟨h₀, ?_, fun z ↦ ?_⟩
  · rw [correctionRank_eq_finrank_origin ho]
    have := hb ⟨z₀, hz₀⟩
    unfold originRank at this
    rw [hr'] at this
    omega
  · have := hb z
    unfold originRank at this
    rw [hr'] at this
    omega

namespace SymPowerChain

/-- Every sheaf in the chain has constant rank and the Euler characteristic of a
tame sheaf of that rank with two punctures. -/
theorem exists_rank_eulerChar (hψ : ψ ≠ 1) (h : SymPowerChain ψ F hF) :
    ∃ r : ℕ, (∀ z, Module.finrank E (F.stalk z).carrier = r) ∧
      compactlySupportedEulerChar F = -(r : ℤ) :=
  (h.invariant hψ).rank

/-- Forward lisseness: every forward Fourier partner of a sheaf in the chain can be
presented on an open containing the multiplicative group, with the same middle
extension. -/
theorem exists_forward (hψ : ψ ≠ 1) (h : SymPowerChain ψ F hF) {P : LisseOnDenseOpen K 2}
    (hp : (puncturedDatum _ F hF).IsFourierPartner ψ P) :
    ∃ Q : LisseOnDenseOpen K 2, (gmOpen K : Set _) ⊆ Set.range Q.j.base ∧
      (puncturedDatum _ F hF).IsFourierPartner ψ Q ∧ Nonempty (Q.directImage ≅ P.directImage) := by
  obtain ⟨a, ha⟩ := (P.U ↘ Spec (.of K)).exists_mem_finitePoints
  obtain ⟨Q, hq, ⟨e⟩⟩ := exists_presentation_of_full_rank P (gmOpen K) ⟨a, ha⟩
    (fun x hx ↦ full_of_flat hp (h.invariant hψ).flat x hx _)
  exact ⟨Q, hq, change_partner hp e, ⟨e⟩⟩

/-- Inverse lisseness: the inverse transform after a forward partner lisse on the
multiplicative group is lisse on the whole of `Y`. -/
theorem exists_output (hψ : ψ ≠ 1) (h : SymPowerChain ψ F hF) {P W : LisseOnDenseOpen K 2}
    (hp : (puncturedDatum _ F hF).IsFourierPartner ψ P)
    (ho : (gmOpen K : Set _) ⊆ Set.range P.j.base)
    (hi : P.kummerTwist.IsFourierPartner ψ⁻¹ W) :
    ∃ (G : WeilSheaf K 2 Y) (hG : G.IsLisse),
      P.kummerTwist.IsFourierPartner ψ⁻¹ (puncturedDatum _ G hG) :=
  exists_punctured_partner hi _
    (NecklaceSealingComplete.full_output hψ (h.invariant hψ).exp hp hi ho)

/-- Rank bounds for one convolution step: the origin rank of the forward partner is
at most `r`, the correction rank is at most `2 r`, and so is the output rank. -/
theorem rank_bounds (hψ : ψ ≠ 1) (h : SymPowerChain ψ F hF) {r : ℕ}
    (hr : ∀ z, Module.finrank E (F.stalk z).carrier = r) {P : LisseOnDenseOpen K 2}
    {G : WeilSheaf K 2 Y} {hG : G.IsLisse}
    (hp : (puncturedDatum _ F hF).IsFourierPartner ψ P)
    (ho : (gmOpen K : Set _) ⊆ Set.range P.j.base)
    (hi : P.kummerTwist.IsFourierPartner ψ⁻¹ (puncturedDatum _ G hG)) :
    Module.finrank E (P.directImage.stalk (affineLine.origin K)).carrier ≤ r ∧
      correctionRank P ≤ 2 * r ∧ ∀ z, Module.finrank E (G.stalk z).carrier ≤ 2 * r :=
  bounds_of_regular hψ (h.invariant hψ).exp (h.invariant hψ).rank hr hp ho hi

/-- One normalized middle convolution step of the necklace type, with the correction
rank hypothesis discharged by the chain. -/
theorem nonempty_necklaceKatzStep (hψ : ψ ≠ 1) (h : SymPowerChain ψ F hF) {r : ℕ}
    (hr : ∀ z, Module.finrank E (F.stalk z).carrier = r) (Z : Finset K)
    (hZ : Z ⊆ punctures K) {P : LisseOnDenseOpen K 2} {G : WeilSheaf K 2 Y} {hG : G.IsLisse}
    (hp : (maskedDatum _ Z hZ F hF).IsFourierPartner ψ P)
    (ho : (gmOpen K : Set _) ⊆ Set.range P.j.base)
    (hi : P.kummerTwist.IsFourierPartner ψ⁻¹ (puncturedDatum _ G hG)) :
    Nonempty (NecklaceKatzStep ψ (punctures K) Z hZ F (G.constantTwist (cyclotomicUnit K 2))
      hF r) := by
  have hm := (h.mask Z hZ).rank_bounds hψ
    (fun z ↦ (finrank_stalk_maskTwistOnPunctured _ _ _ _ z).trans (hr z)) hp ho hi
  exact ⟨⟨P, G, hG, hp, hi, ⟨Iso.refl _⟩, hm.2.1⟩⟩

/-- Closure under a masked middle convolution step: from any forward partner of a
masked sheaf in the chain and any inverse partner, we obtain a forward partner lisse
on the multiplicative group, an output lisse on `Y` that again lies in the chain,
and the corresponding necklace step. -/
theorem step (hψ : ψ ≠ 1) (h : SymPowerChain ψ F hF) {r : ℕ}
    (hr : ∀ z, Module.finrank E (F.stalk z).carrier = r) (Z : Finset K)
    (hZ : Z ⊆ punctures K) {P W : LisseOnDenseOpen K 2}
    (hp : (maskedDatum _ Z hZ F hF).IsFourierPartner ψ P)
    (hi : P.kummerTwist.IsFourierPartner ψ⁻¹ W) :
    ∃ (Q : LisseOnDenseOpen K 2) (G : WeilSheaf K 2 Y) (hG : G.IsLisse),
      (gmOpen K : Set _) ⊆ Set.range Q.j.base ∧
      (maskedDatum _ Z hZ F hF).IsFourierPartner ψ Q ∧
      Q.kummerTwist.IsFourierPartner ψ⁻¹ (puncturedDatum _ G hG) ∧
      SymPowerChain ψ (G.constantTwist (cyclotomicUnit K 2)) hG.constantTwist ∧
      Nonempty (NecklaceKatzStep ψ (punctures K) Z hZ F (G.constantTwist (cyclotomicUnit K 2))
        hF r) := by
  have hm := h.mask Z hZ
  obtain ⟨Q, ho, hq, ⟨e⟩⟩ := hm.exists_forward hψ hp
  obtain ⟨f⟩ := twist_iso e.symm ho
  have hi' : Q.kummerTwist.IsFourierPartner ψ⁻¹ W :=
    ⟨(fourierTransform ψ⁻¹).mapIso (toShiftedComplex.mapIso f.symm) ≪≫ hi.some⟩
  obtain ⟨G, hG, hg⟩ := hm.exists_output hψ hq ho hi'
  exact ⟨Q, G, hG, ho, hq, hg, hm.conv hq ho hg,
    h.nonempty_necklaceKatzStep hψ hr Z hZ hq ho hg⟩

end SymPowerChain

end Consequences

section Unseeded

variable {K : Type u} [Field K] [Fintype K] [Fact (ringChar K ≠ 2)] {ψ : AddChar K E}

local notation "Y" => puncturedAffineLine K (punctures K)

omit [Fintype K] in
private lemma masked_data [Finite K] (s : ℕ) (Z : Finset K) (hZ : Z ⊆ punctures K) :
    RegularExpansion (punctures K) (maskTwistOnPunctured _ Z hZ (legendreSymPower K 2 s)) ∧
      ∃ r : ℕ, (∀ z, Module.finrank E
        ((maskTwistOnPunctured _ Z hZ (legendreSymPower K 2 s)).stalk z).carrier = r) ∧
        compactlySupportedEulerChar (maskTwistOnPunctured _ Z hZ (legendreSymPower K 2 s)) =
          -(r : ℤ) := by
  refine ⟨((regular_legendreSymPower s).masked hZ).1, s + 1, fun z ↦ ?_, ?_⟩
  · exact (finrank_stalk_maskTwistOnPunctured _ _ _ _ z).trans
      (finrank_stalk_legendreSymPower K 2 s z)
  · rw [eulerChar_maskTwist_legendreSymPower]
    push_cast
    ring

/-- For a quadratic mask twist of `Sym^s` of the Legendre sheaf and a forward
partner lisse on the multiplicative group, the inverse transform is lisse on `Y`.
No hypothesis on the forward transform of `Sym^s` itself is needed. -/
theorem exists_output_maskTwist_legendreSymPower (hψ : ψ ≠ 1) (s : ℕ) (Z : Finset K)
    (hZ : Z ⊆ punctures K) {P W : LisseOnDenseOpen K 2}
    (hp : (maskedDatum _ Z hZ _ (isLisse_legendreSymPower K 2 s)).IsFourierPartner ψ P)
    (ho : (gmOpen K : Set _) ⊆ Set.range P.j.base)
    (hi : P.kummerTwist.IsFourierPartner ψ⁻¹ W) :
    ∃ (G : WeilSheaf K 2 Y) (hG : G.IsLisse),
      P.kummerTwist.IsFourierPartner ψ⁻¹ (puncturedDatum _ G hG) :=
  exists_punctured_partner hi _
    (NecklaceSealingComplete.full_output hψ (masked_data s Z hZ).1 hp hi ho)

/-- Rank bounds for a masked convolution step applied to `Sym^s` of the Legendre sheaf:
the origin rank of the forward partner is at most `s + 1`, and the correction rank and
the output rank are at most `2 (s + 1)`. -/
theorem rank_bounds_maskTwist_legendreSymPower (hψ : ψ ≠ 1) (s : ℕ) (Z : Finset K)
    (hZ : Z ⊆ punctures K) {P : LisseOnDenseOpen K 2} {G : WeilSheaf K 2 Y} {hG : G.IsLisse}
    (hp : (maskedDatum _ Z hZ _ (isLisse_legendreSymPower K 2 s)).IsFourierPartner ψ P)
    (ho : (gmOpen K : Set _) ⊆ Set.range P.j.base)
    (hi : P.kummerTwist.IsFourierPartner ψ⁻¹ (puncturedDatum _ G hG)) :
    Module.finrank E (P.directImage.stalk (affineLine.origin K)).carrier ≤ s + 1 ∧
      correctionRank P ≤ 2 * (s + 1) ∧
      ∀ z, Module.finrank E (G.stalk z).carrier ≤ 2 * (s + 1) := by
  obtain ⟨hv, hc⟩ := masked_data s Z hZ
  exact bounds_of_regular hψ hv hc (fun z ↦ (finrank_stalk_maskTwistOnPunctured _ _ _ _ z).trans
    (finrank_stalk_legendreSymPower K 2 s z)) hp ho hi

/-- The masked convolution step applied to `Sym^s` of the Legendre sheaf is a necklace
step of rank `s + 1`, including its correction rank bound. -/
theorem nonempty_necklaceKatzStep_legendreSymPower (hψ : ψ ≠ 1) (s : ℕ) (Z : Finset K)
    (hZ : Z ⊆ punctures K) {P : LisseOnDenseOpen K 2} {G : WeilSheaf K 2 Y} {hG : G.IsLisse}
    (hp : (maskedDatum _ Z hZ _ (isLisse_legendreSymPower K 2 s)).IsFourierPartner ψ P)
    (ho : (gmOpen K : Set _) ⊆ Set.range P.j.base)
    (hi : P.kummerTwist.IsFourierPartner ψ⁻¹ (puncturedDatum _ G hG)) :
    Nonempty (NecklaceKatzStep ψ (punctures K) Z hZ (legendreSymPower K 2 s)
      (G.constantTwist (cyclotomicUnit K 2)) (isLisse_legendreSymPower K 2 s) (s + 1)) :=
  ⟨⟨P, G, hG, hp, hi, ⟨Iso.refl _⟩,
    (rank_bounds_maskTwist_legendreSymPower hψ s Z hZ hp ho hi).2.1⟩⟩

end Unseeded

end Paley.Arithmetic.SymPowerRegularExpansion
