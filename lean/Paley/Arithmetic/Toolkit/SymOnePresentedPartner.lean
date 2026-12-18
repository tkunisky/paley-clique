/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.Toolkit.TameFourierSymPower
public import Paley.Arithmetic.LegendreSeedFlatLines
import all Paley.Arithmetic.NecklaceKatzSealing
import all Paley.Arithmetic.NecklaceLocalFourier
import all Paley.Arithmetic.LegendreSymPowerEuler
import all Paley.Arithmetic.NecklaceSealingComplete
import all Paley.Arithmetic.LegendreSeedFlatLines

/-!
# Appendix C: the first unconditional `MC_χ` stage after `Sym^1`

`AppendixATameFourierSymPower` reduced one Euclidean `MC_χ` transition on `Y = 𝔸¹ \ {0, 1}` to
`HasPresentedPartner`, and `LegendreSeedFlatLines` proved, at `ℓ = 2`, that the untwisted
Legendre sheaf `ℰ = Sym^1` and its masks are flat along lines, so that their forward Fourier
partners are lisse on `𝔾_m`. This module joins the two for the normalized `Sym^1` and for
every mask-and-permutation image of it.

1. **Named forward partners (Section 1, every `ℓ`).** `HasExplicitPartner ψ F r r'` asks for a
 forward partner `Q` of the Katz datum of `F` that is lisse on `𝔾_m`, an `MC_χ` output
 presented on `𝔸¹ \ {0, 1}` by a lisse sheaf of constant rank `r'`, and correction rank of
 `Q` at most `2r`. From it, a stage of error `ε` is followed by a stage for `U v` of error
 `ε + 4r/√q + r'/√(q - 1)`, and a gap `g` followed by `U` costs the same
 (`l2Stage_confExplicit`, `l2Stage_gapConfExplicit`). The proof re-runs `L2Stage.conf` with
 `NecklaceMC.regular_step_bound_of_partners`, which takes the partner explicitly.
2. **One step from the flat-lines invariant (Section 2, `ℓ = 2`).** The private invariant of
 `LegendreSeedFlatLines` (character sum expansion, flatness along lines, constant rank `r`,
 Euler characteristic `-r`) survives constant twists, in particular the Tate normalization
 `q^{-1/2}`. A geometrically irreducible pure sheaf with the invariant and `r ≥ 2` has an
 explicit presented partner with `r' ≤ 2r`, transported from `punctures K` to `insert 0 {1}`.
3. **The Legendre sum under `S₃` (Section 3).** Over any finite field with `χ(-1) = 1`,
 `∑ₜ χ(t (t - 1) (t - (1 - x)))` equals the sum at `x`, and the sum at `1/x` is `χ(x)` times
 the sum at `x`.
4. **The Legendre trace class (Section 4).** The sheaves whose trace over every `𝔽_{q^n}` is
 `c^n` times a Klein mask `χ(x)^{b₀} χ(x - 1)^{b₁}` times the Legendre trace. It contains `ℰ`
 and is closed under constant twists, the four masks, and, when `q ≡ 1 (mod 4)`, the
 pullbacks along `x ↦ 1 - x` and `x ↦ 1/x`, hence along all six permutations of `Y` and
 every word (`legTrace_word`). This is a statement about trace functions only: no
 isomorphism of sheaves `π^* ℰ ≅ (mask) ⊗ ℰ` is constructed or needed.
5. **Results (Section 5, `ℓ = 2`, `q ≡ 1 (mod 4)`).** A lisse sheaf of rank `2` in the class has
 the invariant, since the expansion, flatness along lines and the Euler characteristic are
 all read off traces (`TameRH.eulerChar_galois_congr`). Hence, unconditionally:
 - `hasExplicitPartner_word_normSymOne`: for every word `g` of mask and permutation letters,
 `g (Sym^1 ℰ)` has an explicit presented partner of rank `r' ≤ 4` with correction rank at
 most `4`; special cases are `Sym^1` itself (`hasExplicitPartner_normSymOne`), the four
 masks (`hasExplicitPartner_mask_normSymOne`) and the `24` conjugates `π (mask (Sym^1))`
 (`hasExplicitPartner_perm_mask_normSymOne`);
 - `exists_l2Stage_gapConf_symOne`: for every mask-and-permutation gap `g`, the vector
 `-(U g U_1(V/2) 1_Y)` is within `8/√q + 4/√(q - 1)` in normalized Euclidean norm of the
 real trace of a lisse, pure of weight `0`, geometrically irreducible sheaf on `Y` of
 constant rank at most `4`, with the matching bound on normalized pairings;
 `exists_l2Stage_conf_normSymOne` is the case `g = []`;
 - `abs_openPathNormTrace_gapConf_symOne_le`: the trace-pairing bound of
 `abs_openPathNormTrace_le_of_l2Stage_columns` for the path `U g`, with initial columns
 approximated within `ε₀` by traces of words applied to `Sym^1` and terminal column error
 `ε₀ + 8/√q + 4/√(q - 1)` supplied unconditionally.

Nothing here uses that `q` is prime: `K` is any finite field of odd characteristic with
`q ≡ 1 (mod 4)`.

Not done here (open):
- **`HasPresentedPartner` is now discharged directly** (`HasExplicitPartner.to_hasPresentedPartner`,
 `hasPresentedPartner_word_normSymOne`), after the repair replaced `hP.choose`
 with an explicit intermediate Fourier partner `Q` in `HasPresentedPartner` and `MCClosed`.
 `MCClosed` itself still remains open because only one `U` step is proved unconditionally.
- **Only one `U`.** The output of the step is not shown to lie in the Legendre trace class or to
 satisfy the invariant in a form closed under permutations, so a second `U` after a
 permutation is not covered. (Masks and further `MC_χ` steps without permutations are covered
 by `LegendreSeedFlatLines.LegendreSeedChain`, at the level of sheaves on `Y`, but that chain
 is not connected to Euclidean stages here.)
- **Only `ℓ = 2`.** The flat-lines machinery is stated over `ℚ̄_2`.
- **The output rank** is bounded by `4`, not computed.
- `Sym^s` for `s ≥ 2` is untouched: its forward lisseness on `𝔾_m` is still open.
- The pairing bound `β` and the initial column error `ε₀` remain hypotheses.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.Arithmetic.AppendixASymOne

open AlgebraicGeometry CategoryTheory WeilSheaf Matrix TameCurveBound LegendreSheaf

/-! ## Section 1: presented partners with an explicit forward partner -/

section Explicit

open AppendixAAdmissible AppendixASheaf AppendixAS3 AppendixAL2 AppendixATameFourier QuadraticKummer

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
  {l : ℕ} [Fact l.Prime] [Fact (ringChar K ≠ l)]

local notation "Y₀" => puncturedAffineLine K (insert 0 {1})

/-- **One `MC_χ` step with a named forward partner.** For a sheaf `F` on `Y` of rank `r`: the
Katz datum of `F` has a forward Fourier partner `Q` lisse on `𝔾_m`, whose Kummer twist has the
inverse partner presented on `𝔸¹ \ {0, 1}` by a lisse sheaf `out` of constant rank `r'`, and
the correction rank of `Q` is at most `2r`. Unlike `HasPresentedPartner`, the correction rank
is that of the named partner `Q`, not of the partner picked by `Classical.choose`. -/
def HasExplicitPartner (ψ : AddChar K (PadicAlgCl l)) (F : WeilSheaf K l (legendreBase K))
    (r r' : ℕ) : Prop :=
  ∃ (hF : (transportPunctures (punctures_eq K) F).IsLisse) (out : WeilSheaf K l Y₀)
    (hout : out.IsLisse) (Q : LisseOnDenseOpen K l),
    (katzDatum F hF).IsFourierPartner ψ Q ∧ (gmOpen K : Set _) ⊆ Set.range Q.j.base ∧
      Q.kummerTwist.IsFourierPartner ψ⁻¹ (NecklaceMC.puncturedDatum _ out hout) ∧
      NecklaceMC.correctionRank Q ≤ 2 * r ∧
      ∀ y, Module.finrank (PadicAlgCl l) (out.stalk y).carrier = r'

/-- The pointwise conference comparison with a named forward partner. -/
theorem abs_conf_realTrace_sub_h_mc_le_of_partner (hq : Fintype.card K % 4 = 1)
    {ι : PadicAlgCl l →+* ℂ} {F : WeilSheaf K l (legendreBase K)} {r : ℕ}
    (hw : F.IsPunctuallyPureOfWeight ι 0)
    (hr : ∀ y, Module.finrank (PadicAlgCl l) (F.stalk y).carrier = r)
    {hF : (transportPunctures (punctures_eq K) F).IsLisse}
    {ψ : AddChar K (PadicAlgCl l)} (hψ : ψ ≠ 1) {Q E : LisseOnDenseOpen K l}
    (hFT : (katzDatum F hF).IsFourierPartner ψ Q) (hInv : Q.kummerTwist.IsFourierPartner ψ⁻¹ E)
    (hc : NecklaceMC.correctionRank Q ≤ 2 * r) (x : Kˣ) :
    |(confTorusOp K *ᵥ realTrace ι F) x - NecklaceMC.h_mc ι ψ E x| ≤
      4 * r / Real.sqrt (Fintype.card K) := by
  have hw' : (transportPunctures (punctures_eq K) F).IsPunctuallyPureOfWeight ι 0 :=
    transportPunctures_of (punctures_eq K) (fun _ G ↦ G.IsPunctuallyPureOfWeight ι 0) hw
  obtain ⟨a, ha⟩ := (puncturedAffineLine K (insert 0 {1}) ↘ Spec (.of K)).exists_mem_finitePoints
  have hrk : Module.finrank (PadicAlgCl l)
      ((transportPunctures (punctures_eq K) F).stalk ⟨a, ha⟩).carrier ≤ r :=
    (transportPunctures_of (punctures_eq K)
      (fun _ G ↦ ∀ a, Module.finrank (PadicAlgCl l) (G.stalk a).carrier = r) hr _).le
  have h := NecklaceMC.regular_step_bound_of_partners (z := 1) hψ hw' hFT hInv hrk hc (by simp) x
  have h2 : ∑ y : Kˣ, confTorusOp K x y * (torusTrace ι F y).re =
      convOp (fun t ↦ NecklaceMC.h_raw ι (transportPunctures (punctures_eq K) F) t) x := by
    simp_rw [re_torusTrace, ← h_raw_transportPunctures ι (punctures_eq K) F]
    exact sum_confTorusOp_h_raw hq (Finset.mem_insert_self 0 {1}) ι _ x
  have key : |∑ y : Kˣ, confTorusOp K x y * (torusTrace ι F y).re - NecklaceMC.h_mc ι ψ E x| ≤
      4 * r / Real.sqrt (Fintype.card K) := by
    rw [h2]
    simp only [Paley.Arithmetic.mask, Finset.prod_empty, one_mul, Finset.card_singleton] at h
    refine h.trans (le_of_eq ?_)
    norm_num
  exact key

/-- The named partners of `HasExplicitPartner` directly satisfy `HasPresentedPartner`. -/
theorem HasExplicitPartner.to_hasPresentedPartner {ψ : AddChar K (PadicAlgCl l)}
    {F : WeilSheaf K l (legendreBase K)} {r r' : ℕ} (h : HasExplicitPartner ψ F r r') :
    HasPresentedPartner ψ F r r' := by
  obtain ⟨hF, out, hout, Q, hFT, -, hInv, hc, hr⟩ := h
  exact ⟨hF, out, hout, Q, hFT, hInv, hc, hr⟩

/-- The named partners of `HasExplicitPartner` form a Katz `MC_χ` partner. -/
theorem HasExplicitPartner.exists_mcPartner {ψ : AddChar K (PadicAlgCl l)}
    {F : WeilSheaf K l (legendreBase K)} {r r' : ℕ} (h : HasExplicitPartner ψ F r r') :
    ∃ (hF : (transportPunctures (punctures_eq K) F).IsLisse) (out : WeilSheaf K l Y₀)
      (hout : out.IsLisse),
      KatzMC.IsMiddleConvolutionPartner ψ (katzDatum F hF)
        (NecklaceMC.puncturedDatum _ out hout) ∧
      ∀ y, Module.finrank (PadicAlgCl l) (out.stalk y).carrier = r' := by
  obtain ⟨hF, out, hout, Q, hq, -, hi, -, hr⟩ := h
  exact ⟨hF, out, hout, ⟨Q, hq, hi⟩, hr⟩

namespace L2Stage

variable {ι : PadicAlgCl l →+* ℂ} {F : WeilSheaf K l (legendreBase K)} {r : ℕ}
  {v : Kˣ → ℝ} {ε : ℝ}

/-- `L2Stage.torusL2_conf_sub_h_mc_le` with a named forward partner. -/
theorem torusL2_conf_sub_h_mc_le_of_partner (hq : Fintype.card K % 4 = 1)
    (p : AppendixAL2.L2Stage ι F 0 r v ε) {hF : (transportPunctures (punctures_eq K) F).IsLisse}
    {ψ : AddChar K (PadicAlgCl l)} (hψ : ψ ≠ 1) {Q E : LisseOnDenseOpen K l}
    (hFT : (katzDatum F hF).IsFourierPartner ψ Q) (hInv : Q.kummerTwist.IsFourierPartner ψ⁻¹ E)
    (hc : NecklaceMC.correctionRank Q ≤ 2 * r) :
    torusL2 (confTorusOp K *ᵥ v - fun x : Kˣ ↦ NecklaceMC.h_mc ι ψ E x) ≤
      ε + 4 * r / Real.sqrt (Fintype.card K) := by
  have hsplit : confTorusOp K *ᵥ v - (fun x : Kˣ ↦ NecklaceMC.h_mc ι ψ E x) =
      confTorusOp K *ᵥ (v - realTrace ι F) +
        (confTorusOp K *ᵥ realTrace ι F - fun x : Kˣ ↦ NecklaceMC.h_mc ι ψ E x) := by
    rw [mulVec_sub]
    abel
  rw [hsplit]
  refine (torusL2_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (torusL2_mulVec_le (matOpNormLe_confTorusOp hq) _).trans ?_
    rw [one_mul, torusL2_sub_comm]
    exact p.approx
  · exact torusL2_le_of_abs_le fun x ↦
      abs_conf_realTrace_sub_h_mc_le_of_partner hq p.pure p.rank hψ hFT hInv hc x

/-- **One conference step with a named forward partner.** As `L2Stage.conf`, with the
correction rank bound on the named partner `Q`. -/
theorem conf_of_partner (hq : Fintype.card K % 4 = 1) (p : AppendixAL2.L2Stage ι F 0 r v ε)
    {hF : (transportPunctures (punctures_eq K) F).IsLisse}
    {ψ : AddChar K (PadicAlgCl l)} (hψ : ψ ≠ 1) {Q E : LisseOnDenseOpen K l}
    (hFT : (katzDatum F hF).IsFourierPartner ψ Q) (hInv : Q.kummerTwist.IsFourierPartner ψ⁻¹ E)
    (hc : NecklaceMC.correctionRank Q ≤ 2 * r)
    {G : WeilSheaf K l (legendreBase K)} {r' : ℕ} (hG : MCOutputOnY ι ψ E G r') :
    AppendixAL2.L2Stage ι G 0 r' (confTorusOp K *ᵥ v)
      (ε + 4 * r / Real.sqrt (Fintype.card K) + r' / Real.sqrt (Fintype.card Kˣ)) where
  lisse := hG.lisse
  pure := hG.pure
  geom := hG.geom
  rank := hG.rank
  approx := by
    set h : Kˣ → ℝ := fun x ↦ NecklaceMC.h_mc ι ψ E x
    have hsplit : realTrace ι G - confTorusOp K *ᵥ v =
        (realTrace ι G - h) + (h - confTorusOp K *ᵥ v) := by abel
    have h1 : torusL2 (realTrace ι G - h) ≤ r' / Real.sqrt (Fintype.card Kˣ) := by
      refine (torusL2_le_of_eq_zero_off 1 fun x hx ↦ ?_).trans ?_
      · have hx' : (x : K) ∉ punctures K :=
          not_mem_punctures_of_ne_one fun h ↦ hx (Units.val_eq_one.mp h)
        rw [Pi.sub_apply, hG.trace x hx', sub_self]
      · rw [Pi.sub_apply, realTrace_one, zero_sub, abs_neg]
        obtain ⟨a, ha⟩ := hG.normRank
        gcongr
        exact (abs_h_mc_le hψ hG.normPure a _).trans (by exact_mod_cast ha)
    have h2 := torusL2_conf_sub_h_mc_le_of_partner hq p hψ hFT hInv hc
    rw [torusL2_sub_comm] at h2
    rw [hsplit]
    refine (torusL2_add_le _ _).trans ?_
    linarith

end L2Stage

section Transition

variable {ι : PadicAlgCl l →+* ℂ} {F : WeilSheaf K l (legendreBase K)} {r : ℕ}
  {v : Kˣ → ℝ} {ε : ℝ}

/-- **The `MC_χ` step from an explicit presented partner.** A Euclidean stage of weight `0`,
rank `r` and error `ε` with `HasExplicitPartner ψ F r r'` is followed by the stage `outputOnY`
for `U v`, of rank `r'` and error `ε + 4r/√q + r'/√(q - 1)`. -/
theorem l2Stage_confExplicit (hq : Fintype.card K % 4 = 1) (p : AppendixAL2.L2Stage ι F 0 r v ε)
    {ψ : AddChar K (PadicAlgCl l)} (hψ : ψ ≠ 1) {r' : ℕ} (h : HasExplicitPartner ψ F r r') :
    ∃ G : WeilSheaf K l (legendreBase K),
      AppendixAL2.L2Stage ι G 0 r' (confTorusOp K *ᵥ v)
        (ε + 4 * r / Real.sqrt (Fintype.card K) + r' / Real.sqrt (Fintype.card Kˣ)) := by
  obtain ⟨hF, out, hout, Q, hq', -, hi, hc, hr⟩ := h
  exact ⟨_, L2Stage.conf_of_partner hq p hψ hq' hi hc
    (mcOutputOnY_of_presented ι p.pure p.geom hψ hout ⟨Q, hq', hi⟩ hr)⟩

/-- **A deterministic gap followed by `U`, from an explicit presented partner.** The gap costs
nothing; the conference step adds `4r/√q + r'/√(q - 1)`. -/
theorem l2Stage_gapConfExplicit (hq : Fintype.card K % 4 = 1)
    (p : AppendixAL2.L2Stage ι F 0 r v ε) (g : List DetLetter) (hg : IsMaskPermWord g)
    {ψ : AddChar K (PadicAlgCl l)} (hψ : ψ ≠ 1) {r' : ℕ}
    (h : HasExplicitPartner ψ (openMaskPermSheaf g F) r r') :
    ∃ G : WeilSheaf K l (legendreBase K),
      AppendixAL2.L2Stage ι G 0 r' (evalOpenPath K hq (chainPath [g]) *ᵥ v)
        (ε + 4 * r / Real.sqrt (Fintype.card K) + r' / Real.sqrt (Fintype.card Kˣ)) := by
  obtain ⟨G, pG⟩ := l2Stage_confExplicit hq (p.word hq g hg) hψ h
  refine ⟨G, ?_⟩
  rw [evalOpenPath_chainPath_cons]
  simpa [chainPath, evalOpenPath] using pG

end Transition

end Explicit

/-! ## Section 2: the `ℓ = 2` invariant of `LegendreSeedFlatLines` and one step from it -/

section SeedStep

open Limits QuadraticKummer NecklaceMC FourierGeom MellinModTwoEuler NecklaceSealing
open NecklaceLocalFourier LegendreSymPower LegendreSeedFlatLines

local notation "E" => PadicAlgCl 2

attribute [local instance] extensionFintype extensionDecidableEq

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
  {ψ : AddChar K E}

local notation "L" n:max => FiniteField.galoisExtension K n

omit [DecidableEq K] in
/-- The invariant (character sum expansion, flatness along lines, constant rank `r` and Euler
characteristic `-r`) survives every constant twist. -/
private lemma invariant_constantTwist {F : WeilSheaf K 2 (legendreBase K)} {hF : F.IsLisse}
    (h : Invariant ψ F hF) (b : Eˣ) : Invariant ψ (F.constantTwist b) hF.constantTwist := by
  obtain ⟨r, hr, hχ⟩ := h.rank
  refine ⟨h.exp.normalize b, ?_, ⟨r, fun z ↦
    (AppendixATameFourier.finrank_stalk_constantTwist F b z).trans (hr z),
    (TameEulerChar.eulerChar_constantTwist _ _).trans hχ⟩⟩
  refine flat_congr (flat_scale h.flat (Series.term 1 b.ne_zero trivial)) (punctures K)
    fun n hn x hx ↦ ?_
  let y := (puncturedAffineLinePointsEquiv K (punctures K) (L n)).symm ⟨x, hx⟩
  have hy : (puncturedAffineLinePointsEquiv K (punctures K) (L n) y).val = x :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have e₁ := direct_trace (hF.constantTwist (b := b)) n y
  have e₂ := direct_trace hF n y
  rw [hy] at e₁ e₂
  rw [e₁, e₂, traceFunction_constantTwist, one_mul]

omit [DecidableEq K] in
/-- **One step from the invariant, with a named forward partner.** For a sheaf with the
invariant, any forward and inverse partner of its Katz datum (empty mask) can be replaced by a
forward partner `Q` lisse on `𝔾_m` with output presented on `Y` by `G`; the correction rank of
`Q` is at most `2r` and `G` has constant rank at most `2r`. -/
private lemma step_invariant (hψ : ψ ≠ 1) {F : WeilSheaf K 2 (legendreBase K)}
    {hF : F.IsLisse} (h : Invariant ψ F hF) {r : ℕ}
    (hr : ∀ z, Module.finrank E (F.stalk z).carrier = r) {P W : LisseOnDenseOpen K 2}
    (hp : (maskedDatum _ ∅ (Finset.empty_subset _) F hF).IsFourierPartner ψ P)
    (hi : P.kummerTwist.IsFourierPartner ψ⁻¹ W) :
    ∃ (Q : LisseOnDenseOpen K 2) (G : WeilSheaf K 2 (legendreBase K)) (hG : G.IsLisse),
      (maskedDatum _ ∅ (Finset.empty_subset _) F hF).IsFourierPartner ψ Q ∧
      (gmOpen K : Set _) ⊆ Set.range Q.j.base ∧
      Q.kummerTwist.IsFourierPartner ψ⁻¹ (puncturedDatum _ G hG) ∧
      correctionRank Q ≤ 2 * r ∧
      ∃ r' : ℕ, r' ≤ 2 * r ∧ ∀ z, Module.finrank E (G.stalk z).carrier = r' := by
  have hm := invariant_mask hψ h ∅ (Finset.empty_subset _)
  obtain ⟨a, ha⟩ := (P.U ↘ Spec (.of K)).exists_mem_finitePoints
  obtain ⟨Q, ho, ⟨e⟩⟩ := exists_presentation_of_full_rank P (gmOpen K) ⟨a, ha⟩
    (fun x hx ↦ full_of_flat hp hm.flat x hx _)
  have hq := change_partner hp e
  obtain ⟨f⟩ := twist_iso e.symm ho
  have hi' : Q.kummerTwist.IsFourierPartner ψ⁻¹ W :=
    ⟨(fourierTransform ψ⁻¹).mapIso (toShiftedComplex.mapIso f.symm) ≪≫ hi.some⟩
  obtain ⟨G, hG, hg⟩ := exists_punctured_partner hi' _
    (NecklaceSealingComplete.full_output hψ hm.exp hq hi' ho)
  have hrm : ∀ z, Module.finrank E
      ((maskTwistOnPunctured _ ∅ (Finset.empty_subset _) F).stalk z).carrier = r :=
    fun z ↦ (finrank_stalk_maskTwistOnPunctured _ _ _ _ z).trans (hr z)
  have hb := bounds_of_regular hψ hm.exp hm.rank hrm hq ho hg
  obtain ⟨r', hr', -⟩ := (invariant_conv hψ hm hq ho hg).rank
  have hG' : ∀ z, Module.finrank E (G.stalk z).carrier = r' := fun z ↦
    (AppendixATameFourier.finrank_stalk_constantTwist G _ z).symm.trans (hr' z)
  obtain ⟨z₀, hz₀⟩ := (legendreBase K ↘ Spec (.of K)).exists_mem_finitePoints
  refine ⟨Q, G, hG, hq, ho, hg, hb.2.1, r', ?_, hG'⟩
  rw [← hG' ⟨z₀, hz₀⟩]
  exact hb.2.2 _

/-- **`HasExplicitPartner` from the invariant.** A geometrically irreducible, pure sheaf on `Y`
with the invariant and constant rank `r ≥ 2` has an explicit presented partner of rank
`r' ≤ 2r`: the step of `step_invariant`, transported from `punctures K` to `insert 0 {1}`. -/
private lemma hasExplicitPartner_of_invariant (hψ : ψ ≠ 1) {F : WeilSheaf K 2 (legendreBase K)}
    {hF : F.IsLisse} (h : Invariant ψ F hF) {ι : E →+* ℂ} {w : ℝ}
    (hw : F.IsPunctuallyPureOfWeight ι w) (hg : F.IsGeometricallyIrreducible) {r : ℕ}
    (hr : ∀ z, Module.finrank E (F.stalk z).carrier = r) (h2 : 2 ≤ r) :
    ∃ r' : ℕ, r' ≤ 2 * r ∧ HasExplicitPartner ψ F r r' := by
  obtain ⟨z, hz⟩ := (legendreBase K ↘ Spec (.of K)).exists_mem_finitePoints
  have hr2 : 2 ≤ Module.finrank E
      ((maskedDatum _ ∅ (Finset.empty_subset _) F hF).sheaf.stalk ⟨z, hz⟩).carrier :=
    h2.trans ((finrank_stalk_maskTwistOnPunctured _ _ _ _ _).trans (hr _)).ge
  obtain ⟨P, W, hp, -, -, -, -, hi, -⟩ := exists_middleConvolution_geometricallyIrreducible
    (D := maskedDatum _ ∅ (Finset.empty_subset _) F hF) hψ
    (isGeometricallyIrreducible_maskTwistOnPunctured _ _ _ hg) hr2
    (isPunctuallyPureOfWeight_maskTwistOnPunctured _ _ _ hw)
  obtain ⟨Q, G, hG, hq, ho, hgi, hc, r', hr', hG'⟩ := step_invariant hψ h hr hp hi
  refine ⟨r', hr', ?_⟩
  let Φ : ∀ T : Finset K, WeilSheaf K 2 (puncturedAffineLine K T) → Prop := fun T F' ↦
    ∀ hF' : F'.IsLisse, ∃ (out : WeilSheaf K 2 (puncturedAffineLine K T)) (hout : out.IsLisse)
      (Q : LisseOnDenseOpen K 2),
      (maskedDatum T ∅ (Finset.empty_subset _) F' hF').IsFourierPartner ψ Q ∧
      (gmOpen K : Set _) ⊆ Set.range Q.j.base ∧
      Q.kummerTwist.IsFourierPartner ψ⁻¹ (puncturedDatum T out hout) ∧
      correctionRank Q ≤ 2 * r ∧ ∀ y, Module.finrank E (out.stalk y).carrier = r'
  have hΦ : Φ _ F := fun _ ↦ ⟨G, hG, Q, hq, ho, hgi, hc, hG'⟩
  have hl := AppendixATameFourier.isLisse_transport (l := 2) hF
  obtain ⟨out, hout, Q', h₁, h₂, h₃, h₄, h₅⟩ :=
    AppendixAL2.transportPunctures_of (punctures_eq K) Φ hΦ hl
  exact ⟨hl, out, hout, Q', h₁, h₂, h₃, h₄, h₅⟩

end SeedStep

/-! ## Section 3: the Legendre sum under `x ↦ 1 - x` and `x ↦ 1 / x` -/

section LegSum

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- `-1` is a square in every finite extension of a field of `q ≡ 1 (mod 4)` elements. -/
private lemma quadraticChar_neg_one_of_isSquare (h : IsSquare (-1 : F)) :
    quadraticChar F (-1) = 1 :=
  (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr h

/-- `∑ₜ χ(t (t - 1) (t - (1 - x))) = ∑ₜ χ(t (t - 1) (t - x))` when `χ(-1) = 1`. -/
private lemma legSum_one_sub (h : quadraticChar F (-1) = 1) (a : F) :
    LegendreSymEuler.legSum (1 - a) = LegendreSymEuler.legSum a := by
  unfold LegendreSymEuler.legSum LegendreSymEuler.cubic
  refine Fintype.sum_equiv (Equiv.subLeft (1 : F)) _ _ fun t ↦ ?_
  rw [Equiv.subLeft_apply, show t * (t - 1) * (t - (1 - a)) =
    (-1) * ((1 - t) * (1 - t - 1) * (1 - t - a)) by ring, map_mul, h, one_mul]

/-- `∑ₜ χ(t (t - 1) (t - 1/x)) = χ(x) ∑ₜ χ(t (t - 1) (t - x))` for `x ≠ 0`. -/
private lemma legSum_inv {a : F} (ha : a ≠ 0) :
    LegendreSymEuler.legSum a⁻¹ = quadraticChar F a * LegendreSymEuler.legSum a := by
  unfold LegendreSymEuler.legSum LegendreSymEuler.cubic
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight₀ a ha) _ _ fun t ↦ ?_
  have e : t * a * (t * a - 1) * (t * a - a) = a ^ 2 * (a * (t * (t - 1) * (t - a⁻¹))) := by
    field_simp
  rw [Equiv.mulRight₀_apply, e, map_mul (quadraticChar F) (a ^ 2), quadraticChar_sq_one' ha,
    one_mul, map_mul (quadraticChar F) a, ← mul_assoc, ← pow_two, quadraticChar_sq_one ha,
    one_mul]

end LegSum

/-! ## Section 4: the Legendre trace class, closed under masks, constant twists and `S₃` -/

section TraceClass

open NecklaceMC NecklaceSealing LegendreSymPower LegendreSeedFlatLines AppendixASheaf AppendixAS3
open AppendixAAdmissible

local notation "E" => PadicAlgCl 2

attribute [local instance] extensionFintype extensionDecidableEq

variable {K : Type} [Field K] [Fintype K] [Fact (ringChar K ≠ 2)]

local notation "L" n:max => FiniteField.galoisExtension K n

/-- The coordinate of an `L n`-point of `Y`. -/
private def coord (n : ℕ) (y : (legendreBase K ↘ Spec (.of K)).fieldPoints (L n)) : L n :=
  (puncturedAffineLinePointsEquiv K (punctures K) (L n) y).val

/-- The Klein mask `χ(x)^{b₀} χ(x - 1)^{b₁}` over `L n`. -/
private def maskFn (b₀ b₁ : Bool) {n : ℕ} (x : L n) : E :=
  (if b₀ then signAt x else 1) * (if b₁ then signAt (x - 1) else 1)

/-- The Legendre trace `-∑ₜ χ(t (t - 1) (t - x))` over `L n`. -/
private def legFn {n : ℕ} (x : L n) : E := -(LegendreSymEuler.legSum x : E)

/-- **The Legendre trace class.** Over every `L n` the trace of `F` is `c^n` times a Klein mask
times the Legendre trace. This holds for `ℰ` and is closed under masks, constant twists and all
six permutations of `Y` (with `q ≡ 1 (mod 4)`). -/
private def LegTrace (F : WeilSheaf K 2 (legendreBase K)) : Prop :=
  ∃ (b₀ b₁ : Bool) (c : Eˣ), ∀ n, n ≠ 0 → ∀ y,
    F.traceFunction n y = (c : E) ^ n * (maskFn b₀ b₁ (coord n y) * legFn (coord n y))

omit [Fintype K] [Fact (ringChar K ≠ 2)] in
private lemma coord_ne_zero {n : ℕ} (y : (legendreBase K ↘ Spec (.of K)).fieldPoints (L n)) :
    coord n y ≠ 0 := by
  have h := (puncturedAffineLinePointsEquiv K (punctures K) (L n) y).property 0
    (by simp [punctures])
  rwa [map_zero] at h

omit [Fintype K] [Fact (ringChar K ≠ 2)] in
private lemma coord_ne_one {n : ℕ} (y : (legendreBase K ↘ Spec (.of K)).fieldPoints (L n)) :
    coord n y ≠ 1 := by
  have h := (puncturedAffineLinePointsEquiv K (punctures K) (L n) y).property 1
    (by simp [punctures])
  rwa [map_one] at h

private lemma trace_leg {n : ℕ} (hn : n ≠ 0)
    (y : (legendreBase K ↘ Spec (.of K)).fieldPoints (L n)) :
    (legendreSymPower K 2 1).traceFunction n y = legFn (coord n y) :=
  direct_seed 1 hn y

private lemma trace_mask (b₀ b₁ : Bool) (G : WeilSheaf K 2 (legendreBase K)) {n : ℕ}
    (hn : n ≠ 0) (y : (legendreBase K ↘ Spec (.of K)).fieldPoints (L n)) :
    (openMaskSheaf b₀ b₁ G).traceFunction n y = maskFn b₀ b₁ (coord n y) * G.traceFunction n y := by
  rw [openMaskSheaf, maskTwistOnPunctured, KatzMC.traceFunction_kummerTwist]
  refine congrArg (· * _) ((QuadraticGauss.traceFunction_maskKummerOnPunctured_extension K 2 _ _
    (maskSet_subset b₀ b₁) hn y).trans ?_)
  cases b₀ <;> cases b₁ <;> simp [maskSet, maskFn, signAt, punctures, coord]

omit [Fact (ringChar K ≠ 2)] in
private lemma maskFn_mul {n : ℕ} {x : L n} (h0 : x ≠ 0) (h1 : x ≠ 1) (a₀ a₁ b₀ b₁ : Bool) :
    maskFn a₀ a₁ x * maskFn b₀ b₁ x = maskFn (xor a₀ b₀) (xor a₁ b₁) x := by
  have e₀ := sign_square x h0
  have e₁ := sign_square (x - 1) (sub_ne_zero.mpr h1)
  cases a₀ <;> cases a₁ <;> cases b₀ <;> cases b₁ <;>
    simp only [maskFn, Bool.false_eq_true, ↓reduceIte, one_mul, mul_one, Bool.bne_true,
      Bool.not_false, Bool.bne_false, bne_self_eq_false] <;>
    first | linear_combination | linear_combination e₀ | linear_combination e₁ |
      linear_combination signAt (x - 1) * e₀ | linear_combination signAt x * e₁ |
      linear_combination signAt (x - 1) ^ 2 * e₀ + e₁

private lemma legTrace_congr {F G : WeilSheaf K 2 (legendreBase K)} (h : LegTrace F)
    (he : ∀ n, n ≠ 0 → ∀ y, G.traceFunction n y = F.traceFunction n y) : LegTrace G := by
  obtain ⟨b₀, b₁, c, hc⟩ := h
  exact ⟨b₀, b₁, c, fun n hn y ↦ (he n hn y).trans (hc n hn y)⟩

private lemma legTrace_legendre : LegTrace (legendreSymPower K 2 1) :=
  ⟨false, false, 1, fun n hn y ↦ by
    rw [trace_leg hn, Units.val_one, one_pow, one_mul, maskFn]
    simp⟩

private lemma legTrace_constantTwist {F : WeilSheaf K 2 (legendreBase K)} (h : LegTrace F)
    (b : Eˣ) : LegTrace (F.constantTwist b) := by
  obtain ⟨b₀, b₁, c, hc⟩ := h
  refine ⟨b₀, b₁, b * c, fun n hn y ↦ ?_⟩
  rw [traceFunction_constantTwist, hc n hn y, Units.val_mul, mul_pow]
  ring

private lemma legTrace_mask {F : WeilSheaf K 2 (legendreBase K)} (h : LegTrace F)
    (a₀ a₁ : Bool) : LegTrace (openMaskSheaf a₀ a₁ F) := by
  obtain ⟨b₀, b₁, c, hc⟩ := h
  refine ⟨xor a₀ b₀, xor a₁ b₁, c, fun n hn y ↦ ?_⟩
  rw [trace_mask a₀ a₁ F hn y, hc n hn y,
    ← maskFn_mul (coord_ne_zero y) (coord_ne_one y) a₀ a₁ b₀ b₁]
  ring

omit [Fact (ringChar K ≠ 2)] in
/-- `χ(-1) = 1` over every `L n` when `q ≡ 1 (mod 4)`. -/
private lemma quadraticChar_neg_one_ext (hq : Fintype.card K % 4 = 1) (n : ℕ) :
    quadraticChar (L n) (-1) = 1 := by
  obtain ⟨r, hr⟩ := FiniteField.isSquare_neg_one_iff.mpr (by omega : Fintype.card K % 4 ≠ 3)
  exact quadraticChar_neg_one_of_isSquare
    ⟨algebraMap K (L n) r, by rw [← map_mul, ← hr, map_neg, map_one]⟩

omit [Fact (ringChar K ≠ 2)] in
private lemma signAt_neg_one (hq : Fintype.card K % 4 = 1) (n : ℕ) : signAt (-1 : L n) = 1 := by
  unfold signAt
  rw [quadraticChar_neg_one_ext hq n, Int.cast_one]

omit [Fact (ringChar K ≠ 2)] in
private lemma maskFn_one_sub {n : ℕ} (hneg : signAt (-1 : L n) = 1) (x : L n) (b₀ b₁ : Bool) :
    maskFn b₀ b₁ (1 - x) = maskFn b₁ b₀ x := by
  have e₁ : signAt (1 - x) = signAt (x - 1) := by
    rw [show 1 - x = -1 * (x - 1) by ring, NecklaceSealing.sign_mul, hneg, one_mul]
  have e₀ : signAt (1 - x - 1) = signAt x := by
    rw [show 1 - x - 1 = -1 * x by ring, NecklaceSealing.sign_mul, hneg, one_mul]
  cases b₀ <;> cases b₁ <;> simp only [maskFn, e₀, e₁, Bool.false_eq_true, ↓reduceIte] <;>
    linear_combination

omit [Fact (ringChar K ≠ 2)] in
private lemma maskFn_inv_mul {n : ℕ} (hneg : signAt (-1 : L n) = 1) {x : L n} (h0 : x ≠ 0)
    (b₀ b₁ : Bool) : maskFn b₀ b₁ x⁻¹ * signAt x = maskFn (!xor b₀ b₁) b₁ x := by
  have ei : signAt x⁻¹ = signAt x := by
    have e : x⁻¹ = x * (x⁻¹ * x⁻¹) := by field_simp
    rw [e, NecklaceSealing.sign_mul, NecklaceSealing.sign_mul, ← pow_two,
      sign_square _ (inv_ne_zero h0), mul_one]
  have e₁ : signAt (x⁻¹ - 1) = signAt x * signAt (x - 1) := by
    rw [show x⁻¹ - 1 = -1 * (x⁻¹ * (x - 1)) by field_simp; ring, NecklaceSealing.sign_mul,
      NecklaceSealing.sign_mul, hneg, one_mul, ei]
  have e₀ := sign_square x h0
  cases b₀ <;> cases b₁ <;>
    simp only [maskFn, ei, e₁, Bool.false_eq_true, ↓reduceIte, Bool.bne_true, Bool.not_false,
      Bool.bne_false, bne_self_eq_false, Bool.not_true] <;>
    first | linear_combination | linear_combination e₀ |
      linear_combination signAt (x - 1) * e₀ | linear_combination signAt x * signAt (x - 1) * e₀

omit [Fact (ringChar K ≠ 2)] in
private lemma legFn_inv {n : ℕ} {x : L n} (h0 : x ≠ 0) : legFn x⁻¹ = signAt x * legFn x := by
  rw [legFn, legFn, legSum_inv h0, Int.cast_mul, signAt]
  ring

/-- Trace functions on `Y` of the shape of the Legendre trace class. -/
private def LegFun (T : ∀ n : ℕ, (legendreBase K ↘ Spec (.of K)).fieldPoints (L n) → E) :
    Prop :=
  ∃ (b₀ b₁ : Bool) (c : Eˣ), ∀ n, n ≠ 0 → ∀ y,
    T n y = (c : E) ^ n * (maskFn b₀ b₁ (coord n y) * legFn (coord n y))

/-- The morphisms `φ` of `Y` such that composing a trace function of the class with the point
map of `φ` stays in the class. -/
private def PresVal (φ : legendreBase K ⟶ legendreBase K) : Prop :=
  ∀ T, LegFun T → ∀ m : ∀ n : ℕ, (legendreBase K ↘ Spec (.of K)).fieldPoints (L n) →
    (legendreBase K ↘ Spec (.of K)).fieldPoints (L n),
    (∀ n y, (m n y).val = y.val ≫ φ) → LegFun fun n y ↦ T n (m n y)

omit [Fact (ringChar K ≠ 2)] in
private lemma presVal_oneSub (hq : Fintype.card K % 4 = 1) : PresVal (mobiusOneSub K) := by
  intro T hT m hm
  obtain ⟨b₀, b₁, c, hc⟩ := hT
  refine ⟨b₁, b₀, c, fun n hn y ↦ ?_⟩
  have hx : coord n (m n y) = 1 - coord n y := by
    rw [show m n y = (mobiusOneSub K).mapFieldPoints (L n) y from Subtype.ext (hm n y)]
    exact baseCoord_mobiusOneSub (L n) y
  change T n (m n y) = _
  rw [hc n hn, hx, maskFn_one_sub (signAt_neg_one hq n), legFn, legFn,
    legSum_one_sub (quadraticChar_neg_one_ext hq n)]

omit [Fact (ringChar K ≠ 2)] in
private lemma presVal_inv (hq : Fintype.card K % 4 = 1) : PresVal (mobiusInv K) := by
  intro T hT m hm
  obtain ⟨b₀, b₁, c, hc⟩ := hT
  refine ⟨!xor b₀ b₁, b₁, c, fun n hn y ↦ ?_⟩
  have hx : coord n (m n y) = (coord n y)⁻¹ := by
    rw [show m n y = (mobiusInv K).mapFieldPoints (L n) y from Subtype.ext (hm n y)]
    exact baseCoord_mobiusInv (L n) y
  change T n (m n y) = _
  rw [hc n hn, hx, legFn_inv (coord_ne_zero y),
    ← maskFn_inv_mul (signAt_neg_one hq n) (coord_ne_zero y)]
  ring

omit [Fact (ringChar K ≠ 2)] in
private lemma presVal_comp {f g : legendreBase K ⟶ legendreBase K} [f.IsOver (Spec (.of K))]
    [g.IsOver (Spec (.of K))] (hf : PresVal f) (hg : PresVal g) : PresVal (f ≫ g) := by
  intro T hT m hm
  have h := hf _ (hg T hT (fun n ↦ g.mapFieldPoints (L n)) fun _ _ ↦ rfl)
    (fun n ↦ f.mapFieldPoints (L n)) fun _ _ ↦ rfl
  obtain ⟨b₀, b₁, c, hc⟩ := h
  refine ⟨b₀, b₁, c, fun n hn y ↦ ?_⟩
  have he : m n y = g.mapFieldPoints (L n) (f.mapFieldPoints (L n) y) :=
    Subtype.ext ((hm n y).trans (Category.assoc _ _ _).symm)
  change T n (m n y) = _
  rw [he]
  exact hc n hn y

omit [Fact (ringChar K ≠ 2)] in
private lemma presVal_id : PresVal (𝟙 (legendreBase K)) := by
  intro T hT m hm
  obtain ⟨b₀, b₁, c, hc⟩ := hT
  refine ⟨b₀, b₁, c, fun n hn y ↦ ?_⟩
  have he : m n y = y := Subtype.ext ((hm n y).trans (Category.comp_id _))
  change T n (m n y) = _
  rw [he]
  exact hc n hn y

omit [Fact (ringChar K ≠ 2)] in
private lemma presVal_wordAut (hq : Fintype.card K % 4 = 1) (a : S3Word) :
    PresVal (wordAut K a).asIso.hom := by
  have h₁ := presVal_oneSub hq
  have h₂ := presVal_inv hq
  cases a
  · exact presVal_id
  · exact h₁
  · exact h₂
  · change PresVal (mobiusOneSub K ≫ mobiusInv K)
    exact presVal_comp h₁ h₂
  · change PresVal (mobiusInv K ≫ mobiusOneSub K)
    exact presVal_comp h₂ h₁
  · change PresVal ((mobiusInv K ≫ mobiusOneSub K) ≫ mobiusInv K)
    exact presVal_comp (presVal_comp h₂ h₁) h₂

/-- The Legendre trace class is closed under every mark permutation of `Y`. -/
private lemma legTrace_perm (hq : Fintype.card K % 4 = 1) (π : Equiv.Perm (Fin 3))
    {F : WeilSheaf K 2 (legendreBase K)} (h : LegTrace F) : LegTrace (openPermSheaf π F) := by
  obtain ⟨b₀, b₁, c, hc⟩ := h
  obtain ⟨a, ha⟩ := S3Word.equivPerm.surjective π⁻¹
  have hP : PresVal (mobiusPerm K π⁻¹).asIso.hom := by
    rw [← ha, S3Word.equivPerm_apply, mobiusPerm_toPerm]
    exact presVal_wordAut hq a
  obtain ⟨b₀', b₁', c', hc'⟩ := hP (fun n y ↦ F.traceFunction n y) ⟨b₀, b₁, c, hc⟩
    (fun n ↦ (mobiusPerm K π⁻¹).asIso.hom.mapFieldPoints (L n)) fun _ _ ↦ rfl
  refine ⟨b₀', b₁', c', fun n hn y ↦ ?_⟩
  rw [openPermSheaf, WeilSheaf.traceFunction_upperStar]
  exact hc' n hn y

/-- The Legendre trace class is closed under every word of mask and permutation letters. -/
private lemma legTrace_word (hq : Fintype.card K % 4 = 1) (g : List DetLetter)
    {F : WeilSheaf K 2 (legendreBase K)} (h : LegTrace F) : LegTrace (openMaskPermSheaf g F) := by
  induction g with
  | nil => exact h
  | cons l g ih =>
    cases l with
    | mask b₀ b₁ => exact legTrace_mask ih b₀ b₁
    | perm π => exact legTrace_perm hq π ih
    | confStep => exact ih

end TraceClass

section Append

open AppendixAAdmissible AppendixAS3

variable {K : Type} [Field K] [Finite K] [Fact (ringChar K ≠ 2)]

/-- A word applied after a word is the concatenated word. -/
private lemma openMaskPermSheaf_append (g g' : List DetLetter)
    (F : WeilSheaf K 2 (legendreBase K)) :
    openMaskPermSheaf (g ++ g') F = openMaskPermSheaf g (openMaskPermSheaf g' F) := by
  induction g with
  | nil => rfl
  | cons l g ih => cases l <;> simp only [List.cons_append, openMaskPermSheaf, ih]

end Append

/-! ## Section 5: unconditional presented partners and stages for `g (Sym^1 ℰ)` -/

section Main

open NecklaceMC NecklaceSealing NecklaceLocalFourier LegendreSymPower LegendreSeedFlatLines
open MellinModTwoEuler AppendixAAdmissible AppendixASheaf AppendixAS3 AppendixAL2

local notation "E" => PadicAlgCl 2

attribute [local instance] extensionFintype extensionDecidableEq

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]

local notation "L" n:max => FiniteField.galoisExtension K n

omit [DecidableEq K] in
/-- **The trace class gives the invariant.** A lisse sheaf on `Y` of constant rank `2` in the
Legendre trace class has a character sum expansion, is flat along lines and has Euler
characteristic `-2`: all three are read off its traces, which are those of a constant twist of a
mask twist of `ℰ` over every `L n`. -/
private lemma invariant_of_legTrace {ψ : AddChar K E} (hψ : ψ ≠ 1)
    {F : WeilSheaf K 2 (legendreBase K)} {hF : F.IsLisse} (h : LegTrace F)
    (hr : ∀ z, Module.finrank E (F.stalk z).carrier = 2) : Invariant ψ F hF := by
  obtain ⟨b₀, b₁, c, hc⟩ := h
  have hM := invariant_mask hψ (invariant_sym hψ (le_refl 1)) (maskSet b₀ b₁)
    (maskSet_subset b₀ b₁)
  have htr : ∀ n, n ≠ 0 → ∀ y, F.traceFunction n y = (c : E) ^ n *
      (maskTwistOnPunctured _ (maskSet b₀ b₁) (maskSet_subset b₀ b₁)
        (legendreSymPower K 2 1)).traceFunction n y := fun n hn y ↦ by
    rw [hc n hn y]
    have e := trace_mask b₀ b₁ (legendreSymPower K 2 1) hn y
    rw [openMaskSheaf, trace_leg hn y] at e
    rw [e]
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨f, hf, he⟩ := hM.exp
    exact ⟨_, hf.scale (Series.term 1 c.ne_zero trivial), fun n hn y ↦ by
      rw [htr n hn y, he n hn y, one_mul]⟩
  · refine flat_congr (flat_scale hM.flat (Series.term 1 c.ne_zero trivial)) (punctures K)
      fun n hn x hx ↦ ?_
    let y := (puncturedAffineLinePointsEquiv K (punctures K) (L n)).symm ⟨x, hx⟩
    have hy : (puncturedAffineLinePointsEquiv K (punctures K) (L n) y).val = x :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    have e₁ := direct_trace hF n y
    have e₂ := direct_trace (isLisse_maskTwistOnPunctured _ (maskSet b₀ b₁)
      (maskSet_subset b₀ b₁) (isLisse_legendreSymPower K 2 1)) n y
    rw [hy] at e₁ e₂
    rw [e₁, e₂, htr n hn y, one_mul]
  · obtain ⟨r, hr', hχ⟩ := hM.rank
    obtain ⟨z₀, hz₀⟩ := (legendreBase K ↘ Spec (.of K)).exists_mem_finitePoints
    have hr2 : r = 2 := (hr' ⟨z₀, hz₀⟩).symm.trans
      ((finrank_stalk_maskTwistOnPunctured _ _ _ _ _).trans
        (finrank_stalk_legendreSymPower K 2 1 _))
    refine ⟨2, hr, ?_⟩
    refine (TameRH.eulerChar_galois_congr F ((maskTwistOnPunctured _ (maskSet b₀ b₁)
      (maskSet_subset b₀ b₁) (legendreSymPower K 2 1)).constantTwist c)
      (RingEquiv.refl _) fun n hn y ↦ ?_).trans ?_
    · rw [RingEquiv.refl_apply, traceFunction_constantTwist, htr n hn y]
    · exact (TameEulerChar.eulerChar_constantTwist _ _).trans (hχ.trans (by rw [hr2]))

private lemma hasExplicitPartner_of_legTrace {ψ : AddChar K E} (hψ : ψ ≠ 1)
    {F : WeilSheaf K 2 (legendreBase K)} (hl : F.IsLisse) (h : LegTrace F) {ι : E →+* ℂ}
    {w : ℝ} (hw : F.IsPunctuallyPureOfWeight ι w) (hg : F.IsGeometricallyIrreducible)
    (hr : ∀ z, Module.finrank E (F.stalk z).carrier = 2) :
    ∃ r' : ℕ, r' ≤ 4 ∧ HasExplicitPartner ψ F 2 r' :=
  hasExplicitPartner_of_invariant hψ (invariant_of_legTrace hψ (hF := hl) h hr) hw hg hr le_rfl

variable (ι : E →+* ℂ)

/-- **Unconditional explicit presented partner for every word applied to `Sym^1`.** For
`q ≡ 1 (mod 4)`, every word `g` of mask and permutation letters and every nontrivial `ψ`, the
sheaf `g (Sym^1 ℰ)` (Tate-normalized, `ℓ = 2`) has a forward Fourier partner lisse on `𝔾_m`
whose `MC_χ` output is presented on `Y` by a lisse sheaf of constant rank `r' ≤ 4`, with
correction rank at most `4`. -/
theorem hasExplicitPartner_word_normSymOne (hq : Fintype.card K % 4 = 1) (g : List DetLetter)
    {ψ : AddChar K E} (hψ : ψ ≠ 1) :
    ∃ r' : ℕ, r' ≤ 4 ∧
      HasExplicitPartner ψ (openMaskPermSheaf g (normSymPower (K := K) ι 1)) 2 r' := by
  have p := l2Stage_normSymPower (K := K) ι 1 hq
  have hL : LegTrace (normSymPower (K := K) ι 1) :=
    legTrace_constantTwist legTrace_legendre _
  exact hasExplicitPartner_of_legTrace hψ (isLisse_openMaskPermSheaf g p.lisse)
    (legTrace_word hq g hL) (isPunctuallyPureOfWeight_openMaskPermSheaf g p.pure)
    (isGeometricallyIrreducible_openMaskPermSheaf g p.geom)
    (finrank_stalk_openMaskPermSheaf g p.rank)

/-- **`HasPresentedPartner` for every word applied to `Sym^1`.** Direct corollary of
`hasExplicitPartner_word_normSymOne` after the explicit-partner repair of `HasPresentedPartner`. -/
theorem hasPresentedPartner_word_normSymOne (hq : Fintype.card K % 4 = 1) (g : List DetLetter)
    {ψ : AddChar K E} (hψ : ψ ≠ 1) :
    ∃ r' : ℕ, r' ≤ 4 ∧
      AppendixATameFourier.HasPresentedPartner ψ
        (openMaskPermSheaf g (normSymPower (K := K) ι 1)) 2 r' := by
  obtain ⟨r', hr', h⟩ := hasExplicitPartner_word_normSymOne ι hq g hψ
  exact ⟨r', hr', h.to_hasPresentedPartner⟩

/-- **`Sym^1` itself.** The normalized Legendre sheaf has an explicit presented
partner of rank at most `4`. -/
theorem hasExplicitPartner_normSymOne (hq : Fintype.card K % 4 = 1) {ψ : AddChar K E}
    (hψ : ψ ≠ 1) : ∃ r' : ℕ, r' ≤ 4 ∧ HasExplicitPartner ψ (normSymPower (K := K) ι 1) 2 r' :=
  hasExplicitPartner_word_normSymOne ι hq [] hψ

/-- **All four masks.** `d₀^{b₀} d₁^{b₁} (Sym^1 ℰ)` has an explicit presented partner. -/
theorem hasExplicitPartner_mask_normSymOne (hq : Fintype.card K % 4 = 1) (b₀ b₁ : Bool)
    {ψ : AddChar K E} (hψ : ψ ≠ 1) :
    ∃ r' : ℕ, r' ≤ 4 ∧
      HasExplicitPartner ψ (openMaskSheaf b₀ b₁ (normSymPower (K := K) ι 1)) 2 r' :=
  hasExplicitPartner_word_normSymOne ι hq [.mask b₀ b₁] hψ

/-- **All `24` mask–permutation conjugates.** For each of the six permutations `π` and four
masks, `π (d₀^{b₀} d₁^{b₁} (Sym^1 ℰ))` has an explicit presented partner. -/
theorem hasExplicitPartner_perm_mask_normSymOne (hq : Fintype.card K % 4 = 1)
    (π : Equiv.Perm (Fin 3)) (b₀ b₁ : Bool) {ψ : AddChar K E} (hψ : ψ ≠ 1) :
    ∃ r' : ℕ, r' ≤ 4 ∧
      HasExplicitPartner ψ (openPermSheaf π (openMaskSheaf b₀ b₁ (normSymPower (K := K) ι 1))) 2
        r' :=
  hasExplicitPartner_word_normSymOne ι hq [.perm π, .mask b₀ b₁] hψ

/-- **The first unconditional `MC_χ` stage after a gap, for `Sym^1`.** For every
mask-and-permutation word `g`, the vector `-(U g U_1(V/2) 1_Y)` is within
`8/√q + r'/√(q - 1) ≤ 8/√q + 4/√(q - 1)` in normalized Euclidean norm of the real trace of a
lisse, pure of weight `0`, geometrically irreducible sheaf `G` on `Y` of constant rank
`r' ≤ 4`, and every normalized pairing moves by at most that error times `‖z‖`. -/
theorem exists_l2Stage_gapConf_symOne (hq : Fintype.card K % 4 = 1) (g : List DetLetter)
    (hg : IsMaskPermWord g) {ψ : AddChar K E} (hψ : ψ ≠ 1) :
    ∃ (G : WeilSheaf K 2 (legendreBase K)) (r' : ℕ), r' ≤ 4 ∧
      AppendixAL2.L2Stage ι G 0 r'
        ((-1 : ℝ) ^ 1 • (evalOpenPath K hq (chainPath [g] ++ [.ordinary (1 + 1)]) *ᵥ yInd K))
        (8 / Real.sqrt (Fintype.card K) + 4 / Real.sqrt (Fintype.card Kˣ)) ∧
      ∀ z : Kˣ → ℝ,
        |(Fintype.card Kˣ : ℝ)⁻¹ * ∑ x, ((-1 : ℝ) ^ 1 • (evalOpenPath K hq
              (chainPath [g] ++ [.ordinary (1 + 1)]) *ᵥ yInd K)) x * z x -
            (Fintype.card Kˣ : ℝ)⁻¹ * ∑ x, realTrace ι G x * z x| ≤
          (8 / Real.sqrt (Fintype.card K) + 4 / Real.sqrt (Fintype.card Kˣ)) * torusL2 z := by
  obtain ⟨r', hr', h⟩ := hasExplicitPartner_word_normSymOne ι hq g hψ
  obtain ⟨G, pG⟩ := l2Stage_gapConfExplicit hq (l2Stage_normSymPower ι 1 hq) g hg hψ h
  rw [mulVec_smul, mulVec_mulVec, ← evalOpenPath_singleton_ordinary hq,
    ← evalOpenPath_append, zero_add] at pG
  have hs : 0 ≤ Real.sqrt (Fintype.card Kˣ) := Real.sqrt_nonneg _
  have h4 : (r' : ℝ) / Real.sqrt (Fintype.card Kˣ) ≤ 4 / Real.sqrt (Fintype.card Kˣ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hr') hs
  have pG' := pG.mono (ε' := 8 / Real.sqrt (Fintype.card K) + 4 / Real.sqrt (Fintype.card Kˣ))
    (by push_cast; linarith)
  exact ⟨G, r', hr', pG', pG'.abs_pairing_sub_le⟩

/-- **The first unconditional `MC_χ` stage for `Sym^1`.** The case `g = []` of
`exists_l2Stage_gapConf_symOne`: `-(U U_1(V/2) 1_Y)` is within `8/√q + 4/√(q - 1)` of the real
trace of a stage of rank at most `4`. -/
theorem exists_l2Stage_conf_normSymOne (hq : Fintype.card K % 4 = 1) {ψ : AddChar K E}
    (hψ : ψ ≠ 1) :
    ∃ (G : WeilSheaf K 2 (legendreBase K)) (r' : ℕ), r' ≤ 4 ∧
      AppendixAL2.L2Stage ι G 0 r'
        ((-1 : ℝ) ^ 1 • (evalOpenPath K hq (chainPath [[]] ++ [.ordinary (1 + 1)]) *ᵥ yInd K))
        (8 / Real.sqrt (Fintype.card K) + 4 / Real.sqrt (Fintype.card Kˣ)) := by
  obtain ⟨G, r', hr', pG, -⟩ := exists_l2Stage_gapConf_symOne ι hq [] (fun _ h ↦ by simp at h) hψ
  exact ⟨G, r', hr', pG⟩

/-- **End-to-end column bound for `[Sym^1, g, U]`.** Let the columns of the prepared matrix
`Q` (outside `Bad`) be approximated within `ε₀` by the real traces of `g₀(y) (Sym^1 ℰ)` for words
`g₀(y)` of mask and permutation letters. Then for every mask-and-permutation gap `g`, each image
column under the open path `U g` is approximated, unconditionally, within
`ε₁ = ε₀ + 8/√q + 4/√(q - 1)` by a stage of rank at most `4`, and the normalized trace of `U g`
obeys the bound of `abs_openPathNormTrace_le_of_l2Stage_columns`. The pairing bound `β` between
the initial and terminal stages remains a hypothesis. -/
theorem abs_openPathNormTrace_gapConf_symOne_le (hq : Fintype.card K % 4 = 1)
    (g : List DetLetter) (hg : IsMaskPermWord g) {ψ : AddChar K E} (hψ : ψ ≠ 1)
    {Q : Matrix Kˣ Kˣ ℝ} {δ ε₀ β : ℝ} (hQ : AppendixAColumnL2.GramDefect Q δ) (Bad : Finset Kˣ)
    (g₀ : Kˣ → List DetLetter) (hε₀ : 0 ≤ ε₀) (hβ : 0 ≤ β)
    (hF : ∀ y ∉ Bad, torusL2 (realTrace ι (openMaskPermSheaf (g₀ y) (normSymPower ι 1)) -
      AppendixAColumnL2.prepCol Q y) ≤ ε₀)
    (hpair : ∀ y ∉ Bad, ∀ (G : WeilSheaf K 2 (legendreBase K)) (r' : ℕ), r' ≤ 4 →
      AppendixAL2.L2Stage ι G 0 r'
        (evalOpenPath K hq (chainPath [g]) *ᵥ AppendixAColumnL2.prepCol Q y)
        (ε₀ + 8 / Real.sqrt (Fintype.card K) + 4 / Real.sqrt (Fintype.card Kˣ)) →
      |AppendixAColumnL2.npair (realTrace ι (openMaskPermSheaf (g₀ y) (normSymPower ι 1)))
        (realTrace ι G)| ≤ β) :
    |openPathNormTrace K hq (chainPath [g])| ≤
      Bad.card * openPathNormBound (chainPath [g]) / ((Fintype.card K : ℝ) - 1) +
        (openPathNormBound (chainPath [g]) * ε₀ +
          (1 + ε₀) * (ε₀ + 8 / Real.sqrt (Fintype.card K) + 4 / Real.sqrt (Fintype.card Kˣ)) +
            β) +
          openPathNormBound (chainPath [g]) * δ / ((Fintype.card K : ℝ) - 1) := by
  set ε₁ := ε₀ + 8 / Real.sqrt (Fintype.card K) + 4 / Real.sqrt (Fintype.card Kˣ)
  have p := l2Stage_normSymPower (K := K) ι 1 hq
  have pF : ∀ y ∉ Bad, AppendixAL2.L2Stage ι (openMaskPermSheaf (g₀ y) (normSymPower ι 1)) 0 2
      (AppendixAColumnL2.prepCol Q y) ε₀ := fun y hy ↦
    ⟨isLisse_openMaskPermSheaf _ p.lisse, isPunctuallyPureOfWeight_openMaskPermSheaf _ p.pure,
      isGeometricallyIrreducible_openMaskPermSheaf _ p.geom,
      finrank_stalk_openMaskPermSheaf _ p.rank, hF y hy⟩
  have hex : ∀ y, ∃ (G : WeilSheaf K 2 (legendreBase K)) (r' : ℕ), y ∉ Bad → r' ≤ 4 ∧
      AppendixAL2.L2Stage ι G 0 r'
        (evalOpenPath K hq (chainPath [g]) *ᵥ AppendixAColumnL2.prepCol Q y) ε₁ := by
    intro y
    by_cases hy : y ∈ Bad
    · exact ⟨normSymPower ι 1, 0, fun h ↦ absurd hy h⟩
    obtain ⟨r', hr', h⟩ := hasExplicitPartner_word_normSymOne ι hq (g ++ g₀ y) hψ
    rw [openMaskPermSheaf_append] at h
    obtain ⟨G, pG⟩ := l2Stage_gapConfExplicit hq (pF y hy) g hg hψ h
    have hs : 0 ≤ Real.sqrt (Fintype.card Kˣ) := Real.sqrt_nonneg _
    have h4 : (r' : ℝ) / Real.sqrt (Fintype.card Kˣ) ≤ 4 / Real.sqrt (Fintype.card Kˣ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hr') hs
    exact ⟨G, r', fun _ ↦ ⟨hr', pG.mono (by simp only [ε₁]; push_cast; linarith)⟩⟩
  choose G r' hG using hex
  have hε₁ : 0 ≤ ε₁ := by positivity
  exact AppendixAColumnL2.abs_openPathNormTrace_le_of_l2Stage_columns ι hq (chainPath [g]) hQ Bad
    (fun y ↦ openMaskPermSheaf (g₀ y) (normSymPower ι 1)) G (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 2) r'
    hε₀ hε₁ hβ pF (fun y hy ↦ (hG y hy).2)
    (fun y hy ↦ hpair y hy (G y) (r' y) (hG y hy).1 (hG y hy).2)

end Main

end Paley.Arithmetic.AppendixASymOne
