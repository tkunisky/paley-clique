/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.Toolkit.L2ErrorAndLisseness
public import Paley.Arithmetic.Toolkit.ColumnL2MellinBridge
public import Paley.Arithmetic.FourierGeometricIrred

/-!
# Appendix C: Fourier partners of `Sym^s`, presented `MC_χ` steps and Euclidean transitions

This module bridges the Fourier and middle-convolution results of `WeilConjectures` and
`FourierGeometricIrred` to the Euclidean stages `L2Stage` of `AppendixAL2ErrorAndLisseness`, and
isolates exactly what is still missing for an unconditional `MC_χ` step after `Sym^s` of the
Legendre sheaf `ℰ` for `s ≥ 2`.

1. **Fourier partners of stages (Section 1, unconditional).** Let `F` be lisse, punctually pure
 of weight `w` and geometrically irreducible on `Y = 𝔸¹ \ {0, 1}`, of constant rank `r ≥ 2`.
 Its Katz datum (the transport of `F` to `𝔸¹ \ insert 0 {1}`) is nonexceptional, since a
 geometrically irreducible sheaf of rank at least two has no rank-one Artin–Schreier
 constituent. Hence `FT_ψ` of its middle extension is again a middle extension `(j'_*P)[1]`:
 the transform is perverse, concentrated in one degree, with `P` geometrically irreducible and
 pure of weight `w + 1`; the same holds after the Kummer twist, the inverse transform gives an
 `MC_χ` partner `E`, and the Tate normalization of `E` is geometrically irreducible and pure of
 weight `w` (`exists_katzPartner`, `exists_katzPartner_of_l2Stage`). For a given partner the
 purity and geometric irreducibility hold with no rank hypothesis (`katzPartner_props`).
2. **Presented outputs are stages (Section 2, unconditional).** If the partner is presented on
 `𝔸¹ \ {0, 1}` by a lisse sheaf `out` of constant rank `r'`, then `outputOnY` (Tate
 normalization, the Gauss phase `√q / g(χ, ψ⁻¹)` as a constant twist `phaseUnit`, and
 transport to `Y`) satisfies every field of `MCOutputOnY`, including the trace identity
 `realTrace = h_mc` on `Y(K)` (`realTrace_outputOnY`, `mcOutputOnY_of_presented`).
3. **Transitions (Section 3).** `HasPresentedPartner ψ F r r'` packages the two remaining
 geometric inputs of one step: a partner presented on `Y` of rank `r'`, and correction rank at
 most `2r`. Given it, a stage of error `ε` is followed by a stage for `U v` with error
 `ε + 4r/√q + r'/√(q - 1)` (`l2Stage_confPresented`), and a deterministic gap `g` followed by
 `U` is one transition with the same error, the gap costing nothing (`l2Stage_gapConf`; masks,
 permutations and words alone are `L2Stage.mask`, `.perm`, `.word`, with zero added error).
 A class closed under words in which every member has such a presentation, with `r' ≤ 3r`
 and output in the class, is `MCClosed` (`mcClosed_of_presented`); the chain theorem and the
 trace-pairing bound for `U g₁ ⋯ U gₘ` follow
 (`abs_openPathNormTrace_chainPath_le_of_presented`).
4. **`Sym^s` (Section 4).** For every `s` the normalized `Sym^s` is an exact stage of rank
 `s + 1` with real trace `(-1)^s U_s(V/2) 1_Y` (`l2Stage_seed_symPower`, a restatement of
 `l2Stage_normSymPower`). For `s ≥ 1` and every mask-and-permutation word `g`, the `MC_χ`
 partner of `g (Sym^s)` exists unconditionally with the geometry of item 1
 (`exists_katzPartner_symPower`). Given `HasPresentedPartner` for `g (Sym^s)`, the vector
 `(-1)^s U g U_s(V/2) 1_Y` is within `4 (s + 1)/√q + r'/√(q - 1)` of the real trace of a stage
 of rank `r'`, with the corresponding bound on every normalized pairing
 (`exists_l2Stage_conf_symPower`), and longer chains follow from presentations
 (`exists_l2Stage_chain_symPower_of_presented`).

Proved unconditionally: everything above as stated. All of it holds for every `ℓ` and every
finite field of odd characteristic with `q ≡ 1 (mod 4)` where stated; nothing uses that `q` is
prime.

Not done here (open):
- **The lisseness locus of `FT_ψ`.** The forward partner `P` is lisse on some dense open of the
 dual line, which is not identified. The statement "a middle extension tame at `∞` has
 Fourier transform lisse on `𝔾_m`" (Laumon's local Fourier transform, or an Euler
 characteristic computation of `H_c^1(𝔸¹, j_*F ⊗ ℒ_ψ(tx))` for `t ≠ 0`) is not formalized, and
 `WeilConjectures` has no notion of tameness at `∞`, only `IsUnramifiedAtInfinity`, which
 `Sym^s ℰ` fails for odd `s`. So `HasPresentedPartner` is not proved for `Sym^s`, `s ≥ 2`, nor
 for any stage beyond what `LegendreSeedFlatLines` gives for `s ≤ 1`.
- **Linking the `ℓ = 2` chain machinery.** `SymPowerRegularExpansion` proves, for the
 untwisted `Sym^s ℰ` at `ℓ = 2` and given one forward partner lisse on `𝔾_m`, that the output
 is lisse on `Y` with correction and output ranks at most `2 (s + 1)`. Turning that into
 `HasPresentedPartner` for the Tate-normalized `Sym^s` needs the compatibility of the Kummer
 twist, the boundary sheaves and the correction rank with constant twists, and the transport
 `punctures = {0, 1}`; none of this glue exists, so it is not done here.
- The pairing bound `β` and the initial columns of the trace-pairing bound remain hypotheses,
 as in `AppendixAColumnL2MellinBridge`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

universe u

namespace Paley.Arithmetic.AppendixATameFourier

open AlgebraicGeometry CategoryTheory WeilSheaf Matrix
open TameCurveBound LegendreSheaf AppendixAAdmissible AppendixASheaf AppendixAS3 AppendixAL2

/-! ## Section 1: Fourier partners of stages of rank at least two -/

section Bridge

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
  {l : ℕ} [Fact l.Prime] [Fact (ringChar K ≠ l)]

omit [Fact (ringChar K ≠ 2)] in
/-- Transport to `𝔸¹ \ insert 0 {1}` keeps lisseness. -/
theorem isLisse_transport {F : WeilSheaf K l (legendreBase K)} (hl : F.IsLisse) :
    (transportPunctures (punctures_eq K) F).IsLisse :=
  transportPunctures_of (punctures_eq K) (fun _ G ↦ G.IsLisse) hl

/-- The Katz datum of a geometrically irreducible sheaf is geometrically irreducible. -/
theorem katzDatum_geom {F : WeilSheaf K l (legendreBase K)}
    (hg : F.IsGeometricallyIrreducible)
    (hF : (transportPunctures (punctures_eq K) F).IsLisse) :
    (katzDatum F hF).sheaf.IsGeometricallyIrreducible :=
  NecklaceMC.isGeometricallyIrreducible_maskTwistOnPunctured _ _ _
    (transportPunctures_of (punctures_eq K) (fun _ G ↦ G.IsGeometricallyIrreducible) hg)

/-- The Katz datum of a sheaf pure of weight `w` is pure of weight `w`. -/
theorem katzDatum_pure {ι : PadicAlgCl l →+* ℂ} {w : ℝ} {F : WeilSheaf K l (legendreBase K)}
    (hw : F.IsPunctuallyPureOfWeight ι w)
    (hF : (transportPunctures (punctures_eq K) F).IsLisse) :
    (katzDatum F hF).sheaf.IsPunctuallyPureOfWeight ι w :=
  NecklaceMC.isPunctuallyPureOfWeight_maskTwistOnPunctured _ _ _
    (transportPunctures_of (punctures_eq K) (fun _ G ↦ G.IsPunctuallyPureOfWeight ι w) hw)

/-- The Katz datum of a sheaf of constant rank `r` has constant rank `r`. -/
theorem katzDatum_rank {F : WeilSheaf K l (legendreBase K)} {r : ℕ}
    (hr : ∀ y, Module.finrank (PadicAlgCl l) (F.stalk y).carrier = r)
    (hF : (transportPunctures (punctures_eq K) F).IsLisse)
    (x : (katzDatum F hF).U.finitePoints) :
    Module.finrank (PadicAlgCl l) ((katzDatum F hF).sheaf.stalk x).carrier = r :=
  (NecklaceMC.finrank_stalk_maskTwistOnPunctured _ _ _ _ x).trans
    (transportPunctures_of (punctures_eq K)
      (fun _ G ↦ ∀ a, Module.finrank (PadicAlgCl l) (G.stalk a).carrier = r) hr x)

/-- The open of a Katz datum has a closed point. -/
theorem exists_point_katzDatum {F : WeilSheaf K l (legendreBase K)}
    (hF : (transportPunctures (punctures_eq K) F).IsLisse) :
    Nonempty (katzDatum F hF).U.finitePoints := by
  obtain ⟨a, ha⟩ :=
    (puncturedAffineLine K (insert 0 {1}) ↘ Spec (.of K)).exists_mem_finitePoints
  exact ⟨⟨a, ha⟩⟩

/-- **Unconditional Katz partner of a stage of rank at least two.** -/
theorem exists_katzPartner {ι : PadicAlgCl l →+* ℂ} {w : ℝ}
    {F : WeilSheaf K l (legendreBase K)}
    {r : ℕ} (hl : F.IsLisse) (hw : F.IsPunctuallyPureOfWeight ι w)
    (hg : F.IsGeometricallyIrreducible)
    (hr : ∀ y, Module.finrank (PadicAlgCl l) (F.stalk y).carrier = r) (h2 : 2 ≤ r)
    {ψ : AddChar K (PadicAlgCl l)} (hψ : ψ ≠ 1) :
    ∃ (hF : (transportPunctures (punctures_eq K) F).IsLisse) (P E : LisseOnDenseOpen K l),
      (katzDatum F hF).IsFourierPartner ψ P ∧
      P.sheaf.IsGeometricallyIrreducible ∧ P.sheaf.IsPunctuallyPureOfWeight ι (w + 1) ∧
      P.kummerTwist.sheaf.IsGeometricallyIrreducible ∧
      P.kummerTwist.sheaf.IsPunctuallyPureOfWeight ι (w + 1) ∧
      P.kummerTwist.IsFourierPartner ψ⁻¹ E ∧
      KatzMC.IsMiddleConvolutionPartner ψ (katzDatum F hF) E ∧
      E.sheaf.IsGeometricallyIrreducible ∧ E.sheaf.IsPunctuallyPureOfWeight ι (w + 2) ∧
      (KatzMC.normalize E).sheaf.IsGeometricallyIrreducible ∧
      (KatzMC.normalize E).sheaf.IsPunctuallyPureOfWeight ι w := by
  have hF := isLisse_transport hl
  obtain ⟨x⟩ := exists_point_katzDatum hF
  obtain ⟨P, E, h⟩ := FourierGeom.exists_middleConvolution_geometricallyIrreducible hψ
    (katzDatum_geom hg hF) (x := x) (by rw [katzDatum_rank hr hF x]; exact h2)
    (katzDatum_pure hw hF)
  exact ⟨hF, P, E, h⟩

/-- `exists_katzPartner` for a Euclidean stage of rank at least two. -/
theorem exists_katzPartner_of_l2Stage {ι : PadicAlgCl l →+* ℂ} {w : ℝ}
    {F : WeilSheaf K l (legendreBase K)} {r : ℕ} {v : Kˣ → ℝ} {ε : ℝ}
    (p : L2Stage ι F w r v ε) (h2 : 2 ≤ r) {ψ : AddChar K (PadicAlgCl l)} (hψ : ψ ≠ 1) :
    ∃ (hF : (transportPunctures (punctures_eq K) F).IsLisse) (E : LisseOnDenseOpen K l),
      KatzMC.IsMiddleConvolutionPartner ψ (katzDatum F hF) E ∧
      (KatzMC.normalize E).sheaf.IsGeometricallyIrreducible ∧
      (KatzMC.normalize E).sheaf.IsPunctuallyPureOfWeight ι w := by
  obtain ⟨hF, -, E, -, -, -, -, -, -, hmc, -, -, hN, hwN⟩ :=
    exists_katzPartner p.lisse p.pure p.geom p.rank h2 hψ
  exact ⟨hF, E, hmc, hN, hwN⟩

end Bridge

/-! ## Section 2: presented outputs as stages -/

section Twist

variable {K : Type} [Field K] [Finite K] {l : ℕ} [Fact l.Prime] [Fact (ringChar K ≠ l)]

/-- A constant twist keeps the rank of every stalk. -/
theorem finrank_stalk_constantTwist {X : Scheme} [X.Over (Spec (.of K))] (G : WeilSheaf K l X)
    (b : (PadicAlgCl l)ˣ) (y : X.finitePoints) :
    Module.finrank (PadicAlgCl l) ((G.constantTwist b).stalk y).carrier =
      Module.finrank (PadicAlgCl l) (G.stalk y).carrier := by
  obtain ⟨e⟩ := G.nonempty_equiv_stalk_constantTwist b y
  exact e.toLinearEquiv.finrank_eq.symm

end Twist

section Output

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
  {l : ℕ} [Fact l.Prime] [Fact (ringChar K ≠ l)]

local notation "Y₀" => puncturedAffineLine K (insert 0 {1})

omit [Fact (ringChar K ≠ l)] in
/-- The quadratic Gauss sum `g(χ, ψ⁻¹)` is nonzero, as its absolute value is `√q`. -/
theorem quadGaussSum_inv_ne_zero (ι : PadicAlgCl l →+* ℂ) {ψ : AddChar K (PadicAlgCl l)}
    (hψ : ψ ≠ 1) : QuadraticGauss.quadGaussSum ψ⁻¹ ≠ 0 := by
  intro h
  have hn := QuadraticGauss.norm_quadGaussSum Fact.out (inv_ne_one.mpr hψ) ι
  rw [h, map_zero, norm_zero] at hn
  have : (0 : ℝ) < Real.sqrt (Fintype.card K) :=
    Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)
  linarith

/-- The unit `√q / g(χ, ψ⁻¹)` of `ℚ̄_ℓ` whose image under `ι` is the Gauss phase. -/
def phaseUnit (ι : PadicAlgCl l →+* ℂ) {ψ : AddChar K (PadicAlgCl l)} (hψ : ψ ≠ 1) :
    (PadicAlgCl l)ˣ :=
  (MellinMultConv.halfTwist K l ι)⁻¹ * (Units.mk0 _ (quadGaussSum_inv_ne_zero ι hψ))⁻¹

omit [Fact (ringChar K ≠ l)] in
/-- `ι` sends `phaseUnit` to the Gauss phase `√q / ι g(χ, ψ⁻¹)`. -/
theorem map_phaseUnit (ι : PadicAlgCl l →+* ℂ) {ψ : AddChar K (PadicAlgCl l)} (hψ : ψ ≠ 1) :
    ι (phaseUnit ι hψ) = NecklaceMC.gaussPhase ι ψ := by
  rw [phaseUnit, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, map_mul,
    map_inv₀, map_inv₀, MellinMultConv.map_halfTwist, Units.val_mk0, inv_inv,
    NecklaceMC.gaussPhase, div_eq_mul_inv]

omit [Fact (ringChar K ≠ l)] in
/-- The phase unit has absolute value one, so twisting by it keeps the weight. -/
theorem norm_map_phaseUnit (ι : PadicAlgCl l →+* ℂ) {ψ : AddChar K (PadicAlgCl l)}
    (hψ : ψ ≠ 1) : ‖ι (phaseUnit ι hψ)‖ = 1 := by
  rw [map_phaseUnit, NecklaceMC.norm_gaussPhase hψ]

/-- **Purity and geometric irreducibility of every Katz partner.** For an input on `Y` that is
lisse, pure of weight `w` and geometrically irreducible, every `MC_χ` partner `E` of its Katz
datum is geometrically irreducible, and its Tate normalization is geometrically irreducible and
pure of weight `w`. No rank hypothesis is needed once the partner is given. -/
theorem katzPartner_props {ι : PadicAlgCl l →+* ℂ} {w : ℝ} {F : WeilSheaf K l (legendreBase K)}
    (hw : F.IsPunctuallyPureOfWeight ι w) (hg : F.IsGeometricallyIrreducible)
    {hF : (transportPunctures (punctures_eq K) F).IsLisse}
    {ψ : AddChar K (PadicAlgCl l)} (hψ : ψ ≠ 1) {E : LisseOnDenseOpen K l}
    (hP : KatzMC.IsMiddleConvolutionPartner ψ (katzDatum F hF) E) :
    E.sheaf.IsGeometricallyIrreducible ∧
      (KatzMC.normalize E).sheaf.IsGeometricallyIrreducible ∧
      (KatzMC.normalize E).sheaf.IsPunctuallyPureOfWeight ι w := by
  obtain ⟨hE, hN⟩ := FourierGeom.isGeometricallyIrreducible_middleConvolution hψ
    (katzDatum_geom hg hF) hP
  refine ⟨hE, hN, ?_⟩
  obtain ⟨P, hp, he⟩ := hP
  have hi := NecklaceMC.isIrreducibleLisse_of_geometricallyIrreducible (katzDatum_geom hg hF)
  have hwP := NecklaceMC.pure_fourierPartner hψ hi (katzDatum_pure hw hF) hp
  have hiP := KatzMC.isIrreducibleLisse_fourierPartner hψ hi hp
  have hwE := NecklaceMC.pure_fourierPartner (inv_ne_one.mpr hψ)
    (KatzMC.isIrreducibleLisse_kummerTwist_sheaf P hiP)
    (KatzMC.isPunctuallyPureOfWeight_kummerTwist_sheaf P hwP) he
  rw [add_assoc, one_add_one_eq_two] at hwE
  exact KatzMC.isPunctuallyPureOfWeight_normalize hwE

/-- The sheaf on `Y` presenting a Katz output `out` on `𝔸¹ \ {0, 1}`: Tate-normalize, multiply
by the Gauss phase `√q / g(χ, ψ⁻¹)`, and transport along `{0, 1} = punctures`. -/
def outputOnY (ι : PadicAlgCl l →+* ℂ) {ψ : AddChar K (PadicAlgCl l)} (hψ : ψ ≠ 1)
    (out : WeilSheaf K l Y₀) : WeilSheaf K l (legendreBase K) :=
  transportPunctures (punctures_eq K).symm
    ((out.constantTwist (cyclotomicUnit K l)).constantTwist (phaseUnit ι hψ))

/-- **Trace of the presented output.** On `Y(K)` the real trace of `outputOnY` is the
normalized `MC_χ` trace `h_mc`. -/
theorem realTrace_outputOnY (ι : PadicAlgCl l →+* ℂ) {ψ : AddChar K (PadicAlgCl l)}
    (hψ : ψ ≠ 1) {out : WeilSheaf K l Y₀} (hout : out.IsLisse) {x : Kˣ}
    (hx : (x : K) ∉ punctures K) :
    realTrace ι (outputOnY ι hψ out) x =
      NecklaceMC.h_mc ι ψ (NecklaceMC.puncturedDatum _ out hout) x := by
  have hx' : (x : K) ∉ (insert 0 {1} : Finset K) := by rwa [← punctures_eq K]
  rw [realTrace, re_torusTrace, outputOnY, h_raw_transportPunctures,
    NecklaceMC.h_mc_eq_normalize, NecklaceMC.h_raw, dite_eq_left hx',
    traceFunction_constantTwist, pow_one, map_mul, map_phaseUnit,
    ← NecklaceMC.lineValue_puncturedDatum (hout.constantTwist (b := cyclotomicUnit K l)) _ hx']
  simp only [one_mul]
  rfl


/-- **The Katz output presented on `Y` is the next stage.** Let `F` be lisse, pure of weight
`0` and geometrically irreducible on `Y`, and let the `MC_χ` partner of its Katz datum be
presented on `𝔸¹ \ {0, 1}` by a lisse sheaf `out` of constant rank `r'`. Then `outputOnY` is an
`MCOutputOnY` of rank `r'`: lisseness, purity of weight `0`, geometric irreducibility, the trace
identity and the two conditions on the normalized output all hold with no further hypothesis. -/
theorem mcOutputOnY_of_presented (ι : PadicAlgCl l →+* ℂ) {F : WeilSheaf K l (legendreBase K)}
    (hw : F.IsPunctuallyPureOfWeight ι 0) (hg : F.IsGeometricallyIrreducible)
    {hF : (transportPunctures (punctures_eq K) F).IsLisse}
    {ψ : AddChar K (PadicAlgCl l)} (hψ : ψ ≠ 1) {out : WeilSheaf K l Y₀} (hout : out.IsLisse)
    (hP : KatzMC.IsMiddleConvolutionPartner ψ (katzDatum F hF)
      (NecklaceMC.puncturedDatum _ out hout))
    {r' : ℕ} (hr : ∀ y, Module.finrank (PadicAlgCl l) (out.stalk y).carrier = r') :
    MCOutputOnY ι ψ (NecklaceMC.puncturedDatum _ out hout) (outputOnY ι hψ out) r' := by
  obtain ⟨-, hN, hwN⟩ := katzPartner_props hw hg hψ hP
  have hwN' : ((out.constantTwist (cyclotomicUnit K l)).constantTwist
      (phaseUnit ι hψ)).IsPunctuallyPureOfWeight ι 0 := by
    have h := hwN.constantTwist (b := phaseUnit ι hψ) (c := 0) (by
      rw [norm_map_phaseUnit, Real.logb_one, mul_zero])
    rwa [add_zero] at h
  have hr' : ∀ y, Module.finrank (PadicAlgCl l)
      (((out.constantTwist (cyclotomicUnit K l)).constantTwist (phaseUnit ι hψ)).stalk y).carrier
        = r' := fun y ↦ by
    rw [finrank_stalk_constantTwist, finrank_stalk_constantTwist, hr]
  obtain ⟨a, ha⟩ := (puncturedAffineLine K (insert 0 {1}) ↘ Spec (.of K)).exists_mem_finitePoints
  refine ⟨?_, ?_, ?_, ?_, fun x hx ↦ realTrace_outputOnY ι hψ hout hx, hwN, ⟨⟨a, ha⟩, ?_⟩⟩
  · exact transportPunctures_of (punctures_eq K).symm (fun _ G ↦ G.IsLisse)
      hout.constantTwist.constantTwist
  · exact transportPunctures_of (punctures_eq K).symm (fun _ G ↦ G.IsPunctuallyPureOfWeight ι 0)
      hwN'
  · exact transportPunctures_of (punctures_eq K).symm (fun _ G ↦ G.IsGeometricallyIrreducible)
      hN
  · exact transportPunctures_of (punctures_eq K).symm
      (fun _ G ↦ ∀ y, Module.finrank (PadicAlgCl l) (G.stalk y).carrier = r') hr'
  · exact (finrank_stalk_constantTwist _ _ _).trans (hr _) |>.le

end Output

/-! ## Section 3: one-step transitions and `MCClosed` from presentations -/

section Step

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
  {l : ℕ} [Fact l.Prime] [Fact (ringChar K ≠ l)]

local notation "Y₀" => puncturedAffineLine K (insert 0 {1})

/-- **The two remaining geometric inputs of one `MC_χ` step.** For a sheaf `F` on `Y` of rank
`r`, some `MC_χ` partner of its Katz datum is presented on `𝔸¹ \ {0, 1}` by a lisse sheaf of
constant rank `r'`, witnessed by an explicit intermediate Fourier partner `Q` of correction rank
at most `2r`. Existence of the partner itself is unconditional for rank at least two
(`exists_katzPartner`); what this asks is that the partner be lisse on all of `Y` with an explicit
intermediate partner `Q` of controlled correction rank. -/
def HasPresentedPartner (ψ : AddChar K (PadicAlgCl l)) (F : WeilSheaf K l (legendreBase K))
    (r r' : ℕ) : Prop :=
  ∃ (hF : (transportPunctures (punctures_eq K) F).IsLisse) (out : WeilSheaf K l Y₀)
    (hout : out.IsLisse) (Q : WeilSheaf.LisseOnDenseOpen K l),
    (katzDatum F hF).IsFourierPartner ψ Q ∧
      Q.kummerTwist.IsFourierPartner ψ⁻¹ (NecklaceMC.puncturedDatum _ out hout) ∧
      NecklaceMC.correctionRank Q ≤ 2 * r ∧
      ∀ y, Module.finrank (PadicAlgCl l) (out.stalk y).carrier = r'

section Transition

variable {ι : PadicAlgCl l →+* ℂ} {F : WeilSheaf K l (legendreBase K)} {r : ℕ}
  {v : Kˣ → ℝ} {ε : ℝ}

/-- **The `MC_χ` step from a presented partner.** A Euclidean stage of weight `0`, rank `r` and
error `ε`, whose Katz partner is presented on `Y` with rank `r'` and explicit intermediate
correction rank at most `2r`, is followed by the Euclidean stage `outputOnY` for `U v` of rank
`r'` and error `ε + 4r/√q + r'/√(q - 1)`. -/
theorem l2Stage_confPresented (hq : Fintype.card K % 4 = 1) (p : L2Stage ι F 0 r v ε)
    {ψ : AddChar K (PadicAlgCl l)} (hψ : ψ ≠ 1) {r' : ℕ} (h : HasPresentedPartner ψ F r r') :
    ∃ G : WeilSheaf K l (legendreBase K),
      L2Stage ι G 0 r' (confTorusOp K *ᵥ v)
        (ε + 4 * r / Real.sqrt (Fintype.card K) + r' / Real.sqrt (Fintype.card Kˣ)) := by
  obtain ⟨hF, out, hout, Q, hFT, hInv, hc, hr⟩ := h
  exact ⟨_, p.conf hq hψ hFT hInv hc
    (mcOutputOnY_of_presented ι p.pure p.geom hψ hout ⟨Q, hFT, hInv⟩ hr)⟩

/-- **One deterministic gap followed by one `MC_χ` step, as one transition.** A
mask-and-permutation word `g` adds no error; the conference step adds `4r/√q + r'/√(q - 1)`.
The vector is `U g v`, that is, the open path `chainPath [g]` applied to `v`. -/
theorem l2Stage_gapConf (hq : Fintype.card K % 4 = 1) (p : L2Stage ι F 0 r v ε)
    (g : List DetLetter) (hg : IsMaskPermWord g) {ψ : AddChar K (PadicAlgCl l)} (hψ : ψ ≠ 1)
    {r' : ℕ} (h : HasPresentedPartner ψ (openMaskPermSheaf g F) r r') :
    ∃ G : WeilSheaf K l (legendreBase K),
      L2Stage ι G 0 r' (evalOpenPath K hq (chainPath [g]) *ᵥ v)
        (ε + 4 * r / Real.sqrt (Fintype.card K) + r' / Real.sqrt (Fintype.card Kˣ)) := by
  obtain ⟨G, pG⟩ := l2Stage_confPresented hq (p.word hq g hg) hψ h
  refine ⟨G, ?_⟩
  rw [evalOpenPath_chainPath_cons]
  simpa [chainPath, evalOpenPath] using pG

end Transition

/-- **`MCClosed` from presentations.** A class `P` of sheaves on `Y` closed under
mask-and-permutation words is closed under the chain steps as soon as every lisse, pure,
geometrically irreducible member of rank `r` has a partner presented on `Y` of rank at most `3r`
and correction rank at most `2r` whose presentation `outputOnY` lies in `P`. Purity, geometric
irreducibility and the trace identity of the output are supplied here. -/
theorem mcClosed_of_presented (ι : PadicAlgCl l →+* ℂ) {ψ : AddChar K (PadicAlgCl l)}
    (hψ : ψ ≠ 1) {P : WeilSheaf K l (legendreBase K) → Prop}
    (hword : ∀ F g, IsMaskPermWord g → P F → P (openMaskPermSheaf g F))
    (hstep : ∀ F r, P F → F.IsLisse → F.IsPunctuallyPureOfWeight ι 0 →
      F.IsGeometricallyIrreducible →
      (∀ y, Module.finrank (PadicAlgCl l) (F.stalk y).carrier = r) →
      ∃ (hF : (transportPunctures (punctures_eq K) F).IsLisse) (out : WeilSheaf K l Y₀)
        (hout : out.IsLisse) (Q : WeilSheaf.LisseOnDenseOpen K l),
        (katzDatum F hF).IsFourierPartner ψ Q ∧
          Q.kummerTwist.IsFourierPartner ψ⁻¹ (NecklaceMC.puncturedDatum _ out hout) ∧
          NecklaceMC.correctionRank Q ≤ 2 * r ∧ ∃ r' : ℕ, r' ≤ 3 * r ∧
          (∀ y, Module.finrank (PadicAlgCl l) (out.stalk y).carrier = r') ∧
          P (outputOnY ι hψ out)) :
    MCClosed ι ψ P where
  word := hword
  mc F r hP hl hw hg hr := by
    obtain ⟨hF, out, hout, Q, hFT, hInv, hc, r', hr', hrank, hPo⟩ := hstep F r hP hl hw hg hr
    exact ⟨hF, Q, _, hFT, hInv, hc, outputOnY ι hψ out, r', hr', hPo,
      mcOutputOnY_of_presented ι hw hg hψ hout ⟨Q, hFT, hInv⟩ hrank⟩

/-- **Trace-pairing bound for conference chains from presentations.** The bound of
`abs_openPathNormTrace_chainPath_le`, with `MCClosed` replaced by the presentation hypotheses of
`mcClosed_of_presented`. The pairing bound `β` remains a hypothesis. -/
theorem abs_openPathNormTrace_chainPath_le_of_presented (ι : PadicAlgCl l →+* ℂ)
    (hq : Fintype.card K % 4 = 1) {ψ : AddChar K (PadicAlgCl l)} (hψ : ψ ≠ 1)
    {P : WeilSheaf K l (legendreBase K) → Prop}
    (hword : ∀ F g, IsMaskPermWord g → P F → P (openMaskPermSheaf g F))
    (hstep : ∀ F r, P F → F.IsLisse → F.IsPunctuallyPureOfWeight ι 0 →
      F.IsGeometricallyIrreducible →
      (∀ y, Module.finrank (PadicAlgCl l) (F.stalk y).carrier = r) →
      ∃ (hF : (transportPunctures (punctures_eq K) F).IsLisse) (out : WeilSheaf K l Y₀)
        (hout : out.IsLisse) (Q : WeilSheaf.LisseOnDenseOpen K l),
        (katzDatum F hF).IsFourierPartner ψ Q ∧
          Q.kummerTwist.IsFourierPartner ψ⁻¹ (NecklaceMC.puncturedDatum _ out hout) ∧
          NecklaceMC.correctionRank Q ≤ 2 * r ∧ ∃ r' : ℕ, r' ≤ 3 * r ∧
          (∀ y, Module.finrank (PadicAlgCl l) (out.stalk y).carrier = r') ∧
          P (outputOnY ι hψ out))
    (gs : List (List DetLetter)) (hgs : ∀ g ∈ gs, IsMaskPermWord g)
    {Q : Matrix Kˣ Kˣ ℝ} {δ ε₀ β : ℝ} (hQ : AppendixAColumnL2.GramDefect Q δ)
    (Bad : Finset Kˣ) (F : Kˣ → WeilSheaf K l (legendreBase K)) (r : ℕ) (hε₀ : 0 ≤ ε₀)
    (hβ : 0 ≤ β) (hP : ∀ y ∉ Bad, P (F y))
    (pF : ∀ y ∉ Bad, L2Stage ι (F y) 0 r (AppendixAColumnL2.prepCol Q y) ε₀)
    (hpair : ∀ y ∉ Bad, ∀ (G : WeilSheaf K l (legendreBase K)) (r' : ℕ), P G →
      r' ≤ 3 ^ gs.length * r →
      L2Stage ι G 0 r' (evalOpenPath K hq (chainPath gs) *ᵥ AppendixAColumnL2.prepCol Q y)
        (ε₀ + 4 * ((3 : ℝ) ^ gs.length - 1) * r / Real.sqrt (Fintype.card Kˣ)) →
      |AppendixAColumnL2.npair (realTrace ι (F y)) (realTrace ι G)| ≤ β) :
    |openPathNormTrace K hq (chainPath gs)| ≤
      Bad.card * openPathNormBound (chainPath gs) / ((Fintype.card K : ℝ) - 1) +
        (openPathNormBound (chainPath gs) * ε₀ +
          (1 + ε₀) * (ε₀ + 4 * ((3 : ℝ) ^ gs.length - 1) * r / Real.sqrt (Fintype.card Kˣ)) +
            β) +
          openPathNormBound (chainPath gs) * δ / ((Fintype.card K : ℝ) - 1) :=
  AppendixAColumnL2.abs_openPathNormTrace_chainPath_le ι hq hψ
    (mcClosed_of_presented ι hψ hword hstep) gs hgs hQ Bad F r hε₀ hβ hP pF hpair

end Step

/-! ## Section 4: the symmetric powers of the Legendre sheaf -/

section SymPower

open Polynomial Chebyshev LegendreSymPower AppendixAColumnL2

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
  {l : ℕ} [Fact l.Prime] [Fact (ringChar K ≠ l)] (ι : PadicAlgCl l →+* ℂ)

/-- **The unconditional seed for every `Sym^s`.** The Tate-normalized `Sym^s` of the Legendre
sheaf is an exact Euclidean stage of weight `0` and rank `s + 1`, with real trace
`(-1)^s U_s(V/2)` on `Y(K)` and `0` at `x = 1`. This restates `l2Stage_normSymPower` and
`realTrace_normSymPower`. -/
theorem l2Stage_seed_symPower (hq : Fintype.card K % 4 = 1) (s : ℕ) :
    L2Stage ι (normSymPower (K := K) ι s) 0 (s + 1) (realTrace ι (normSymPower (K := K) ι s)) 0 ∧
      realTrace ι (normSymPower (K := K) ι s) =
        (-1 : ℝ) ^ s • (ordinaryOp K (s + 1) *ᵥ yInd K) := by
  refine ⟨?_, realTrace_normSymPower ι s hq⟩
  rw [realTrace_normSymPower ι s hq]
  exact l2Stage_normSymPower ι s hq

/-- **Unconditional `MC_χ` partners after any deterministic gap, for `Sym^s` with `s ≥ 1`.**
For every mask-and-permutation word `g`, the Katz datum of `g` applied to the normalized `Sym^s`
has an `MC_χ` partner. The forward Fourier transform is a middle extension of a geometrically
irreducible lisse sheaf pure of weight `1`; the output and its Tate normalization are
geometrically irreducible, and the normalization is pure of weight `0`. The open on which the
partners are lisse is not identified. -/
theorem exists_katzPartner_symPower (hq : Fintype.card K % 4 = 1) {s : ℕ} (hs : 1 ≤ s)
    (g : List DetLetter) (hg : IsMaskPermWord g) {ψ : AddChar K (PadicAlgCl l)} (hψ : ψ ≠ 1) :
    ∃ (hF : (transportPunctures (punctures_eq K)
        (openMaskPermSheaf g (normSymPower (K := K) ι s))).IsLisse) (P E : LisseOnDenseOpen K l),
      (katzDatum _ hF).IsFourierPartner ψ P ∧
      P.sheaf.IsGeometricallyIrreducible ∧ P.sheaf.IsPunctuallyPureOfWeight ι (0 + 1) ∧
      P.kummerTwist.sheaf.IsGeometricallyIrreducible ∧
      P.kummerTwist.sheaf.IsPunctuallyPureOfWeight ι (0 + 1) ∧
      P.kummerTwist.IsFourierPartner ψ⁻¹ E ∧
      KatzMC.IsMiddleConvolutionPartner ψ (katzDatum _ hF) E ∧
      E.sheaf.IsGeometricallyIrreducible ∧ E.sheaf.IsPunctuallyPureOfWeight ι (0 + 2) ∧
      (KatzMC.normalize E).sheaf.IsGeometricallyIrreducible ∧
      (KatzMC.normalize E).sheaf.IsPunctuallyPureOfWeight ι 0 := by
  have p := (l2Stage_normSymPower ι s hq).word hq g hg
  exact exists_katzPartner p.lisse p.pure p.geom p.rank (by omega) hψ

/-- **One `MC_χ` step after `Sym^s`, given the presentation.** For a mask-and-permutation word
`g`, if the partner of `g (Sym^s)` is presented on `Y` with rank `r'` and correction rank at most
`2 (s + 1)`, then the vector `(-1)^s U g U_s(V/2) 1_Y` is within
`4 (s + 1)/√q + r'/√(q - 1)` in normalized Euclidean norm of the real trace of a lisse, pure,
geometrically irreducible sheaf `G` on `Y` of rank `r'`, and every normalized pairing with a
test vector `z` moves by at most that error times `‖z‖`. -/
theorem exists_l2Stage_conf_symPower (hq : Fintype.card K % 4 = 1) (s : ℕ)
    (g : List DetLetter) (hg : IsMaskPermWord g) {ψ : AddChar K (PadicAlgCl l)} (hψ : ψ ≠ 1)
    {r' : ℕ}
    (h : HasPresentedPartner ψ (openMaskPermSheaf g (normSymPower (K := K) ι s)) (s + 1) r') :
    ∃ G : WeilSheaf K l (legendreBase K),
      L2Stage ι G 0 r'
        ((-1 : ℝ) ^ s • (evalOpenPath K hq (chainPath [g] ++ [.ordinary (s + 1)]) *ᵥ yInd K))
        (4 * ((s + 1 : ℕ) : ℝ) / Real.sqrt (Fintype.card K) +
          r' / Real.sqrt (Fintype.card Kˣ)) ∧
      ∀ z : Kˣ → ℝ,
        |(Fintype.card Kˣ : ℝ)⁻¹ * ∑ x, ((-1 : ℝ) ^ s • (evalOpenPath K hq
              (chainPath [g] ++ [.ordinary (s + 1)]) *ᵥ yInd K)) x * z x -
            (Fintype.card Kˣ : ℝ)⁻¹ * ∑ x, realTrace ι G x * z x| ≤
          (4 * ((s + 1 : ℕ) : ℝ) / Real.sqrt (Fintype.card K) +
            r' / Real.sqrt (Fintype.card Kˣ)) * torusL2 z := by
  obtain ⟨G, pG⟩ := l2Stage_gapConf hq (l2Stage_normSymPower ι s hq) g hg hψ h
  rw [mulVec_smul, mulVec_mulVec, ← evalOpenPath_singleton_ordinary hq,
    ← evalOpenPath_append, zero_add] at pG
  exact ⟨G, pG, pG.abs_pairing_sub_le⟩

/-- **Chains after `Sym^s` from presentations.** If a class `P` closed under
mask-and-permutation words contains `g₀ (Sym^s)` and every member has a presented partner of
rank at most `3r` and correction rank at most `2r` whose presentation lies in `P`, then the
conclusion of `exists_l2Stage_chain_normSymPower` holds: the vector
`(-1)^s U g₁ ⋯ U gₘ g₀ U_s(V/2) 1_Y` is within `4 (3^m - 1)(s + 1)/√(q - 1)` of the real trace of a
stage in `P` of rank at most `3^m (s + 1)`. -/
theorem exists_l2Stage_chain_symPower_of_presented (hq : Fintype.card K % 4 = 1) (s : ℕ)
    (g₀ : List DetLetter) (hg₀ : IsMaskPermWord g₀) (gs : List (List DetLetter))
    (hgs : ∀ g ∈ gs, IsMaskPermWord g) {ψ : AddChar K (PadicAlgCl l)} (hψ : ψ ≠ 1)
    {P : WeilSheaf K l (legendreBase K) → Prop}
    (hword : ∀ F g, IsMaskPermWord g → P F → P (openMaskPermSheaf g F))
    (hstep : ∀ F r, P F → F.IsLisse → F.IsPunctuallyPureOfWeight ι 0 →
      F.IsGeometricallyIrreducible →
      (∀ y, Module.finrank (PadicAlgCl l) (F.stalk y).carrier = r) →
      ∃ (hF : (transportPunctures (punctures_eq K) F).IsLisse)
        (out : WeilSheaf K l (puncturedAffineLine K (insert 0 {1}))) (hout : out.IsLisse)
        (Q : WeilSheaf.LisseOnDenseOpen K l),
        (katzDatum F hF).IsFourierPartner ψ Q ∧
          Q.kummerTwist.IsFourierPartner ψ⁻¹ (NecklaceMC.puncturedDatum _ out hout) ∧
          NecklaceMC.correctionRank Q ≤ 2 * r ∧ ∃ r' : ℕ, r' ≤ 3 * r ∧
          (∀ y, Module.finrank (PadicAlgCl l) (out.stalk y).carrier = r') ∧
          P (outputOnY ι hψ out))
    (hS : P (normSymPower (K := K) ι s)) :
    ∃ (G : WeilSheaf K l (legendreBase K)) (r' : ℕ), P G ∧ r' ≤ 3 ^ gs.length * (s + 1) ∧
      L2Stage ι G 0 r'
        ((-1 : ℝ) ^ s • (evalOpenPath K hq (chainPath gs ++ g₀.map .det ++ [.ordinary (s + 1)])
          *ᵥ yInd K))
        (4 * ((3 : ℝ) ^ gs.length - 1) * ((s + 1 : ℕ) : ℝ) / Real.sqrt (Fintype.card Kˣ)) :=
  exists_l2Stage_chain_normSymPower ι s hq g₀ hg₀ gs hgs hψ
    (mcClosed_of_presented ι hψ hword hstep) hS

end SymPower

end Paley.Arithmetic.AppendixATameFourier
