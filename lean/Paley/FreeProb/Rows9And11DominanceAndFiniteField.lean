/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.Rows9And11TreeMomentComparisonBridge
import all Paley.FreeProb.SignChartAndCliqueFaces
import all Paley.Tree.CliqueStateFaces
import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.FreeProb.Rows9And11DominanceDiagnosticAndFiniteFieldPush

open Paley.Tree Paley.Tree.Realization Paley.Quartet MeasureTheory Filter Topology
open Rows9And11TreeMomentComparisonBridge WeightedInverse FiveFaceCliqueBridge
open Row9BocaFreeProductRepair CliqueFrameArithmeticBridge Row12TwoCopyOperatorBridge
open scoped Matrix BigOperators

/-- Positivity alone allows the zero functional. -/
theorem exists_pos_functional_iff_nonpos {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {T : E →L[ℝ] E} (ht : PosOp (-T)) (w : ℝ) :
    (∃ ρ : (E →L[ℝ] E) →ₗ[ℝ] ℝ, (∀ A : E →L[ℝ] E, PosOp A → 0 ≤ ρ A) ∧ w ≤ ρ T) ↔ w ≤ 0 := by
  constructor
  · rintro ⟨ρ, hp, hw⟩
    have h := hp _ ht
    rw [map_neg, neg_nonneg] at h
    exact hw.trans h
  · exact fun hw => ⟨0, fun _ _ => le_rfl, hw⟩

private theorem diagnostic {σ : Measure ℝ} [IsProbabilityMeasure σ]
    {B : H σ →L[ℝ] H σ} {p : WeightedInverse.Test} {c : ℝ} (hc : 0 < c)
    (ht : PosOp (-p.face.sandwich (Z σ) (Xlift σ) B p.z p.lam p.g))
    (hx : ∀ {m : Measure ℝ} {n : Measure (Fin 5 → ℝ)} [IsProbabilityMeasure m]
      [IsProbabilityMeasure n], CliqueFaceLaw m c → ExchangeableFaces m n →
      faceWeight m n c p.g p.face.a p.face.ℓ p.face.f ≤ 0 → False) :
    LimitDominance p B c ↔ NoLimit c := by
  constructor
  · intro h seq ν hs hr hv
    have : IsProbabilityMeasure ((ν : Measure (Fin 5 → ℝ)).map fun v => v 0) :=
      isProbabilityMeasure_marginal0 ν
    exact hx (limit_cliqueFaceLaw_fourthMoment_of_weak_tendsto seq hv hc hr)
      (limit_exchangeableFaces_of_weak_tendsto seq hv)
      ((exists_pos_functional_iff_nonpos ht _).mp (h seq ν hs hr hv))
  · exact fun h seq ν hs hr hv => (h seq ν hs hr hv).elim

set_option maxRecDepth 4096 in
theorem limitDominance_weighted_iff_noLimit :
    LimitDominance WeightedInverse.weighted weightedB (65785 / 100000) ↔
      NoLimit (65785 / 100000) :=
  diagnostic (σ := cubicLaw) (p := WeightedInverse.weighted) (by norm_num)
    weighted_sandwich_posOp_unconditional
    (fun law faces => weighted_exchangeable_contradiction law faces)

set_option maxRecDepth 4096 in
theorem limitDominance_semiweight_iff_noLimit :
    LimitDominance semiweight semiweightB (63299 / 100000) ↔ NoLimit (63299 / 100000) :=
  diagnostic (σ := semicircle) (p := semiweight) (by norm_num)
    semiweight_sandwich_posOp_unconditional
    (fun law faces => semiweight_exchangeable_contradiction law faces)

section Finite

open Paley.Spectral

variable (K : Type*) [Field K] [Fintype K] [DecidableEq K]

/-- The expanded sandwich retains the actual centered square at finite field size. -/
def finiteSandwichOp (p : WeightedInverse.Test) (b : ℝ) :=
  let F := diagF K p.face.f
  let L := diagF K p.face.ℓ
  let X := localX K
  diagF K p.face.a + L * X * F + F * X * L +
    p.g • (F * (X ^ 2 - (1 / 4 : ℝ) • 1) * F) + F * opBb K b * F

/-- Evaluation of the original sandwich when the vertex values lie in the test interval. -/
theorem finiteSandwichOp_eq (p : WeightedInverse.Test) (b : ℝ)
    (hv : ∀ x, vertexV K x ∈ Set.Icc (-2 : ℝ) 2) :
    let ev : VertexAlgebra →ₐ[ℝ] (localSet K → ℝ) :=
      { toFun := fun a x => a ⟨vertexV K x, hv x⟩
        map_one' := rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl
        map_mul' := fun _ _ => rfl
        commutes' := fun _ => rfl }
    finiteSandwichOp K p b = p.face.sandwich ((Matrix.diagonalAlgHom ℝ).comp ev)
      (localX K) (opBb K b) p.z p.lam p.g := by
  intro ev
  rw [FaceTest.reduce _ _ _ (localX K ^ 2 - (1 / 4 : ℝ) • 1) _ _ _ _
    (by rw [sq, add_sub_cancel])]
  rfl

/-- Average over ordered base triples of the quadratic form on the normalized chart vector. -/
def finiteFaceSandwich (p : WeightedInverse.Test) (b : ℝ) (S : Finset (Option K)) : ℝ :=
  𝔼 t ∈ orderedTriples S, cliqueChartVec S t ⬝ᵥ finiteSandwichOp K p b *ᵥ cliqueChartVec S t

variable {K} {S : Finset (Option K)} (hq : Fintype.card K % 4 = 1)
  (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → projConfR K x y = 1) (hn : 5 ≤ S.card)

include hq hS hn in
private theorem correction (f : ℝ → ℝ) :
    let F := diagF K f
    let W := cliqueFrame S
    let q := (Fintype.card K : ℝ)
    normTrace (W * F * (localX K ^ 2 - (1 / 4 : ℝ) • 1) * F) =
      normTrace (W * F * opBb K 0 * F) -
      9 / (4 * q) * normTrace (W * diagF K (f * f)) -
      3 / (2 * Real.sqrt q) * normTrace (W * F * localX K * F) := by
  intro F W q
  let D := Matrix.of (fun _ _ : localSet K => (1 : ℝ)) - 1 -
    Real.sqrt q • localX K
  have hz : normTrace (cliqueFrame S * (F * D * F)) = 0 := by
    rw [frame_sum hq hS hn _ (fun _ _ => 0) (fun _ _ _ => 0)]
    · simp
    · intro t ht u hu x hx
      simp [F, diagF, Matrix.mul_diagonal, Matrix.diagonal_mul, D, localX, projU,
        projConfR_diag hq]
    · intro t ht u hu v hv huv x y hx hy
      have hxy : x ≠ y := by
        rintro rfl
        exact huv ((pgl2Act_bijective _).1 (hx.trans hy.symm))
      have hq' : 0 < q := by unfold q; positivity
      simp [F, diagF, Matrix.mul_diagonal, Matrix.diagonal_mul, D, localX, projU,
        Matrix.one_apply_ne hxy, chart_edge hq hS ht hu hv huv hx hy, q,
        Real.sqrt_ne_zero'.mpr (show 0 < (Fintype.card K : ℝ) from hq')]
  have he : localX K ^ 2 - (1 / 4 : ℝ) • 1 = opBb K 0 -
      (9 / (4 * q)) • 1 - (3 / (2 * Real.sqrt q)) • localX K - (3 / (2 * q)) • D := by
    have h := opB0_sub_centered_sq hq
    rw [← sub_sub_cancel (opB0 K) (localX K ^ 2 - _), h]
    simp only [opBb, sub_zero, one_smul, zero_smul, add_zero, D, smul_sub, smul_smul]
    have hp : 0 < q := by unfold q; positivity
    change opB0 K - ((3 / (4 * q)) • _ + (3 / (2 * q)) • _) = _
    match_scalars <;> field_simp <;> nlinarith [Real.sq_sqrt hp.le]
  have hf : diagF K (f * f) = F * F :=
    (Matrix.diagonal_mul_diagonal _ _).symm
  change normTrace (W * (F * D * F)) = 0 at hz
  rw [he, hf]
  simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, ← mul_assoc,
    normTrace, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, sub_div, mul_div_assoc] at hz ⊢
  rw [hz, mul_zero, sub_zero]

end Finite

section Limits

variable (seq : PrimeCliqueSeq) {ν : ProbabilityMeasure (Fin 5 → ℝ)} {c : ℝ}

/-- The two correction terms vanish separately, even for zero limiting density. -/
private theorem centered_limit (hs : StrictMono seq.p)
    (hr : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 c))
    (hv : Tendsto seq.fiveFaceProb atTop (𝓝 ν))
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-2 : ℝ) 2)) :
    Tendsto (fun k => seq.centeredSqTrace k f f) atTop
      (𝓝 (3 / 4 * c * ∫ v, f (v 0) * f (v 1) * v 2 ∂(ν : Measure (Fin 5 → ℝ)))) := by
  have hw := (seq.weaklyConvergesTo_iff_tendsto ν).mpr hv
  have : IsProbabilityMeasure ((ν : Measure (Fin 5 → ℝ)).map fun v => v 0) :=
    isProbabilityMeasure_marginal0 ν
  have hp : Tendsto (fun k => (seq.p k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hs.tendsto_atTop
  have h₁ : Tendsto (fun k => 9 / (4 * (seq.p k : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hp.const_mul_atTop (by norm_num))
  have h₂ : Tendsto (fun k => 3 / (2 * Real.sqrt (seq.p k : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((Real.tendsto_sqrt_atTop.comp hp).const_mul_atTop (by norm_num))
  have ht := ((seq.tendsto_markedTrace hw hr 0 hf hf).sub
    (h₁.mul (seq.tendsto_vertexTrace hw (integral_marginal0_bcf ν) (hf.mul hf)))).sub
    (h₂.mul (seq.tendsto_edgeTrace hw hr hf hf))
  simp only [zero_mul, sub_zero] at ht
  refine ht.congr fun k => ?_
  have : Fact (seq.p k).Prime := seq.prime k
  simpa only [PrimeCliqueSeq.centeredSqTrace, PrimeCliqueSeq.markedTrace,
    PrimeCliqueSeq.vertexTrace, PrimeCliqueSeq.edgeTrace, ZMod.card] using
    (correction (card_zmod_mod_four seq k) (seq.clique k) (seq.card_ge_five k) f).symm

/-- Exact limit for the finite matrix, with no comparison model or spectral hypothesis. -/
theorem tendsto_finiteFaceSandwich (hs : StrictMono seq.p)
    (hr : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 c))
    (hv : Tendsto seq.fiveFaceProb atTop (𝓝 ν)) (p : WeightedInverse.Test) (b : ℝ) :
    Tendsto (fun k =>
      have : Fact (seq.p k).Prime := seq.prime k
      finiteFaceSandwich (ZMod (seq.p k)) p b (seq.S k)) atTop
      (𝓝 (faceWeight ((ν : Measure (Fin 5 → ℝ)).map fun v => v 0) ν c p.g
        p.face.a p.face.ℓ p.face.f)) := by
  have hw := (seq.weaklyConvergesTo_iff_tendsto ν).mpr hv
  have : IsProbabilityMeasure ((ν : Measure (Fin 5 → ℝ)).map fun v => v 0) :=
    isProbabilityMeasure_marginal0 ν
  have ha := seq.tendsto_vertexTrace hw (integral_marginal0_bcf ν) p.face.ha
  have hl := seq.tendsto_edgeTrace hw hr p.face.hℓ p.face.hf
  have hf := seq.tendsto_edgeTrace hw hr p.face.hf p.face.hℓ
  have hx := centered_limit seq hs hr hv p.face.hf
  have hb := seq.tendsto_markedTrace hw hr b p.face.hf p.face.hf
  have ht := ((((ha.add hl).add hf).add (hx.const_mul p.g)).add hb)
  have he := (limit_exchangeableFaces_of_weak_tendsto seq hv).pair _ _ p.face.hf
    p.face.hℓ 1 0 (by decide)
  rw [show (fun v : Fin 5 → ℝ => p.face.f (v 1) * p.face.ℓ (v 0)) =
    (fun v => p.face.ℓ (v 0) * p.face.f (v 1)) from funext fun _ => mul_comm _ _] at he
  rw [← he] at ht
  unfold faceWeight
  convert ht using 2
  · rename_i k
    have : Fact (seq.p k).Prime := seq.prime k
    unfold finiteFaceSandwich
    rw [← normTrace_cliqueFrame_mul]
    simp only [finiteSandwichOp, PrimeCliqueSeq.vertexTrace, PrimeCliqueSeq.edgeTrace,
      PrimeCliqueSeq.centeredSqTrace, PrimeCliqueSeq.markedTrace, mul_add, mul_smul_comm,
      ← mul_assoc, normTrace, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, add_div,
      mul_div_assoc]
  · ring

end Limits

/-- A pre-limit bound with any vanishing error has the required upper sign. -/
theorem faceWeight_nonpos_of_finiteFaceSandwich_le (seq : PrimeCliqueSeq)
    {ν : ProbabilityMeasure (Fin 5 → ℝ)} {c : ℝ} (hs : StrictMono seq.p)
    (hr : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 c))
    (hv : Tendsto seq.fiveFaceProb atTop (𝓝 ν)) (p : WeightedInverse.Test) (b : ℝ)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hle : ∀ᶠ k in atTop,
      have : Fact (seq.p k).Prime := seq.prime k
      finiteFaceSandwich (ZMod (seq.p k)) p b (seq.S k) ≤ ε k) :
    faceWeight ((ν : Measure (Fin 5 → ℝ)).map fun v => v 0) ν c p.g
      p.face.a p.face.ℓ p.face.f ≤ 0 :=
  le_of_tendsto_of_tendsto (tendsto_finiteFaceSandwich seq hs hr hv p b) hε hle

/-- A single error envelope for every vector on each prime chart. -/
def FiniteFieldSpectralBound (p : WeightedInverse.Test) (b : ℝ) : Prop :=
  ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
    ∀ (q : ℕ) [Fact q.Prime], q % 4 = 1 → ∀ v : Spectral.localSet (ZMod q) → ℝ,
      v ⬝ᵥ finiteSandwichOp (ZMod q) p b *ᵥ v ≤ err q * (v ⬝ᵥ v)

def FiniteFieldRow9SandwichBound : Prop :=
  FiniteFieldSpectralBound WeightedInverse.weighted WeightedTree.b'

def FiniteFieldRow11SandwichBound : Prop :=
  FiniteFieldSpectralBound semiweight Degree8.b'

/-- Average the matrix bound over chart vectors. The mean squared length is exactly one. -/
theorem finiteFaceSandwich_le {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) {S : Finset (Option K)}
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Spectral.projConfR K x y = 1) (hn : 5 ≤ S.card)
    {p : WeightedInverse.Test} {b e : ℝ}
    (h : ∀ v, v ⬝ᵥ finiteSandwichOp K p b *ᵥ v ≤ e * (v ⬝ᵥ v)) :
    finiteFaceSandwich K p b S ≤ e := by
  have he := normTrace_cliqueFrame_mul S 1
  simp only [mul_one, Matrix.one_mulVec, normTrace_cliqueFrame hq hS hn] at he
  unfold finiteFaceSandwich
  calc
    _ ≤ 𝔼 t ∈ Spectral.orderedTriples S,
        e * (Spectral.cliqueChartVec S t ⬝ᵥ Spectral.cliqueChartVec S t) :=
      Finset.expect_le_expect fun _ _ => h _
    _ = e := by rw [← Finset.mul_expect, ← he, mul_one]

private theorem dominance_of_spectral {σ : Measure ℝ} [IsProbabilityMeasure σ]
    {B : H σ →L[ℝ] H σ} {p : WeightedInverse.Test} {b c : ℝ}
    (h : FiniteFieldSpectralBound p b) : LimitDominance p B c := by
  obtain ⟨err, herr, hle⟩ := h
  intro seq ν hs hr hv
  refine ⟨0, fun _ _ => le_rfl, ?_⟩
  apply faceWeight_nonpos_of_finiteFaceSandwich_le seq hs hr hv p b
    (herr.comp hs.tendsto_atTop)
  refine Eventually.of_forall fun k => ?_
  have : Fact (seq.p k).Prime := seq.prime k
  exact finiteFaceSandwich_le (card_zmod_mod_four seq k) (seq.clique k)
    (seq.card_ge_five k) (hle _ (seq.mod_four k))

theorem cliqueBound_c65785_of_finiteField_row9_spectral (h : FiniteFieldRow9SandwichBound) :
    paleyCliqueConst < ((65785 / 100000 : ℝ) : EReal) :=
  cliqueBound_c65785_of_dominance (dominance_of_spectral (σ := cubicLaw) h)

theorem cliqueBound_c63299_of_finiteField_row11_spectral (h : FiniteFieldRow11SandwichBound) :
    paleyCliqueConst < ((63299 / 100000 : ℝ) : EReal) :=
  cliqueBound_c63299_of_dominance (dominance_of_spectral (σ := semicircle) h)

end Paley.FreeProb.Rows9And11DominanceDiagnosticAndFiniteFieldPush
