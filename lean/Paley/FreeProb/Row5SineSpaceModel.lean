/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.AmalgamatedCenteringBookkeeping
public import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic

/-!
# Symmetric Row 5 Amalgamated Model, Uncompressed Word Expansion, and Sine-Space Realization

Repairs Code (, ) and Code (, ) for the Row 5
(`0.68634297`) amalgamated-freeness bridge (the manuscript lines 1208–1327):

* Section 1 (`SymmetricQuartetModel`): restricts the deterministic Banach algebra of
 `quartetConcreteModel` to the closed `S₄`-invariant subalgebra `quartetSymDom`, packages it as
 `quartetSymModel : SubordinationModel QuartetH`, proves that `quartetTau ∘ quartetSymE` agrees
 identically with `quartetSymTrace` and is tracial on `quartetSymDom`, explicitly verifies that
 the non-symmetric coordinate-1 projection `coord1Proj` lies in
 `quartetDom \ quartetSymDom`, establishes `quartetFreeMoment_eq_symAmalgModel_trace`, records
 the `Y = 0` partial consistency witness (`exists_tracial_symAmalgModel_zero`), defines the
 explicit `paper.tex:1260` generator scalings `row5ScaleA` / `row5ScaleY` and unscaled corner
 element `quartetSymPT2P`, and proves the concrete deterministic conditional-expectation word
 rules on `quartetSymModel` (`quartetSymE_projection`, `quartetSymE_P_base_P`,
 `quartetSymE_P_chebT_P`, `quartetSymE_PT2P`, `quartetSymE_A`, `quartetSym_tau_E_A`, and
 `quartetSym_multi_P_lift`).
* Section 2 (`UncompressedWordExpansion`): keeps `A` and `P` on `.det` and the uncompressed Mellin
 operator `Y` on `.mel`, proving that every length-`j` binary word in `(A, P * Y * P)` (and its
 scaled form `(cA • A, P * (cY • Y) * P)`) expands into an uncompressed raw word
 `uncompressedQuartetWord gA gP gY w` of length `≤ 2 * j + 1` whenever `P^2 = P` and
 `P A = A P = A`.
* Section 3 (`ChebyshevSymbolicSystem`): proves the Chebyshev-I product identity
 `2 * T_m * T_n = T_{m+n} + T_{|m-n|}`, constructs the concrete contractive `SymbolicAmalgSystem`
 `row5SymbolicSystem` with `T_j(s)` base, alternating `(T_j(s), P)` deterministic words (with
 explicit `paper.tex:1260` scaling documentation on `detWordPT2P` and `melWordPhi10`), and
 normalized symmetric Chebyshev-II Mellin basis `T_j(s) Φ_{a,b}(h₀, h₁)` (`paper.tex:1306-1314`),
 links `evalDetWord` directly to `quartetSymModel.E`, and builds a partial consistency witness
 over `Matrix (Fin 6) (Fin 6) (ℝ[X][X])` for single-letter centering and bimodule/contraction
 laws (`exists_tracial_row5Symbolic_realization`).
* Section 4 (`FiniteFieldSineSpace`): embeds `Spectral.localSet K` into `Quartet.squareSet K`,
 defines `ambientSignProj`, `ambientCleanA`, `sineProj`, and uncompressed single-pair Mellin
 operators `ambientMellinY` / `ambientMellinYSine`, proves `trace_sineProj`
 (`(sineProj K hq).trace = |D_q|`), constructs the sine corner algebra `SineCorner K hq`
 (`e_q M_{Q_q}(ℝ) e_q`, unit `sineProj K hq`) and prime specialization `PrimeSineCorner p hp`,
 proves unit normalization `sineCornerTrace_one` (`sineCornerTrace p hp 1 = 1` for `13 ≤ p`),
 traciality `sineCornerTrace_tracial`, exact scaling identities `row5ScaleA_smul_sineCornerPT2P`
 and `row5ScaleY_smul_sineCornerPhi10`, and exact word-trace agreement
 `six_mul_sineCornerTrace_wordProd`.
* Section 5 (`Row5UncompressedTransfer`): delivers the unit-normalized Row 5 transfer theorems over
 `PrimeSineCorner p hp` (`paleyCliqueConst_lt_c68634297_of_uncompressed_scaled_centering`,
 `paleyCliqueConst_lt_c68634297_of_uncompressed_centering`,
 `paleyCliqueConst_lt_c68634297_of_symAmalgModel_and_uncompressed_centering`, and
 `paleyCliqueConst_lt_c68634297_of_symAmalgModel_scaled_basis`).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.FreeProb.Row5SineSpaceModel

open MeasureTheory Filter Set
open Paley.FreeProb.AmalgamatedCentering
open scoped Matrix RealInnerProductSpace Topology MatrixGroups LinearAlgebra.Projectivization

local notation "B" => ContinuousMap Base ℝ
local notation "M₆" => quartetConcreteModel
local notation "β₆" => (Quartet.qParamBeta : ℝ)

/-! ## Section 1: Symmetric deterministic subalgebra model and consistency proof -/

section SymmetricQuartetModel

/-- Closed `S₄`-invariant deterministic subalgebra inside `QuartetH →L[ℝ] QuartetH`: operators
in `quartetDom` commuting with every simultaneous permutation `quartetAction π`. On this subalgebra,
`quartetSymTrace` coincides identically with `quartetTau ∘ quartetE`. -/
def quartetSymDom : Subalgebra ℝ (QuartetH →L[ℝ] QuartetH) :=
  quartetDom ⊓ Subalgebra.centralizer ℝ (Set.range quartetAction)

theorem quartetSymDom_closed : IsClosed (quartetSymDom : Set (QuartetH →L[ℝ] QuartetH)) := by
  change IsClosed
    ((quartetDom : Set (QuartetH →L[ℝ] QuartetH)) ∩
      (Subalgebra.centralizer ℝ (Set.range quartetAction) : Set (QuartetH →L[ℝ] QuartetH)))
  exact quartetDom_closed.inter (Set.isClosed_centralizer (Set.range quartetAction))

theorem quartetP_mem_sym : quartetP ∈ quartetSymDom :=
  ⟨quartetP_mem, quartetP_symmetric⟩

theorem quartetA_mem_sym : quartetA ∈ quartetSymDom :=
  ⟨quartetA_mem, quartetA_symmetric⟩

theorem quartetMulBase_mem_sym (u : B) : quartetMulBase u ∈ quartetSymDom :=
  ⟨quartetMulBase_mem u, quartetMulBase_symmetric u⟩

/-- Conditional expectation `quartetE` restricted to the symmetric deterministic algebra. -/
def quartetSymE : quartetSymDom →L[ℝ] B :=
  quartetE.comp
    ({ toFun := fun T => ⟨T.val, T.property.1⟩
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl
       cont := continuous_subtypeVal.subtype_mk _ } : quartetSymDom →L[ℝ] quartetDom)

/-- Concrete subordination model restricted to the permutation-invariant deterministic algebra
`quartetSymDom`, where `quartetTau ∘ quartetSymE` equals `quartetSymTrace` and is tracial. -/
def quartetSymModel : SubordinationModel QuartetH where
  P := quartetP
  A := quartetA
  proj := quartetP_proj
  symP := quartetP_symm
  symA := quartetA_symm
  leftA := quartetA_left
  rightA := quartetA_right
  mulBase := quartetMulBase
  contractive := quartetMulBase_contractive
  symBase := quartetMulBase_symm
  posBase := quartetMulBase_pos
  dom := quartetSymDom
  closed := quartetSymDom_closed
  memP := quartetP_mem_sym
  memA := quartetA_mem_sym
  memBase := quartetMulBase_mem_sym
  E := quartetSymE
  positive := fun T h => quartetE_positive ⟨T.val, T.property.1⟩ h
  bimodule := fun u T v => quartetE_bimodule u ⟨T.val, T.property.1⟩ v
  unital := quartetE_one
  mass := quartetE_mass
  τ := quartetTau
  state_pos := quartetTau_pos
  state_one := quartetTau_one

/-- Algebra inclusion `quartetSymModel.dom →ₐ[ℝ] (M₆).dom`. -/
def quartetSymInclAlg : quartetSymModel.dom →ₐ[ℝ] (M₆).dom where
  toFun T := ⟨T.val, T.property.1⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- Continuous linear inclusion `quartetSymModel.dom →L[ℝ] (M₆).dom`. -/
def quartetSymIncl : quartetSymModel.dom →L[ℝ] (M₆).dom where
  toFun T := ⟨T.val, T.property.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_subtypeVal.subtype_mk _

/-- On `quartetSymModel.dom`, the symmetrized trace agrees identically with
`quartetTau ∘ quartetSymModel.E`. -/
theorem quartetSymDom_trace_eq (T : quartetSymModel.dom) :
    quartetSymTrace (quartetSymIncl T) = quartetTau (quartetSymModel.E T) :=
  quartetSymTrace_eq_of_symmetric T.property.2

/-- Traciality of `quartetTau ∘ quartetSymModel.E` on the symmetric deterministic algebra. -/
theorem quartetSymDom_tau_E_tracial (U V : quartetSymModel.dom) :
    quartetTau (quartetSymModel.E (U * V)) = quartetTau (quartetSymModel.E (V * U)) := by
  rw [← quartetSymDom_trace_eq, ← quartetSymDom_trace_eq]
  exact quartetSymTrace_tracial (quartetSymIncl U) (quartetSymIncl V)

theorem quartetSymDom_tau_E_one : quartetTau (quartetSymModel.E 1) = 1 := by
  rw [quartetSymModel.unital, quartetTau_one]

theorem quartetSymDom_tau_E_positive (T : quartetSymModel.dom)
    (h : Paley.Tree.PosOp T.val) :
    0 ≤ quartetTau (quartetSymModel.E T) := by
  rw [← quartetSymDom_trace_eq]
  exact quartetSymTrace_positive (quartetSymIncl T) h

/-- Coordinate-1 block projection on `QuartetH`, the explicit witness showing why global
traciality of `quartetSymTrace ∘ C` conflicted with `quartetE` on the full algebra `quartetDom`. -/
def coord1Proj : QuartetH →L[ℝ] QuartetH :=
  (quartetIn 1).comp (quartetOut 1)

theorem quartetBlock_coord1Proj (i j : Fin 6) :
    quartetBlock i j coord1Proj = if i = 1 ∧ j = 1 then 1 else 0 := by
  refine ContinuousLinearMap.ext fun x => ?_
  rw [quartetBlock_apply]
  change quartetIn 1 (quartetIn j x 1) i = _
  by_cases hj : j = 1
  · subst hj
    have h1 : quartetIn (1 : Fin 6) x 1 = x :=
      lp.single_apply_self (E := fun _ : Fin 6 => Paley.Tree.Realization.TreeH) 2 1 x
    rw [h1]
    by_cases hi : i = 1
    · subst hi
      simp only [and_self, ↓reduceIte]
      exact h1
    · simp only [hi, false_and, ↓reduceIte]
      exact lp.single_apply_ne (E := fun _ : Fin 6 => Paley.Tree.Realization.TreeH) 2 1 x hi
  · have h0 : quartetIn j x 1 = 0 :=
      lp.single_apply_ne (E := fun _ : Fin 6 => Paley.Tree.Realization.TreeH) 2 j x (Ne.symm hj)
    rw [h0, (quartetIn 1).map_zero]
    simp [hj]

theorem coord1Proj_mem_dom : coord1Proj ∈ quartetDom := by
  intro i j
  rw [quartetBlock_coord1Proj]
  split_ifs
  · exact reducedTreeAlg.one_mem
  · exact reducedTreeAlg.zero_mem

theorem quartetE_coord1Proj : quartetE ⟨coord1Proj, coord1Proj_mem_dom⟩ = 0 := by
  have hb : block00 ⟨coord1Proj, coord1Proj_mem_dom⟩ = 0 := by
    apply Subtype.ext
    change quartetBlock 0 0 coord1Proj = 0
    rw [quartetBlock_coord1Proj]
    simp
  have h0 : quartetE 0 = 0 := by
    have h := quartetE_bimodule (0 : B) 1 (0 : B)
    have hz : (⟨quartetMulBase 0, quartetMulBase_mem 0⟩ : quartetDom) * 1 *
        ⟨quartetMulBase 0, quartetMulBase_mem 0⟩ = 0 := by
      apply Subtype.ext
      change quartetMulBase 0 * 1 * quartetMulBase 0 = 0
      rw [map_zero, zero_mul, zero_mul]
    rw [hz, zero_mul, zero_mul] at h
    exact h
  have hb0 : block00 (0 : quartetDom) = 0 := Subtype.ext rfl
  change spineExpect (block00 ⟨coord1Proj, coord1Proj_mem_dom⟩) = 0
  rw [hb, ← hb0]
  exact h0

theorem quartetSymTrace_coord1Proj :
    quartetSymTrace ⟨coord1Proj, coord1Proj_mem_dom⟩ = 1 / 6 := by
  rw [quartetSymTrace_apply]
  have hsum : ∑ i : Fin 6, treeRootState (quartetBlock i i coord1Proj) = 1 := by
    rw [Finset.sum_eq_single (1 : Fin 6)]
    · rw [quartetBlock_coord1Proj]
      simp only [and_self, ↓reduceIte]
      exact Paley.Tree.Realization.omega_unit
    · intro i _ hi
      rw [quartetBlock_coord1Proj]
      simp only [hi, false_and, ↓reduceIte]
      exact treeRootState.map_zero
    · intro h
      exact absurd (Finset.mem_univ (1 : Fin 6)) h
  rw [hsum, mul_one]

/-- Anti-regression theorem: the non-symmetric coordinate-1 projection `coord1Proj` belongs
to `quartetDom`, has `quartetE = 0` and `quartetSymTrace = 1/6`, and is excluded from
`quartetSymDom`. -/
theorem coord1Proj_not_mem_sym : coord1Proj ∉ quartetSymDom := by
  intro hmem
  have heq := quartetSymDom_trace_eq (⟨coord1Proj, hmem⟩ : quartetSymModel.dom)
  change quartetSymTrace ⟨coord1Proj, coord1Proj_mem_dom⟩ =
    quartetTau (quartetE ⟨coord1Proj, coord1Proj_mem_dom⟩) at heq
  rw [quartetSymTrace_coord1Proj, quartetE_coord1Proj, quartetTau.map_zero] at heq
  norm_num at heq

theorem quartetSymIncl_cornerInverse_zero {w : ℝ} (hw : ‖(M₆).A‖ + 1 < w) :
    quartetSymIncl (quartetSymModel.cornerInverse w 0) = (M₆).cornerInverse w 0 := by
  have hu : IsUnit (quartetSymModel.pencil w 0) := quartetSymModel.pencil_zero_unit hw
  have hu' : IsUnit ((M₆).pencil w 0) := (M₆).pencil_zero_unit hw
  have hpencil : quartetSymInclAlg (quartetSymModel.pencil w 0) = (M₆).pencil w 0 :=
    Subtype.ext rfl
  have hinv : quartetSymInclAlg (Ring.inverse (quartetSymModel.pencil w 0)) =
      Ring.inverse ((M₆).pencil w 0) := by
    apply hu'.mul_left_cancel
    rw [Ring.mul_inverse_cancel _ hu', ← hpencil, ← map_mul, Ring.mul_inverse_cancel _ hu,
      map_one]
  change quartetSymInclAlg (quartetSymModel.projection *
    Ring.inverse (quartetSymModel.pencil w 0) * quartetSymModel.projection) = _
  rw [map_mul, map_mul, hinv]
  rfl

private lemma quartetSymIncl_add (U V : quartetSymModel.dom) :
    quartetSymIncl (U + V) = quartetSymIncl U + quartetSymIncl V := rfl

private lemma quartetSymIncl_zero : quartetSymIncl 0 = 0 := rfl

private lemma quartetSymIncl_smul (r : ℝ) (U : quartetSymModel.dom) :
    quartetSymIncl (r • U) = r • quartetSymIncl U := rfl

private lemma quartetSymIncl_mul (U V : quartetSymModel.dom) :
    quartetSymIncl (U * V) = quartetSymIncl U * quartetSymIncl V := rfl

private lemma quartetSymIncl_sum {ι : Type*} (s : Finset ι) (f : ι → quartetSymModel.dom) :
    quartetSymIncl (∑ i ∈ s, f i) = ∑ i ∈ s, quartetSymIncl (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [quartetSymIncl_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, quartetSymIncl_add, ih]

private lemma quartetSymIncl_baseEmbed (u : B) :
    quartetSymIncl (baseEmbed quartetSymModel u) = baseEmbed M₆ u :=
  Subtype.ext rfl

private lemma quartetSymE_eq (T : quartetSymModel.dom) :
    quartetSymModel.E T = (M₆).E (quartetSymIncl T) := rfl

theorem quartetSymIncl_ncWordVal (κ : ℕ → ℝ) (D : quartetSymModel.dom) (n : ℕ) :
    quartetSymIncl (ncWordVal κ (baseEmbed quartetSymModel).toLinearMap
        quartetSymModel.E.toLinearMap D n) =
      ncWordVal κ (baseEmbed M₆).toLinearMap (M₆).E.toLinearMap (quartetSymIncl D) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [ncWordVal_zero, ncWordVal_zero]
    | succ n =>
      rw [ncWordVal_succ, ncWordVal_succ, quartetSymIncl_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [quartetSymIncl_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      unfold blockTerm
      rw [quartetSymIncl_smul, quartetSymIncl_mul, quartetSymIncl_mul]
      congr 1
      congr 1
      · congr 1
        change quartetSymIncl (baseEmbed quartetSymModel _) = baseEmbed M₆ _
        rw [quartetSymIncl_baseEmbed]
        refine congrArg (baseEmbed M₆) ?_
        refine Finset.prod_congr rfl fun i _ => ?_
        change quartetSymModel.E _ = (M₆).E _
        rw [quartetSymE_eq, ih (a i.castSucc) (gap_lt ha i.castSucc)]
      · exact ih (a (Fin.last j)) (gap_lt ha (Fin.last j))

theorem quartetSymIncl_ncResolvent_eventually :
    ∀ᶠ w : ℝ in atTop,
      quartetSymIncl (ncResolvent (avgCumulant β₆) (baseEmbed quartetSymModel)
          quartetSymModel.E (quartetSymModel.cornerInverse w 0)) =
        ncResolvent (avgCumulant β₆) (baseEmbed M₆) (M₆).E ((M₆).cornerInverse w 0) := by
  let : CompleteSpace quartetSymModel.dom := quartetSymModel.closed.completeSpace_coe
  have hβ : 0 < β₆ := by norm_num [Quartet.qParamBeta, Quartet.qParamB]
  let r : ℝ := Quartet.semicircleCauchy β₆ (2 * β₆ + 1)
  have hr : 0 < r := Paley.FreeProb.semicircleCauchy_pos hβ (by linarith)
  have hs : Summable fun j => |avgCumulant β₆ (j + 1)| * r ^ j :=
    avgCumulant_radius hβ (by linarith)
  obtain ⟨_, hev⟩ := eventually_smallResolvent quartetSymModel hr hs
  filter_upwards [hev, eventually_gt_atTop (‖(M₆).A‖ + 1)] with w hw hwA
  have hsum : Summable (fun n => ncWordVal (avgCumulant β₆)
      (baseEmbed quartetSymModel).toLinearMap quartetSymModel.E.toLinearMap
      (quartetSymModel.cornerInverse w 0) n) := hw.2.of_norm
  have hmap := (hsum.hasSum.map quartetSymIncl quartetSymIncl.continuous).tsum_eq
  change quartetSymIncl (∑' n, _) = ∑' n, _
  rw [← hmap]
  refine tsum_congr fun n => ?_
  change quartetSymIncl _ = _
  rw [quartetSymIncl_ncWordVal, quartetSymIncl_cornerInverse_zero hwA]

/-- Exact amalgamated free product moment identity on the symmetric deterministic algebra
`quartetSymModel.dom = quartetSymDom`: in any Banach-algebra amalgamated free product model of
`quartetSymModel` with a free Mellin variable `Y` matching the `avgCumulant β₆` R-transform,
`6 * quartetTau (quartetSymModel.E (C ((L A + L P * Y * L P) ^ j)))` coincides identically with
`QuartetFreeMoments.quartetFreeMoment j` for all `j ≥ 1`. -/
theorem quartetFreeMoment_eq_symAmalgModel_trace
    {M : Type*} [NormedRing M] [NormedAlgebra ℝ M] [CompleteSpace M]
    (L : quartetSymModel.dom →ₐ[ℝ] M) (hL : Continuous L)
    (C : M →L[ℝ] quartetSymModel.dom) (S : Subalgebra ℝ M)
    (Y : M) (hY : Y ∈ S) (hS : IsClosed (S : Set M))
    (hbase : ∀ b, L (baseEmbed quartetSymModel b) ∈ S)
    (hfix : ∀ a, C (L a) = a)
    (hbimod : ∀ a z b, C (L a * z * L b) = a * C z * b)
    (hfree : ∀ z, ReducedWord L C quartetSymModel.E S z → C z = 0)
    (hcenter : ∀ g : B,
      ‖g‖ < Quartet.semicircleCauchy β₆ (2 * β₆ + 1) →
      quartetSymModel.E (C (centeredResolvent
        (Y - L (baseEmbed quartetSymModel (baseRTransform (avgCumulant β₆) g)))
        (L (baseEmbed quartetSymModel g)))) = 0)
    (j : ℕ) (hj : 1 ≤ j) :
    6 * quartetTau (quartetSymModel.E (C ((L ⟨quartetSymModel.A, quartetSymModel.memA⟩ +
        L quartetSymModel.projection * Y * L quartetSymModel.projection) ^ j))) =
      QuartetFreeMoments.quartetFreeMoment j := by
  let P0 : quartetSymModel.dom := quartetSymModel.projection
  let A0 : quartetSymModel.dom := ⟨quartetSymModel.A, quartetSymModel.memA⟩
  let PM : M := L P0
  let T : M := L A0 + PM * Y * PM
  have hP0_sq : P0 * P0 = P0 := Subtype.ext quartetSymModel.proj
  have hPM_sq : PM * PM = PM := by
    dsimp only [PM]
    rw [← map_mul, hP0_sq]
  have hPM_T : PM * T = T := by
    dsimp only [T, PM]
    rw [mul_add, ← map_mul, show P0 * A0 = A0 from Subtype.ext quartetSymModel.leftA,
      ← mul_assoc, ← mul_assoc, hPM_sq]
  have hT_PM : T * PM = T := by
    dsimp only [T, PM]
    rw [add_mul, ← map_mul, show A0 * P0 = A0 from Subtype.ext quartetSymModel.rightA,
      mul_assoc (PM * Y), hPM_sq]
  have hβ : 0 < β₆ := by norm_num [Quartet.qParamBeta, Quartet.qParamB]
  let φ : M →L[ℝ] ℝ := (quartetTau.comp quartetSymModel.E).comp C
  have hres_ev := amalgModel_cornerResolvent_eventually_eq quartetSymModel hβ L hL C S Y hY hS
    hbase hfix hbimod hfree hcenter
  have hev_eq : ∀ᶠ w : ℝ in atTop,
      (∑' k : ℕ, (6 * quartetTau (quartetSymModel.E (C (cornerPowAmb PM T k)))) * w⁻¹ ^ (k + 1)) =
        ∑' k : ℕ, QuartetFreeMoments.quartetFreeMoment k * w⁻¹ ^ (k + 1) := by
    filter_upwards [QuartetFreeMoments.quartetSymTrace_ncResolvent_eq_tsum_pow,
      quartetSymIncl_ncResolvent_eventually, hres_ev,
      eventually_gt_atTop (‖T‖ + 1)] with w hq_eq hincl hC_eq hw
    have hwT : ‖T‖ < w := by linarith
    obtain ⟨_, hHasSum⟩ := hasSum_cornerInverse_amb hPM_sq hPM_T hT_PM hwT
    have htr_has := (hHasSum.map φ φ.continuous).mul_left 6
    have htr_lhs :
        (∑' k : ℕ,
            (6 * quartetTau (quartetSymModel.E (C (cornerPowAmb PM T k)))) * w⁻¹ ^ (k + 1)) =
          6 * quartetTau (quartetSymModel.E
            (C (PM * Ring.inverse (w • PM - T + (1 - PM)) * PM))) := by
      refine (htr_has.congr_fun fun k => ?_).tsum_eq
      change 6 * φ (cornerPowAmb PM T k) * w⁻¹ ^ (k + 1) =
        6 * φ (w⁻¹ ^ (k + 1) • cornerPowAmb PM T k)
      rw [φ.map_smul, smul_eq_mul]
      ring
    rw [htr_lhs]
    have hC_eq' : C (PM * Ring.inverse (w • PM - T + (1 - PM)) * PM) =
        ncResolvent (avgCumulant β₆) (baseEmbed quartetSymModel) quartetSymModel.E
          (quartetSymModel.cornerInverse w 0) := hC_eq
    rw [hC_eq', ← quartetSymDom_trace_eq, hincl]
    exact hq_eq
  obtain ⟨t₂, ht₂, hb_sum⟩ := summable_abs_quartetFreeMoment
  let t₁ : ℝ := (2 * (‖T‖ + 1))⁻¹
  have ht₁ : 0 < t₁ := by dsimp only [t₁]; positivity
  let t₀ : ℝ := min t₁ t₂
  have ht₀ : 0 < t₀ := lt_min ht₁ ht₂
  have ha_sum : Summable fun k : ℕ =>
      |6 * quartetTau (quartetSymModel.E (C (cornerPowAmb PM T k)))| * t₀ ^ k := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
      ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (6 * ‖φ‖ * ‖PM‖))
    have h1 : |6 * quartetTau (quartetSymModel.E (C (cornerPowAmb PM T k)))| ≤
        6 * ‖φ‖ * (‖PM‖ * ‖T‖ ^ k) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      calc |quartetTau (quartetSymModel.E (C (cornerPowAmb PM T k)))|
          = ‖φ (cornerPowAmb PM T k)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖φ‖ * ‖cornerPowAmb PM T k‖ := φ.le_opNorm _
        _ ≤ ‖φ‖ * (‖PM‖ * ‖T‖ ^ k) :=
            mul_le_mul_of_nonneg_left (norm_cornerPowAmb_le PM T k) (norm_nonneg φ)
    have hT_t0 : ‖T‖ * t₀ ≤ 1 / 2 := by
      calc ‖T‖ * t₀ ≤ ‖T‖ * t₁ := mul_le_mul_of_nonneg_left (min_le_left _ _) (norm_nonneg _)
        _ ≤ (‖T‖ + 1) * (2 * (‖T‖ + 1))⁻¹ :=
            mul_le_mul_of_nonneg_right (by linarith) ht₁.le
        _ = 1 / 2 := by field_simp [show ‖T‖ + 1 ≠ 0 by positivity]
    calc |6 * quartetTau (quartetSymModel.E (C (cornerPowAmb PM T k)))| * t₀ ^ k
        ≤ 6 * ‖φ‖ * (‖PM‖ * ‖T‖ ^ k) * t₀ ^ k :=
          mul_le_mul_of_nonneg_right h1 (pow_nonneg ht₀.le k)
      _ = 6 * ‖φ‖ * ‖PM‖ * (‖T‖ * t₀) ^ k := by rw [mul_pow]; ring
      _ ≤ 6 * ‖φ‖ * ‖PM‖ * (1 / 2 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) hT_t0 k) (by positivity)
  have hb_sum' : Summable fun k : ℕ => |QuartetFreeMoments.quartetFreeMoment k| * t₀ ^ k :=
    Summable.of_nonneg_of_le (fun _ => by positivity) (fun k =>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht₀.le (min_le_right _ _) k) (abs_nonneg _))
      hb_sum
  have hall := eq_of_tsum_inv_pow_eventually_eq ht₀ ha_sum hb_sum' hev_eq
  have hj_eq := hall j
  rwa [cornerPowAmb_eq_pow hPM_T j hj] at hj_eq

/-- Closed base subalgebra `{T ∈ quartetSymModel.dom | baseEmbed (quartetSymModel.E T) = T}`. -/
def quartetSymBaseSubalg : Subalgebra ℝ quartetSymModel.dom where
  carrier := {T : quartetSymModel.dom | baseEmbed quartetSymModel (quartetSymModel.E T) = T}
  mul_mem' {T U} hT hU := by
    change baseEmbed quartetSymModel (quartetSymModel.E (T * U)) = T * U
    have hT' : baseEmbed quartetSymModel (quartetSymModel.E T) = T := hT
    have hU' : baseEmbed quartetSymModel (quartetSymModel.E U) = U := hU
    have hTU : T * U =
        baseEmbed quartetSymModel (quartetSymModel.E T * quartetSymModel.E U) := by
      have h1 : T * U = baseEmbed quartetSymModel (quartetSymModel.E T) *
          baseEmbed quartetSymModel (quartetSymModel.E U) := by rw [hT', hU']
      exact h1.trans (Subtype.ext (map_mul quartetMulBase _ _).symm)
    rw [hTU, baseEmbed_retract]
  one_mem' := by
    change baseEmbed quartetSymModel (quartetSymModel.E 1) = 1
    rw [quartetSymModel.unital]
    exact Subtype.ext (map_one quartetMulBase)
  add_mem' {T U} hT hU := by
    change baseEmbed quartetSymModel (quartetSymModel.E (T + U)) = T + U
    have hT' : baseEmbed quartetSymModel (quartetSymModel.E T) = T := hT
    have hU' : baseEmbed quartetSymModel (quartetSymModel.E U) = U := hU
    rw [quartetSymModel.E.map_add, (baseEmbed quartetSymModel).map_add, hT', hU']
  zero_mem' := by
    change baseEmbed quartetSymModel (quartetSymModel.E 0) = 0
    rw [quartetSymModel.E.map_zero, (baseEmbed quartetSymModel).map_zero]
  algebraMap_mem' r := by
    change baseEmbed quartetSymModel (quartetSymModel.E (algebraMap ℝ quartetSymModel.dom r)) =
      algebraMap ℝ quartetSymModel.dom r
    rw [Algebra.algebraMap_eq_smul_one, quartetSymModel.E.map_smul,
      (baseEmbed quartetSymModel).map_smul, quartetSymModel.unital]
    exact congrArg (r • ·) (Subtype.ext (map_one quartetMulBase))

theorem quartetSymBaseSubalg_closed :
    IsClosed (quartetSymBaseSubalg : Set quartetSymModel.dom) :=
  isClosed_eq ((baseEmbed quartetSymModel).continuous.comp quartetSymModel.E.continuous)
    continuous_id

private lemma reducedWord_eq_zero_of_all_centered_zero
    {R M : Type*} [NormedRing R] [NormedAlgebra ℝ R] [NormedRing M] [NormedAlgebra ℝ M]
    {L : R →ₐ[ℝ] M} {C : M →L[ℝ] R} {E : R →L[ℝ] B} {S : Subalgebra ℝ M}
    (hS0 : ∀ x ∈ S, E (C x) = 0 → x = 0) :
    ∀ z, ReducedWord L C E S z → z = 0 := by
  intro z hz
  cases hz with
  | single hx hc => exact hS0 _ hx hc
  | step hx hc _ _ => rw [hS0 _ hx hc, zero_mul, zero_mul]

private lemma baseEmbed_sym_zero : baseEmbed quartetSymModel 0 = 0 :=
  Subtype.ext (map_zero quartetMulBase)

private lemma quartetSymE_zero : quartetSymModel.E 0 = 0 := by
  have h00 : (0 : quartetSymModel.dom) + 0 = 0 := Subtype.ext (add_zero _)
  have hadd : quartetSymModel.E ((0 : quartetSymModel.dom) + 0) =
      quartetSymModel.E 0 + quartetSymModel.E 0 :=
    quartetSymModel.E.toLinearMap.map_add' 0 0
  rw [h00] at hadd
  exact (add_left_cancel (a := quartetSymModel.E 0) (by rw [add_zero]; exact hadd)).symm

/-- Partial consistency witness at `Y = 0` : the symmetric deterministic algebra
`quartetSymModel.dom`, its tracial state `quartetTau ∘ quartetSymModel.E`, and the bimodule /
reduced-word / centering axioms are simultaneously realized on `M = quartetSymModel.dom` with
`Y = 0` (vanishing `R`-transform shift). Constructing a tracial amalgamated free product model
with nonzero Mellin variable `Y ≠ 0` matching the `avgCumulant β₆` `R`-transform shift remains
open. -/
theorem exists_tracial_symAmalgModel_zero :
    ∃ (L : quartetSymModel.dom →ₐ[ℝ] quartetSymModel.dom)
      (C : quartetSymModel.dom →L[ℝ] quartetSymModel.dom)
      (S : Subalgebra ℝ quartetSymModel.dom) (Y : quartetSymModel.dom),
      Continuous L ∧ Y ∈ S ∧ IsClosed (S : Set quartetSymModel.dom) ∧
      (∀ b, L (baseEmbed quartetSymModel b) ∈ S) ∧
      (∀ a, C (L a) = a) ∧
      (∀ a z b, C (L a * z * L b) = a * C z * b) ∧
      (∀ z, ReducedWord L C quartetSymModel.E S z → C z = 0) ∧
      (∀ x y : quartetSymModel.dom,
        quartetTau (quartetSymModel.E (C (x * y))) =
          quartetTau (quartetSymModel.E (C (y * x)))) ∧
      (∀ g : B,
        quartetSymModel.E (C (centeredResolvent Y (L (baseEmbed quartetSymModel g)))) = 0) := by
  refine ⟨AlgHom.id ℝ quartetSymModel.dom, ContinuousLinearMap.id ℝ quartetSymModel.dom,
    quartetSymBaseSubalg, 0, continuous_id, quartetSymBaseSubalg.zero_mem,
    quartetSymBaseSubalg_closed, ?_, fun _ => rfl, fun _ _ _ => rfl, ?_,
    quartetSymDom_tau_E_tracial, ?_⟩
  · intro b
    change baseEmbed quartetSymModel (quartetSymModel.E (baseEmbed quartetSymModel b)) =
      baseEmbed quartetSymModel b
    rw [baseEmbed_retract]
  · intro z hz
    exact reducedWord_eq_zero_of_all_centered_zero
      (fun x hx hc => by
        have hx' : baseEmbed quartetSymModel (quartetSymModel.E x) = x := hx
        have hc' : quartetSymModel.E x = 0 := hc
        rw [← hx', hc', baseEmbed_sym_zero])
      z hz
  · intro g
    have hcr : centeredResolvent (0 : quartetSymModel.dom)
        (AlgHom.id ℝ quartetSymModel.dom (baseEmbed quartetSymModel g)) = 0 := by
      rw [centeredResolvent, mul_zero]
    rw [hcr, ContinuousLinearMap.id_apply, quartetSymE_zero]

/-- Explicit deterministic generator scaling `c_A(b) = 3 (1 - b) / 4` (`paper.tex:1263`),
relating `A = c_A(b) • (P T_2(s) P)` to the unscaled basis element `detWordPT2P`. -/
def row5ScaleA (b : ℝ) : ℝ := 3 * (1 - b) / 4

/-- Explicit Mellin generator scaling `c_Y(b) = 3 b / 2` (`paper.tex:1263, 1308-1310`), relating
`Y = c_Y(b) • Φ_{1,0}` (where `Φ_{1,0} = (h₀ + h₁) / 4 = h / 2`, so
`c_Y(b) • Φ_{1,0} = (3 b / 4) h = 2 β • Φ_{1,0}`) to the unscaled basis element `melWordPhi10`. -/
def row5ScaleY (b : ℝ) : ℝ := 3 * b / 2

theorem abs_row5ScaleA_qParamB_le_one : |row5ScaleA (Quartet.qParamB : ℝ)| ≤ 1 := by
  norm_num [row5ScaleA, Quartet.qParamB]

theorem abs_row5ScaleY_qParamB_le_one : |row5ScaleY (Quartet.qParamB : ℝ)| ≤ 1 := by
  norm_num [row5ScaleY, Quartet.qParamB]

/-- Unscaled deterministic corner operator `P T_2(s) P` inside `quartetSymModel.dom`. -/
def quartetSymPT2P : quartetSymModel.dom :=
  quartetSymModel.projection * baseEmbed quartetSymModel baseT₂ * quartetSymModel.projection

theorem quartetSymPT2P_left : quartetSymModel.projection * quartetSymPT2P = quartetSymPT2P := by
  unfold quartetSymPT2P
  rw [← mul_assoc, ← mul_assoc]
  exact congrArg (· * baseEmbed quartetSymModel baseT₂ * quartetSymModel.projection)
    (Subtype.ext quartetSymModel.proj)

theorem quartetSymPT2P_right : quartetSymPT2P * quartetSymModel.projection = quartetSymPT2P := by
  unfold quartetSymPT2P
  rw [mul_assoc]
  exact congrArg (quartetSymModel.projection * baseEmbed quartetSymModel baseT₂ * ·)
    (Subtype.ext quartetSymModel.proj)

/-- Exact `paper.tex:1260-1263` generator scaling identity in `quartetSymModel.dom`:
`(3 (1 - b) / 4) • (P T_2(s) P) = quartetA`. -/
theorem row5ScaleA_smul_quartetSymPT2P :
    row5ScaleA (Quartet.qParamB : ℝ) • quartetSymPT2P =
      ⟨quartetSymModel.A, quartetSymModel.memA⟩ := by
  apply Subtype.ext
  change (3 * (1 - (Quartet.qParamB : ℝ)) / 4) •
      (quartetP * quartetMulBase baseT₂ * quartetP) = quartetA
  rw [quartet_compression, smul_smul, quartetA]
  congr 1
  ring

/-- Average of the six pair-functional-calculus operators `pairAt i u` on `TreeH`. -/
def quartetPairAvg (u : B) :
    Paley.Tree.Realization.TreeH →L[ℝ] Paley.Tree.Realization.TreeH :=
  (1 / 6 : ℝ) • ∑ i : Fin 6, pairAt i u

theorem quartetPairAvg_mem (u : B) : quartetPairAvg u ∈ reducedTreeAlg :=
  reducedTreeAlg.smul_mem (reducedTreeAlg.sum_mem fun _ _ => pairFuncCalc_mem _ _ _ u) _

/-- Exact lift identity for `P u(s) P` on `QuartetH`: compressing `quartetMulBase u` by `quartetP`
lifts the six-pair average `quartetPairAvg u` on `TreeH`. -/
theorem quartetP_mul_quartetMulBase_mul_quartetP (u : B) :
    quartetP * quartetMulBase u * quartetP = quartetLift (quartetPairAvg u) := by
  refine ContinuousLinearMap.ext fun x => lp.ext <| funext fun k => ?_
  change quartetP (quartetMulBase u (quartetP x)) k = quartetLift (quartetPairAvg u) x k
  rw [quartetP_apply, quartetLift_apply]
  have h1 : ∀ i : Fin 6, quartetMulBase u (quartetP x) i = pairAt i u (quartetMean x) := fun i => by
    rw [quartetMulBase_apply, quartetP, quartetLift_apply, one_apply_eq_self]
  simp_rw [h1]
  rw [quartetPairAvg, _root_.smul_apply, _root_.sum_apply]

/-- Multi-`P` deterministic word lift on `QuartetH`: any alternating chain
`P * u₁(s) * P * ... * u_k(s) * P` equals `quartetLift` of the product of pair averages
`quartetPairAvg u_i`. -/
def quartetSymChain : List B → quartetSymModel.dom
  | [] => quartetSymModel.projection
  | u :: rest =>
      quartetSymModel.projection * baseEmbed quartetSymModel u * quartetSymChain rest

/-- Product of pair averages on `TreeH` matching `quartetSymChain`. -/
def quartetPairAvgProd :
    List B → (Paley.Tree.Realization.TreeH →L[ℝ] Paley.Tree.Realization.TreeH)
  | [] => 1
  | u :: rest => quartetPairAvg u * quartetPairAvgProd rest

theorem quartetPairAvgProd_mem (l : List B) : quartetPairAvgProd l ∈ reducedTreeAlg := by
  induction l with
  | nil => exact reducedTreeAlg.one_mem
  | cons u rest ih => exact reducedTreeAlg.mul_mem (quartetPairAvg_mem u) ih

theorem quartetSymChain_val (l : List B) :
    (quartetSymChain l).val = quartetLift (quartetPairAvgProd l) := by
  induction l with
  | nil => rfl
  | cons u rest ih =>
    have hmul : quartetP * quartetMulBase u * quartetLift (quartetPairAvgProd rest) =
        (quartetP * quartetMulBase u * quartetP) * quartetLift (quartetPairAvgProd rest) := by
      have hp : quartetP * quartetLift (quartetPairAvgProd rest) =
          quartetLift (quartetPairAvgProd rest) := by
        rw [quartetP, lift_mul, one_mul]
      rw [mul_assoc (quartetP * quartetMulBase u) quartetP (quartetLift (quartetPairAvgProd rest)),
        hp]
    change quartetP * quartetMulBase u * (quartetSymChain rest).val = _
    rw [ih, hmul, quartetP_mul_quartetMulBase_mul_quartetP, lift_mul]
    rfl

/-- Concrete deterministic conditional expectation of any multi-`P` chain
`P u₁(s) P ... u_k(s) P` in `quartetSymModel`, reducing it to `(1/6) • spineExpect` of the
tree operator product `quartetPairAvgProd l`. -/
theorem quartetSym_multi_P_lift (l : List B) :
    quartetSymModel.E (quartetSymChain l) =
      (1 / 6 : ℝ) • spineExpect ⟨quartetPairAvgProd l, quartetPairAvgProd_mem l⟩ := by
  have hb : block00 ⟨(quartetSymChain l).val, (quartetSymChain l).property.1⟩ =
      (1 / 6 : ℝ) • (⟨quartetPairAvgProd l, quartetPairAvgProd_mem l⟩ : reducedTreeAlg) := by
    apply Subtype.ext
    rw [block00_val, quartetSymChain_val, quartetBlock_lift]
    rfl
  change spineExpect (block00 ⟨(quartetSymChain l).val, (quartetSymChain l).property.1⟩) = _
  rw [hb, map_smul]

/-- Concrete deterministic conditional expectation of `P`: `E(P) = 1/6`. -/
theorem quartetSymE_projection :
    quartetSymModel.E quartetSymModel.projection = (1 / 6 : ℝ) • (1 : B) := by
  ext i
  change quartetSymModel.E ⟨quartetSymModel.P, quartetSymModel.memP⟩ i = (1 / 6 : ℝ) * 1
  rw [quartetSymModel.mass i, mul_one]

private lemma pairAt_mem (i : Fin 6) (u : B) : pairAt i u ∈ reducedTreeAlg :=
  pairFuncCalc_mem _ _ _ u

/-- Concrete deterministic conditional expectation of `P u(s) P` for every `u ∈ C([-1, 1])`. -/
theorem quartetSymE_P_base_P (u : B) :
    quartetSymModel.E (quartetSymModel.projection * baseEmbed quartetSymModel u *
        quartetSymModel.projection) =
      (1 / 36 : ℝ) • ∑ i : Fin 6, spineExpect ⟨pairAt i u, pairFuncCalc_mem _ _ _ u⟩ := by
  have hb : block00 ⟨quartetP * quartetMulBase u * quartetP,
      quartetDom.mul_mem (quartetDom.mul_mem quartetP_mem (quartetMulBase_mem u)) quartetP_mem⟩ =
      (1 / 36 : ℝ) • ∑ i : Fin 6, (⟨pairAt i u, pairAt_mem i u⟩ : reducedTreeAlg) := by
    apply Subtype.ext
    change quartetBlock 0 0 (quartetP * quartetMulBase u * quartetP) =
      reducedTreeAlg.val.toLinearMap ((1 / 36 : ℝ) • ∑ i : Fin 6,
        (⟨pairAt i u, pairAt_mem i u⟩ : reducedTreeAlg))
    rw [quartetP_mul_quartetMulBase_mul_quartetP, quartetBlock_lift, quartetPairAvg,
      smul_smul, show (1 / 6 : ℝ) * (1 / 6) = 1 / 36 by norm_num,
      map_smul, map_sum]
    rfl
  change spineExpect (block00 ⟨quartetP * quartetMulBase u * quartetP,
      quartetDom.mul_mem (quartetDom.mul_mem quartetP_mem (quartetMulBase_mem u))
        quartetP_mem⟩) = _
  rw [hb]
  exact (spineExpect.toLinearMap.map_smul' (1 / 36 : ℝ)
      (∑ i : Fin 6, (⟨pairAt i u, pairAt_mem i u⟩ : reducedTreeAlg))).trans
    (congrArg ((1 / 36 : ℝ) • ·) (map_sum spineExpect.toLinearMap _ _))

private lemma spineExpect_S (c : Fin 4) :
    spineExpect ⟨Paley.Tree.Realization.S c, S_mem_reduced c⟩ =
      if c = 0 ∨ c = 1 then chebT 1 else 0 := by
  let w : Paley.Tree.FreeFourInv := ⟨[c], rfl⟩
  have hS : (⟨Paley.Tree.Realization.S c, S_mem_reduced c⟩ : reducedTreeAlg) =
      ⟨Paley.Tree.Realization.stringOp w.val, string_mem w.val⟩ := by
    apply Subtype.ext
    change Paley.Tree.Realization.S c = Paley.Tree.Realization.S c * 1
    rw [mul_one]
  rw [hS, spineExpect_word w]
  unfold wordSymbol
  fin_cases c
  · change (if (⟨[0], rfl⟩ : Paley.Tree.FreeFourInv) = ⟨[0], rfl⟩ ∨
        (⟨[0], rfl⟩ : Paley.Tree.FreeFourInv) = ⟨[1], rfl⟩ then chebT 1 else 0) =
        if (0 : Fin 4) = 0 ∨ (0 : Fin 4) = 1 then chebT 1 else 0
    rw [ite_eq_left (Or.inl rfl), ite_eq_left (Or.inl rfl)]
  · change (if (⟨[1], rfl⟩ : Paley.Tree.FreeFourInv) = ⟨[0], rfl⟩ ∨
        (⟨[1], rfl⟩ : Paley.Tree.FreeFourInv) = ⟨[1], rfl⟩ then chebT 1 else 0) =
        if (1 : Fin 4) = 0 ∨ (1 : Fin 4) = 1 then chebT 1 else 0
    rw [ite_eq_left (Or.inr rfl), ite_eq_left (Or.inr rfl)]
  · change (if (⟨[2], rfl⟩ : Paley.Tree.FreeFourInv) = ⟨[0], rfl⟩ ∨
        (⟨[2], rfl⟩ : Paley.Tree.FreeFourInv) = ⟨[1], rfl⟩ then chebT 1 else 0) =
        if (2 : Fin 4) = 0 ∨ (2 : Fin 4) = 1 then chebT 1 else 0
    rw [ite_eq_right (by rintro (h | h) <;> cases congrArg Subtype.val h),
      ite_eq_right (by decide)]
  · change (if (⟨[3], rfl⟩ : Paley.Tree.FreeFourInv) = ⟨[0], rfl⟩ ∨
        (⟨[3], rfl⟩ : Paley.Tree.FreeFourInv) = ⟨[1], rfl⟩ then chebT 1 else 0) =
        if (3 : Fin 4) = 0 ∨ (3 : Fin 4) = 1 then chebT 1 else 0
    rw [ite_eq_right (by rintro (h | h) <;> cases congrArg Subtype.val h),
      ite_eq_right (by decide)]

private lemma pairFuncCalc_chebT_eq_half_stringOp {a b : Fin 4} (hab : a ≠ b)
    {n : ℕ} (hn : 1 ≤ n) :
    pairFuncCalc a b hab (chebT n) =
      (1 / 2 : ℝ) • (Paley.Tree.Realization.stringOp (Paley.Tree.altWordList a b n) +
        Paley.Tree.Realization.stringOp (Paley.Tree.altWordList b a n)) := by
  refine ContinuousLinearMap.ext fun x => lp.ext <| funext fun w => ?_
  rw [pairFuncCalc_chebT, Paley.Tree.chebPairOp_eq_half_alt a b n hn,
    _root_.smul_apply, _root_.add_apply, lp.coeFn_smul, lp.coeFn_add,
    Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    Paley.Tree.Realization.stringOp_apply, Paley.Tree.Realization.stringOp_apply]
  change (x (Paley.Tree.rightMulList w (Paley.Tree.altWordList a b n)) +
      x (Paley.Tree.rightMulList w (Paley.Tree.altWordList b a n))) / 2 = _
  ring

private lemma wordSymbol_altWord_eq_zero {a b : Fin 4} (hab : a ≠ b) (m : ℕ)
    (hnot : ¬ ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0))) :
    wordSymbol (Paley.Tree.altWord hab (m + 2)) = 0 := by
  unfold wordSymbol
  have hlen : (Paley.Tree.altWord hab (m + 2)).val.length = m + 2 :=
    Paley.Tree.altWordList_length a b (m + 2)
  rw [hlen, ite_eq_right]
  rintro (h0 | h1)
  · have hv := congrArg Subtype.val h0
    simp only [Paley.Tree.altWord, Paley.Tree.altWordList, List.cons.injEq] at hv
    exact hnot (Or.inl ⟨hv.1, hv.2.1⟩)
  · have hv := congrArg Subtype.val h1
    simp only [Paley.Tree.altWord, Paley.Tree.altWordList, List.cons.injEq] at hv
    exact hnot (Or.inr ⟨hv.1, hv.2.1⟩)

/-- Concrete deterministic conditional-expectation word rule on `quartetSymModel` for
`P T_n(s) P` (`paper.tex:1229-1241`):
* `n = 0`: `E(P T_0(s) P) = (1 / 6) T_0(s)`,
* `n = 1`: `E(P T_1(s) P) = (1 / 12) T_1(s)`,
* `n ≥ 2`: `E(P T_n(s) P) = (1 / 36) T_n(s)`. -/
theorem quartetSymE_P_chebT_P (n : ℕ) :
    quartetSymModel.E (quartetSymModel.projection *
        baseEmbed quartetSymModel (chebT n) * quartetSymModel.projection) =
      (if n = 0 then (1 / 6 : ℝ) else if n = 1 then (1 / 12 : ℝ) else (1 / 36 : ℝ)) •
        chebT n := by
  rw [quartetSymE_P_base_P]
  match n with
  | 0 =>
    rw [ite_eq_left rfl]
    have hterm : ∀ i : Fin 6,
        spineExpect ⟨pairAt i (chebT 0), pairFuncCalc_mem _ _ _ (chebT 0)⟩ = chebT 0 := fun i => by
      have h1 : (⟨pairAt i (chebT 0), pairFuncCalc_mem _ _ _ (chebT 0)⟩ : reducedTreeAlg) = 1 :=
        Subtype.ext (map_one (pairAt i))
      rw [h1, spineExpect_one]
      rfl
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul]
    congr 1
    norm_num
  | 1 =>
    rw [ite_eq_right (by decide), ite_eq_left rfl]
    have hsum : ∑ i : Fin 6,
        spineExpect ⟨pairAt i (chebT 1), pairFuncCalc_mem _ _ _ (chebT 1)⟩ =
        (3 : ℝ) • chebT 1 := by
      let f : Fin 6 → B := fun i =>
        spineExpect ⟨pairAt i (chebT 1), pairFuncCalc_mem _ _ _ (chebT 1)⟩
      have hf : ∀ i : Fin 6,
          f i = (1 / 2 : ℝ) •
            ((if (pairOf i).1 = 0 ∨ (pairOf i).1 = 1 then chebT 1 else 0) +
              (if (pairOf i).2 = 0 ∨ (pairOf i).2 = 1 then chebT 1 else 0)) := fun i => by
        have h1 : (⟨pairAt i (chebT 1), pairFuncCalc_mem _ _ _ (chebT 1)⟩ : reducedTreeAlg) =
            (1 / 2 : ℝ) • (⟨Paley.Tree.Realization.S (pairOf i).1, S_mem_reduced _⟩ +
              ⟨Paley.Tree.Realization.S (pairOf i).2, S_mem_reduced _⟩) := by
          apply Subtype.ext
          exact pairFuncCalc_coord (pairOf i).1 (pairOf i).2 (pairOf_ne i)
        change spineExpect ⟨pairAt i (chebT 1), pairFuncCalc_mem _ _ _ (chebT 1)⟩ = _
        rw [h1, map_smul, map_add, spineExpect_S, spineExpect_S]
      have h0 : f 0 = chebT 1 := by rw [hf 0]; simp [pairOf]; module
      have h1 : f 1 = (1 / 2 : ℝ) • chebT 1 := by rw [hf 1]; simp [pairOf]
      have h2 : f 2 = (1 / 2 : ℝ) • chebT 1 := by rw [hf 2]; simp [pairOf]
      have h3 : f 3 = (1 / 2 : ℝ) • chebT 1 := by rw [hf 3]; simp [pairOf]
      have h4 : f 4 = (1 / 2 : ℝ) • chebT 1 := by rw [hf 4]; simp [pairOf]
      have h5 : f 5 = 0 := by rw [hf 5]; simp [pairOf]
      change ∑ i : Fin 6, f i = (3 : ℝ) • chebT 1
      have huniv : (Finset.univ : Finset (Fin 6)) = {0, 1, 2, 3, 4, 5} := by decide
      rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton, h0, h1, h2, h3, h4, h5]
      module
    rw [hsum, smul_smul]
    congr 1
    norm_num
  | m + 2 =>
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have hsum : ∑ i : Fin 6,
        spineExpect ⟨pairAt i (chebT (m + 2)), pairFuncCalc_mem _ _ _ (chebT (m + 2))⟩ =
        chebT (m + 2) := by
      rw [Finset.sum_eq_single (0 : Fin 6)]
      · exact spineExpect_pairFuncCalc (chebT (m + 2))
      · intro i _ hi
        have hsplit : (⟨pairAt i (chebT (m + 2)),
            pairFuncCalc_mem _ _ _ (chebT (m + 2))⟩ : reducedTreeAlg) =
            (1 / 2 : ℝ) •
              (⟨Paley.Tree.Realization.stringOp
                  (Paley.Tree.altWord (pairOf_ne i) (m + 2)).val,
                  string_mem _⟩ +
                ⟨Paley.Tree.Realization.stringOp
                  (Paley.Tree.altWord (pairOf_ne i).symm (m + 2)).val,
                  string_mem _⟩) :=
          Subtype.ext (pairFuncCalc_chebT_eq_half_stringOp (pairOf_ne i) (by omega))
        rw [hsplit, map_smul, map_add, spineExpect_word, spineExpect_word]
        have hnot1 : ¬ (((pairOf i).1 = 0 ∧ (pairOf i).2 = 1) ∨
            ((pairOf i).1 = 1 ∧ (pairOf i).2 = 0)) := by
          fin_cases i
          · exact absurd rfl hi
          · decide
          · decide
          · decide
          · decide
          · decide
        have hnot2 : ¬ (((pairOf i).2 = 0 ∧ (pairOf i).1 = 1) ∨
            ((pairOf i).2 = 1 ∧ (pairOf i).1 = 0)) := by
          fin_cases i
          · exact absurd rfl hi
          · decide
          · decide
          · decide
          · decide
          · decide
        rw [wordSymbol_altWord_eq_zero (pairOf_ne i) m hnot1,
          wordSymbol_altWord_eq_zero (pairOf_ne i).symm m hnot2, add_zero, smul_zero]
      · intro h; exact absurd (Finset.mem_univ (0 : Fin 6)) h
    rw [hsum]

/-- Bimodule-lifted deterministic expectation rule on `quartetSymModel` for
`T_{j₀}(s) * P * T_n(s) * P * T_{j₂}(s)`. -/
theorem quartetSymE_chebT_P_chebT_P_chebT (j₀ n j₂ : ℕ) :
    quartetSymModel.E (baseEmbed quartetSymModel (chebT j₀) *
        (quartetSymModel.projection * baseEmbed quartetSymModel (chebT n) *
          quartetSymModel.projection) *
        baseEmbed quartetSymModel (chebT j₂)) =
      (if n = 0 then (1 / 6 : ℝ) else if n = 1 then (1 / 12 : ℝ) else (1 / 36 : ℝ)) •
        (chebT j₀ * chebT n * chebT j₂) := by
  have hbi := quartetSymModel.bimodule (chebT j₀)
    (quartetSymModel.projection * baseEmbed quartetSymModel (chebT n) *
      quartetSymModel.projection) (chebT j₂)
  change quartetSymModel.E (baseEmbed quartetSymModel (chebT j₀) * _ *
      baseEmbed quartetSymModel (chebT j₂)) = _ at hbi
  rw [hbi, quartetSymE_P_chebT_P n, mul_smul_comm, smul_mul_assoc]

theorem quartetSymE_PT2P :
    quartetSymModel.E quartetSymPT2P = (1 / 36 : ℝ) • baseT₂ := by
  have h := quartetSymE_P_chebT_P 2
  rw [ite_eq_right (by decide), ite_eq_right (by decide), chebT_two] at h
  exact h

theorem quartetSymE_A :
    quartetSymModel.E ⟨quartetSymModel.A, quartetSymModel.memA⟩ =
      ((1 - (Quartet.qParamB : ℝ)) / 48 : ℝ) • baseT₂ := by
  rw [← row5ScaleA_smul_quartetSymPT2P, map_smul, quartetSymE_PT2P, smul_smul, row5ScaleA]
  congr 1
  ring

theorem quartetTau_chebT_succ (n : ℕ) : quartetTau (chebT (n + 1)) = 0 := by
  have h := spineExpect_coeff 1 (n + 1)
  rw [spineExpect_one, mul_one] at h
  rw [h]
  change (Paley.Tree.Realization.Ω
      (Paley.Tree.altWord (show (0 : Fin 4) ≠ 1 by decide) (n + 1)) +
      Paley.Tree.Realization.Ω
      (Paley.Tree.altWord (show (1 : Fin 4) ≠ 0 by decide) (n + 1))) / 2 = 0
  have hval : ∀ w : Paley.Tree.FreeFourInv, w ≠ Paley.Tree.rootWord →
      Paley.Tree.Realization.Ω w = 0 := fun w hw => by
    rw [← Paley.Tree.Realization.treeBasis_inner, Paley.Tree.Realization.Ω,
      orthonormal_iff_ite.mp Paley.Tree.Realization.treeBasis.orthonormal, ite_eq_right hw]
  have hne0 : Paley.Tree.altWord (show (0 : Fin 4) ≠ 1 by decide) (n + 1) ≠
      Paley.Tree.rootWord := fun he => by
    have hl := congrArg (fun w : Paley.Tree.FreeFourInv => w.val.length) he
    simp [Paley.Tree.altWord, Paley.Tree.altWordList_length, Paley.Tree.rootWord] at hl
  have hne1 : Paley.Tree.altWord (show (1 : Fin 4) ≠ 0 by decide) (n + 1) ≠
      Paley.Tree.rootWord := fun he => by
    have hl := congrArg (fun w : Paley.Tree.FreeFourInv => w.val.length) he
    simp [Paley.Tree.altWord, Paley.Tree.altWordList_length, Paley.Tree.rootWord] at hl
  rw [hval _ hne0, hval _ hne1]
  norm_num

theorem quartetSym_tau_E_A :
    quartetTau (quartetSymModel.E ⟨quartetSymModel.A, quartetSymModel.memA⟩) = 0 := by
  rw [quartetSymE_A, map_smul, ← chebT_two, quartetTau_chebT_succ 1, smul_zero]

end SymmetricQuartetModel

/-! ## Section 2: Uncompressed binary-word expansion (fixing ) -/

section UncompressedWordExpansion

/-- Helper expanding the tail of a binary word in `(A, P * Y * P)` into uncompressed letters
`(gA : .det, gP : .det, gY : .mel)`. When the flag is `false`, `A` stands immediately to the left
(absorbing a leading `P` via `A * P = A`); when `true`, a trailing `P` is still owed on the left. -/
def expandCompressedAux {S : SymbolicAmalgSystem}
    (gA gP : S.Gen .det) (gY : S.Gen .mel) :
    Bool → List Bool → List (Sigma S.Gen)
  | false, [] => []
  | true, [] => [⟨.det, gP⟩]
  | false, false :: rest => ⟨.det, gA⟩ :: expandCompressedAux gA gP gY false rest
  | true, false :: rest => ⟨.det, gA⟩ :: expandCompressedAux gA gP gY false rest
  | false, true :: rest => ⟨.mel, gY⟩ :: expandCompressedAux gA gP gY true rest
  | true, true :: rest => ⟨.det, gP⟩ :: ⟨.mel, gY⟩ :: expandCompressedAux gA gP gY true rest

/-- Expand any binary word `w` in `(A, P * Y * P)` into an uncompressed symbolic word of length
`≤ 2 * w.length + 1` in `(gA : .det, gP : .det, gY : .mel)`, keeping `P` on `.det` and `Y`
uncompressed on `.mel`. -/
def uncompressedQuartetWord {S : SymbolicAmalgSystem}
    (gA gP : S.Gen .det) (gY : S.Gen .mel) : List Bool → List (Sigma S.Gen)
  | [] => []
  | false :: rest => ⟨.det, gA⟩ :: expandCompressedAux gA gP gY false rest
  | true :: rest => ⟨.det, gP⟩ :: ⟨.mel, gY⟩ :: expandCompressedAux gA gP gY true rest

theorem expandCompressedAux_length_le {S : SymbolicAmalgSystem}
    (gA gP : S.Gen .det) (gY : S.Gen .mel) (w : List Bool) :
    (expandCompressedAux gA gP gY false w).length ≤ 2 * w.length ∧
      (expandCompressedAux gA gP gY true w).length ≤ 2 * w.length + 1 := by
  induction w with
  | nil => simp [expandCompressedAux]
  | cons c rest ih =>
    cases c <;> simp only [expandCompressedAux, List.length_cons] <;> omega

theorem uncompressedQuartetWord_length_le {S : SymbolicAmalgSystem}
    (gA gP : S.Gen .det) (gY : S.Gen .mel) (w : List Bool) :
    (uncompressedQuartetWord gA gP gY w).length ≤ 2 * w.length + 1 := by
  cases w with
  | nil => simp [uncompressedQuartetWord]
  | cons c rest =>
    have h := expandCompressedAux_length_le gA gP gY rest
    cases c <;> simp only [uncompressedQuartetWord, List.length_cons] <;> omega

private lemma totalDeg_le_length_mul_of_forall {S : SymbolicAmalgSystem}
    (u : List (Sigma S.Gen)) (D : ℕ) (h : ∀ x ∈ u, S.degG x.1 x.2 ≤ D) :
    totalDeg S u ≤ u.length * D := by
  induction u with
  | nil => simp
  | cons x xs ih =>
    rw [totalDeg_cons, List.length_cons, Nat.add_mul, one_mul]
    have hx := h x (by simp)
    have hxs := ih fun y hy => h y (by simp [hy])
    omega

private lemma mem_expandCompressedAux_deg_le {S : SymbolicAmalgSystem}
    (gA gP : S.Gen .det) (gY : S.Gen .mel) :
    ∀ (b : Bool) (w : List Bool) (x : Sigma S.Gen),
      x ∈ expandCompressedAux gA gP gY b w →
      S.degG x.1 x.2 ≤ max (S.degG .det gA) (max (S.degG .det gP) (S.degG .mel gY))
  | false, [], _, h => by cases h
  | true, [], x, h => by
    simp only [expandCompressedAux, List.mem_singleton] at h
    subst h
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  | false, false :: rest, x, h => by
    simp only [expandCompressedAux, List.mem_cons] at h
    rcases h with rfl | h
    · exact le_max_left _ _
    · exact mem_expandCompressedAux_deg_le gA gP gY false rest x h
  | true, false :: rest, x, h => by
    simp only [expandCompressedAux, List.mem_cons] at h
    rcases h with rfl | h
    · exact le_max_left _ _
    · exact mem_expandCompressedAux_deg_le gA gP gY false rest x h
  | false, true :: rest, x, h => by
    simp only [expandCompressedAux, List.mem_cons] at h
    rcases h with rfl | h
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
    · exact mem_expandCompressedAux_deg_le gA gP gY true rest x h
  | true, true :: rest, x, h => by
    simp only [expandCompressedAux, List.mem_cons] at h
    rcases h with rfl | rfl | h
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
    · exact mem_expandCompressedAux_deg_le gA gP gY true rest x h

theorem uncompressedQuartetWord_totalDeg_le {S : SymbolicAmalgSystem}
    (gA gP : S.Gen .det) (gY : S.Gen .mel) (w : List Bool) :
    totalDeg S (uncompressedQuartetWord gA gP gY w) ≤
      (2 * w.length + 1) * max (S.degG .det gA) (max (S.degG .det gP) (S.degG .mel gY)) := by
  let D := max (S.degG .det gA) (max (S.degG .det gP) (S.degG .mel gY))
  have hall : ∀ x ∈ uncompressedQuartetWord gA gP gY w, S.degG x.1 x.2 ≤ D := by
    intro x hx
    cases w with
    | nil => cases hx
    | cons c rest =>
      cases c with
      | false =>
        simp only [uncompressedQuartetWord, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact le_max_left _ _
        · exact mem_expandCompressedAux_deg_le gA gP gY false rest x hx
      | true =>
        simp only [uncompressedQuartetWord, List.mem_cons] at hx
        rcases hx with rfl | rfl | hx
        · exact le_trans (le_max_left _ _) (le_max_right _ _)
        · exact le_trans (le_max_right _ _) (le_max_right _ _)
        · exact mem_expandCompressedAux_deg_le gA gP gY true rest x hx
  exact (totalDeg_le_length_mul_of_forall _ D hall).trans
    (Nat.mul_le_mul_right D (uncompressedQuartetWord_length_le gA gP gY w))

theorem evalRaw_expandCompressedAux {S : SymbolicAmalgSystem} {R : Type*}
    [Ring R] [Algebra ℝ R] (real : Realization S R)
    (gA gP : S.Gen .det) (gY : S.Gen .mel)
    (hPP : real.evalG .det gP * real.evalG .det gP = real.evalG .det gP)
    (hPA : real.evalG .det gP * real.evalG .det gA = real.evalG .det gA)
    (hAP : real.evalG .det gA * real.evalG .det gP = real.evalG .det gA)
    (w : List Bool) :
    let A := real.evalG .det gA
    let P := real.evalG .det gP
    let Y := real.evalG .mel gY
    (A * evalRaw real (expandCompressedAux gA gP gY false w) =
        A * QuartetWordExpansion.wordProd A (P * Y * P) w) ∧
      (evalRaw real (expandCompressedAux gA gP gY true w) =
        P * QuartetWordExpansion.wordProd A (P * Y * P) w) := by
  let A := real.evalG .det gA
  let P := real.evalG .det gP
  let Y := real.evalG .mel gY
  induction w with
  | nil =>
    simp [expandCompressedAux, evalRaw, QuartetWordExpansion.wordProd]
  | cons c rest ih =>
    rcases ih with ⟨ihF, ihT⟩
    cases c with
    | false =>
      constructor
      · change A * (A * evalRaw real (expandCompressedAux gA gP gY false rest)) =
          A * (A * QuartetWordExpansion.wordProd A (P * Y * P) rest)
        rw [ihF]
      · change A * evalRaw real (expandCompressedAux gA gP gY false rest) =
          P * (A * QuartetWordExpansion.wordProd A (P * Y * P) rest)
        rw [ihF, ← mul_assoc, hPA]
    | true =>
      constructor
      · change A * (Y * evalRaw real (expandCompressedAux gA gP gY true rest)) =
          A * (P * Y * P * QuartetWordExpansion.wordProd A (P * Y * P) rest)
        rw [ihT]
        calc A * (Y * (P * QuartetWordExpansion.wordProd A (P * Y * P) rest))
            = (A * P) * (Y * (P * QuartetWordExpansion.wordProd A (P * Y * P) rest)) := by
              rw [hAP]
          _ = A * (P * Y * P * QuartetWordExpansion.wordProd A (P * Y * P) rest) := by
              simp only [mul_assoc]
      · change P * (Y * evalRaw real (expandCompressedAux gA gP gY true rest)) =
          P * (P * Y * P * QuartetWordExpansion.wordProd A (P * Y * P) rest)
        rw [ihT]
        calc P * (Y * (P * QuartetWordExpansion.wordProd A (P * Y * P) rest))
            = (P * P) * (Y * (P * QuartetWordExpansion.wordProd A (P * Y * P) rest)) := by
              rw [hPP]
          _ = P * (P * Y * P * QuartetWordExpansion.wordProd A (P * Y * P) rest) := by
              simp only [mul_assoc]

/-- Exact compressed-word expansion theorem: in any realization with `P^2 = P` and `P A = A P = A`,
evaluating the uncompressed raw word `uncompressedQuartetWord gA gP gY w` reproduces the binary
word product `wordProd A (P * Y * P) w`. -/
theorem evalRaw_uncompressedQuartetWord {S : SymbolicAmalgSystem} {R : Type*}
    [Ring R] [Algebra ℝ R] (real : Realization S R)
    (gA gP : S.Gen .det) (gY : S.Gen .mel)
    (hPP : real.evalG .det gP * real.evalG .det gP = real.evalG .det gP)
    (hPA : real.evalG .det gP * real.evalG .det gA = real.evalG .det gA)
    (hAP : real.evalG .det gA * real.evalG .det gP = real.evalG .det gA)
    (w : List Bool) :
    evalRaw real (uncompressedQuartetWord gA gP gY w) =
      QuartetWordExpansion.wordProd (real.evalG .det gA)
        (real.evalG .det gP * real.evalG .mel gY * real.evalG .det gP) w := by
  let A := real.evalG .det gA
  let P := real.evalG .det gP
  let Y := real.evalG .mel gY
  cases w with
  | nil => rfl
  | cons c rest =>
    have haux := evalRaw_expandCompressedAux real gA gP gY hPP hPA hAP rest
    cases c with
    | false =>
      change A * evalRaw real (expandCompressedAux gA gP gY false rest) =
        A * QuartetWordExpansion.wordProd A (P * Y * P) rest
      exact haux.1
    | true =>
      change P * (Y * evalRaw real (expandCompressedAux gA gP gY true rest)) =
        P * Y * P * QuartetWordExpansion.wordProd A (P * Y * P) rest
      rw [haux.2]
      simp only [mul_assoc]
      rfl

/-- Number of `false` (`A`) letters in a binary word. -/
def countFalse : List Bool → ℕ
  | [] => 0
  | false :: rest => countFalse rest + 1
  | true :: rest => countFalse rest

/-- Number of `true` (`B`) letters in a binary word. -/
def countTrue : List Bool → ℕ
  | [] => 0
  | false :: rest => countTrue rest
  | true :: rest => countTrue rest + 1

theorem countFalse_add_countTrue (w : List Bool) :
    countFalse w + countTrue w = w.length := by
  induction w with
  | nil => rfl
  | cons c rest ih => cases c <;> simp [countFalse, countTrue] <;> omega

/-- Homogeneity of binary word products under scalar rescaling of the two generators. -/
theorem wordProd_smul {R : Type*} [Ring R] [Algebra ℝ R]
    (cA cB : ℝ) (X Y : R) (w : List Bool) :
    QuartetWordExpansion.wordProd (cA • X) (cB • Y) w =
      (cA ^ countFalse w * cB ^ countTrue w) • QuartetWordExpansion.wordProd X Y w := by
  induction w with
  | nil => simp [QuartetWordExpansion.wordProd, countFalse, countTrue]
  | cons c rest ih =>
    cases c with
    | false =>
      change (cA • X) * QuartetWordExpansion.wordProd (cA • X) (cB • Y) rest = _
      rw [ih, smul_mul_assoc, mul_smul_comm, smul_smul]
      congr 1
      simp only [countFalse, countTrue, pow_succ]
      ring
    | true =>
      change (cB • Y) * QuartetWordExpansion.wordProd (cA • X) (cB • Y) rest = _
      rw [ih, smul_mul_assoc, mul_smul_comm, smul_smul]
      congr 1
      simp only [countFalse, countTrue, pow_succ]
      ring

/-- Scaled compressed-word expansion theorem (`paper.tex:1260`): for unscaled basis generators
`(gA, gP, gY)` with `P^2 = P` and `P A = A P = A`, every binary word in
`(cA • A, P * (cY • Y) * P)` equals `(cA ^ countFalse w * cY ^ countTrue w)` times the
uncompressed raw word product `evalRaw real (uncompressedQuartetWord gA gP gY w)`. -/
theorem evalRaw_uncompressedQuartetWord_scaled {S : SymbolicAmalgSystem} {R : Type*}
    [Ring R] [Algebra ℝ R] (real : Realization S R)
    (gA gP : S.Gen .det) (gY : S.Gen .mel) (cA cY : ℝ)
    (hPP : real.evalG .det gP * real.evalG .det gP = real.evalG .det gP)
    (hPA : real.evalG .det gP * real.evalG .det gA = real.evalG .det gA)
    (hAP : real.evalG .det gA * real.evalG .det gP = real.evalG .det gA)
    (w : List Bool) :
    (cA ^ countFalse w * cY ^ countTrue w) •
        evalRaw real (uncompressedQuartetWord gA gP gY w) =
      QuartetWordExpansion.wordProd (cA • real.evalG .det gA)
        (real.evalG .det gP * (cY • real.evalG .mel gY) * real.evalG .det gP) w := by
  rw [evalRaw_uncompressedQuartetWord real gA gP gY hPP hPA hAP w,
    mul_smul_comm cY (real.evalG .det gP) (real.evalG .mel gY),
    smul_mul_assoc cY (real.evalG .det gP * real.evalG .mel gY) (real.evalG .det gP),
    wordProd_smul]

end UncompressedWordExpansion

/-! ## Section 3: Explicit Chebyshev symbolic system (`paper.tex:1306-1314`) and non-vacuity -/

section ChebyshevSymbolicSystem

/-- Absolute difference `|m - n|` on natural numbers. -/
def absDiff (m n : ℕ) : ℕ := (m - n) + (n - m)

theorem absDiff_comm (m n : ℕ) : absDiff m n = absDiff n m := by
  unfold absDiff
  omega

theorem absDiff_le_add (m n : ℕ) : absDiff m n ≤ m + n := by
  unfold absDiff
  omega

private lemma two_X_mul_chebyshevT {n : ℕ} (hn : 1 ≤ n) :
    2 * Polynomial.X * Polynomial.Chebyshev.T ℝ (n : ℤ) =
      Polynomial.Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ) +
        Polynomial.Chebyshev.T ℝ ((n - 1 : ℕ) : ℤ) := by
  cases n with
  | zero => omega
  | succ k =>
    have hrec := Polynomial.Chebyshev.T_add_two ℝ (k : ℤ)
    have h1 : (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
    have h2 : (k : ℤ) + 2 = ((k + 2 : ℕ) : ℤ) := by push_cast; ring
    rw [h1, h2] at hrec
    rw [Nat.add_sub_cancel]
    linear_combination -hrec

private lemma chebyshevT_mul_eq_of_le :
    ∀ m n : ℕ, m ≤ n →
      2 * Polynomial.Chebyshev.T ℝ (m : ℤ) * Polynomial.Chebyshev.T ℝ (n : ℤ) =
        Polynomial.Chebyshev.T ℝ ((m + n : ℕ) : ℤ) +
          Polynomial.Chebyshev.T ℝ ((n - m : ℕ) : ℤ) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro n hmn
    match m with
    | 0 =>
      simp only [Nat.cast_zero, Polynomial.Chebyshev.T_zero, mul_one, zero_add, Nat.sub_zero]
      ring
    | 1 =>
      rw [Nat.cast_one, Polynomial.Chebyshev.T_one, two_X_mul_chebyshevT hmn, add_comm 1 n]
    | k + 2 =>
      have hrec : Polynomial.Chebyshev.T ℝ ((k + 2 : ℕ) : ℤ) =
          2 * Polynomial.X * Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ) -
            Polynomial.Chebyshev.T ℝ (k : ℤ) := by
        have h := Polynomial.Chebyshev.T_add_two ℝ (k : ℤ)
        have h1 : (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
        have h2 : (k : ℤ) + 2 = ((k + 2 : ℕ) : ℤ) := by push_cast; ring
        rwa [h1, h2] at h
      have ih1 := ih (k + 1) (by omega) n (by omega)
      have ih0 := ih k (by omega) n (by omega)
      have hstep1 := two_X_mul_chebyshevT (n := k + 1 + n) (by omega)
      have hstep2 := two_X_mul_chebyshevT (n := n - (k + 1)) (by omega)
      have h1a : k + 1 + n + 1 = k + 2 + n := by omega
      have h1b : k + 1 + n - 1 = k + n := by omega
      have h2a : n - (k + 1) + 1 = n - k := by omega
      have h2b : n - (k + 1) - 1 = n - (k + 2) := by omega
      rw [h1a, h1b] at hstep1
      rw [h2a, h2b] at hstep2
      have hrew : 2 * Polynomial.Chebyshev.T ℝ ((k + 2 : ℕ) : ℤ) *
            Polynomial.Chebyshev.T ℝ (n : ℤ) =
          2 * Polynomial.X * (2 * Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ) *
              Polynomial.Chebyshev.T ℝ (n : ℤ)) -
            2 * Polynomial.Chebyshev.T ℝ (k : ℤ) * Polynomial.Chebyshev.T ℝ (n : ℤ) := by
        rw [hrec]
        ring
      rw [hrew, ih1, ih0, mul_add, hstep1, hstep2]
      ring

/-- Exact Chebyshev-I product identity `2 * T_m * T_n = T_{m+n} + T_{|m-n|}`. -/
theorem chebyshevT_mul_eq (m n : ℕ) :
    2 * Polynomial.Chebyshev.T ℝ (m : ℤ) * Polynomial.Chebyshev.T ℝ (n : ℤ) =
      Polynomial.Chebyshev.T ℝ ((m + n : ℕ) : ℤ) +
        Polynomial.Chebyshev.T ℝ ((absDiff m n : ℕ) : ℤ) := by
  rcases le_total m n with hmn | hnm
  · have hd : absDiff m n = n - m := by unfold absDiff; omega
    rw [hd]
    exact chebyshevT_mul_eq_of_le m n hmn
  · have hd : absDiff m n = m - n := by unfold absDiff; omega
    rw [hd, mul_right_comm, add_comm m n]
    exact chebyshevT_mul_eq_of_le n m hnm

/-- Contractive Chebyshev-I base multiplication rule
`T_j * T_k = (1/2) T_{j+k} + (1/2) T_{|j-k|}`. -/
def chebBaseMul (j k : ℕ) : List (ℝ × ℕ) :=
  [((1 / 2 : ℝ), j + k), ((1 / 2 : ℝ), absDiff j k)]

theorem chebBaseMul_l1 (j k : ℕ) : l1Weight (chebBaseMul j k) ≤ 1 := by
  simp only [chebBaseMul, l1Weight_cons, l1Weight_nil]
  norm_num

theorem chebBaseMul_deg (j k : ℕ) (t : ℝ × ℕ) (ht : t ∈ chebBaseMul j k) :
    t.2 ≤ j + k := by
  simp only [chebBaseMul, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact le_rfl
  · exact absDiff_le_add j k

/-- Evaluate `T_j(s)` in any `ℝ`-algebra `A`. -/
def evalChebT {A : Type*} [Ring A] [Algebra ℝ A] (s : A) (j : ℕ) : A :=
  Polynomial.aeval s (Polynomial.Chebyshev.T ℝ (j : ℤ))

theorem evalChebT_zero {A : Type*} [Ring A] [Algebra ℝ A] (s : A) :
    evalChebT s 0 = 1 := by
  simp [evalChebT, Polynomial.Chebyshev.T_zero]

theorem evalChebT_comm {A : Type*} [Ring A] [Algebra ℝ A] (s : A) (j k : ℕ) :
    evalChebT s j * evalChebT s k = evalChebT s k * evalChebT s j := by
  unfold evalChebT
  rw [← map_mul, mul_comm, map_mul]

theorem evalChebT_mul {A : Type*} [Ring A] [Algebra ℝ A] (s : A) (j k : ℕ) :
    evalChebT s j * evalChebT s k = evalLin (evalChebT s) (chebBaseMul j k) := by
  have h := congrArg (Polynomial.aeval s) (chebyshevT_mul_eq j k)
  simp only [map_mul, map_ofNat, map_add] at h
  have hhalf : evalChebT s j * evalChebT s k =
      (1 / 2 : ℝ) • evalChebT s (j + k) + (1 / 2 : ℝ) • evalChebT s (absDiff j k) := by
    have h2 : (2 : ℝ) • (evalChebT s j * evalChebT s k) =
        evalChebT s (j + k) + evalChebT s (absDiff j k) := by
      rw [Algebra.smul_def, map_ofNat, ← mul_assoc]
      exact h
    have hscaled := congrArg ((1 / 2 : ℝ) • ·) h2
    rw [smul_smul, smul_add, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at hscaled
    exact hscaled
  simp only [chebBaseMul, evalLin_cons, evalLin_nil, add_zero]
  exact hhalf

/-- Deterministic word `(j₀, [j₁, ..., j_k])` representing
`T_{j₀}(s) P T_{j₁}(s) ... P T_{j_k}(s)`. -/
abbrev DetWord := ℕ × List ℕ

/-- Degree of a deterministic word counting Chebyshev degrees plus `P`-count. -/
def DetWord.deg (w : DetWord) : ℕ := w.1 + w.2.sum + w.2.length

/-- Deterministic generator for `P = T_0(s) P T_0(s)`. -/
def detWordP : DetWord := (0, [0])

/-- Deterministic basis generator for `P T_2(s) P`. By `paper.tex:1260-1263` and
`row5ScaleA_smul_quartetSymPT2P`, the deterministic quartet summand is
`A = row5ScaleA b • (P T_2(s) P) = (3 (1 - b) / 4) • (P T_2(s) P)`. -/
def detWordPT2P : DetWord := (0, [2, 0])

/-- Contractive multiplication of two deterministic words in `(T_j(s), P)`. -/
def detWordMul (w₁ w₂ : DetWord) : List (ℝ × DetWord) :=
  match splitInitLast w₁.2 with
  | none => (chebBaseMul w₁.1 w₂.1).map fun t => (t.1, (t.2, w₂.2))
  | some (mid, last) =>
    (chebBaseMul last w₂.1).map fun t => (t.1, (w₁.1, mid ++ t.2 :: w₂.2))

/-- Left base action `T_b * w` on deterministic words. -/
def detActL (b : ℕ) (w : DetWord) : List (ℝ × DetWord) :=
  (chebBaseMul b w.1).map fun t => (t.1, (t.2, w.2))

/-- Right base action `w * T_b` on deterministic words. -/
def detActR (w : DetWord) (b : ℕ) : List (ℝ × DetWord) :=
  detWordMul w (b, [])

/-- Deterministic conditional expectation lifted from an inner `P ... P` rule `innerExp` by
bimodularity on the outer `T_{j₀}` and `T_{j_last}` base factors. -/
def detExpOfInner (innerExp : List ℕ → List (ℝ × ℕ)) (w : DetWord) : List (ℝ × ℕ) :=
  match splitInitLast w.2 with
  | none => [(1, w.1)]
  | some (mid, last) =>
    bindCombo (chebBaseMul w.1 last) fun a =>
      bindCombo (innerExp mid) fun b => chebBaseMul a b

/-- Mellin basis index `(j, (a, b))` representing
`T_j(s) Φ_{a,b}(h₀, h₁)` (`paper.tex:1308-1310`). -/
abbrev MelWord := ℕ × (ℕ × ℕ)

/-- Total degree of a Mellin basis element `T_j(s) Φ_{a,b}(h₀, h₁)`. -/
def MelWord.deg (g : MelWord) : ℕ := g.1 + g.2.1 + g.2.2

/-- Uncompressed Mellin basis generator `Φ_{1, 0}(h₀, h₁) = (h₀ + h₁) / 4 = h / 2`. By
`paper.tex:1260-1263, 1308-1310`, the Mellin summand is
`Y = row5ScaleY b • Φ_{1, 0} = (3 b / 2) • Φ_{1, 0}` (`row5ScaleY_smul_sineCornerPhi10`). -/
def melWordPhi10 : MelWord := (0, (1, 0))

/-- Contractive multiplication on the Mellin side combining `chebBaseMul` and `symChebMulTerms`. -/
def melWordMul (g₁ g₂ : MelWord) : List (ℝ × MelWord) :=
  bindCombo (chebBaseMul g₁.1 g₂.1) fun j =>
    (symChebMulTerms g₁.2 g₂.2).map fun t => (t.1, (j, t.2))

def melActL (b : ℕ) (g : MelWord) : List (ℝ × MelWord) :=
  (chebBaseMul b g.1).map fun t => (t.1, (t.2, g.2))

def melActR (g : MelWord) (b : ℕ) : List (ℝ × MelWord) :=
  (chebBaseMul g.1 b).map fun t => (t.1, (t.2, g.2))

/-- Exact semicircle conditional expectation on the Mellin side: retains only `(a, b) = (0, 0)`. -/
def melWordExp (g : MelWord) : List (ℝ × ℕ) :=
  if g.2.1 = 0 ∧ g.2.2 = 0 then [(1, g.1)] else []

private lemma l1Weight_map_snd' {α β : Type*} (L : List (ℝ × α)) (f : α → β) :
    l1Weight (L.map fun t => (t.1, f t.2)) = l1Weight L := by
  induction L with
  | nil => rfl
  | cons t ts ih => simp [l1Weight_cons, ih]

private lemma detWordMul_l1 (w₁ w₂ : DetWord) : l1Weight (detWordMul w₁ w₂) ≤ 1 := by
  unfold detWordMul
  cases splitInitLast w₁.2 with
  | none =>
    dsimp only
    rw [l1Weight_map_snd' (f := fun j => (j, w₂.2))]
    exact chebBaseMul_l1 _ _
  | some p =>
    dsimp only
    rw [l1Weight_map_snd' (f := fun j => (w₁.1, p.1 ++ j :: w₂.2))]
    exact chebBaseMul_l1 _ _

private lemma detWordMul_deg (w₁ w₂ : DetWord) (t : ℝ × DetWord) (ht : t ∈ detWordMul w₁ w₂) :
    t.2.deg ≤ w₁.deg + w₂.deg := by
  unfold detWordMul at ht
  cases hsp : splitInitLast w₁.2 with
  | none =>
    rw [hsp] at ht
    have hnil : w₁.2 = [] := (splitInitLast_none_iff w₁.2).mp hsp
    rcases List.mem_map.mp ht with ⟨u, hu, rfl⟩
    have hdu := chebBaseMul_deg w₁.1 w₂.1 u hu
    simp only [DetWord.deg, hnil, List.sum_nil, List.length_nil] at hdu ⊢
    omega
  | some p =>
    rw [hsp] at ht
    rcases p with ⟨mid, last⟩
    have hsplit : w₁.2 = mid ++ [last] := splitInitLast_some w₁.2 mid last hsp
    rcases List.mem_map.mp ht with ⟨u, hu, rfl⟩
    have hdu := chebBaseMul_deg last w₂.1 u hu
    simp only [DetWord.deg, hsplit, List.sum_append, List.sum_cons, List.sum_nil,
      List.length_append, List.length_cons, List.length_nil] at hdu ⊢
    omega

private lemma detExpOfInner_l1 (innerExp : List ℕ → List (ℝ × ℕ))
    (h_l1 : ∀ mid, l1Weight (innerExp mid) ≤ 1) (w : DetWord) :
    l1Weight (detExpOfInner innerExp w) ≤ 1 := by
  unfold detExpOfInner
  cases splitInitLast w.2 with
  | none => simp [l1Weight]
  | some p =>
    refine (l1Weight_bindCombo_le _ _ 1 fun a _ => ?_).trans ?_
    · refine (l1Weight_bindCombo_le _ _ 1 fun b _ => chebBaseMul_l1 a.2 b.2).trans ?_
      rw [mul_one]
      exact h_l1 p.1
    · rw [mul_one]
      exact chebBaseMul_l1 w.1 p.2

private lemma detExpOfInner_deg (innerExp : List ℕ → List (ℝ × ℕ))
    (h_deg : ∀ mid t, t ∈ innerExp mid → t.2 ≤ mid.sum + mid.length + 1)
    (w : DetWord) (t : ℝ × ℕ) (ht : t ∈ detExpOfInner innerExp w) :
    t.2 ≤ w.deg := by
  unfold detExpOfInner at ht
  cases hsp : splitInitLast w.2 with
  | none =>
    rw [hsp] at ht
    simp only [List.mem_singleton] at ht
    subst ht
    simp only [DetWord.deg]
    omega
  | some p =>
    rw [hsp] at ht
    rcases p with ⟨mid, last⟩
    have hsplit : w.2 = mid ++ [last] := splitInitLast_some w.2 mid last hsp
    rw [mem_bindCombo] at ht
    rcases ht with ⟨a, ha, u, hu, rfl⟩
    rw [mem_bindCombo] at hu
    rcases hu with ⟨b, hb, c, hc, rfl⟩
    have hda := chebBaseMul_deg w.1 last a ha
    have hdb := h_deg mid b hb
    have hdc := chebBaseMul_deg a.2 b.2 c hc
    simp only [DetWord.deg, hsplit, List.sum_append, List.sum_cons, List.sum_nil,
      List.length_append, List.length_cons, List.length_nil] at hda hdb hdc ⊢
    omega

/-- Explicit contractive Row 5 `SymbolicAmalgSystem` implementing `paper.tex:1306-1314`:
base `T_j(s)`, deterministic words in `(T_j(s), P)`, and uncompressed symmetric Chebyshev-II
Mellin basis `T_j(s) Φ_{a,b}(h₀, h₁)`. -/
abbrev row5SymbolicSystem (innerExp : List ℕ → List (ℝ × ℕ))
    (h_l1 : ∀ mid, l1Weight (innerExp mid) ≤ 1)
    (h_deg : ∀ mid t, t ∈ innerExp mid → t.2 ≤ mid.sum + mid.length + 1) :
    SymbolicAmalgSystem where
  Base := ℕ
  Gen
    | .det => DetWord
    | .mel => MelWord
  degB j := j
  degG
    | .det, w => w.deg
    | .mel, g => g.deg
  oneB := 0
  degB_one := rfl
  mulB := chebBaseMul
  mulSide
    | .det => detWordMul
    | .mel => melWordMul
  actL
    | .det => detActL
    | .mel => melActL
  actR
    | .det => detActR
    | .mel => melActR
  expSide
    | .det => detExpOfInner innerExp
    | .mel => melWordExp
  mulB_l1 := chebBaseMul_l1
  mulSide_l1 := fun s g₁ g₂ => by
    cases s with
    | det => exact detWordMul_l1 g₁ g₂
    | mel =>
      dsimp only
      refine (l1Weight_bindCombo_le _ _ 1 fun j _ => ?_).trans ?_
      · rw [l1Weight_map_snd', symChebMulTerms_l1]
      · rw [mul_one]; exact chebBaseMul_l1 g₁.1 g₂.1
  actL_l1 := fun s b g => by
    cases s with
    | det =>
      dsimp only
      rw [detActL, l1Weight_map_snd' (f := fun j => (j, g.2))]
      exact chebBaseMul_l1 b g.1
    | mel =>
      dsimp only
      rw [melActL, l1Weight_map_snd' (f := fun j => (j, g.2))]
      exact chebBaseMul_l1 b g.1
  actR_l1 := fun s g b => by
    cases s with
    | det => exact detWordMul_l1 g (b, [])
    | mel =>
      dsimp only
      rw [melActR, l1Weight_map_snd' (f := fun j => (j, g.2))]
      exact chebBaseMul_l1 g.1 b
  expSide_l1 := fun s g => by
    cases s with
    | det => exact detExpOfInner_l1 innerExp h_l1 g
    | mel =>
      dsimp only [melWordExp]
      split_ifs <;> simp [l1Weight]
  mulB_deg := chebBaseMul_deg
  mulSide_deg := fun s g₁ g₂ t ht => by
    cases s with
    | det => exact detWordMul_deg g₁ g₂ t ht
    | mel =>
      dsimp only [melWordMul] at ht
      rw [mem_bindCombo] at ht
      rcases ht with ⟨j, hj, u, hu, rfl⟩
      rcases List.mem_map.mp hu with ⟨v, hv, rfl⟩
      have hdj := chebBaseMul_deg g₁.1 g₂.1 j hj
      have hdv := symChebMulTerms_deg_le g₁.2 g₂.2 v hv
      simp only [MelWord.deg] at hdj hdv ⊢
      omega
  actL_deg := fun s b g t ht => by
    cases s with
    | det =>
      dsimp only [detActL] at ht
      rcases List.mem_map.mp ht with ⟨u, hu, rfl⟩
      have hdu := chebBaseMul_deg b g.1 u hu
      simp only [DetWord.deg] at hdu ⊢
      omega
    | mel =>
      dsimp only [melActL] at ht
      rcases List.mem_map.mp ht with ⟨u, hu, rfl⟩
      have hdu := chebBaseMul_deg b g.1 u hu
      simp only [MelWord.deg] at hdu ⊢
      omega
  actR_deg := fun s g b t ht => by
    cases s with
    | det =>
      have h := detWordMul_deg g (b, []) t ht
      simpa [DetWord.deg] using h
    | mel =>
      dsimp only [melActR] at ht
      rcases List.mem_map.mp ht with ⟨u, hu, rfl⟩
      have hdu := chebBaseMul_deg g.1 b u hu
      simp only [MelWord.deg] at hdu ⊢
      omega
  expSide_deg := fun s g t ht => by
    cases s with
    | det => exact detExpOfInner_deg innerExp h_deg g t ht
    | mel =>
      dsimp only [melWordExp] at ht
      split_ifs at ht with h0
      · simp only [List.mem_singleton] at ht
        subst ht
        simp only [MelWord.deg]
        omega
      · cases ht

/-- Constant-rank-1 inner conditional expectation rule `mid ↦ [(1 / 6, 0)]`, modeling the collapsed
`s = 1` specialization where `T_n(1) = 1` and every `P ... P` collapses to `P` with `E(P) = 1/6`
(used in the partial witness `polyMatReal`). On the true non-constant base `quartetSymModel`,
`E(P T_n(s) P)` is `(1/6) T_0`, `(1/12) T_1`, `(1/36) T_n` for `n ≥ 2` (`quartetSymE_P_chebT_P`). -/
def constSixthInnerExp : List ℕ → List (ℝ × ℕ) :=
  fun _ => [((1 / 6 : ℝ), 0)]

/-- Concrete instantiation of `row5SymbolicSystem` with `E(P) = 1/6`. -/
abbrev row5ConcreteSymbolicSystem : SymbolicAmalgSystem :=
  row5SymbolicSystem constSixthInnerExp
    (fun _ => by simp only [constSixthInnerExp, l1Weight_cons, l1Weight_nil]; norm_num)
    (fun _ t ht => by
      simp only [constSixthInnerExp, List.mem_singleton] at ht
      subst ht
      simp)

/-- Evaluate a deterministic word `(j₀, [j₁, ..., j_k])` in any `ℝ`-algebra with elements `s, P`. -/
def evalDetTail {A : Type*} [Ring A] [Algebra ℝ A] (s P : A) : List ℕ → A
  | [] => 1
  | j :: rest => P * evalChebT s j * evalDetTail s P rest

def evalDetWord {A : Type*} [Ring A] [Algebra ℝ A] (s P : A) (w : DetWord) : A :=
  evalChebT s w.1 * evalDetTail s P w.2

private lemma evalDetTail_append {A : Type*} [Ring A] [Algebra ℝ A] (s P : A)
    (u v : List ℕ) :
    evalDetTail s P (u ++ v) = evalDetTail s P u * evalDetTail s P v := by
  induction u with
  | nil => simp [evalDetTail]
  | cons j rest ih => simp [evalDetTail, ih, mul_assoc]

private lemma evalLin_map_snd' {α β A : Type*} [AddCommMonoid A] [Module ℝ A]
    (g : β → A) (f : α → β) (L : List (ℝ × α)) :
    evalLin g (L.map fun t => (t.1, f t.2)) = evalLin (fun a => g (f a)) L := by
  induction L with
  | nil => rfl
  | cons t ts ih => simp [evalLin_cons, ih]

theorem evalDetWord_mul {A : Type*} [Ring A] [Algebra ℝ A] (s P : A) (w₁ w₂ : DetWord) :
    evalDetWord s P w₁ * evalDetWord s P w₂ = evalLin (evalDetWord s P) (detWordMul w₁ w₂) := by
  unfold detWordMul
  cases hsp : splitInitLast w₁.2 with
  | none =>
    dsimp only
    have hnil : w₁.2 = [] := (splitInitLast_none_iff w₁.2).mp hsp
    rw [evalLin_map_snd' (f := fun j => (j, w₂.2))]
    simp only [evalDetWord, hnil, evalDetTail, mul_one, ← evalLin_mul_right, ← evalChebT_mul,
      mul_assoc]
  | some p =>
    rcases p with ⟨mid, last⟩
    dsimp only
    have hsplit : w₁.2 = mid ++ [last] := splitInitLast_some w₁.2 mid last hsp
    rw [evalLin_map_snd' (f := fun j => (w₁.1, mid ++ j :: w₂.2))]
    have hcongr : evalLin (fun j => evalDetWord s P (w₁.1, mid ++ j :: w₂.2))
        (chebBaseMul last w₂.1) =
        evalChebT s w₁.1 * evalDetTail s P mid * P *
          evalLin (evalChebT s) (chebBaseMul last w₂.1) * evalDetTail s P w₂.2 := by
      rw [evalLin_mul_left, evalLin_mul_right]
      refine evalLin_congr fun t _ => ?_
      simp only [evalDetWord, evalDetTail_append, evalDetTail, mul_assoc]
    rw [hcongr, ← evalChebT_mul]
    simp only [evalDetWord, hsplit, evalDetTail_append, evalDetTail, mul_one, mul_assoc]

/-- Evaluating Chebyshev polynomials `evalChebT` at the embedded coordinate `baseCoord` inside
`quartetSymModel.dom` reproduces `baseEmbed quartetSymModel (chebT j)`. -/
theorem evalChebT_baseEmbed_quartetSym (j : ℕ) :
    evalChebT (baseEmbed quartetSymModel baseCoord) j =
      baseEmbed quartetSymModel (chebT j) := by
  induction j using Nat.twoStepInduction with
  | zero =>
    rw [evalChebT_zero]
    exact Subtype.ext (map_one quartetMulBase).symm
  | one =>
    unfold evalChebT
    rw [Nat.cast_one, Polynomial.Chebyshev.T_one, Polynomial.aeval_X]
    rfl
  | more n h0 h1 =>
    have hrec := Polynomial.Chebyshev.T_add_two ℝ (n : ℤ)
    have hcast1 : (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
    have hcast2 : (n : ℤ) + 2 = ((n + 2 : ℕ) : ℤ) := by push_cast; ring
    rw [hcast1, hcast2] at hrec
    have hev := congrArg (Polynomial.aeval (baseEmbed quartetSymModel baseCoord)) hrec
    simp only [map_sub, map_mul, map_ofNat, Polynomial.aeval_X] at hev
    change evalChebT (baseEmbed quartetSymModel baseCoord) (n + 2) =
        2 * baseEmbed quartetSymModel baseCoord *
          evalChebT (baseEmbed quartetSymModel baseCoord) (n + 1) -
        evalChebT (baseEmbed quartetSymModel baseCoord) n at hev
    rw [hev, h0, h1]
    apply Subtype.ext
    have h2 : ((2 : quartetSymModel.dom) : QuartetH →L[ℝ] QuartetH) = (2 : ℝ) • 1 := by
      rw [show (2 : quartetSymModel.dom) = (2 : ℝ) • (1 : quartetSymModel.dom) by
        rw [two_smul, one_add_one_eq_two]]
      rfl
    change ((2 : quartetSymModel.dom) : QuartetH →L[ℝ] QuartetH) * quartetMulBase baseCoord *
        quartetMulBase (chebT (n + 1)) - quartetMulBase (chebT n) =
      quartetMulBase ((2 : ℝ) • (baseCoord * chebT (n + 1)) - chebT n)
    rw [h2, map_sub, map_smul, map_mul, smul_mul_assoc, one_mul, smul_mul_assoc]

theorem evalDetWord_quartetSym_P :
    evalDetWord (baseEmbed quartetSymModel baseCoord) quartetSymModel.projection detWordP =
      quartetSymModel.projection := by
  simp [evalDetWord, detWordP, evalDetTail, evalChebT_zero]

theorem evalDetWord_quartetSym_PT2P :
    evalDetWord (baseEmbed quartetSymModel baseCoord) quartetSymModel.projection detWordPT2P =
      quartetSymPT2P := by
  simp only [evalDetWord, detWordPT2P, evalDetTail, evalChebT_zero, one_mul, mul_one,
    evalChebT_baseEmbed_quartetSym 2, chebT_two]
  rfl

/-- Concrete single-`P` deterministic word rule on `quartetSymModel`:
`E(T_{j₀}(s) P T_{j₁}(s)) = (1 / 6) T_{j₀}(s) T_{j₁}(s)`. -/
theorem quartetSymE_evalDetWord_singleP (j₀ j₁ : ℕ) :
    quartetSymModel.E
        (evalDetWord (baseEmbed quartetSymModel baseCoord) quartetSymModel.projection (j₀, [j₁])) =
      (1 / 6 : ℝ) • (chebT j₀ * chebT j₁) := by
  have hew : evalDetWord (baseEmbed quartetSymModel baseCoord)
        quartetSymModel.projection (j₀, [j₁]) =
      baseEmbed quartetSymModel (chebT j₀) * quartetSymModel.projection *
        baseEmbed quartetSymModel (chebT j₁) := by
    simp only [evalDetWord, evalDetTail, evalChebT_baseEmbed_quartetSym, mul_one, mul_assoc]
  rw [hew]
  have hbi := quartetSymModel.bimodule (chebT j₀) quartetSymModel.projection (chebT j₁)
  change quartetSymModel.E (baseEmbed quartetSymModel (chebT j₀) * quartetSymModel.projection *
      baseEmbed quartetSymModel (chebT j₁)) = _ at hbi
  rw [hbi, quartetSymE_projection, mul_smul_comm, smul_mul_assoc, mul_one]

/-- Concrete double-`P` deterministic word rule on `quartetSymModel`:
`E(T_{j₀}(s) P T_n(s) P T_{j₂}(s)) = c_n • (T_{j₀}(s) T_n(s) T_{j₂}(s))` where
`c_0 = 1/6`, `c_1 = 1/12`, and `c_n = 1/36` for `n ≥ 2`. -/
theorem quartetSymE_evalDetWord_doubleP (j₀ n j₂ : ℕ) :
    quartetSymModel.E
        (evalDetWord (baseEmbed quartetSymModel baseCoord)
          quartetSymModel.projection (j₀, [n, j₂])) =
      (if n = 0 then (1 / 6 : ℝ) else if n = 1 then (1 / 12 : ℝ) else (1 / 36 : ℝ)) •
        (chebT j₀ * chebT n * chebT j₂) := by
  have hew : evalDetWord (baseEmbed quartetSymModel baseCoord)
        quartetSymModel.projection (j₀, [n, j₂]) =
      baseEmbed quartetSymModel (chebT j₀) *
        (quartetSymModel.projection * baseEmbed quartetSymModel (chebT n) *
          quartetSymModel.projection) *
        baseEmbed quartetSymModel (chebT j₂) := by
    simp only [evalDetWord, evalDetTail, evalChebT_baseEmbed_quartetSym, mul_one, mul_assoc]
  rw [hew]
  exact quartetSymE_chebT_P_chebT_P_chebT j₀ n j₂

private lemma evalLin_detExpOfInner {A : Type*} [Ring A] [Algebra ℝ A]
    (innerExp : List ℕ → List (ℝ × ℕ)) (s : A) (w : DetWord) :
    evalLin (evalChebT s) (detExpOfInner innerExp w) =
      match splitInitLast w.2 with
      | none => evalChebT s w.1
      | some (mid, last) =>
        evalChebT s w.1 * evalChebT s last * evalLin (evalChebT s) (innerExp mid) := by
  unfold detExpOfInner
  cases splitInitLast w.2 with
  | none => simp [evalLin]
  | some p =>
    dsimp only
    rcases p with ⟨mid, last⟩
    rw [evalLin_bindCombo]
    have hstep : ∀ a ∈ chebBaseMul w.1 last,
        evalLin (evalChebT s) (bindCombo (innerExp mid) fun b => chebBaseMul a.2 b) =
          evalChebT s a.2 * evalLin (evalChebT s) (innerExp mid) := fun a _ => by
      rw [evalLin_bindCombo, evalLin_mul_left]
      exact evalLin_congr fun b _ => (evalChebT_mul s a.2 b.2).symm
    rw [evalLin_congr (g := fun a => evalChebT s a * evalLin (evalChebT s) (innerExp mid)) hstep,
      ← evalLin_mul_right, ← evalChebT_mul]

/-- One-dimensional semicircle state on `ℝ[X]`. -/
private def semiState1D : Polynomial ℝ →ₗ[ℝ] ℝ where
  toFun p := ∫ x in (-2 : ℝ)..2, p.eval x * Quartet.semicircleDensity x
  map_add' p q := by
    have hcongr : ∫ x in (-2 : ℝ)..2, (p + q).eval x * Quartet.semicircleDensity x =
        ∫ x in (-2 : ℝ)..2,
          (p.eval x * Quartet.semicircleDensity x + q.eval x * Quartet.semicircleDensity x) :=
      intervalIntegral.integral_congr fun x _ => by rw [Polynomial.eval_add, add_mul]
    rw [hcongr]
    exact intervalIntegral.integral_add
      ((p.continuous.mul Quartet.continuous_semicircleDensity).intervalIntegrable _ _)
      ((q.continuous.mul Quartet.continuous_semicircleDensity).intervalIntegrable _ _)
  map_smul' r p := by
    have hcongr : ∫ x in (-2 : ℝ)..2, (r • p).eval x * Quartet.semicircleDensity x =
        ∫ x in (-2 : ℝ)..2, r * (p.eval x * Quartet.semicircleDensity x) :=
      intervalIntegral.integral_congr fun x _ => by
        rw [Polynomial.eval_smul, smul_eq_mul, mul_assoc]
    rw [hcongr, intervalIntegral.integral_const_mul]
    rfl

private def semiMoment (k : ℕ) : ℝ :=
  ∫ x in (-2 : ℝ)..2, x ^ k * Quartet.semicircleDensity x

private lemma continuous_finset_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegral_finset_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    ∫ x in (-2 : ℝ)..2, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in (-2 : ℝ)..2, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hcongr : ∫ x in (-2 : ℝ)..2, ∑ i ∈ insert a s, f i x =
        ∫ x in (-2 : ℝ)..2, (f a x + ∑ i ∈ s, f i x) :=
      intervalIntegral.integral_congr fun x _ => Finset.sum_insert ha
    have hcont_s : Continuous fun x => ∑ i ∈ s, f i x :=
      continuous_finset_sum_aux s f fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [hcongr, intervalIntegral.integral_add
      ((hf a (Finset.mem_insert_self a s)).intervalIntegrable _ _)
      (hcont_s.intervalIntegrable _ _),
      Finset.sum_insert ha, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma semiState1D_eq_sum (p : Polynomial ℝ) :
    semiState1D p = ∑ i ∈ p.support, p.coeff i * semiMoment i := by
  change ∫ x in (-2 : ℝ)..2, p.eval x * Quartet.semicircleDensity x = _
  have hcongr : ∫ x in (-2 : ℝ)..2, p.eval x * Quartet.semicircleDensity x =
      ∫ x in (-2 : ℝ)..2,
        ∑ i ∈ p.support, p.coeff i * (x ^ i * Quartet.semicircleDensity x) := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hcongr, intervalIntegral_finset_sum_aux]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_const_mul]
    rfl
  · intro i _
    exact continuous_const.mul ((continuous_pow i).mul Quartet.continuous_semicircleDensity)

private def polyUHalf (n : ℕ) : Polynomial ℝ :=
  (Polynomial.Chebyshev.U ℝ (n : ℤ)).comp ((1 / 2 : ℝ) • Polynomial.X)

private lemma poly_finset_sum_comp {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ)
    (q : Polynomial ℝ) :
    (∑ i ∈ s, f i).comp q = ∑ i ∈ s, (f i).comp q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.add_comp, ih]

private lemma polyUHalf_mul_eq_sum (a b : ℕ) :
    polyUHalf a * polyUHalf b =
      ∑ i ∈ Finset.range (min a b + 1), polyUHalf (a + b - 2 * i) := by
  unfold polyUHalf
  rw [← Polynomial.mul_comp, chebyshevU_mul_eq_sum a b, poly_finset_sum_comp]

private lemma semiState1D_chebUHalf (n : ℕ) :
    semiState1D (polyUHalf n) = if n = 0 then 1 else 0 := by
  change ∫ x in (-2 : ℝ)..2,
      ((Polynomial.Chebyshev.U ℝ (n : ℤ)).comp ((1 / 2 : ℝ) • Polynomial.X)).eval x *
        Quartet.semicircleDensity x = _
  have hcongr :
      ∫ x in (-2 : ℝ)..2,
          ((Polynomial.Chebyshev.U ℝ (n : ℤ)).comp ((1 / 2 : ℝ) • Polynomial.X)).eval x *
            Quartet.semicircleDensity x =
        ∫ x in (-2 : ℝ)..2,
          (Real.sqrt (4 - x ^ 2) / (2 * Real.pi)) *
            (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval (x / 2) := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [Polynomial.eval_comp, Polynomial.eval_smul, Polynomial.eval_X, smul_eq_mul,
      Quartet.semicircleDensity, mul_comm]
    congr 2
    ring
  rw [hcongr]
  exact Paley.Mellin.integral_semicircle_chebyshev_U n

private abbrev Poly2 := Polynomial (Polynomial ℝ)
private abbrev PolyMat := Matrix (Fin 6) (Fin 6) Poly2

private lemma poly2_coeff_smul (r : ℝ) (P : Poly2) (i : ℕ) :
    (r • P).coeff i = r • P.coeff i := by
  rw [Algebra.smul_def, show algebraMap ℝ Poly2 r = Polynomial.C (Polynomial.C r) from rfl,
    Polynomial.coeff_C_mul, Polynomial.smul_eq_C_mul]

/-- Two-variable independent semicircle state on `ℝ[X][X]`. -/
private def semiState2DFun (P : Poly2) : ℝ :=
  ∑ i ∈ P.support, semiState1D (P.coeff i) * semiMoment i

private lemma semiState2DFun_eq_sum_of_subset (P : Poly2)
    {s : Finset ℕ} (hs : P.support ⊆ s) :
    semiState2DFun P = ∑ i ∈ s, semiState1D (P.coeff i) * semiMoment i := by
  unfold semiState2DFun
  refine Finset.sum_subset hs fun i _ hi => ?_
  have hc : P.coeff i = 0 := by simpa [Polynomial.mem_support_iff] using hi
  rw [hc, map_zero, zero_mul]

private def semiState2D : Poly2 →ₗ[ℝ] ℝ where
  toFun := semiState2DFun
  map_add' P Q := by
    rw [semiState2DFun_eq_sum_of_subset (P + Q) Polynomial.support_add,
      semiState2DFun_eq_sum_of_subset P Finset.subset_union_left,
      semiState2DFun_eq_sum_of_subset Q Finset.subset_union_right,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.coeff_add, map_add, add_mul]
  map_smul' r P := by
    have hsub : (r • P).support ⊆ P.support := fun i hi => by
      rw [Polynomial.mem_support_iff] at hi ⊢
      intro h0
      apply hi
      rw [poly2_coeff_smul, h0, smul_zero]
    rw [semiState2DFun_eq_sum_of_subset (r • P) hsub]
    change ∑ i ∈ P.support, semiState1D ((r • P).coeff i) * semiMoment i =
      r * ∑ i ∈ P.support, semiState1D (P.coeff i) * semiMoment i
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [poly2_coeff_smul, map_smul, smul_eq_mul, mul_assoc]

private def mapC : Polynomial ℝ →+* Poly2 :=
  Polynomial.mapRingHom Polynomial.C

private lemma semiState2D_prod (p q : Polynomial ℝ) :
    semiState2D (Polynomial.C p * mapC q) = semiState1D p * semiState1D q := by
  have hsub : (Polynomial.C p * mapC q).support ⊆ q.support := fun i hi => by
    rw [Polynomial.mem_support_iff] at hi ⊢
    intro h0
    apply hi
    change (Polynomial.C p * q.map Polynomial.C).coeff i = 0
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, h0, map_zero, mul_zero]
  change semiState2DFun _ = _
  rw [semiState2DFun_eq_sum_of_subset _ hsub, semiState1D_eq_sum q, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change semiState1D ((Polynomial.C p * q.map Polynomial.C).coeff i) * semiMoment i = _
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]
  have hsm : p * Polynomial.C (q.coeff i) = q.coeff i • p := by
    rw [mul_comm, ← Polynomial.smul_eq_C_mul]
  rw [hsm, map_smul, smul_eq_mul]
  ring

private def polySymCheb (a b : ℕ) : Poly2 :=
  ((2 * (((a : ℝ) + 1) * ((b : ℝ) + 1)))⁻¹ : ℝ) •
    (Polynomial.C (polyUHalf a) * mapC (polyUHalf b) +
      Polynomial.C (polyUHalf b) * mapC (polyUHalf a))

private lemma polySymCheb_zero_zero : polySymCheb 0 0 = 1 := by
  unfold polySymCheb polyUHalf
  simp only [Nat.cast_zero, Polynomial.Chebyshev.U_zero, Polynomial.one_comp, map_one, mul_one]
  rw [← two_smul ℝ (1 : Poly2), smul_smul,
    show ((2 * ((0 + 1) * (0 + 1)))⁻¹ : ℝ) * 2 = 1 by norm_num, one_smul]

private lemma semiState2D_polySymCheb (a b : ℕ) :
    semiState2D (polySymCheb a b) = if a = 0 ∧ b = 0 then 1 else 0 := by
  unfold polySymCheb
  rw [map_smul, map_add, semiState2D_prod, semiState2D_prod,
    semiState1D_chebUHalf a, semiState1D_chebUHalf b, smul_eq_mul]
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb]; norm_num

private lemma semiState2D_one : semiState2D (1 : Poly2) = 1 := by
  have h := semiState2D_polySymCheb 0 0
  rw [polySymCheb_zero_zero] at h
  simpa using h

private lemma sum_map_range_poly2 (n : ℕ) (f : ℕ → Poly2) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, Finset.sum_range_succ, ih]

private lemma sum_map_flatMap_poly2 {α β : Type*} (L : List α) (f : α → List β) (g : β → Poly2) :
    ((L.flatMap f).map g).sum = (L.map fun a => ((f a).map g).sum).sum := by
  induction L with
  | nil => simp
  | cons a as ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]

private lemma polySymCheb_cgPairList (a₁ a₂ b₁ b₂ : ℕ) :
    evalLin (fun r : ℕ × ℕ => polySymCheb r.1 r.2) (cgPairList a₁ a₂ b₁ b₂) =
      ((4 * (((a₁ : ℝ) + 1) * ((a₂ : ℝ) + 1) * ((b₁ : ℝ) + 1) * ((b₂ : ℝ) + 1)))⁻¹ : ℝ) •
        (Polynomial.C (polyUHalf a₁ * polyUHalf a₂) *
            mapC (polyUHalf b₁ * polyUHalf b₂) +
          Polynomial.C (polyUHalf b₁ * polyUHalf b₂) *
            mapC (polyUHalf a₁ * polyUHalf a₂)) := by
  set D : ℝ := 4 * (((a₁ : ℝ) + 1) * ((a₂ : ℝ) + 1) * ((b₁ : ℝ) + 1) * ((b₂ : ℝ) + 1))
  have hterm : ∀ i j : ℕ,
      ((1 / 2 : ℝ) * cgWeight a₁ a₂ i * cgWeight b₁ b₂ j) •
          polySymCheb (a₁ + a₂ - 2 * i) (b₁ + b₂ - 2 * j) =
        D⁻¹ • (Polynomial.C (polyUHalf (a₁ + a₂ - 2 * i)) *
              mapC (polyUHalf (b₁ + b₂ - 2 * j)) +
            Polynomial.C (polyUHalf (b₁ + b₂ - 2 * j)) *
              mapC (polyUHalf (a₁ + a₂ - 2 * i))) := fun i j => by
    unfold polySymCheb cgWeight
    rw [smul_smul]
    congr 1
    have ha' : (((a₁ + a₂ - 2 * i : ℕ) : ℝ) + 1) ≠ 0 := by positivity
    have hb' : (((b₁ + b₂ - 2 * j : ℕ) : ℝ) + 1) ≠ 0 := by positivity
    have ha1 : ((a₁ : ℝ) + 1) ≠ 0 := by positivity
    have ha2 : ((a₂ : ℝ) + 1) ≠ 0 := by positivity
    have hb1 : ((b₁ : ℝ) + 1) ≠ 0 := by positivity
    have hb2 : ((b₂ : ℝ) + 1) ≠ 0 := by positivity
    dsimp only [D]
    field_simp [ha', hb', ha1, ha2, hb1, hb2]
    ring
  unfold evalLin cgPairList
  rw [sum_map_flatMap_poly2, sum_map_range_poly2]
  have hinner : ∀ i : ℕ,
      (((List.range (min b₁ b₂ + 1)).map fun j =>
          ((1 / 2 : ℝ) * cgWeight a₁ a₂ i * cgWeight b₁ b₂ j,
            (a₁ + a₂ - 2 * i, b₁ + b₂ - 2 * j))).map
          fun t => t.1 • polySymCheb t.2.1 t.2.2).sum =
        D⁻¹ • (Polynomial.C (polyUHalf (a₁ + a₂ - 2 * i)) *
              mapC (polyUHalf b₁ * polyUHalf b₂) +
            Polynomial.C (polyUHalf b₁ * polyUHalf b₂) *
              mapC (polyUHalf (a₁ + a₂ - 2 * i))) := fun i => by
    rw [List.map_map, sum_map_range_poly2]
    change ∑ j ∈ Finset.range (min b₁ b₂ + 1),
        ((1 / 2 : ℝ) * cgWeight a₁ a₂ i * cgWeight b₁ b₂ j) •
          polySymCheb (a₁ + a₂ - 2 * i) (b₁ + b₂ - 2 * j) = _
    simp_rw [hterm i]
    rw [← Finset.smul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      ← map_sum mapC, ← map_sum Polynomial.C, ← polyUHalf_mul_eq_sum]
  simp_rw [hinner]
  rw [← Finset.smul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    ← map_sum Polynomial.C, ← map_sum mapC, ← polyUHalf_mul_eq_sum]

private lemma polySymCheb_mul (p q : ℕ × ℕ) :
    polySymCheb p.1 p.2 * polySymCheb q.1 q.2 =
      evalLin (fun r : ℕ × ℕ => polySymCheb r.1 r.2) (symChebMulTerms p q) := by
  rw [symChebMulTerms, evalLin_append, polySymCheb_cgPairList, polySymCheb_cgPairList]
  unfold polySymCheb
  rw [smul_mul_smul_comm]
  have hc : ((2 * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)))⁻¹ *
        (2 * (((q.1 : ℝ) + 1) * ((q.2 : ℝ) + 1)))⁻¹) =
      (4 * (((p.1 : ℝ) + 1) * ((q.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) * ((q.2 : ℝ) + 1)))⁻¹ := by
    have hp1 : ((p.1 : ℝ) + 1) ≠ 0 := by positivity
    have hp2 : ((p.2 : ℝ) + 1) ≠ 0 := by positivity
    have hq1 : ((q.1 : ℝ) + 1) ≠ 0 := by positivity
    have hq2 : ((q.2 : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hp1, hp2, hq1, hq2]
    ring
  have hc2 : (4 * (((p.1 : ℝ) + 1) * ((q.2 : ℝ) + 1) * ((p.2 : ℝ) + 1) * ((q.1 : ℝ) + 1)))⁻¹ =
      (4 * (((p.1 : ℝ) + 1) * ((q.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) * ((q.2 : ℝ) + 1)))⁻¹ := by
    congr 1; ring
  rw [hc, hc2, ← smul_add]
  congr 1
  simp only [map_mul]
  ring

private def polyMatScalarL : Poly2 →ₗ[ℝ] PolyMat where
  toFun p := Matrix.diagonal fun _ : Fin 6 => p
  map_add' p q := by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.add_apply, Matrix.diagonal_apply]
    split_ifs <;> simp
  map_smul' r p := by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.smul_apply, Matrix.diagonal_apply, RingHom.id_apply]
    split_ifs <;> simp

private lemma polyMatScalarL_apply (p : Poly2) :
    polyMatScalarL p = Matrix.diagonal (fun _ : Fin 6 => p) := rfl

private lemma polyMatScalarL_mul (p q : Poly2) :
    polyMatScalarL (p * q) = polyMatScalarL p * polyMatScalarL q := by
  rw [polyMatScalarL_apply, polyMatScalarL_apply, polyMatScalarL_apply,
    Matrix.diagonal_mul_diagonal]

private lemma polyMatScalarL_trace (p : Poly2) :
    (polyMatScalarL p).trace = (6 : ℝ) • p := by
  rw [polyMatScalarL_apply]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_apply_eq, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin]
  rw [nsmul_eq_mul, Algebra.smul_def, map_ofNat, Nat.cast_ofNat]

private def polyMatP : PolyMat :=
  (1 / 6 : ℝ) • Matrix.of fun (_ _ : Fin 6) => (1 : Poly2)

private lemma polyMatP_mul_self : polyMatP * polyMatP = polyMatP := by
  have hJ : (Matrix.of fun (_ _ : Fin 6) => (1 : Poly2)) *
      (Matrix.of fun (_ _ : Fin 6) => (1 : Poly2)) =
      (6 : ℝ) • Matrix.of fun (_ _ : Fin 6) => (1 : Poly2) := by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, mul_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [nsmul_eq_mul, Algebra.smul_def, map_ofNat, Nat.cast_ofNat]
  unfold polyMatP
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hJ, smul_smul]
  congr 1
  norm_num

private lemma evalChebT_one_polyMat (j : ℕ) : evalChebT (1 : PolyMat) j = 1 := by
  unfold evalChebT
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    match j with
    | 0 => simp [Polynomial.Chebyshev.T_zero]
    | 1 => simp [Polynomial.Chebyshev.T_one]
    | k + 2 =>
      rw [show ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 by push_cast; ring,
        Polynomial.Chebyshev.T_add_two, map_sub, map_mul, map_mul, map_ofNat, Polynomial.aeval_X]
      have h1 : (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [h1, ih (k + 1) (by omega), ih k (by omega), mul_one, mul_one,
        ← one_add_one_eq_two, add_sub_cancel_right]

private lemma evalDetTail_one_polyMatP (js : List ℕ) :
    evalDetTail (1 : PolyMat) polyMatP js = if js = [] then 1 else polyMatP := by
  induction js with
  | nil => simp [evalDetTail]
  | cons j rest ih =>
    simp only [evalDetTail, evalChebT_one_polyMat j, mul_one, ih, List.cons_ne_nil, ↓reduceIte]
    split_ifs
    · rw [mul_one]
    · exact polyMatP_mul_self

private def polyMatReal : Realization row5ConcreteSymbolicSystem PolyMat where
  evalB := evalChebT (1 : PolyMat)
  evalG s := match s with
    | .det => fun w => evalDetWord (1 : PolyMat) polyMatP w
    | .mel => fun g => evalChebT (1 : PolyMat) g.1 * polyMatScalarL (polySymCheb g.2.1 g.2.2)
  evalB_one := evalChebT_zero (1 : PolyMat)
  eval_mulB := evalChebT_mul (1 : PolyMat)
  eval_mulSide s g₁ g₂ := by
    cases s with
    | det => exact evalDetWord_mul (1 : PolyMat) polyMatP g₁ g₂
    | mel =>
      change (evalChebT (1 : PolyMat) g₁.1 * polyMatScalarL (polySymCheb g₁.2.1 g₁.2.2)) *
          (evalChebT (1 : PolyMat) g₂.1 * polyMatScalarL (polySymCheb g₂.2.1 g₂.2.2)) =
        evalLin (fun g : MelWord =>
          evalChebT (1 : PolyMat) g.1 * polyMatScalarL (polySymCheb g.2.1 g.2.2))
          (melWordMul g₁ g₂)
      rw [evalChebT_one_polyMat g₁.1, evalChebT_one_polyMat g₂.1, one_mul, one_mul,
        ← polyMatScalarL_mul, polySymCheb_mul, melWordMul, evalLin_bindCombo]
      have hstep : ∀ t ∈ chebBaseMul g₁.1 g₂.1,
          evalLin (fun g : MelWord =>
              evalChebT (1 : PolyMat) g.1 * polyMatScalarL (polySymCheb g.2.1 g.2.2))
            ((symChebMulTerms g₁.2 g₂.2).map fun u => (u.1, (t.2, u.2))) =
            polyMatScalarL
              (evalLin (fun r : ℕ × ℕ => polySymCheb r.1 r.2) (symChebMulTerms g₁.2 g₂.2)) := by
        intro t _
        rw [evalLin_map_snd', map_evalLin polyMatScalarL]
        exact evalLin_congr fun u _ => by rw [evalChebT_one_polyMat t.2, one_mul]
      rw [evalLin_congr (g := fun _ : ℕ => polyMatScalarL
        (evalLin (fun r : ℕ × ℕ => polySymCheb r.1 r.2) (symChebMulTerms g₁.2 g₂.2))) hstep]
      simp only [chebBaseMul, evalLin_cons, evalLin_nil, add_zero, ← add_smul]
      rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_smul]
  eval_actL s b g := by
    cases s with
    | det =>
      change evalChebT (1 : PolyMat) b * evalDetWord (1 : PolyMat) polyMatP g =
        evalLin (evalDetWord (1 : PolyMat) polyMatP) (detActL b g)
      rw [detActL, evalLin_map_snd' (f := fun j => (j, g.2))]
      simp only [evalDetWord, ← evalLin_mul_right, ← evalChebT_mul, mul_assoc]
    | mel =>
      change evalChebT (1 : PolyMat) b *
          (evalChebT (1 : PolyMat) g.1 * polyMatScalarL (polySymCheb g.2.1 g.2.2)) =
        evalLin (fun g' : MelWord =>
          evalChebT (1 : PolyMat) g'.1 * polyMatScalarL (polySymCheb g'.2.1 g'.2.2))
          (melActL b g)
      rw [melActL, evalLin_map_snd' (f := fun j => (j, g.2))]
      dsimp only
      rw [← evalLin_mul_right, ← evalChebT_mul, mul_assoc]
  eval_actR s g b := by
    cases s with
    | det =>
      change evalDetWord (1 : PolyMat) polyMatP g * evalChebT (1 : PolyMat) b =
        evalLin (evalDetWord (1 : PolyMat) polyMatP) (detWordMul g (b, []))
      have h := evalDetWord_mul (1 : PolyMat) polyMatP g (b, [])
      simpa [evalDetWord, evalDetTail] using h
    | mel =>
      change (evalChebT (1 : PolyMat) g.1 * polyMatScalarL (polySymCheb g.2.1 g.2.2)) *
          evalChebT (1 : PolyMat) b =
        evalLin (fun g' : MelWord =>
          evalChebT (1 : PolyMat) g'.1 * polyMatScalarL (polySymCheb g'.2.1 g'.2.2))
          (melActR g b)
      rw [melActR, evalLin_map_snd' (f := fun j => (j, g.2))]
      dsimp only
      rw [← evalLin_mul_right, ← evalChebT_mul, evalChebT_one_polyMat b,
        evalChebT_one_polyMat g.1]
      simp only [one_mul, mul_one]
  eval_exp_actL s b g := by
    cases s with
    | det =>
      change evalLin (fun g' => evalLin (evalChebT (1 : PolyMat))
          (detExpOfInner constSixthInnerExp g')) (detActL b g) =
        evalChebT (1 : PolyMat) b *
          evalLin (evalChebT (1 : PolyMat)) (detExpOfInner constSixthInnerExp g)
      rw [detActL, evalLin_map_snd' (f := fun j => (j, g.2)), evalLin_detExpOfInner]
      have hcongr : evalLin (fun j => evalLin (evalChebT (1 : PolyMat))
            (detExpOfInner constSixthInnerExp (j, g.2))) (chebBaseMul b g.1) =
          evalLin (fun j => match splitInitLast g.2 with
            | none => evalChebT (1 : PolyMat) j
            | some (mid, last) => evalChebT (1 : PolyMat) j * evalChebT (1 : PolyMat) last *
                evalLin (evalChebT (1 : PolyMat)) (constSixthInnerExp mid))
            (chebBaseMul b g.1) :=
        evalLin_congr fun t _ =>
          evalLin_detExpOfInner constSixthInnerExp (1 : PolyMat) (t.2, g.2)
      rw [hcongr]
      cases splitInitLast g.2 with
      | none =>
        dsimp only
        rw [← evalChebT_mul]
      | some p =>
        dsimp only
        rw [← evalLin_mul_right, ← evalLin_mul_right, ← evalChebT_mul]
        simp only [mul_assoc]
    | mel =>
      change evalLin (fun g' => evalLin (evalChebT (1 : PolyMat)) (melWordExp g')) (melActL b g) =
        evalChebT (1 : PolyMat) b * evalLin (evalChebT (1 : PolyMat)) (melWordExp g)
      rw [melActL, evalLin_map_snd' (f := fun j => (j, g.2))]
      by_cases h0 : g.2.1 = 0 ∧ g.2.2 = 0
      · simp only [melWordExp, h0, and_self, ↓reduceIte, evalLin_cons, evalLin_nil, one_smul,
          add_zero]
        rw [← evalChebT_mul]
      · simp only [melWordExp, h0, ↓reduceIte, evalLin_nil, mul_zero]
        simp [chebBaseMul, evalLin]
  eval_exp_actR s g b := by
    cases s with
    | det =>
      change evalLin (fun g' => evalLin (evalChebT (1 : PolyMat))
          (detExpOfInner constSixthInnerExp g')) (detWordMul g (b, [])) =
        evalLin (evalChebT (1 : PolyMat)) (detExpOfInner constSixthInnerExp g) *
          evalChebT (1 : PolyMat) b
      rw [evalLin_detExpOfInner]
      unfold detWordMul
      cases hsp : splitInitLast g.2 with
      | none =>
        dsimp only
        rw [evalLin_map_snd' (f := fun j => (j, ([] : List ℕ)))]
        have hcongr : evalLin (fun j => evalLin (evalChebT (1 : PolyMat))
              (detExpOfInner constSixthInnerExp (j, []))) (chebBaseMul g.1 b) =
            evalLin (evalChebT (1 : PolyMat)) (chebBaseMul g.1 b) :=
          evalLin_congr fun t _ => by simp [detExpOfInner, splitInitLast, evalLin]
        rw [hcongr, ← evalChebT_mul]
      | some p =>
        rcases p with ⟨mid, last⟩
        dsimp only
        rw [evalLin_map_snd' (f := fun j => (g.1, mid ++ [j]))]
        have hcongr : evalLin (fun j => evalLin (evalChebT (1 : PolyMat))
              (detExpOfInner constSixthInnerExp (g.1, mid ++ [j]))) (chebBaseMul last b) =
            evalLin (fun j => evalChebT (1 : PolyMat) g.1 * evalChebT (1 : PolyMat) j *
              evalLin (evalChebT (1 : PolyMat)) (constSixthInnerExp mid))
              (chebBaseMul last b) :=
          evalLin_congr fun t _ => by
            have hmid : splitInitLast (mid ++ [t.2]) = some (mid, t.2) := by
              have hs : ∀ l : List ℕ, splitInitLast (l ++ [t.2]) = some (l, t.2) := fun l => by
                induction l with
                | nil => rfl
                | cons x xs ih =>
                  cases xs with
                  | nil => simp [splitInitLast]
                  | cons y ys =>
                    rw [List.cons_append, List.cons_append, splitInitLast, ← List.cons_append, ih]
                    rfl
              exact hs mid
            simpa [hmid] using evalLin_detExpOfInner constSixthInnerExp (1 : PolyMat)
              (g.1, mid ++ [t.2])
        have hconst : evalLin (fun j => evalChebT (1 : PolyMat) g.1 * evalChebT (1 : PolyMat) j *
              evalLin (evalChebT (1 : PolyMat)) (constSixthInnerExp mid))
              (chebBaseMul last b) =
            evalLin (evalChebT (1 : PolyMat)) (chebBaseMul last b) *
              evalLin (evalChebT (1 : PolyMat)) (constSixthInnerExp mid) := by
          rw [evalLin_mul_right]
          exact evalLin_congr fun t _ => by rw [evalChebT_one_polyMat g.1, one_mul]
        rw [hcongr, hconst, ← evalChebT_mul,
          evalChebT_one_polyMat g.1, evalChebT_one_polyMat last, evalChebT_one_polyMat b]
        simp only [one_mul, mul_one]
    | mel =>
      change evalLin (fun g' => evalLin (evalChebT (1 : PolyMat)) (melWordExp g')) (melActR g b) =
        evalLin (evalChebT (1 : PolyMat)) (melWordExp g) * evalChebT (1 : PolyMat) b
      rw [melActR, evalLin_map_snd' (f := fun j => (j, g.2))]
      by_cases h0 : g.2.1 = 0 ∧ g.2.2 = 0
      · simp only [melWordExp, h0, and_self, ↓reduceIte, evalLin_cons, evalLin_nil, one_smul,
          add_zero]
        rw [← evalChebT_mul]
      · simp only [melWordExp, h0, ↓reduceIte, evalLin_nil, zero_mul]
        simp [chebBaseMul, evalLin]

private def polyMatTau : PolyMat →ₗ[ℝ] ℝ where
  toFun M := (1 / 6 : ℝ) * semiState2D M.trace
  map_add' M N := by rw [Matrix.trace_add, map_add, mul_add]
  map_smul' r M := by
    simp only [Matrix.trace_smul, map_smul, smul_eq_mul, RingHom.id_apply]
    ring

private lemma polyMatTau_one : polyMatTau 1 = 1 := by
  have h1 : (1 : PolyMat) = polyMatScalarL 1 := by
    refine Matrix.ext fun i j => ?_
    rw [polyMatScalarL_apply, Matrix.one_apply, Matrix.diagonal_apply]
  change (1 / 6 : ℝ) * semiState2D (1 : PolyMat).trace = 1
  rw [h1, polyMatScalarL_trace, map_smul, semiState2D_one, smul_eq_mul]
  norm_num

private lemma polyMatTau_P : polyMatTau polyMatP = 1 / 6 := by
  have htrP : polyMatP.trace = (1 : Poly2) := by
    rw [polyMatP, Matrix.trace_smul]
    have htrJ : (Matrix.of fun (_ _ : Fin 6) => (1 : Poly2)).trace = (6 : ℝ) • (1 : Poly2) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin]
      rw [nsmul_eq_mul, Algebra.smul_def, map_ofNat, Nat.cast_ofNat]
    rw [htrJ, smul_smul, show (1 / 6 : ℝ) * 6 = 1 by norm_num, one_smul]
  change (1 / 6 : ℝ) * semiState2D polyMatP.trace = 1 / 6
  rw [htrP, semiState2D_one, mul_one]

/-- Partial consistency witness for single-letter centering and bimodule/contraction laws of
`row5ConcreteSymbolicSystem` : constructs a tracial realization in
`Matrix (Fin 6) (Fin 6) (ℝ[X][X])` with a rank-1 projection `P` (`P^2 = P`, `τ(P) = 1/6`),
collapsed base `s = 1`, and commuting scalar Mellin variables `Φ_{a,b}(h₀, h₁)` (note that because
the Mellin variables commute with `P`, `τ[(P - 1/6) Φ_{1,0} (P - 1/6) Φ_{1,0}] = 5 / 288 ≠ 0`,
so this witnesses single-letter centering and bimodule laws rather than amalgamated freeness of
alternating words of length `≥ 2`). -/
theorem exists_tracial_row5Symbolic_realization :
    ∃ (A : Type) (_ : Ring A) (_ : Algebra ℝ A)
      (R : Realization row5ConcreteSymbolicSystem A) (τ : A →ₗ[ℝ] ℝ),
      (∀ x y : A, τ (x * y) = τ (y * x)) ∧
      R.evalG .det detWordP * R.evalG .det detWordP = R.evalG .det detWordP ∧
      τ (R.evalG .det detWordP) = 1 / 6 ∧
      (∀ (s : Side) (g : row5ConcreteSymbolicSystem.Gen s), τ (evalCentered R s g) = 0) := by
  refine ⟨PolyMat, inferInstance, inferInstance, polyMatReal, polyMatTau, ?_, ?_, ?_, ?_⟩
  · intro x y
    change (1 / 6 : ℝ) * semiState2D (x * y).trace = (1 / 6 : ℝ) * semiState2D (y * x).trace
    rw [Matrix.trace_mul_comm]
  · change evalDetWord (1 : PolyMat) polyMatP detWordP *
        evalDetWord (1 : PolyMat) polyMatP detWordP =
      evalDetWord (1 : PolyMat) polyMatP detWordP
    simp only [evalDetWord, detWordP, evalChebT_one_polyMat 0, one_mul, evalDetTail_one_polyMatP,
      List.cons_ne_nil, ↓reduceIte, polyMatP_mul_self]
  · change polyMatTau (evalDetWord (1 : PolyMat) polyMatP detWordP) = 1 / 6
    simp only [evalDetWord, detWordP, evalChebT_one_polyMat 0, one_mul, evalDetTail_one_polyMatP,
      List.cons_ne_nil, ↓reduceIte, polyMatTau_P]
  · intro s g
    rw [evalCentered, map_sub, evalExp]
    cases s with
    | det =>
      change polyMatTau (evalDetWord (1 : PolyMat) polyMatP g) -
          polyMatTau (evalLin (evalChebT (1 : PolyMat))
            (detExpOfInner constSixthInnerExp g)) = 0
      rw [evalLin_detExpOfInner]
      cases hsp : splitInitLast g.2 with
      | none =>
        have hnil : g.2 = [] := (splitInitLast_none_iff g.2).mp hsp
        simp [evalDetWord, hnil, evalDetTail, evalChebT_one_polyMat]
      | some p =>
        have hne : g.2 ≠ [] := fun h => by
          rw [h, splitInitLast] at hsp
          cases hsp
        simp only [evalDetWord, evalChebT_one_polyMat, one_mul, evalDetTail_one_polyMatP,
          hne, ↓reduceIte, constSixthInnerExp, evalLin_cons, evalLin_nil, add_zero, map_smul,
          polyMatTau_P, polyMatTau_one, smul_eq_mul]
        ring
    | mel =>
      change polyMatTau (evalChebT (1 : PolyMat) g.1 *
          polyMatScalarL (polySymCheb g.2.1 g.2.2)) -
          polyMatTau (evalLin (evalChebT (1 : PolyMat)) (melWordExp g)) = 0
      rw [evalChebT_one_polyMat g.1, one_mul]
      have hτ_sc : polyMatTau (polyMatScalarL (polySymCheb g.2.1 g.2.2)) =
          if g.2.1 = 0 ∧ g.2.2 = 0 then 1 else 0 := by
        change (1 / 6 : ℝ) * semiState2D (polyMatScalarL (polySymCheb g.2.1 g.2.2)).trace = _
        rw [polyMatScalarL_trace, map_smul, semiState2D_polySymCheb, smul_eq_mul]
        split_ifs <;> norm_num
      rw [hτ_sc]
      unfold melWordExp
      split_ifs <;> simp [evalLin, evalChebT_one_polyMat, polyMatTau_one]

end ChebyshevSymbolicSystem

/-! ## Section 4: Concrete finite-field ambient square/sine-space realization -/

section FiniteFieldSineSpace

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- Inclusion of `Spectral.localSet K` (`D_q`) into `Quartet.squareSet K` (`Q_q`). -/
def inclLocalToSquare (x : Spectral.localSet K) : Quartet.squareSet K :=
  ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp x.property).2.1⟩⟩

theorem inclLocalToSquare_injective : Function.Injective (inclLocalToSquare (K := K)) :=
  fun _ _ h => Subtype.ext (congrArg (fun z : Quartet.squareSet K => z.val) h)

/-- Zero-extension embedding of matrices on `localSet K` into matrices on `squareSet K`. -/
def embedLocalToSquare (M : Matrix (Spectral.localSet K) (Spectral.localSet K) ℝ) :
    Matrix (Quartet.squareSet K) (Quartet.squareSet K) ℝ :=
  Matrix.of fun x y =>
    if hx : x.val ∈ Spectral.localSet K then
      if hy : y.val ∈ Spectral.localSet K then M ⟨x.val, hx⟩ ⟨y.val, hy⟩ else 0
    else 0

theorem embedLocalToSquare_apply_incl (M : Matrix (Spectral.localSet K) (Spectral.localSet K) ℝ)
    (x y : Spectral.localSet K) :
    embedLocalToSquare M (inclLocalToSquare x) (inclLocalToSquare y) = M x y := by
  simp [embedLocalToSquare, inclLocalToSquare, x.property, y.property]

private lemma sum_squareSet_dite_localSet (f : Spectral.localSet K → ℝ) :
    (∑ z : Quartet.squareSet K,
      if hz : z.val ∈ Spectral.localSet K then f ⟨z.val, hz⟩ else 0) =
    ∑ z : Spectral.localSet K, f z := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (inclLocalToSquare (K := K))))]
  · rw [Finset.sum_image (fun a _ b _ h => inclLocalToSquare_injective h)]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp [inclLocalToSquare, z.property]
  · intro z _ hnot
    have hnotmem : z.val ∉ Spectral.localSet K := by
      intro hz
      apply hnot
      exact Finset.mem_image.mpr ⟨⟨z.val, hz⟩, Finset.mem_univ _, Subtype.ext rfl⟩
    simp [hnotmem]

theorem embedLocalToSquare_add (M N : Matrix (Spectral.localSet K) (Spectral.localSet K) ℝ) :
    embedLocalToSquare (M + N) = embedLocalToSquare M + embedLocalToSquare N := by
  ext x y
  simp only [embedLocalToSquare, Matrix.add_apply, Matrix.of_apply]
  split_ifs <;> simp

theorem embedLocalToSquare_smul (r : ℝ)
    (M : Matrix (Spectral.localSet K) (Spectral.localSet K) ℝ) :
    embedLocalToSquare (r • M) = r • embedLocalToSquare M := by
  ext x y
  simp only [embedLocalToSquare, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  split_ifs <;> simp

theorem embedLocalToSquare_trace (M : Matrix (Spectral.localSet K) (Spectral.localSet K) ℝ) :
    (embedLocalToSquare M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, embedLocalToSquare, Matrix.of_apply]
  have hcongr : (∑ x : Quartet.squareSet K,
      if hx : x.val ∈ Spectral.localSet K then
        if hy : x.val ∈ Spectral.localSet K then M ⟨x.val, hx⟩ ⟨x.val, hy⟩ else 0
      else 0) =
      ∑ x : Quartet.squareSet K,
        if hx : x.val ∈ Spectral.localSet K then M ⟨x.val, hx⟩ ⟨x.val, hx⟩ else 0 :=
    Finset.sum_congr rfl fun x _ => by split_ifs <;> rfl
  rw [hcongr]
  exact sum_squareSet_dite_localSet fun z => M z z

theorem embedLocalToSquare_mul_right_mul_embedLocalToSquare
    (L R : Matrix (Spectral.localSet K) (Spectral.localSet K) ℝ)
    (M : Matrix (Quartet.squareSet K) (Quartet.squareSet K) ℝ) :
    embedLocalToSquare L * M * embedLocalToSquare R =
      embedLocalToSquare
        (L * M.submatrix inclLocalToSquare inclLocalToSquare * R) := by
  ext x y
  simp only [Matrix.mul_apply, embedLocalToSquare, Matrix.of_apply, Matrix.submatrix_apply]
  by_cases hx : x.val ∈ Spectral.localSet K
  · by_cases hy : y.val ∈ Spectral.localSet K
    · simp only [hx, hy, ↓reduceDIte]
      have houter : ∀ v : Quartet.squareSet K,
          (∑ u : Quartet.squareSet K,
              (if hu : u.val ∈ Spectral.localSet K then L ⟨x.val, hx⟩ ⟨u.val, hu⟩ else 0) *
                M u v) *
            (if hv : v.val ∈ Spectral.localSet K then R ⟨v.val, hv⟩ ⟨y.val, hy⟩ else 0) =
          if hv : v.val ∈ Spectral.localSet K then
            (∑ u : Spectral.localSet K,
                L ⟨x.val, hx⟩ u * M (inclLocalToSquare u) (inclLocalToSquare ⟨v.val, hv⟩)) *
              R ⟨v.val, hv⟩ ⟨y.val, hy⟩
          else 0 := fun v => by
        by_cases hv : v.val ∈ Spectral.localSet K
        · simp only [hv, ↓reduceDIte]
          congr 1
          have hinner : (∑ u : Quartet.squareSet K,
              (if hu : u.val ∈ Spectral.localSet K then L ⟨x.val, hx⟩ ⟨u.val, hu⟩ else 0) *
                M u v) =
              ∑ u : Quartet.squareSet K,
                if hu : u.val ∈ Spectral.localSet K then
                  L ⟨x.val, hx⟩ ⟨u.val, hu⟩ *
                    M (inclLocalToSquare ⟨u.val, hu⟩) (inclLocalToSquare ⟨v.val, hv⟩)
                else 0 :=
            Finset.sum_congr rfl fun u _ => by
              by_cases hu : u.val ∈ Spectral.localSet K
              · simp [hu, inclLocalToSquare]
              · simp [hu]
          exact hinner.trans (sum_squareSet_dite_localSet fun u =>
            L ⟨x.val, hx⟩ u * M (inclLocalToSquare u) (inclLocalToSquare ⟨v.val, hv⟩))
        · simp [hv]
      rw [Finset.sum_congr rfl fun v _ => houter v]
      exact sum_squareSet_dite_localSet fun v =>
        (∑ u : Spectral.localSet K,
            L ⟨x.val, hx⟩ u * M (inclLocalToSquare u) (inclLocalToSquare v)) *
          R v ⟨y.val, hy⟩
    · simp [hx, hy]
  · simp [hx]

theorem embedLocalToSquare_mul (M N : Matrix (Spectral.localSet K) (Spectral.localSet K) ℝ) :
    embedLocalToSquare (M * N) = embedLocalToSquare M * embedLocalToSquare N := by
  ext x y
  simp only [Matrix.mul_apply, embedLocalToSquare, Matrix.of_apply]
  by_cases hx : x.val ∈ Spectral.localSet K
  · by_cases hy : y.val ∈ Spectral.localSet K
    · simp only [hx, hy, ↓reduceDIte]
      have hterm : ∀ z : Quartet.squareSet K,
          (if hz : z.val ∈ Spectral.localSet K then M ⟨x.val, hx⟩ ⟨z.val, hz⟩ else 0) *
            (if hz : z.val ∈ Spectral.localSet K then N ⟨z.val, hz⟩ ⟨y.val, hy⟩ else 0) =
          if hz : z.val ∈ Spectral.localSet K then
            M ⟨x.val, hx⟩ ⟨z.val, hz⟩ * N ⟨z.val, hz⟩ ⟨y.val, hy⟩
          else 0 := fun z => by
        by_cases hz : z.val ∈ Spectral.localSet K <;> simp [hz]
      rw [Finset.sum_congr rfl fun z _ => hterm z]
      exact (sum_squareSet_dite_localSet fun z => M ⟨x.val, hx⟩ z * N z ⟨y.val, hy⟩).symm
    · simp [hx, hy]
  · simp [hx]

/-- Ambient sign projection `P` on `Quartet.squareSet K` (`Q_q`), zero-extended from `D_q`. -/
def ambientSignProj (K : Type*) [Field K] [Fintype K] [DecidableEq K] :
    Matrix (Quartet.squareSet K) (Quartet.squareSet K) ℝ :=
  embedLocalToSquare (Quartet.signProj K)

/-- Ambient clean deterministic quartet operator `A` on `Quartet.squareSet K`. -/
def ambientCleanA (K : Type*) [Field K] [Fintype K] [DecidableEq K] (b : ℝ) :
    Matrix (Quartet.squareSet K) (Quartet.squareSet K) ℝ :=
  embedLocalToSquare (QuartetWordExpansion.cleanQuartetA K b)

/-- Uncompressed single-pair Mellin operator `(3 * b) • signedPairKernel K` on `squareSet K`. -/
def ambientMellinY (K : Type*) [Field K] [Fintype K] [DecidableEq K] (b : ℝ) :
    Matrix (Quartet.squareSet K) (Quartet.squareSet K) ℝ :=
  (3 * b) • Quartet.signedPairKernel K

theorem ambientSignProj_mul_self (hq : Fintype.card K % 4 = 1) :
    ambientSignProj K * ambientSignProj K = ambientSignProj K := by
  rw [ambientSignProj, ← embedLocalToSquare_mul, Quartet.signProj_mul_self hq]

theorem ambientSignProj_mul_ambientCleanA (hq : Fintype.card K % 4 = 1) (b : ℝ) :
    ambientSignProj K * ambientCleanA K b = ambientCleanA K b := by
  rw [ambientSignProj, ambientCleanA, ← embedLocalToSquare_mul,
    QuartetWordExpansion.signProj_mul_cleanQuartetA hq b]

theorem ambientCleanA_mul_ambientSignProj (hq : Fintype.card K % 4 = 1) (b : ℝ) :
    ambientCleanA K b * ambientSignProj K = ambientCleanA K b := by
  rw [ambientSignProj, ambientCleanA, ← embedLocalToSquare_mul,
    QuartetWordExpansion.cleanQuartetA_mul_signProj hq b]

private lemma permLocal_inv_left (hq : Fintype.card K % 4 = 1) (σ : Equiv.Perm (Fin 3))
    (x : Spectral.localSet K) :
    Quartet.permLocal hq σ⁻¹ (Quartet.permLocal hq σ x) = x := by
  apply Subtype.ext
  apply Option.some_injective
  rw [← Quartet.permLocal_spec hq, ← Quartet.permLocal_spec hq, ← Spectral.pgl2Act_mul,
    ← Quartet.permPGL_mul, inv_mul_cancel, Quartet.permPGL_one, Spectral.pgl2Act_one]

private lemma permLocal_inv_right (hq : Fintype.card K % 4 = 1) (σ : Equiv.Perm (Fin 3))
    (x : Spectral.localSet K) :
    Quartet.permLocal hq σ (Quartet.permLocal hq σ⁻¹ x) = x := by
  simpa using permLocal_inv_left hq σ⁻¹ x

private lemma permMat_apply_eq (hq : Fintype.card K % 4 = 1) (σ : Equiv.Perm (Fin 3))
    (x y : Spectral.localSet K) :
    Quartet.permMat K σ x y = if Quartet.permLocal hq σ y = x then 1 else 0 := by
  simp only [Quartet.permMat, Matrix.of_apply, Quartet.permLocal_spec hq, Option.some.injEq,
    Subtype.ext_iff]

theorem signProj_mul_permMat (hq : Fintype.card K % 4 = 1) (σ : Equiv.Perm (Fin 3)) :
    Quartet.signProj K * Quartet.permMat K σ =
      ((Equiv.Perm.sign σ : ℤ) : ℝ) • Quartet.signProj K := by
  rw [Quartet.signProj, Matrix.smul_mul, Matrix.sum_mul, smul_comm]
  congr 1
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun π => ?_
  rw [Matrix.smul_mul, ← Quartet.permMat_mul hq π σ, smul_smul]
  congr 1
  change ((Equiv.Perm.sign π : ℤ) : ℝ) =
    ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign (π * σ) : ℤ) : ℝ)
  have hsq : ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  simp only [map_mul, Units.val_mul, Int.cast_mul]
  linear_combination ((Equiv.Perm.sign π : ℤ) : ℝ) * hsq.symm

theorem permMat_mul_signProj (hq : Fintype.card K % 4 = 1) (σ : Equiv.Perm (Fin 3)) :
    Quartet.permMat K σ * Quartet.signProj K =
      ((Equiv.Perm.sign σ : ℤ) : ℝ) • Quartet.signProj K := by
  rw [Quartet.signProj, Matrix.mul_smul, Matrix.mul_sum, smul_comm]
  congr 1
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun π => ?_
  rw [Matrix.mul_smul, ← Quartet.permMat_mul hq σ π, smul_smul]
  congr 1
  change ((Equiv.Perm.sign π : ℤ) : ℝ) =
    ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign (σ * π) : ℤ) : ℝ)
  have hsq : ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  simp only [map_mul, Units.val_mul, Int.cast_mul]
  linear_combination ((Equiv.Perm.sign π : ℤ) : ℝ) * hsq.symm

private lemma permMat_mul_mul_permMat_inv (hq : Fintype.card K % 4 = 1) (σ : Equiv.Perm (Fin 3))
    (D : Matrix (Spectral.localSet K) (Spectral.localSet K) ℝ) :
    Quartet.permMat K σ⁻¹ * D * Quartet.permMat K σ =
      D.submatrix (Quartet.permLocal hq σ) (Quartet.permLocal hq σ) := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, permMat_apply_eq hq]
  rw [Finset.sum_eq_single (Quartet.permLocal hq σ y)]
  · simp only [↓reduceIte, mul_one]
    rw [Finset.sum_eq_single (Quartet.permLocal hq σ x)]
    · simp [permLocal_inv_left hq]
    · intro u _ hu
      have hne : Quartet.permLocal hq σ⁻¹ u ≠ x := fun h =>
        hu (by rw [← h, permLocal_inv_right hq])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro v _ hv
    have hne : Quartet.permLocal hq σ y ≠ v := Ne.symm hv
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem signProj_mul_submatrix_permLocal_mul_signProj (hq : Fintype.card K % 4 = 1)
    (σ : Equiv.Perm (Fin 3)) (D : Matrix (Spectral.localSet K) (Spectral.localSet K) ℝ) :
    Quartet.signProj K *
        D.submatrix (Quartet.permLocal hq σ) (Quartet.permLocal hq σ) *
        Quartet.signProj K =
      Quartet.signProj K * D * Quartet.signProj K := by
  have hinv : ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign σ⁻¹ : ℤ) : ℝ) = 1 := by
    rw [map_inv]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  calc Quartet.signProj K *
        D.submatrix (Quartet.permLocal hq σ) (Quartet.permLocal hq σ) *
        Quartet.signProj K
      = (Quartet.signProj K * Quartet.permMat K σ⁻¹) * D *
          (Quartet.permMat K σ * Quartet.signProj K) := by
        rw [← permMat_mul_mul_permMat_inv hq σ D]
        simp only [Matrix.mul_assoc]
    _ = (((Equiv.Perm.sign σ⁻¹ : ℤ) : ℝ) • Quartet.signProj K) * D *
          (((Equiv.Perm.sign σ : ℤ) : ℝ) • Quartet.signProj K) := by
        rw [signProj_mul_permMat hq, permMat_mul_signProj hq]
    _ = (((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign σ⁻¹ : ℤ) : ℝ)) •
          (Quartet.signProj K * D * Quartet.signProj K) := by
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    _ = Quartet.signProj K * D * Quartet.signProj K := by
        rw [hinv, one_smul]

private lemma permLocal_projConfR (hq : Fintype.card K % 4 = 1) (σ : Equiv.Perm (Fin 3))
    (x y : Spectral.localSet K) :
    Spectral.projConfR K (some (Quartet.permLocal hq σ x).val)
        (some (Quartet.permLocal hq σ y).val) =
      Spectral.projConfR K (some x.val) (some y.val) := by
  obtain ⟨G, hG⟩ := Matrix.ProjGenLinGroup.mk_surjective (Quartet.permPGL (K := K) σ)
  obtain ⟨hd, hs⟩ := Quartet.permPGL_switch_const hq σ G hG
  rw [← Quartet.permLocal_spec hq, ← Quartet.permLocal_spec hq, ← hG,
    Spectral.projConfR_switching hq, hd, one_mul,
    hs _ (.inr (.inr (.inr ⟨x, rfl⟩))), hs _ (.inr (.inr (.inr ⟨y, rfl⟩))), ← sq]
  have he : (quadraticChar K (Spectral.switchScale G (Quartet.refMark (σ⁻¹ 0)) : K) : ℝ) ^ 2 =
      1 := by
    exact_mod_cast quadraticChar_sq_one (Spectral.switchScale G (Quartet.refMark (σ⁻¹ 0))).ne_zero
  rw [he, one_mul]

private lemma rotated_signedPairKernel_apply (hq : Fintype.card K % 4 = 1)
    (σ : Equiv.Perm (Fin 3)) (x y : Spectral.localSet K) :
    ((Quartet.signedPairKernel K).submatrix inclLocalToSquare inclLocalToSquare).submatrix
        (Quartet.permLocal hq σ) (Quartet.permLocal hq σ) x y =
      if x = y then 0
      else Spectral.projConfR K (some x.val) (some y.val) *
        (1 / (4 * Real.sqrt (Fintype.card K : ℝ))) *
        Quartet.quartetV K (Quartet.refMark (σ⁻¹ 0)) (Quartet.refMark (σ⁻¹ 1))
          (some x.val) (some y.val) := by
  have hm : ∀ i : Fin 3, Quartet.refMark (K := K) i = none ∨ Quartet.refMark i = some (0 : K) ∨
      Quartet.refMark i = some (1 : K) ∨
      ∃ z : Spectral.localSet K, Quartet.refMark i = some z.val :=
    fun i => by fin_cases i <;> simp [Quartet.refMark]
  have hv := Quartet.quartetV_perm_invariance hq σ (hm (σ⁻¹ 0)) (hm (σ⁻¹ 1))
    (c := some x.val) (d := some y.val) (.inr (.inr (.inr ⟨x, rfl⟩)))
    (.inr (.inr (.inr ⟨y, rfl⟩)))
  simp only [Quartet.pgl2Act_permPGL, Quartet.permLocal_spec hq] at hv
  rw [show σ (σ⁻¹ 0) = 0 from σ.apply_symm_apply 0,
    show σ (σ⁻¹ 1) = 1 from σ.apply_symm_apply 1] at hv
  have hinj : Function.Injective (Quartet.permLocal hq σ) := fun a b h => by
    rw [← permLocal_inv_left hq σ a, ← permLocal_inv_left hq σ b, h]
  simp only [Matrix.submatrix_apply, Quartet.signedPairKernel, Quartet.unsignedPairKernel,
    Matrix.of_apply]
  simp only [inclLocalToSquare_injective.eq_iff, hinj.eq_iff]
  change Spectral.projConfR K (some (Quartet.permLocal hq σ x).val)
        (some (Quartet.permLocal hq σ y).val) *
      (if x = y then 0
        else 1 / (4 * Real.sqrt (Fintype.card K : ℝ)) *
          Quartet.quartetV K none (some 0) (some (Quartet.permLocal hq σ x).val)
            (some (Quartet.permLocal hq σ y).val)) = _
  have hv' : Quartet.quartetV K none (some 0)
      (some (Quartet.permLocal hq σ x).val) (some (Quartet.permLocal hq σ y).val) =
      Quartet.quartetV K (Quartet.refMark (σ⁻¹ 0)) (Quartet.refMark (σ⁻¹ 1))
        (some x.val) (some y.val) := hv
  rw [permLocal_projConfR hq, hv']
  by_cases hxy : x = y
  · simp [hxy]
  · simp only [hxy, ↓reduceIte]
    ring

/-- Exact 3-pair compression identity (`paper.tex:1261-1267`): compressing `3 • signedPairKernel`
by `signProj` reproduces `signProj * opB1 * signProj`. -/
theorem signProj_mul_signedPairKernel_mul_signProj (hq : Fintype.card K % 4 = 1) :
    Quartet.signProj K * Quartet.opB1 K * Quartet.signProj K =
      (3 : ℝ) • (Quartet.signProj K *
        (Quartet.signedPairKernel K).submatrix inclLocalToSquare inclLocalToSquare *
        Quartet.signProj K) := by
  let D := (Quartet.signedPairKernel K).submatrix inclLocalToSquare inclLocalToSquare
  let σ₂ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let σ₃ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 0 2
  have hop : Quartet.opB1 K =
      D + D.submatrix (Quartet.permLocal hq σ₂) (Quartet.permLocal hq σ₂) +
        D.submatrix (Quartet.permLocal hq σ₃) (Quartet.permLocal hq σ₃) := by
    ext x y
    have hD1 : D x y = if x = y then 0 else
        Spectral.projConfR K (some x.val) (some y.val) *
          (1 / (4 * Real.sqrt (Fintype.card K : ℝ))) *
          Quartet.quartetV K none (some 0) (some x.val) (some y.val) := by
      simp only [D, Matrix.submatrix_apply, Quartet.signedPairKernel, Quartet.unsignedPairKernel,
        Matrix.of_apply]
      simp only [inclLocalToSquare_injective.eq_iff]
      change Spectral.projConfR K (some x.val) (some y.val) *
          (if x = y then 0
            else 1 / (4 * Real.sqrt (Fintype.card K : ℝ)) *
              Quartet.quartetV K none (some 0) (some x.val) (some y.val)) = _
      by_cases hxy : x = y <;> simp [hxy, mul_assoc]
    have hD2 : D.submatrix (Quartet.permLocal hq σ₂) (Quartet.permLocal hq σ₂) x y =
        if x = y then 0 else
          Spectral.projConfR K (some x.val) (some y.val) *
            (1 / (4 * Real.sqrt (Fintype.card K : ℝ))) *
            Quartet.quartetV K (Quartet.refMark (σ₂⁻¹ 0)) (Quartet.refMark (σ₂⁻¹ 1))
              (some x.val) (some y.val) := rotated_signedPairKernel_apply hq σ₂ x y
    have hD3 : D.submatrix (Quartet.permLocal hq σ₃) (Quartet.permLocal hq σ₃) x y =
        if x = y then 0 else
          Spectral.projConfR K (some x.val) (some y.val) *
            (1 / (4 * Real.sqrt (Fintype.card K : ℝ))) *
            Quartet.quartetV K (Quartet.refMark (σ₃⁻¹ 0)) (Quartet.refMark (σ₃⁻¹ 1))
              (some x.val) (some y.val) := rotated_signedPairKernel_apply hq σ₃ x y
    simp only [Matrix.add_apply]
    rw [hD1, hD2, hD3, show σ₂⁻¹ 0 = 0 by decide, show σ₂⁻¹ 1 = 2 by decide,
      show σ₃⁻¹ 0 = 1 by decide, show σ₃⁻¹ 1 = 2 by decide]
    simp only [Quartet.opB1, Quartet.opB0, Matrix.of_apply, Quartet.refMark]
    by_cases hxy : x = y
    · simp [hxy]
    · simp only [hxy, ↓reduceIte]
      ring
  rw [hop, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
    signProj_mul_submatrix_permLocal_mul_signProj hq σ₂ D,
    signProj_mul_submatrix_permLocal_mul_signProj hq σ₃ D]
  ext x y
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Exact ambient compression identity on `Quartet.squareSet K`:
`ambientSignProj * ambientMellinY * ambientSignProj = embedLocalToSquare cleanQuartetB`. -/
theorem ambientSignProj_mul_ambientMellinY_mul_ambientSignProj (hq : Fintype.card K % 4 = 1)
    (b : ℝ) :
    ambientSignProj K * ambientMellinY K b * ambientSignProj K =
      embedLocalToSquare (QuartetWordExpansion.cleanQuartetB K b) := by
  rw [ambientSignProj, ambientMellinY, Matrix.mul_smul, Matrix.smul_mul,
    embedLocalToSquare_mul_right_mul_embedLocalToSquare, ← embedLocalToSquare_smul,
    QuartetWordExpansion.cleanQuartetB, signProj_mul_signedPairKernel_mul_signProj hq,
    smul_smul, mul_comm 3 b]

lemma permPGL_swap01_maps_squareSet (hq : Fintype.card K % 4 = 1)
    (x : Quartet.squareSet K) :
    ∃ y : Quartet.squareSet K,
      Spectral.pgl2Act (Quartet.permPGL (Equiv.swap (0 : Fin 3) 1)) (some x.val) = some y.val := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  have h0 : Spectral.pgl2Act (Quartet.permPGL (K := K) σ) none = some (0 : K) := by
    have h := Quartet.pgl2Act_permPGL (K := K) σ 0
    rw [show σ 0 = 1 by decide] at h
    simpa [Quartet.refMark] using h
  have h1 : Spectral.pgl2Act (Quartet.permPGL (K := K) σ) (some (0 : K)) = none := by
    have h := Quartet.pgl2Act_permPGL (K := K) σ 1
    rw [show σ 1 = 0 by decide] at h
    simpa [Quartet.refMark] using h
  have hx1 : quadraticChar K x.val = 1 := (Finset.mem_filter.mp x.property).2
  have hx0 : x.val ≠ 0 := by
    intro hxz
    rw [hxz, quadraticChar_zero] at hx1
    exact zero_ne_one hx1
  have hne_none : Spectral.pgl2Act (Quartet.permPGL σ) (some x.val) ≠ none := by
    intro hnone
    have heq :=
      (Spectral.pgl2Act_bijective (Quartet.permPGL (K := K) σ)).1 (hnone.trans h1.symm)
    exact hx0 (Option.some.inj heq)
  cases hgy : Spectral.pgl2Act (Quartet.permPGL σ) (some x.val) with
  | none => exact absurd hgy hne_none
  | some y =>
    obtain ⟨G, hG⟩ := Matrix.ProjGenLinGroup.mk_surjective (Quartet.permPGL (K := K) σ)
    have hdetR : (quadraticChar K (G : Matrix (Fin 2) (Fin 2) K).det : ℝ) = 1 :=
      (Quartet.permPGL_switch_const hq σ G hG).1
    have hdet : quadraticChar K (G : Matrix (Fin 2) (Fin 2) K).det = 1 :=
      Int.cast_eq_one.mp hdetR
    have htri := Spectral.projConferenceMatrix_triangle_switching hq G none (some 0) (some x.val)
    rw [hG, h0, h1, hgy, hdet, one_mul,
      Paley.Basic.projConferenceMatrix_some_none hq 0,
      Paley.Basic.projConferenceMatrix_none_some hq y,
      Paley.Basic.projConferenceMatrix_some_some hq y 0,
      Paley.Basic.projConferenceMatrix_none_some hq 0,
      Paley.Basic.projConferenceMatrix_some_some hq 0 x.val,
      Paley.Basic.projConferenceMatrix_some_none hq x.val,
      Paley.Basic.quadraticChar_sub_comm hq 0 x.val, sub_zero, sub_zero, hx1] at htri
    have hy : quadraticChar K y = 1 := by linarith
    exact ⟨⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩, rfl⟩

/-- Projective inversion map `x ↦ x⁻¹` on `Quartet.squareSet K`, realized via the `PGL₂(K)`
involution `permPGL (Equiv.swap 0 1)` swapping `(∞, 0)` and fixing `1`. -/
def invSquare (hq : Fintype.card K % 4 = 1) (x : Quartet.squareSet K) : Quartet.squareSet K :=
  Classical.choose (permPGL_swap01_maps_squareSet hq x)

private lemma invSquare_spec (hq : Fintype.card K % 4 = 1) (x : Quartet.squareSet K) :
    Spectral.pgl2Act (Quartet.permPGL (Equiv.swap (0 : Fin 3) 1)) (some x.val) =
      some (invSquare hq x).val :=
  Classical.choose_spec (permPGL_swap01_maps_squareSet hq x)

theorem invSquare_invSquare (hq : Fintype.card K % 4 = 1) (x : Quartet.squareSet K) :
    invSquare hq (invSquare hq x) = x := by
  apply Subtype.ext
  apply Option.some_injective
  rw [← invSquare_spec hq, ← invSquare_spec hq, ← Spectral.pgl2Act_mul, ← Quartet.permPGL_mul,
    show Equiv.swap (0 : Fin 3) 1 * Equiv.swap (0 : Fin 3) 1 = 1 by decide,
    Quartet.permPGL_one, Spectral.pgl2Act_one]

/-- Inversion permutation matrix `R_j` on `Quartet.squareSet K`. -/
def invPermMat (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) :
    Matrix (Quartet.squareSet K) (Quartet.squareSet K) ℝ :=
  Matrix.of fun x y => if invSquare hq y = x then 1 else 0

theorem invPermMat_mul_self (hq : Fintype.card K % 4 = 1) :
    invPermMat K hq * invPermMat K hq = 1 := by
  ext x y
  simp only [invPermMat, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (invSquare hq y)]
  · simp [invSquare_invSquare hq, eq_comm]
  · intro z _ hz
    have hne : invSquare hq y ≠ z := Ne.symm hz
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Orthogonal projection `J_sin = (1/2) (1 - R_j)` onto the sine space of functions on `Q_q`
odd under inversion `x ↦ x⁻¹` (`paper.tex:1215-1217`). -/
def sineProj (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) :
    Matrix (Quartet.squareSet K) (Quartet.squareSet K) ℝ :=
  (1 / 2 : ℝ) • (1 - invPermMat K hq)

theorem sineProj_mul_self (hq : Fintype.card K % 4 = 1) :
    sineProj K hq * sineProj K hq = sineProj K hq := by
  rw [sineProj, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_sub, one_mul, one_mul, mul_one, invPermMat_mul_self hq]
  ext x y
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  ring

private lemma permLocal_swap01_eq_inv (hq : Fintype.card K % 4 = 1) (x : Spectral.localSet K) :
    inclLocalToSquare (Quartet.permLocal hq (Equiv.swap (0 : Fin 3) 1) x) =
      invSquare hq (inclLocalToSquare x) := by
  apply Subtype.ext
  apply Option.some_injective
  have h1 := Quartet.permLocal_spec hq (Equiv.swap (0 : Fin 3) 1) x
  have h2 := invSquare_spec hq (inclLocalToSquare x)
  exact h1.symm.trans h2

private lemma invSquare_mem_localSet_iff (hq : Fintype.card K % 4 = 1)
    (x : Quartet.squareSet K) :
    (invSquare hq x).val ∈ Spectral.localSet K ↔ x.val ∈ Spectral.localSet K := by
  have hdir : ∀ z : Quartet.squareSet K,
      z.val ∈ Spectral.localSet K → (invSquare hq z).val ∈ Spectral.localSet K := fun z hz => by
    have h := permLocal_swap01_eq_inv hq ⟨z.val, hz⟩
    have hval : (invSquare hq z).val =
        (Quartet.permLocal hq (Equiv.swap (0 : Fin 3) 1) ⟨z.val, hz⟩).val :=
      (congrArg (fun u : Quartet.squareSet K => u.val) h).symm
    rw [hval]
    exact (Quartet.permLocal hq (Equiv.swap (0 : Fin 3) 1) ⟨z.val, hz⟩).property
  exact ⟨fun h => by simpa [invSquare_invSquare hq] using hdir (invSquare hq x) h, hdir x⟩

private lemma invPermMat_mul_ambientSignProj (hq : Fintype.card K % 4 = 1) :
    invPermMat K hq * ambientSignProj K = -ambientSignProj K := by
  have hswap_inv : (Equiv.swap (0 : Fin 3) 1)⁻¹ = Equiv.swap (0 : Fin 3) 1 := by decide
  have hsign : ((Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) : ℤ) : ℝ) = -1 := by
    rw [Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)]
    simp
  have hmul : Quartet.permMat K (Equiv.swap (0 : Fin 3) 1) * Quartet.signProj K =
      -Quartet.signProj K := by
    rw [permMat_mul_signProj hq, hsign, neg_one_smul]
  have hcomp : invPermMat K hq * ambientSignProj K =
      embedLocalToSquare (Quartet.permMat K (Equiv.swap (0 : Fin 3) 1) * Quartet.signProj K) := by
    ext x y
    simp only [invPermMat, ambientSignProj, embedLocalToSquare, Matrix.mul_apply, Matrix.of_apply,
      permMat_apply_eq hq]
    rw [Finset.sum_eq_single (invSquare hq x)]
    · simp only [invSquare_invSquare hq, ↓reduceIte, one_mul]
      by_cases hx : x.val ∈ Spectral.localSet K
      · have hix : (invSquare hq x).val ∈ Spectral.localSet K :=
          (invSquare_mem_localSet_iff hq x).mpr hx
        by_cases hy : y.val ∈ Spectral.localSet K
        · simp only [hx, hix, hy, ↓reduceDIte]
          rw [Finset.sum_eq_single (Quartet.permLocal hq (Equiv.swap (0 : Fin 3) 1) ⟨x.val, hx⟩)]
          · have hswap : Quartet.permLocal hq (Equiv.swap (0 : Fin 3) 1)
                (Quartet.permLocal hq (Equiv.swap (0 : Fin 3) 1) ⟨x.val, hx⟩) = ⟨x.val, hx⟩ := by
              simpa [hswap_inv] using
                permLocal_inv_left hq (Equiv.swap (0 : Fin 3) 1) ⟨x.val, hx⟩
            have hix_eq : (⟨(invSquare hq x).val, hix⟩ : Spectral.localSet K) =
                Quartet.permLocal hq (Equiv.swap (0 : Fin 3) 1) ⟨x.val, hx⟩ :=
              inclLocalToSquare_injective (permLocal_swap01_eq_inv hq ⟨x.val, hx⟩).symm
            rw [hswap, hix_eq]
            simp
          · intro z _ hz
            have hne : Quartet.permLocal hq (Equiv.swap (0 : Fin 3) 1) z ≠ ⟨x.val, hx⟩ := by
              intro h
              apply hz
              have h2 := congrArg (Quartet.permLocal hq (Equiv.swap (0 : Fin 3) 1)) h
              have hinv' : Quartet.permLocal hq (Equiv.swap (0 : Fin 3) 1)
                  (Quartet.permLocal hq (Equiv.swap (0 : Fin 3) 1) z) = z := by
                simpa [hswap_inv] using
                  permLocal_inv_left hq (Equiv.swap (0 : Fin 3) 1) z
              exact hinv'.symm.trans h2
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp [hx, hix, hy]
      · have hix : (invSquare hq x).val ∉ Spectral.localSet K :=
          mt (invSquare_mem_localSet_iff hq x).mp hx
        simp [hx, hix]
    · intro z _ hz
      have hne : invSquare hq z ≠ x := fun h => hz (by rw [← h, invSquare_invSquare hq])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hcomp, hmul, ← neg_one_smul ℝ (Quartet.signProj K), embedLocalToSquare_smul, neg_one_smul]
  rfl

private lemma ambientSignProj_mul_invPermMat (hq : Fintype.card K % 4 = 1) :
    ambientSignProj K * invPermMat K hq = -ambientSignProj K := by
  have hsymP : (ambientSignProj K)ᵀ = ambientSignProj K := by
    ext x y
    simp only [ambientSignProj, embedLocalToSquare, Matrix.transpose_apply, Matrix.of_apply]
    by_cases hx : x.val ∈ Spectral.localSet K <;> by_cases hy : y.val ∈ Spectral.localSet K
    · simp only [hx, hy, ↓reduceDIte]
      exact congrArg (fun M : Matrix (Spectral.localSet K) (Spectral.localSet K) ℝ =>
        M ⟨x.val, hx⟩ ⟨y.val, hy⟩) Quartet.signProj_isSymm.eq
    · simp [hx, hy]
    · simp [hx, hy]
    · simp [hx, hy]
  have hsymJ : (invPermMat K hq)ᵀ = invPermMat K hq := by
    ext x y
    simp only [invPermMat, Matrix.transpose_apply, Matrix.of_apply]
    have hiff : invSquare hq x = y ↔ invSquare hq y = x :=
      ⟨fun h => by rw [← h, invSquare_invSquare hq], fun h => by rw [← h, invSquare_invSquare hq]⟩
    simp [hiff]
  have ht := congrArg Matrix.transpose (invPermMat_mul_ambientSignProj hq)
  rw [Matrix.transpose_mul, Matrix.transpose_neg, hsymP, hsymJ] at ht
  exact ht

theorem sineProj_mul_ambientSignProj (hq : Fintype.card K % 4 = 1) :
    sineProj K hq * ambientSignProj K = ambientSignProj K := by
  rw [sineProj, Matrix.smul_mul, Matrix.sub_mul, one_mul, invPermMat_mul_ambientSignProj hq,
    sub_neg_eq_add]
  ext x y
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

theorem ambientSignProj_mul_sineProj (hq : Fintype.card K % 4 = 1) :
    ambientSignProj K * sineProj K hq = ambientSignProj K := by
  rw [sineProj, Matrix.mul_smul, Matrix.mul_sub, mul_one, ambientSignProj_mul_invPermMat hq,
    sub_neg_eq_add]
  ext x y
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

/-- Uncompressed single-pair Mellin operator restricted to the sine subspace `im(sineProj K hq)`. -/
def ambientMellinYSine (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) (b : ℝ) :
    Matrix (Quartet.squareSet K) (Quartet.squareSet K) ℝ :=
  sineProj K hq * ambientMellinY K b * sineProj K hq

/-- Prime-field specialization of `ambientMellinYSine` for `p ≡ 1 (mod 4)`. -/
def primeMellinYSine (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (b : ℝ) :
    Matrix (Quartet.squareSet (ZMod p)) (Quartet.squareSet (ZMod p)) ℝ :=
  ambientMellinYSine (ZMod p) (by simpa [ZMod.card] using hp) b

/-- Exact compression identity on the sine space:
`ambientSignProj * ambientMellinYSine * ambientSignProj = embedLocalToSquare cleanQuartetB`. -/
theorem ambientSignProj_mul_ambientMellinYSine_mul_ambientSignProj
    (hq : Fintype.card K % 4 = 1) (b : ℝ) :
    ambientSignProj K * ambientMellinYSine K hq b * ambientSignProj K =
      embedLocalToSquare (QuartetWordExpansion.cleanQuartetB K b) := by
  calc ambientSignProj K * ambientMellinYSine K hq b * ambientSignProj K
      = (ambientSignProj K * sineProj K hq) * ambientMellinY K b *
          (sineProj K hq * ambientSignProj K) := by
        unfold ambientMellinYSine
        simp only [Matrix.mul_assoc]
    _ = ambientSignProj K * ambientMellinY K b * ambientSignProj K := by
        rw [ambientSignProj_mul_sineProj hq, sineProj_mul_ambientSignProj hq]
    _ = embedLocalToSquare (QuartetWordExpansion.cleanQuartetB K b) :=
        ambientSignProj_mul_ambientMellinY_mul_ambientSignProj hq b

/-- Every nonempty binary word in `(ambientCleanA, P * ambientMellinYSine * P)` equals the
zero-extension of the corresponding binary word in `(cleanQuartetA, cleanQuartetB)`. -/
theorem wordProd_ambient_eq_embedLocalToSquare (hq : Fintype.card K % 4 = 1) (b : ℝ) :
    ∀ w : List Bool, w ≠ [] →
      QuartetWordExpansion.wordProd (ambientCleanA K b)
          (ambientSignProj K * ambientMellinYSine K hq b * ambientSignProj K) w =
        embedLocalToSquare
          (QuartetWordExpansion.wordProd (QuartetWordExpansion.cleanQuartetA K b)
            (QuartetWordExpansion.cleanQuartetB K b) w)
  | [], h => (h rfl).elim
  | [c], _ => by
    cases c with
    | false => simp [QuartetWordExpansion.wordProd, ambientCleanA]
    | true =>
      simp [QuartetWordExpansion.wordProd,
        ambientSignProj_mul_ambientMellinYSine_mul_ambientSignProj hq b]
  | c :: d :: rest, _ => by
    have ih := wordProd_ambient_eq_embedLocalToSquare hq b (d :: rest) (List.cons_ne_nil d rest)
    cases c with
    | false =>
      change ambientCleanA K b * QuartetWordExpansion.wordProd _ _ (d :: rest) =
        embedLocalToSquare (QuartetWordExpansion.cleanQuartetA K b *
          QuartetWordExpansion.wordProd _ _ (d :: rest))
      rw [ih, ambientCleanA, embedLocalToSquare_mul]
    | true =>
      change (ambientSignProj K * ambientMellinYSine K hq b * ambientSignProj K) *
          QuartetWordExpansion.wordProd _ _ (d :: rest) =
        embedLocalToSquare (QuartetWordExpansion.cleanQuartetB K b *
          QuartetWordExpansion.wordProd _ _ (d :: rest))
      rw [ih, ambientSignProj_mul_ambientMellinYSine_mul_ambientSignProj hq b,
        embedLocalToSquare_mul]

/-- Normalized ambient sine-space matrix trace `M ↦ M.trace / |D_p|` on the full matrix algebra
`Matrix (Quartet.squareSet (ZMod p)) (Quartet.squareSet (ZMod p)) ℝ`.
Note : on the full matrix unit `1`, `ambientSineTrace p 1 = |Q_p| / |D_p| → 2 ≠ 1`.
Realizations of `SymbolicAmalgSystem` must therefore target the sine corner algebra
`PrimeSineCorner p hp` with unit `sineProj` and normalized trace `sineCornerTrace p hp`
(`sineCornerTrace_one : sineCornerTrace p hp 1 = 1` for `13 ≤ p`). -/
def ambientSineTrace (p : ℕ) [Fact p.Prime] :
    Matrix (Quartet.squareSet (ZMod p)) (Quartet.squareSet (ZMod p)) ℝ →ₗ[ℝ] ℝ where
  toFun M := M.trace / ((Spectral.localSet (ZMod p)).card : ℝ)
  map_add' M N := by rw [Matrix.trace_add, add_div]
  map_smul' r M := by
    simp only [Matrix.trace_smul, smul_eq_mul, RingHom.id_apply]
    ring

theorem ambientSineTrace_tracial (p : ℕ) [Fact p.Prime]
    (M N : Matrix (Quartet.squareSet (ZMod p)) (Quartet.squareSet (ZMod p)) ℝ) :
    ambientSineTrace p (M * N) = ambientSineTrace p (N * M) := by
  change (M * N).trace / ((Spectral.localSet (ZMod p)).card : ℝ) =
    (N * M).trace / ((Spectral.localSet (ZMod p)).card : ℝ)
  rw [Matrix.trace_mul_comm]

theorem six_mul_ambientSineTrace_embedLocalToSquare (p : ℕ) [Fact p.Prime]
    (M : Matrix (Spectral.localSet (ZMod p)) (Spectral.localSet (ZMod p)) ℝ) :
    6 * ambientSineTrace p (embedLocalToSquare M) = finiteSignTrace p M := by
  change 6 * ((embedLocalToSquare M).trace / ((Spectral.localSet (ZMod p)).card : ℝ)) =
    6 * (M.trace / ((Spectral.localSet (ZMod p)).card : ℝ))
  rw [embedLocalToSquare_trace]

theorem six_mul_ambientSineTrace_wordProd (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (b : ℝ)
    {j : ℕ} (hj : 1 ≤ j) (w : Fin j → Bool) :
    6 * ambientSineTrace p
        (QuartetWordExpansion.wordProd (ambientCleanA (ZMod p) b)
          (ambientSignProj (ZMod p) * primeMellinYSine p hp b *
            ambientSignProj (ZMod p)) (List.ofFn w)) =
      finiteSignTrace p
        (QuartetWordExpansion.wordProd (QuartetWordExpansion.cleanQuartetA (ZMod p) b)
          (QuartetWordExpansion.cleanQuartetB (ZMod p) b) (List.ofFn w)) := by
  have hq : Fintype.card (ZMod p) % 4 = 1 := by simpa [ZMod.card] using hp
  have hne : List.ofFn w ≠ [] := by
    intro h
    have hl := congrArg List.length h
    simp only [List.length_ofFn, List.length_nil] at hl
    omega
  rw [primeMellinYSine, wordProd_ambient_eq_embedLocalToSquare hq b (List.ofFn w) hne,
    six_mul_ambientSineTrace_embedLocalToSquare]

/-- Exact cardinality of nonzero squares `Q_q = Quartet.squareSet K`: `2 |Q_q| = q - 1` for
`q ≡ 1 (mod 4)`. -/
theorem two_mul_card_squareSet (hq : Fintype.card K % 4 = 1) :
    2 * (Quartet.squareSet K).card = Fintype.card K - 1 := by
  have h2 : ringChar K ≠ 2 := Paley.Basic.ringChar_ne_two_of_card_mod_four hq
  let U : Finset K := Finset.univ.erase (0 : K)
  have hU_card : U.card = Fintype.card K - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : K)), Finset.card_univ]
  have hsum_ind : ∑ x ∈ U, (1 + quadraticChar K x) = 2 * ((Quartet.squareSet K).card : ℤ) := by
    have hterm : ∀ x ∈ U, (1 + quadraticChar K x : ℤ) =
        if x ∈ Quartet.squareSet K then 2 else 0 := fun x hx => by
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
      rcases quadraticChar_dichotomy (F := K) hx0 with hcx | hcx
      · have hmem : x ∈ Quartet.squareSet K := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hcx⟩
        rw [ite_eq_left hmem, hcx]
        norm_num
      · have hnot : x ∉ Quartet.squareSet K := by
          simp only [Quartet.squareSet, Finset.mem_filter, Finset.mem_univ, true_and, hcx]
          norm_num
        rw [ite_eq_right hnot, hcx]
        norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
    have hsub : Quartet.squareSet K ⊆ U := by
      intro x hx
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ x⟩
      rintro rfl
      have h0 : quadraticChar K (0 : K) = 1 := (Finset.mem_filter.mp hx).2
      rw [quadraticChar_zero] at h0
      exact zero_ne_one h0
    rw [Finset.inter_eq_right.mpr hsub]
    ring
  have hsum_val : ∑ x ∈ U, (1 + quadraticChar K x) = (Fintype.card K : ℤ) - 1 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hU_card]
    have htot := quadraticChar_sum_zero (F := K) h2
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K)), quadraticChar_zero, zero_add] at htot
    have hpos : 1 ≤ Fintype.card K := Fintype.card_pos (α := K)
    rw [htot, add_zero]
    omega
  have hint : 2 * ((Quartet.squareSet K).card : ℤ) = (Fintype.card K : ℤ) - 1 :=
    hsum_ind.symm.trans hsum_val
  omega

private lemma even_card_of_invol_ne {α : Type*} (f : α → α)
    (hf_inv : ∀ x, f (f x) = x) :
    ∀ (n : ℕ) (s : Finset α), s.card = n →
      (∀ x ∈ s, f x ∈ s) → (∀ x ∈ s, f x ≠ x) → Even s.card := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s hcard hclosed hne
    by_cases hempty : s = ∅
    · subst hempty; simp
    · obtain ⟨x, hx⟩ := Finset.ne_empty_iff_nonempty.mp hempty
      let s' := (s.erase x).erase (f x)
      have hfx : f x ∈ s.erase x := Finset.mem_erase.mpr ⟨hne x hx, hclosed x hx⟩
      have hcard' : s.card = s'.card + 2 := by
        have h1 : s'.card + 1 = (s.erase x).card := Finset.card_erase_add_one hfx
        have h2 : (s.erase x).card + 1 = s.card := Finset.card_erase_add_one hx
        omega
      have hclosed' : ∀ y ∈ s', f y ∈ s' := fun y hy => by
        rcases Finset.mem_erase.mp hy with ⟨hyfx, hy'⟩
        rcases Finset.mem_erase.mp hy' with ⟨hyx, hys⟩
        refine Finset.mem_erase.mpr ⟨fun h => hyx (by rw [← hf_inv y, h, hf_inv x]),
          Finset.mem_erase.mpr ⟨fun h => hyfx (by rw [← hf_inv y, h]), hclosed y hys⟩⟩
      have hne' : ∀ y ∈ s', f y ≠ y := fun y hy =>
        hne y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))
      have hev' := ih s'.card (by omega) s' rfl hclosed' hne'
      rw [hcard']
      exact hev'.add ⟨1, rfl⟩

/-- Inversion `x ↦ x⁻¹` has exactly two fixed points in `Q_q` for `q ≡ 1 (mod 4)` (at least `1`
since it fixes `1`, at most `2` by `card_pgl2Act_fixedPoints_le_two`, and even by involution
parity on the even-cardinality set `Q_q`), so `(invPermMat K hq).trace = 2`. -/
theorem invPermMat_trace (hq : Fintype.card K % 4 = 1) :
    (invPermMat K hq).trace = 2 := by
  let fix : Finset (Quartet.squareSet K) := Finset.univ.filter fun x => invSquare hq x = x
  let nonfix : Finset (Quartet.squareSet K) := Finset.univ.filter fun x => invSquare hq x ≠ x
  have hsplit : fix.card + nonfix.card = (Quartet.squareSet K).card := by
    have hdisj : Disjoint fix nonfix := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hunion : fix ∪ nonfix = Finset.univ := by
      ext x
      simp only [fix, nonfix, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro (em _)
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_coe]
  have hnonfix_even : Even nonfix.card :=
    even_card_of_invol_ne (invSquare hq) (invSquare_invSquare hq) nonfix.card nonfix rfl
      (fun x hx => by
        have hne : invSquare hq x ≠ x := (Finset.mem_filter.mp hx).2
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by rw [invSquare_invSquare hq]; exact hne.symm⟩)
      (fun x hx => (Finset.mem_filter.mp hx).2)
  have hQ_even : Even (Quartet.squareSet K).card := by
    have hq5 : 5 ≤ Fintype.card K := Paley.Basic.card_ge_five_of_card_mod_four hq
    have hQ := two_mul_card_squareSet hq
    have hD := Spectral.four_mul_card_localSet hq
    exact ⟨(Spectral.localSet K).card + 1, by omega⟩
  have hfix_ge_one : 1 ≤ fix.card := by
    let x₁ : Quartet.squareSet K := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
    have hx₁ : invSquare hq x₁ = x₁ := by
      apply Subtype.ext
      apply Option.some_injective
      rw [← invSquare_spec hq x₁]
      have h := Quartet.pgl2Act_permPGL (K := K) (Equiv.swap (0 : Fin 3) 1) 2
      rw [show Equiv.swap (0 : Fin 3) 1 2 = 2 by decide] at h
      simpa [Quartet.refMark, x₁] using h
    exact Finset.card_pos.mpr ⟨x₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₁⟩⟩
  have hg_ne : Quartet.permPGL (K := K) (Equiv.swap (0 : Fin 3) 1) ≠ 1 := by
    intro h1
    have h := Quartet.pgl2Act_permPGL (K := K) (Equiv.swap (0 : Fin 3) 1) 0
    rw [show Equiv.swap (0 : Fin 3) 1 0 = 1 by decide, h1, Spectral.pgl2Act_one] at h
    simp [Quartet.refMark] at h
  have hfix_le_two : fix.card ≤ 2 := by
    let g := Quartet.permPGL (K := K) (Equiv.swap (0 : Fin 3) 1)
    let emb : Quartet.squareSet K → Option K := fun x => some x.val
    have hemb_inj : Function.Injective emb := fun a b h => Subtype.ext (Option.some.inj h)
    have hsub : fix.image emb ⊆
        Finset.univ.filter fun u : Option K => Spectral.pgl2Act g u = u := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change Spectral.pgl2Act g (some x.val) = some x.val
      rw [invSquare_spec hq x, (Finset.mem_filter.mp hx).2]
    calc fix.card = (fix.image emb).card := (Finset.card_image_of_injective fix hemb_inj).symm
      _ ≤ (Finset.univ.filter fun u : Option K => Spectral.pgl2Act g u = u).card :=
          Finset.card_le_card hsub
      _ ≤ 2 := Quartet.card_pgl2Act_fixedPoints_le_two hg_ne
  rcases hnonfix_even with ⟨k, hk⟩
  rcases hQ_even with ⟨m, hm⟩
  have hfix_eq : fix.card = 2 := by omega
  simp only [Matrix.trace, Matrix.diag_apply, invPermMat, Matrix.of_apply]
  rw [← Finset.sum_subset (Finset.subset_univ fix)]
  · have h1 : ∀ x ∈ fix, (if invSquare hq x = x then (1 : ℝ) else 0) = 1 := fun x hx =>
      ite_eq_left (Finset.mem_filter.mp hx).2
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one, hfix_eq]
    norm_num
  · intro x _ hx
    have hne : invSquare hq x ≠ x := fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
    exact ite_eq_right hne

/-- Exact trace of the sine-space projection: `(sineProj K hq).trace = |D_q| = (q - 5) / 4`
for every finite field `K` with `|K| ≡ 1 (mod 4)`. -/
theorem trace_sineProj (hq : Fintype.card K % 4 = 1) :
    (sineProj K hq).trace = ((Spectral.localSet K).card : ℝ) := by
  have hq5 : 5 ≤ Fintype.card K := Paley.Basic.card_ge_five_of_card_mod_four hq
  have hQ := two_mul_card_squareSet hq
  have hD := Spectral.four_mul_card_localSet hq
  have hcard_nat : (Quartet.squareSet K).card = 2 * (Spectral.localSet K).card + 2 := by omega
  have hcard_real : ((Quartet.squareSet K).card : ℝ) =
      2 * ((Spectral.localSet K).card : ℝ) + 2 := by
    exact_mod_cast hcard_nat
  rw [sineProj, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one, Fintype.card_coe,
    invPermMat_trace hq, smul_eq_mul, hcard_real]
  ring

/-- The sine corner subalgebra `e_q M_{Q_q}(ℝ) e_q` (`e_q = sineProj K hq`), whose multiplicative
unit is `sineProj K hq` of trace `|D_q| = (q - 5) / 4` (resolving ). -/
structure SineCorner (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) where
  val : Matrix (Quartet.squareSet K) (Quartet.squareSet K) ℝ
  left_eq : sineProj K hq * val = val
  right_eq : val * sineProj K hq = val

namespace SineCorner

@[ext] theorem ext {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {hq : Fintype.card K % 4 = 1} {a b : SineCorner K hq} (h : a.val = b.val) : a = b := by
  cases a
  cases b
  cases h
  rfl

section Instances

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {hq : Fintype.card K % 4 = 1}

instance : Zero (SineCorner K hq) :=
  ⟨⟨0, Matrix.mul_zero _, Matrix.zero_mul _⟩⟩

instance : Add (SineCorner K hq) :=
  ⟨fun a b => ⟨a.val + b.val, by rw [Matrix.mul_add, a.left_eq, b.left_eq],
    by rw [Matrix.add_mul, a.right_eq, b.right_eq]⟩⟩

instance : Neg (SineCorner K hq) :=
  ⟨fun a => ⟨-a.val, by rw [Matrix.mul_neg, a.left_eq], by rw [Matrix.neg_mul, a.right_eq]⟩⟩

instance : Sub (SineCorner K hq) :=
  ⟨fun a b => ⟨a.val - b.val, by rw [Matrix.mul_sub, a.left_eq, b.left_eq],
    by rw [Matrix.sub_mul, a.right_eq, b.right_eq]⟩⟩

instance : One (SineCorner K hq) :=
  ⟨⟨sineProj K hq, sineProj_mul_self hq, sineProj_mul_self hq⟩⟩

instance : Mul (SineCorner K hq) :=
  ⟨fun a b => ⟨a.val * b.val, by rw [← Matrix.mul_assoc, a.left_eq],
    by rw [Matrix.mul_assoc, b.right_eq]⟩⟩

instance : SMul ℝ (SineCorner K hq) :=
  ⟨fun r a => ⟨r • a.val, by rw [Matrix.mul_smul, a.left_eq],
    by rw [Matrix.smul_mul, a.right_eq]⟩⟩

@[simp] theorem val_zero : (0 : SineCorner K hq).val = 0 := rfl
@[simp] theorem val_one : (1 : SineCorner K hq).val = sineProj K hq := rfl
@[simp] theorem val_add (a b : SineCorner K hq) : (a + b).val = a.val + b.val := rfl
@[simp] theorem val_neg (a : SineCorner K hq) : (-a).val = -a.val := rfl
@[simp] theorem val_sub (a b : SineCorner K hq) : (a - b).val = a.val - b.val := rfl
@[simp] theorem val_mul (a b : SineCorner K hq) : (a * b).val = a.val * b.val := rfl
@[simp] theorem val_smul (r : ℝ) (a : SineCorner K hq) : (r • a).val = r • a.val := rfl

instance : Ring (SineCorner K hq) where
  add_assoc a b c := SineCorner.ext (add_assoc a.val b.val c.val)
  zero_add a := SineCorner.ext (zero_add a.val)
  add_zero a := SineCorner.ext (add_zero a.val)
  nsmul := nsmulRec
  add_comm a b := SineCorner.ext (add_comm a.val b.val)
  zsmul := zsmulRec
  neg_add_cancel a := SineCorner.ext (neg_add_cancel a.val)
  sub_eq_add_neg a b := SineCorner.ext (sub_eq_add_neg a.val b.val)
  left_distrib a b c := SineCorner.ext (Matrix.mul_add a.val b.val c.val)
  right_distrib a b c := SineCorner.ext (Matrix.add_mul a.val b.val c.val)
  zero_mul a := SineCorner.ext (Matrix.zero_mul a.val)
  mul_zero a := SineCorner.ext (Matrix.mul_zero a.val)
  mul_assoc a b c := SineCorner.ext (Matrix.mul_assoc a.val b.val c.val)
  one_mul a := SineCorner.ext a.left_eq
  mul_one a := SineCorner.ext a.right_eq

instance : Algebra ℝ (SineCorner K hq) where
  algebraMap :=
    { toFun := fun r => r • (1 : SineCorner K hq)
      map_one' := SineCorner.ext (one_smul ℝ (sineProj K hq))
      map_mul' := fun r s => SineCorner.ext <| by
        change (r * s) • sineProj K hq = (r • sineProj K hq) * (s • sineProj K hq)
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, sineProj_mul_self hq]
      map_zero' := SineCorner.ext (zero_smul ℝ (sineProj K hq))
      map_add' := fun r s => SineCorner.ext (add_smul r s (sineProj K hq)) }
  commutes' r a := SineCorner.ext <| by
    change (r • sineProj K hq) * a.val = a.val * (r • sineProj K hq)
    rw [Matrix.smul_mul, Matrix.mul_smul, a.left_eq, a.right_eq]
  smul_def' r a := SineCorner.ext <| by
    change r • a.val = (r • sineProj K hq) * a.val
    rw [Matrix.smul_mul, a.left_eq]

end Instances

end SineCorner

/-- Prime-field sine corner algebra `e_p M_{Q_p}(ℝ) e_p` for `p ≡ 1 (mod 4)`. -/
abbrev PrimeSineCorner (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) :=
  SineCorner (ZMod p) (by simpa [ZMod.card] using hp)

theorem sineProj_mul_ambientCleanA (hq : Fintype.card K % 4 = 1) (b : ℝ) :
    sineProj K hq * ambientCleanA K b = ambientCleanA K b := by
  rw [← ambientSignProj_mul_ambientCleanA hq b, ← Matrix.mul_assoc,
    sineProj_mul_ambientSignProj hq]

theorem ambientCleanA_mul_sineProj (hq : Fintype.card K % 4 = 1) (b : ℝ) :
    ambientCleanA K b * sineProj K hq = ambientCleanA K b := by
  rw [← ambientCleanA_mul_ambientSignProj hq b, Matrix.mul_assoc,
    ambientSignProj_mul_sineProj hq]

theorem sineProj_mul_ambientMellinYSine (hq : Fintype.card K % 4 = 1) (b : ℝ) :
    sineProj K hq * ambientMellinYSine K hq b = ambientMellinYSine K hq b := by
  unfold ambientMellinYSine
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, sineProj_mul_self hq]

theorem ambientMellinYSine_mul_sineProj (hq : Fintype.card K % 4 = 1) (b : ℝ) :
    ambientMellinYSine K hq b * sineProj K hq = ambientMellinYSine K hq b := by
  unfold ambientMellinYSine
  rw [Matrix.mul_assoc, sineProj_mul_self hq]

/-- Sign projection `P` inside `SineCorner K hq`. -/
def sineCornerSignProj (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) : SineCorner K hq :=
  ⟨ambientSignProj K, sineProj_mul_ambientSignProj hq, ambientSignProj_mul_sineProj hq⟩

/-- Clean deterministic quartet operator `A` inside `SineCorner K hq`. -/
def sineCornerCleanA (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) (b : ℝ) : SineCorner K hq :=
  ⟨ambientCleanA K b, sineProj_mul_ambientCleanA hq b, ambientCleanA_mul_sineProj hq b⟩

/-- Uncompressed single-pair Mellin operator `Y` inside `SineCorner K hq`. -/
def sineCornerMellinY (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) (b : ℝ) : SineCorner K hq :=
  ⟨ambientMellinYSine K hq b,
    sineProj_mul_ambientMellinYSine hq b,
    ambientMellinYSine_mul_sineProj hq b⟩

/-- Unscaled deterministic quartet generator `(4 / 3) • (P (X² - (1 / 4) I) P)` inside
`SineCorner K hq`, matching `P T_2(s) P` (`paper.tex:1260-1263`). -/
def sineCornerPT2P (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) : SineCorner K hq :=
  (4 / 3 : ℝ) • sineCornerCleanA K hq 0

/-- Unscaled single-pair Mellin basis operator `2 • (e_q * signedPairKernel * e_q)` inside
`SineCorner K hq`, matching `Φ_{1,0} = (h₀ + h₁) / 4 = h / 2` (`paper.tex:1260-1263, 1308-1310`). -/
def sineCornerPhi10 (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) : SineCorner K hq :=
  ⟨(2 : ℝ) • (sineProj K hq * Quartet.signedPairKernel K * sineProj K hq),
    by rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, sineProj_mul_self hq],
    by rw [Matrix.smul_mul, Matrix.mul_assoc, sineProj_mul_self hq]⟩

theorem sineCornerSignProj_mul_self (hq : Fintype.card K % 4 = 1) :
    sineCornerSignProj K hq * sineCornerSignProj K hq = sineCornerSignProj K hq :=
  SineCorner.ext (ambientSignProj_mul_self hq)

theorem sineCornerSignProj_mul_cleanA (hq : Fintype.card K % 4 = 1) (b : ℝ) :
    sineCornerSignProj K hq * sineCornerCleanA K hq b = sineCornerCleanA K hq b :=
  SineCorner.ext (ambientSignProj_mul_ambientCleanA hq b)

theorem sineCornerCleanA_mul_signProj (hq : Fintype.card K % 4 = 1) (b : ℝ) :
    sineCornerCleanA K hq b * sineCornerSignProj K hq = sineCornerCleanA K hq b :=
  SineCorner.ext (ambientCleanA_mul_ambientSignProj hq b)

theorem sineCornerSignProj_mul_PT2P (hq : Fintype.card K % 4 = 1) :
    sineCornerSignProj K hq * sineCornerPT2P K hq = sineCornerPT2P K hq := by
  rw [sineCornerPT2P, mul_smul_comm, sineCornerSignProj_mul_cleanA]

theorem sineCornerPT2P_mul_signProj (hq : Fintype.card K % 4 = 1) :
    sineCornerPT2P K hq * sineCornerSignProj K hq = sineCornerPT2P K hq := by
  rw [sineCornerPT2P, smul_mul_assoc, sineCornerCleanA_mul_signProj]

/-- Exact `paper.tex:1260-1263` deterministic generator scaling in `SineCorner K hq`:
`(3 (1 - b) / 4) • sineCornerPT2P = sineCornerCleanA b`. -/
theorem row5ScaleA_smul_sineCornerPT2P (hq : Fintype.card K % 4 = 1) (b : ℝ) :
    row5ScaleA b • sineCornerPT2P K hq = sineCornerCleanA K hq b := by
  apply SineCorner.ext
  change (3 * (1 - b) / 4) • ((4 / 3 : ℝ) • ambientCleanA K 0) = ambientCleanA K b
  rw [smul_smul, show (3 * (1 - b) / 4) * (4 / 3 : ℝ) = 1 - b by ring,
    ambientCleanA, ambientCleanA, QuartetWordExpansion.cleanQuartetA,
    QuartetWordExpansion.cleanQuartetA, sub_zero, one_smul, embedLocalToSquare_smul]

/-- Exact `paper.tex:1260-1263, 1308-1310` Mellin generator scaling in `SineCorner K hq`:
`(3 b / 2) • sineCornerPhi10 = sineCornerMellinY b`. -/
theorem row5ScaleY_smul_sineCornerPhi10 (hq : Fintype.card K % 4 = 1) (b : ℝ) :
    row5ScaleY b • sineCornerPhi10 K hq = sineCornerMellinY K hq b := by
  apply SineCorner.ext
  change (3 * b / 2) • ((2 : ℝ) • (sineProj K hq * Quartet.signedPairKernel K * sineProj K hq)) =
    sineProj K hq * ((3 * b) • Quartet.signedPairKernel K) * sineProj K hq
  rw [smul_smul, show (3 * b / 2) * (2 : ℝ) = 3 * b by ring, Matrix.mul_smul, Matrix.smul_mul]

/-- Prime-field specializations of the sine-corner operators for `p ≡ 1 (mod 4)`. -/
def primeSineCornerSignProj (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) : PrimeSineCorner p hp :=
  sineCornerSignProj (ZMod p) (by simpa [ZMod.card] using hp)

def primeSineCornerCleanA (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (b : ℝ) :
    PrimeSineCorner p hp :=
  sineCornerCleanA (ZMod p) (by simpa [ZMod.card] using hp) b

def primeSineCornerMellinY (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (b : ℝ) :
    PrimeSineCorner p hp :=
  sineCornerMellinY (ZMod p) (by simpa [ZMod.card] using hp) b

def primeSineCornerPT2P (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) : PrimeSineCorner p hp :=
  sineCornerPT2P (ZMod p) (by simpa [ZMod.card] using hp)

def primeSineCornerPhi10 (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) : PrimeSineCorner p hp :=
  sineCornerPhi10 (ZMod p) (by simpa [ZMod.card] using hp)

/-- Normalized trace `M ↦ M.val.trace / |D_p|` on the sine corner algebra `PrimeSineCorner p hp`.
By `sineCornerTrace_one`, it is identically normalized (`sineCornerTrace p hp 1 = 1`) for every
prime `p ≡ 1 (mod 4)` with `13 ≤ p`. -/
def sineCornerTrace (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) :
    PrimeSineCorner p hp →ₗ[ℝ] ℝ where
  toFun M := M.val.trace / ((Spectral.localSet (ZMod p)).card : ℝ)
  map_add' M N := by
    change (M.val + N.val).trace / _ = _
    rw [Matrix.trace_add, add_div]
  map_smul' r M := by
    change (r • M.val).trace / _ = _
    simp only [Matrix.trace_smul, smul_eq_mul, RingHom.id_apply]
    ring

/-- Anti-regression theorem (traciality): `sineCornerTrace` is tracial on
`PrimeSineCorner p hp`. -/
theorem sineCornerTrace_tracial (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1)
    (M N : PrimeSineCorner p hp) :
    sineCornerTrace p hp (M * N) = sineCornerTrace p hp (N * M) := by
  change (M.val * N.val).trace / ((Spectral.localSet (ZMod p)).card : ℝ) =
    (N.val * M.val).trace / ((Spectral.localSet (ZMod p)).card : ℝ)
  rw [Matrix.trace_mul_comm]

/-- Anti-regression theorem (unit normalization): for every prime `p ≡ 1 (mod 4)` with
`13 ≤ p`, `sineCornerTrace p hp 1 = 1` identically, eliminating the `ambientSineTrace p 1 → 2` contradiction. -/
theorem sineCornerTrace_one (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (hp13 : 13 ≤ p) :
    sineCornerTrace p hp 1 = 1 := by
  have hq : Fintype.card (ZMod p) % 4 = 1 := by simpa [ZMod.card] using hp
  have hcard4 : 4 * (Spectral.localSet (ZMod p)).card = p - 5 := by
    simpa [ZMod.card] using Spectral.four_mul_card_localSet hq
  have hpos : 0 < (Spectral.localSet (ZMod p)).card := by omega
  have hne : ((Spectral.localSet (ZMod p)).card : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  change (sineProj (ZMod p) hq).trace / ((Spectral.localSet (ZMod p)).card : ℝ) = 1
  rw [trace_sineProj hq, div_self hne]

theorem wordProd_sineCorner_val (hq : Fintype.card K % 4 = 1) (b : ℝ) :
    ∀ w : List Bool, w ≠ [] →
      (QuartetWordExpansion.wordProd (sineCornerCleanA K hq b)
          (sineCornerSignProj K hq * sineCornerMellinY K hq b * sineCornerSignProj K hq) w).val =
        QuartetWordExpansion.wordProd (ambientCleanA K b)
          (ambientSignProj K * ambientMellinYSine K hq b * ambientSignProj K) w
  | [], h => (h rfl).elim
  | [c], _ => by
    cases c with
    | false =>
      change (sineCornerCleanA K hq b * 1).val = ambientCleanA K b * 1
      rw [mul_one, mul_one]
      rfl
    | true =>
      change ((sineCornerSignProj K hq * sineCornerMellinY K hq b *
          sineCornerSignProj K hq) * 1).val =
        (ambientSignProj K * ambientMellinYSine K hq b * ambientSignProj K) * 1
      rw [mul_one, mul_one]
      rfl
  | c :: d :: rest, _ => by
    have ih := wordProd_sineCorner_val hq b (d :: rest) (List.cons_ne_nil d rest)
    cases c with
    | false =>
      change (sineCornerCleanA K hq b).val *
          (QuartetWordExpansion.wordProd (sineCornerCleanA K hq b)
            (sineCornerSignProj K hq * sineCornerMellinY K hq b *
              sineCornerSignProj K hq) (d :: rest)).val =
        ambientCleanA K b * QuartetWordExpansion.wordProd (ambientCleanA K b)
          (ambientSignProj K * ambientMellinYSine K hq b * ambientSignProj K) (d :: rest)
      rw [ih]
      rfl
    | true =>
      change (sineCornerSignProj K hq * sineCornerMellinY K hq b *
            sineCornerSignProj K hq).val *
          (QuartetWordExpansion.wordProd (sineCornerCleanA K hq b)
            (sineCornerSignProj K hq * sineCornerMellinY K hq b *
              sineCornerSignProj K hq) (d :: rest)).val =
        (ambientSignProj K * ambientMellinYSine K hq b * ambientSignProj K) *
          QuartetWordExpansion.wordProd (ambientCleanA K b)
            (ambientSignProj K * ambientMellinYSine K hq b * ambientSignProj K) (d :: rest)
      rw [ih]
      rfl

/-- Exact word-trace agreement between `PrimeSineCorner p hp` (`sineCornerTrace`) and the
localized sign-space trace `finiteSignTrace p`. -/
theorem six_mul_sineCornerTrace_wordProd (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (b : ℝ)
    {j : ℕ} (hj : 1 ≤ j) (w : Fin j → Bool) :
    6 * sineCornerTrace p hp
        (QuartetWordExpansion.wordProd (primeSineCornerCleanA p hp b)
          (primeSineCornerSignProj p hp * primeSineCornerMellinY p hp b *
            primeSineCornerSignProj p hp) (List.ofFn w)) =
      finiteSignTrace p
        (QuartetWordExpansion.wordProd (QuartetWordExpansion.cleanQuartetA (ZMod p) b)
          (QuartetWordExpansion.cleanQuartetB (ZMod p) b) (List.ofFn w)) := by
  have hq : Fintype.card (ZMod p) % 4 = 1 := by simpa [ZMod.card] using hp
  have hne : List.ofFn w ≠ [] := by
    intro h
    have hl := congrArg List.length h
    simp only [List.length_ofFn, List.length_nil] at hl
    omega
  change 6 * ((QuartetWordExpansion.wordProd (primeSineCornerCleanA p hp b)
      (primeSineCornerSignProj p hp * primeSineCornerMellinY p hp b *
        primeSineCornerSignProj p hp) (List.ofFn w)).val.trace /
      ((Spectral.localSet (ZMod p)).card : ℝ)) = _
  rw [primeSineCornerCleanA, primeSineCornerSignProj, primeSineCornerMellinY,
    wordProd_sineCorner_val hq b (List.ofFn w) hne]
  exact six_mul_ambientSineTrace_wordProd p hp b hj w

end FiniteFieldSineSpace

/-! ## Section 5: Repaired Row 5 uncompressed transfer theorems over `PrimeSineCorner` -/

section Row5UncompressedTransfer

/-- Unit-normalized Table 1 Row 5 (`0.68634297`) bridge via uncompressed amalgamated centering
bookkeeping on the sine corner algebra `PrimeSineCorner p hp` (`13 ≤ p`, `sineCornerTrace p hp 1 =
1`), accepting explicit real generator scales `cA, cY` (`|cA| ≤ 1`, `|cY| ≤ 1`) so unscaled basis
generators (`P T_2(s) P`, `P`, `Φ_{1,0}`) can be carried directly (`paper.tex:1260`). -/
theorem paleyCliqueConst_lt_c68634297_of_uncompressed_scaled_centering
    (S : SymbolicAmalgSystem) (gA gP : S.Gen .det) (gY : S.Gen .mel)
    (cA cY : ℝ) (hcA : |cA| ≤ 1) (hcY : |cY| ≤ 1)
    {Amod : Type*} [Ring Amod] [Algebra ℝ Amod]
    (Rmod : Realization S Amod) (τmod : Amod →ₗ[ℝ] ℝ)
    (htrmod : ∀ x y, τmod (x * y) = τmod (y * x))
    (hmod_PP : Rmod.evalG .det gP * Rmod.evalG .det gP = Rmod.evalG .det gP)
    (hmod_PA : Rmod.evalG .det gP * Rmod.evalG .det gA = Rmod.evalG .det gA)
    (hmod_AP : Rmod.evalG .det gA * Rmod.evalG .det gP = Rmod.evalG .det gA)
    (hmod_single : ∀ (s : Side) (g : S.Gen s), τmod (evalCentered Rmod s g) = 0)
    (hmod_free : ∀ u : List (Sigma S.Gen), IsCyclicallyAlternating u →
      τmod (evalCenteredWord Rmod u) = 0)
    (hmod_moments : ∀ j : ℕ, 1 ≤ j →
      6 * τmod ((cA • Rmod.evalG .det gA +
          Rmod.evalG .det gP * (cY • Rmod.evalG .mel gY) * Rmod.evalG .det gP) ^ j) =
        QuartetFreeMoments.quartetFreeMoment j)
    (Rp : ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1), 13 ≤ p →
      Realization S (PrimeSineCorner p hp))
    (hRp_A : ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (hp13 : 13 ≤ p),
      cA • (Rp p hp hp13).evalG .det gA = primeSineCornerCleanA p hp (Quartet.qParamB : ℝ))
    (hRp_P : ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (hp13 : 13 ≤ p),
      (Rp p hp hp13).evalG .det gP = primeSineCornerSignProj p hp)
    (hRp_PA : ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (hp13 : 13 ≤ p),
      (Rp p hp hp13).evalG .det gP * (Rp p hp hp13).evalG .det gA = (Rp p hp hp13).evalG .det gA)
    (hRp_AP : ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (hp13 : 13 ≤ p),
      (Rp p hp hp13).evalG .det gA * (Rp p hp hp13).evalG .det gP = (Rp p hp hp13).evalG .det gA)
    (hRp_Y : ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (hp13 : 13 ≤ p),
      cY • (Rp p hp hp13).evalG .mel gY = primeSineCornerMellinY p hp (Quartet.qParamB : ℝ))
    (hmarg_alt : ∀ K' : ℝ, 0 < K' → ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ A₀ : ℝ, 0 < A₀ ∧
      ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p → ∀ (hp : p % 4 = 1) (hp13 : 13 ≤ p),
        ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ K' * Real.log (Real.log p) →
          let Lmax := 2 * j + 1
          let Dmax := Lmax * max (S.degG .det gA) (max (S.degG .det gP) (S.degG .mel gY))
          let err := (p : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (C₀ * (1 + (j : ℝ)) ^ A₀)
          (∀ b : S.Base, S.degB b ≤ Dmax →
            |sineCornerTrace p hp ((Rp p hp hp13).evalB b) - τmod (Rmod.evalB b)| ≤ err) ∧
          (∀ (s : Side) (g : S.Gen s), S.degG s g ≤ Dmax →
            |sineCornerTrace p hp ((Rp p hp hp13).evalG s g) - τmod (Rmod.evalG s g)| ≤ err) ∧
          (∀ u : List (Sigma S.Gen),
            IsCyclicallyAlternating u → u.length ≤ Lmax → totalDeg S u ≤ Dmax →
            |sineCornerTrace p hp (evalCenteredWord (Rp p hp hp13) u)| ≤ err)) :
    paleyCliqueConst < ((68634297 / 100000000 : ℝ) : EReal) := by
  let coeff : ∀ j : ℕ, (Fin j → Bool) → ℝ :=
    fun _ w => cA ^ countFalse (List.ofFn w) * cY ^ countTrue (List.ofFn w)
  let W : ∀ j : ℕ, (Fin j → Bool) → ℝ :=
    fun j w => 6 * (coeff j w *
      τmod (evalRaw Rmod (uncompressedQuartetWord gA gP gY (List.ofFn w))))
  have hsum : ∀ j : ℕ, 1 ≤ j →
      ∑ w : Fin j → Bool, W j w = QuartetFreeMoments.quartetFreeMoment j := by
    intro j hj
    rw [← hmod_moments j hj, QuartetWordExpansion.add_pow_eq_sum_words, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    dsimp only [W, coeff]
    rw [← evalRaw_uncompressedQuartetWord_scaled Rmod gA gP gY cA cY hmod_PP hmod_PA hmod_AP,
      map_smul, smul_eq_mul]
  refine QuartetUnconditionalMellin.paleyCliqueConst_lt_c68634297_of_word_conv W hsum ?_
  intro K' hK'
  obtain ⟨C₀, hC₀, A₀, _, N, hN⟩ := hmarg_alt K' hK'
  let A : ℝ := max A₀ 1
  let C : ℝ := C₀ + 9
  have hA_pos : 0 < A := lt_of_lt_of_le one_pos (le_max_right A₀ 1)
  have hC_pos : 0 < C := by dsimp only [C]; linarith
  refine ⟨C, hC_pos, A, hA_pos, max N 13, fun p _ hpN hp4 j hj hlog w => ?_⟩
  have hpN' : N ≤ p := le_trans (le_max_left N 13) hpN
  have hp13 : 13 ≤ p := le_trans (le_max_right N 13) hpN
  obtain ⟨hbase, hgen, halt⟩ := hN p hpN' hp4 hp13 j hj hlog
  have hq : Fintype.card (ZMod p) % 4 = 1 := by simpa [ZMod.card] using hp4
  let u := uncompressedQuartetWord gA gP gY (List.ofFn w)
  have hlen_u : u.length ≤ 2 * j + 1 := by
    simpa only [List.length_ofFn] using uncompressedQuartetWord_length_le gA gP gY (List.ofFn w)
  have hdeg_u : totalDeg S u ≤
      (2 * j + 1) * max (S.degG .det gA) (max (S.degG .det gP) (S.degG .mel gY)) := by
    simpa only [List.length_ofFn] using uncompressedQuartetWord_totalDeg_le gA gP gY (List.ofFn w)
  have herr_nn : 0 ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (C₀ * (1 + (j : ℝ)) ^ A₀) := by
    positivity
  have hcmp := abs_trace_sub_model_le_of_marginal_and_alt
    (Rp p hp4 hp13) (sineCornerTrace p hp4) (sineCornerTrace_tracial p hp4)
    Rmod τmod htrmod hmod_single hmod_free u herr_nn herr_nn
    (fun b hb => hbase b (hb.trans hdeg_u))
    (fun s g hg => hgen s g (hg.trans hdeg_u))
    (fun v hv hlv hdv => halt v hv (hlv.trans hlen_u) (hdv.trans hdeg_u))
  have hRp_PP : (Rp p hp4 hp13).evalG .det gP * (Rp p hp4 hp13).evalG .det gP =
      (Rp p hp4 hp13).evalG .det gP := by
    rw [hRp_P p hp4 hp13]
    exact sineCornerSignProj_mul_self hq
  have hval_p : 6 * (coeff j w * sineCornerTrace p hp4 (evalRaw (Rp p hp4 hp13) u)) =
      finiteSignTrace p (QuartetWordExpansion.wordProd
        (QuartetWordExpansion.cleanQuartetA (ZMod p) (Quartet.qParamB : ℝ))
        (QuartetWordExpansion.cleanQuartetB (ZMod p) (Quartet.qParamB : ℝ)) (List.ofFn w)) := by
    dsimp only [u, coeff]
    rw [← smul_eq_mul (cA ^ countFalse (List.ofFn w) * cY ^ countTrue (List.ofFn w)),
      ← map_smul (sineCornerTrace p hp4),
      evalRaw_uncompressedQuartetWord_scaled (Rp p hp4 hp13) gA gP gY cA cY
        hRp_PP (hRp_PA p hp4 hp13) (hRp_AP p hp4 hp13),
      hRp_A p hp4 hp13, hRp_P p hp4 hp13, hRp_Y p hp4 hp13]
    exact six_mul_sineCornerTrace_wordProd p hp4 (Quartet.qParamB : ℝ) hj w
  have hcoeff_le : |coeff j w| ≤ 1 := by
    dsimp only [coeff]
    rw [abs_mul, abs_pow, abs_pow]
    calc |cA| ^ countFalse (List.ofFn w) * |cY| ^ countTrue (List.ofFn w)
        ≤ 1 * 1 := mul_le_mul (pow_le_one₀ (abs_nonneg cA) hcA)
          (pow_le_one₀ (abs_nonneg cY) hcY) (pow_nonneg (abs_nonneg cY) _) zero_le_one
      _ = 1 := mul_one 1
  have hscaled :
      |finiteSignTrace p (QuartetWordExpansion.wordProd
          (QuartetWordExpansion.cleanQuartetA (ZMod p) (Quartet.qParamB : ℝ))
          (QuartetWordExpansion.cleanQuartetB (ZMod p) (Quartet.qParamB : ℝ)) (List.ofFn w)) -
        W j w| ≤
        6 * (3 * (10 : ℝ) ^ u.length *
          (((p : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (C₀ * (1 + (j : ℝ)) ^ A₀)) +
            ((p : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (C₀ * (1 + (j : ℝ)) ^ A₀)))) := by
    rw [← hval_p]
    dsimp only [W]
    rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    have h1 := mul_le_mul hcoeff_le hcmp (abs_nonneg _) zero_le_one
    rw [one_mul] at h1
    exact mul_le_mul_of_nonneg_left h1 (by norm_num)
  change |finiteSignTrace p (QuartetWordExpansion.wordProd
      (QuartetWordExpansion.cleanQuartetA (ZMod p) (Quartet.qParamB : ℝ))
      (QuartetWordExpansion.cleanQuartetB (ZMod p) (Quartet.qParamB : ℝ)) (List.ofFn w)) -
      W j w| ≤ _
  refine hscaled.trans ?_
  have hpow10 : (10 : ℝ) ^ u.length ≤ (10 : ℝ) ^ (2 * j + 1) :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) hlen_u
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h360 : (360 : ℝ) ≤ Real.exp 9 := by
    have h9 : (2 : ℝ) ^ 9 ≤ (Real.exp 1) ^ 9 := pow_le_pow_left₀ (by norm_num) h2e 9
    have hexp9 : (Real.exp 1) ^ 9 = Real.exp 9 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [hexp9] at h9
    norm_num at h9
    linarith
  have h100 : (100 : ℝ) ≤ Real.exp 7 := by
    have h7 : (2 : ℝ) ^ 7 ≤ (Real.exp 1) ^ 7 := pow_le_pow_left₀ (by norm_num) h2e 7
    have hexp7 : (Real.exp 1) ^ 7 = Real.exp 7 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [hexp7] at h7
    norm_num at h7
    linarith
  have h100pow : (100 : ℝ) ^ j ≤ Real.exp (7 * (j : ℝ)) := by
    have h1 : (100 : ℝ) ^ j ≤ (Real.exp 7) ^ j := pow_le_pow_left₀ (by norm_num) h100 j
    have h2 : (Real.exp 7) ^ j = Real.exp (7 * (j : ℝ)) := by
      rw [← Real.exp_natCast_mul, mul_comm]
    exact h1.trans_eq h2
  have hcoef : 36 * (10 : ℝ) ^ u.length ≤ Real.exp (9 * (1 + (j : ℝ))) := by
    have h1 : 36 * (10 : ℝ) ^ u.length ≤ 360 * (100 : ℝ) ^ j := by
      calc 36 * (10 : ℝ) ^ u.length
          ≤ 36 * (10 : ℝ) ^ (2 * j + 1) := mul_le_mul_of_nonneg_left hpow10 (by norm_num)
        _ = 360 * (100 : ℝ) ^ j := by
            rw [pow_succ, pow_mul, show (10 : ℝ) ^ 2 = 100 by norm_num]
            ring
    calc 36 * (10 : ℝ) ^ u.length
        ≤ 360 * (100 : ℝ) ^ j := h1
      _ ≤ Real.exp 9 * Real.exp (7 * (j : ℝ)) :=
          mul_le_mul h360 h100pow (by positivity) (Real.exp_pos _).le
      _ = Real.exp (9 + 7 * (j : ℝ)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (9 * (1 + (j : ℝ))) := by
          refine Real.exp_le_exp.mpr ?_
          linarith [Nat.cast_nonneg (α := ℝ) j]
  have hj1_ge : (1 : ℝ) ≤ 1 + (j : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hpow_A0 : (1 + (j : ℝ)) ^ A₀ ≤ (1 + (j : ℝ)) ^ A :=
    Real.rpow_le_rpow_of_exponent_le hj1_ge (le_max_left A₀ 1)
  have hpow_1 : 1 + (j : ℝ) ≤ (1 + (j : ℝ)) ^ A := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hj1_ge (le_max_right A₀ 1)
  have hcomb : 6 * (3 * (10 : ℝ) ^ u.length *
        (((p : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (C₀ * (1 + (j : ℝ)) ^ A₀)) +
          ((p : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (C₀ * (1 + (j : ℝ)) ^ A₀)))) =
      (p : ℝ) ^ (-(1 / 2 : ℝ)) *
        (36 * (10 : ℝ) ^ u.length * Real.exp (C₀ * (1 + (j : ℝ)) ^ A₀)) := by
    ring
  rw [hcomb]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (Nat.cast_nonneg p) _)
  calc 36 * (10 : ℝ) ^ u.length * Real.exp (C₀ * (1 + (j : ℝ)) ^ A₀)
      ≤ Real.exp (9 * (1 + (j : ℝ))) * Real.exp (C₀ * (1 + (j : ℝ)) ^ A₀) :=
        mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le
    _ = Real.exp (9 * (1 + (j : ℝ)) + C₀ * (1 + (j : ℝ)) ^ A₀) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (C * (1 + (j : ℝ)) ^ A) := by
        refine Real.exp_le_exp.mpr ?_
        dsimp only [C]
        nlinarith

/-- Repaired Table 1 Row 5 (`0.68634297`) bridge via uncompressed amalgamated centering
bookkeeping on the unit-normalized sine corner algebra `PrimeSineCorner p hp` (`13 ≤ p`,
`sineCornerTrace p hp 1 = 1`), fixing . -/
theorem paleyCliqueConst_lt_c68634297_of_uncompressed_centering
    (S : SymbolicAmalgSystem) (gA gP : S.Gen .det) (gY : S.Gen .mel)
    {Amod : Type*} [Ring Amod] [Algebra ℝ Amod]
    (Rmod : Realization S Amod) (τmod : Amod →ₗ[ℝ] ℝ)
    (htrmod : ∀ x y, τmod (x * y) = τmod (y * x))
    (hmod_PP : Rmod.evalG .det gP * Rmod.evalG .det gP = Rmod.evalG .det gP)
    (hmod_PA : Rmod.evalG .det gP * Rmod.evalG .det gA = Rmod.evalG .det gA)
    (hmod_AP : Rmod.evalG .det gA * Rmod.evalG .det gP = Rmod.evalG .det gA)
    (hmod_single : ∀ (s : Side) (g : S.Gen s), τmod (evalCentered Rmod s g) = 0)
    (hmod_free : ∀ u : List (Sigma S.Gen), IsCyclicallyAlternating u →
      τmod (evalCenteredWord Rmod u) = 0)
    (hmod_moments : ∀ j : ℕ, 1 ≤ j →
      6 * τmod ((Rmod.evalG .det gA +
          Rmod.evalG .det gP * Rmod.evalG .mel gY * Rmod.evalG .det gP) ^ j) =
        QuartetFreeMoments.quartetFreeMoment j)
    (Rp : ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1), 13 ≤ p →
      Realization S (PrimeSineCorner p hp))
    (hRp_A : ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (hp13 : 13 ≤ p),
      (Rp p hp hp13).evalG .det gA = primeSineCornerCleanA p hp (Quartet.qParamB : ℝ))
    (hRp_P : ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (hp13 : 13 ≤ p),
      (Rp p hp hp13).evalG .det gP = primeSineCornerSignProj p hp)
    (hRp_Y : ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (hp13 : 13 ≤ p),
      (Rp p hp hp13).evalG .mel gY = primeSineCornerMellinY p hp (Quartet.qParamB : ℝ))
    (hmarg_alt : ∀ K' : ℝ, 0 < K' → ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ A₀ : ℝ, 0 < A₀ ∧
      ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p → ∀ (hp : p % 4 = 1) (hp13 : 13 ≤ p),
        ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ K' * Real.log (Real.log p) →
          let Lmax := 2 * j + 1
          let Dmax := Lmax * max (S.degG .det gA) (max (S.degG .det gP) (S.degG .mel gY))
          let err := (p : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (C₀ * (1 + (j : ℝ)) ^ A₀)
          (∀ b : S.Base, S.degB b ≤ Dmax →
            |sineCornerTrace p hp ((Rp p hp hp13).evalB b) - τmod (Rmod.evalB b)| ≤ err) ∧
          (∀ (s : Side) (g : S.Gen s), S.degG s g ≤ Dmax →
            |sineCornerTrace p hp ((Rp p hp hp13).evalG s g) - τmod (Rmod.evalG s g)| ≤ err) ∧
          (∀ u : List (Sigma S.Gen),
            IsCyclicallyAlternating u → u.length ≤ Lmax → totalDeg S u ≤ Dmax →
            |sineCornerTrace p hp (evalCenteredWord (Rp p hp hp13) u)| ≤ err)) :
    paleyCliqueConst < ((68634297 / 100000000 : ℝ) : EReal) :=
  paleyCliqueConst_lt_c68634297_of_uncompressed_scaled_centering S gA gP gY 1 1
    (by norm_num) (by norm_num) Rmod τmod htrmod hmod_PP hmod_PA hmod_AP hmod_single hmod_free
    (fun j hj => by simpa only [one_smul] using hmod_moments j hj)
    Rp
    (fun p _ hp hp13 => by rw [one_smul]; exact hRp_A p hp hp13)
    hRp_P
    (fun p _ hp hp13 => by
      rw [hRp_P p hp hp13, hRp_A p hp hp13]
      exact sineCornerSignProj_mul_cleanA (by simpa [ZMod.card] using hp) _)
    (fun p _ hp hp13 => by
      rw [hRp_A p hp hp13, hRp_P p hp hp13]
      exact sineCornerCleanA_mul_signProj (by simpa [ZMod.card] using hp) _)
    (fun p _ hp hp13 => by rw [one_smul]; exact hRp_Y p hp hp13)
    hmarg_alt

/-- End-to-end repaired Row 5 (`0.68634297`) reduction combining the symmetric amalgamated model
moment theorem (`quartetFreeMoment_eq_symAmalgModel_trace`) with the unit-normalized sine-corner
uncompressed centering bridge (`paleyCliqueConst_lt_c68634297_of_uncompressed_centering`, fixing
). -/
theorem paleyCliqueConst_lt_c68634297_of_symAmalgModel_and_uncompressed_centering
    {M : Type*} [NormedRing M] [NormedAlgebra ℝ M] [CompleteSpace M]
    (L : quartetSymModel.dom →ₐ[ℝ] M) (hL : Continuous L)
    (C : M →L[ℝ] quartetSymModel.dom) (Sfree : Subalgebra ℝ M)
    (Y : M) (hY : Y ∈ Sfree) (hSfree : IsClosed (Sfree : Set M))
    (hbase_free : ∀ b, L (baseEmbed quartetSymModel b) ∈ Sfree)
    (hfix : ∀ a, C (L a) = a)
    (hbimod : ∀ a z b, C (L a * z * L b) = a * C z * b)
    (hfree_red : ∀ z, ReducedWord L C quartetSymModel.E Sfree z → C z = 0)
    (hcenter : ∀ g : B,
      ‖g‖ < Quartet.semicircleCauchy β₆ (2 * β₆ + 1) →
      quartetSymModel.E (C (centeredResolvent
        (Y - L (baseEmbed quartetSymModel (baseRTransform (avgCumulant β₆) g)))
        (L (baseEmbed quartetSymModel g)))) = 0)
    (htrM : ∀ x y : M,
      quartetTau (quartetSymModel.E (C (x * y))) =
        quartetTau (quartetSymModel.E (C (y * x))))
    (S : SymbolicAmalgSystem) (gA gP : S.Gen .det) (gY : S.Gen .mel)
    (Rmod : Realization S M)
    (hRmod_A : Rmod.evalG .det gA = L ⟨quartetSymModel.A, quartetSymModel.memA⟩)
    (hRmod_P : Rmod.evalG .det gP = L quartetSymModel.projection)
    (hRmod_Y : Rmod.evalG .mel gY = Y)
    (hmod_single : ∀ (s : Side) (g : S.Gen s),
      quartetTau (quartetSymModel.E (C (evalCentered Rmod s g))) = 0)
    (hmod_free : ∀ u : List (Sigma S.Gen), IsCyclicallyAlternating u →
      quartetTau (quartetSymModel.E (C (evalCenteredWord Rmod u))) = 0)
    (Rp : ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1), 13 ≤ p →
      Realization S (PrimeSineCorner p hp))
    (hRp_A : ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (hp13 : 13 ≤ p),
      (Rp p hp hp13).evalG .det gA = primeSineCornerCleanA p hp (Quartet.qParamB : ℝ))
    (hRp_P : ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (hp13 : 13 ≤ p),
      (Rp p hp hp13).evalG .det gP = primeSineCornerSignProj p hp)
    (hRp_Y : ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (hp13 : 13 ≤ p),
      (Rp p hp hp13).evalG .mel gY = primeSineCornerMellinY p hp (Quartet.qParamB : ℝ))
    (hmarg_alt : ∀ K' : ℝ, 0 < K' → ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ A₀ : ℝ, 0 < A₀ ∧
      ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p → ∀ (hp : p % 4 = 1) (hp13 : 13 ≤ p),
        ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ K' * Real.log (Real.log p) →
          let Lmax := 2 * j + 1
          let Dmax := Lmax * max (S.degG .det gA) (max (S.degG .det gP) (S.degG .mel gY))
          let err := (p : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (C₀ * (1 + (j : ℝ)) ^ A₀)
          (∀ b : S.Base, S.degB b ≤ Dmax →
            |sineCornerTrace p hp ((Rp p hp hp13).evalB b) -
              quartetTau (quartetSymModel.E (C (Rmod.evalB b)))| ≤ err) ∧
          (∀ (s : Side) (g : S.Gen s), S.degG s g ≤ Dmax →
            |sineCornerTrace p hp ((Rp p hp hp13).evalG s g) -
              quartetTau (quartetSymModel.E (C (Rmod.evalG s g)))| ≤ err) ∧
          (∀ u : List (Sigma S.Gen),
            IsCyclicallyAlternating u → u.length ≤ Lmax → totalDeg S u ≤ Dmax →
            |sineCornerTrace p hp (evalCenteredWord (Rp p hp hp13) u)| ≤ err)) :
    paleyCliqueConst < ((68634297 / 100000000 : ℝ) : EReal) := by
  let τmod : M →ₗ[ℝ] ℝ := ((quartetTau.comp quartetSymModel.E).comp C).toLinearMap
  have hmod_PP : Rmod.evalG .det gP * Rmod.evalG .det gP = Rmod.evalG .det gP := by
    rw [hRmod_P, ← map_mul]
    exact congrArg L (Subtype.ext quartetSymModel.proj)
  have hmod_PA : Rmod.evalG .det gP * Rmod.evalG .det gA = Rmod.evalG .det gA := by
    rw [hRmod_P, hRmod_A, ← map_mul]
    exact congrArg L (Subtype.ext quartetSymModel.leftA)
  have hmod_AP : Rmod.evalG .det gA * Rmod.evalG .det gP = Rmod.evalG .det gA := by
    rw [hRmod_A, hRmod_P, ← map_mul]
    exact congrArg L (Subtype.ext quartetSymModel.rightA)
  refine paleyCliqueConst_lt_c68634297_of_uncompressed_centering S gA gP gY Rmod τmod
    htrM hmod_PP hmod_PA hmod_AP hmod_single hmod_free (fun j hj => ?_)
    Rp hRp_A hRp_P hRp_Y hmarg_alt
  change 6 * quartetTau (quartetSymModel.E (C ((Rmod.evalG .det gA +
      Rmod.evalG .det gP * Rmod.evalG .mel gY * Rmod.evalG .det gP) ^ j))) = _
  rw [hRmod_A, hRmod_P, hRmod_Y]
  exact quartetFreeMoment_eq_symAmalgModel_trace L hL C Sfree Y hY hSfree hbase_free hfix hbimod
    hfree_red hcenter j hj

/-- Scaled-basis Row 5 (`0.68634297`) reduction carrying the `paper.tex:1260` generator scalings
`A = (3 (1 - b) / 4) • (P T_2(s) P)` and `Y = (3 b / 2) • Φ_{1,0}` explicitly (+
): accepts unscaled basis generators `(gPT2P, gP, gPhi10)` evaluating to
`(quartetSymPT2P, P, Φ_{1,0})` in `M` and `(primeSineCornerPT2P, P, primeSineCornerPhi10)` in
`PrimeSineCorner p hp`. -/
theorem paleyCliqueConst_lt_c68634297_of_symAmalgModel_scaled_basis
    {M : Type*} [NormedRing M] [NormedAlgebra ℝ M] [CompleteSpace M]
    (L : quartetSymModel.dom →ₐ[ℝ] M) (hL : Continuous L)
    (C : M →L[ℝ] quartetSymModel.dom) (Sfree : Subalgebra ℝ M)
    (Y : M) (hY : Y ∈ Sfree) (hSfree : IsClosed (Sfree : Set M))
    (hbase_free : ∀ b, L (baseEmbed quartetSymModel b) ∈ Sfree)
    (hfix : ∀ a, C (L a) = a)
    (hbimod : ∀ a z b, C (L a * z * L b) = a * C z * b)
    (hfree_red : ∀ z, ReducedWord L C quartetSymModel.E Sfree z → C z = 0)
    (hcenter : ∀ g : B,
      ‖g‖ < Quartet.semicircleCauchy β₆ (2 * β₆ + 1) →
      quartetSymModel.E (C (centeredResolvent
        (Y - L (baseEmbed quartetSymModel (baseRTransform (avgCumulant β₆) g)))
        (L (baseEmbed quartetSymModel g)))) = 0)
    (htrM : ∀ x y : M,
      quartetTau (quartetSymModel.E (C (x * y))) =
        quartetTau (quartetSymModel.E (C (y * x))))
    (S : SymbolicAmalgSystem) (gPT2P gP : S.Gen .det) (gPhi10 : S.Gen .mel)
    (Rmod : Realization S M)
    (hRmod_PT2P : Rmod.evalG .det gPT2P = L quartetSymPT2P)
    (hRmod_P : Rmod.evalG .det gP = L quartetSymModel.projection)
    (hRmod_Phi10 : row5ScaleY (Quartet.qParamB : ℝ) • Rmod.evalG .mel gPhi10 = Y)
    (hmod_single : ∀ (s : Side) (g : S.Gen s),
      quartetTau (quartetSymModel.E (C (evalCentered Rmod s g))) = 0)
    (hmod_free : ∀ u : List (Sigma S.Gen), IsCyclicallyAlternating u →
      quartetTau (quartetSymModel.E (C (evalCenteredWord Rmod u))) = 0)
    (Rp : ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1), 13 ≤ p →
      Realization S (PrimeSineCorner p hp))
    (hRp_PT2P : ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (hp13 : 13 ≤ p),
      (Rp p hp hp13).evalG .det gPT2P = primeSineCornerPT2P p hp)
    (hRp_P : ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (hp13 : 13 ≤ p),
      (Rp p hp hp13).evalG .det gP = primeSineCornerSignProj p hp)
    (hRp_Phi10 : ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (hp13 : 13 ≤ p),
      (Rp p hp hp13).evalG .mel gPhi10 = primeSineCornerPhi10 p hp)
    (hmarg_alt : ∀ K' : ℝ, 0 < K' → ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ A₀ : ℝ, 0 < A₀ ∧
      ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p → ∀ (hp : p % 4 = 1) (hp13 : 13 ≤ p),
        ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ K' * Real.log (Real.log p) →
          let Lmax := 2 * j + 1
          let Dmax :=
            Lmax * max (S.degG .det gPT2P) (max (S.degG .det gP) (S.degG .mel gPhi10))
          let err := (p : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (C₀ * (1 + (j : ℝ)) ^ A₀)
          (∀ b : S.Base, S.degB b ≤ Dmax →
            |sineCornerTrace p hp ((Rp p hp hp13).evalB b) -
              quartetTau (quartetSymModel.E (C (Rmod.evalB b)))| ≤ err) ∧
          (∀ (s : Side) (g : S.Gen s), S.degG s g ≤ Dmax →
            |sineCornerTrace p hp ((Rp p hp hp13).evalG s g) -
              quartetTau (quartetSymModel.E (C (Rmod.evalG s g)))| ≤ err) ∧
          (∀ u : List (Sigma S.Gen),
            IsCyclicallyAlternating u → u.length ≤ Lmax → totalDeg S u ≤ Dmax →
            |sineCornerTrace p hp (evalCenteredWord (Rp p hp hp13) u)| ≤ err)) :
    paleyCliqueConst < ((68634297 / 100000000 : ℝ) : EReal) := by
  let τmod : M →ₗ[ℝ] ℝ := ((quartetTau.comp quartetSymModel.E).comp C).toLinearMap
  have hmod_PP : Rmod.evalG .det gP * Rmod.evalG .det gP = Rmod.evalG .det gP := by
    rw [hRmod_P, ← map_mul]
    exact congrArg L (Subtype.ext quartetSymModel.proj)
  have hmod_PA : Rmod.evalG .det gP * Rmod.evalG .det gPT2P = Rmod.evalG .det gPT2P := by
    rw [hRmod_P, hRmod_PT2P, ← map_mul]
    exact congrArg L quartetSymPT2P_left
  have hmod_AP : Rmod.evalG .det gPT2P * Rmod.evalG .det gP = Rmod.evalG .det gPT2P := by
    rw [hRmod_PT2P, hRmod_P, ← map_mul]
    exact congrArg L quartetSymPT2P_right
  refine paleyCliqueConst_lt_c68634297_of_uncompressed_scaled_centering S gPT2P gP gPhi10
    (row5ScaleA (Quartet.qParamB : ℝ)) (row5ScaleY (Quartet.qParamB : ℝ))
    abs_row5ScaleA_qParamB_le_one abs_row5ScaleY_qParamB_le_one
    Rmod τmod htrM hmod_PP hmod_PA hmod_AP hmod_single hmod_free (fun j hj => ?_)
    Rp
    (fun p _ hp hp13 => by
      rw [hRp_PT2P p hp hp13]
      exact row5ScaleA_smul_sineCornerPT2P (by simpa [ZMod.card] using hp) (Quartet.qParamB : ℝ))
    hRp_P
    (fun p _ hp hp13 => by
      rw [hRp_P p hp hp13, hRp_PT2P p hp hp13]
      exact sineCornerSignProj_mul_PT2P (by simpa [ZMod.card] using hp))
    (fun p _ hp hp13 => by
      rw [hRp_PT2P p hp hp13, hRp_P p hp hp13]
      exact sineCornerPT2P_mul_signProj (by simpa [ZMod.card] using hp))
    (fun p _ hp hp13 => by
      rw [hRp_Phi10 p hp hp13]
      exact row5ScaleY_smul_sineCornerPhi10 (by simpa [ZMod.card] using hp) (Quartet.qParamB : ℝ))
    hmarg_alt
  change 6 * quartetTau (quartetSymModel.E (C ((row5ScaleA (Quartet.qParamB : ℝ) •
      Rmod.evalG .det gPT2P +
      Rmod.evalG .det gP * (row5ScaleY (Quartet.qParamB : ℝ) • Rmod.evalG .mel gPhi10) *
        Rmod.evalG .det gP) ^ j))) = _
  have hL_smul : row5ScaleA (Quartet.qParamB : ℝ) • L quartetSymPT2P =
      L (row5ScaleA (Quartet.qParamB : ℝ) • quartetSymPT2P) := by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul L, L.commutes]
  rw [hRmod_PT2P, hL_smul, row5ScaleA_smul_quartetSymPT2P, hRmod_P, hRmod_Phi10]
  exact quartetFreeMoment_eq_symAmalgModel_trace L hL C Sfree Y hY hSfree hbase_free hfix hbimod
    hfree_red hcenter j hj

end Row5UncompressedTransfer

end Paley.FreeProb.Row5SineSpaceModel
