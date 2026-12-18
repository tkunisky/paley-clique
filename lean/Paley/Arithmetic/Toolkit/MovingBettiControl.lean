/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.Toolkit.MovingAutomatonClosure
import all Paley.Arithmetic.Toolkit.MultiStepDilatedChains
import all Paley.Arithmetic.Toolkit.DilatedLegendreChains
import all Paley.Arithmetic.Toolkit.SheafPairingAndChains
import all Paley.Arithmetic.NecklaceKatzSealing
import all Paley.Arithmetic.NecklaceLocalFourier
import all Paley.Arithmetic.NecklaceMiddleConvStep
import all Paley.Arithmetic.TameEulerChar
import Paley.Arithmetic.TameRiemannHurwitz

/-!
# Betti numbers at the end of a signed moving chain

Excision subtracts the full rank for each new puncture.
For a quadratic twist we also use the character-sum expansion proved during propagation.
The arithmetic scalar in a rank-one return is kept throughout.

The two terms of `movingBetti` use the second sheaf and its dual.
For a rank-one seed against rank at least two, both dimensions equal (|S| - 1) times the rank.
The argument uses the actual sheaf constructed on the signed suffix.
A general `AutomatonRun` records only its degree-one trace and stage data.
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
variable {K : Type} [Field K] [Fintype K] [Fact (ringChar K ≠ 2)]
local notation "L" n:max => galoisExtension K n
local notation "q" => (Fintype.card K : ℝ)
local notation "N" => (Fintype.card Kˣ : ℝ)
local notation "U" => confTorusOp K
local notation "Q" => confTorusOp K * maskMat K true false * confTorusOp K

variable {ι : E →+* ℂ} {S T : Finset K} {r : ℕ}
  {F : WeilSheaf K 2 (puncturedAffineLine K S)}

/-- Excision on the same direct image. Every newly deleted point was lisse. -/
theorem euler_cutColumn (hf : F.IsLisse) (h : S ⊆ T)
    (rank : ∀ z, Module.finrank E (F.stalk z).carrier = r)
    (he : compactlySupportedEulerChar F = (1 - (S.card : ℤ)) * r) :
    compactlySupportedEulerChar (cutColumn F hf h) = (1 - (T.card : ℤ)) * r := by
  classical
  let D := puncturedDatum S F hf
  let f := fun a ↦ (rationalStalkRank D.directImage a : ℤ)
  have hS : compactlySupportedEulerChar F =
      compactlySupportedEulerChar D.directImage - ∑ a ∈ S, f a :=
    compactlySupportedEulerChar_puncturedAffineLine F
  have hT : compactlySupportedEulerChar D.directImage =
      compactlySupportedEulerChar (cutColumn F hf h) + ∑ a ∈ T, f a :=
    column_euler D T (covers_cut hf h)
  obtain ⟨z, hz⟩ := (puncturedAffineLine K S ↘ Spec (.of K)).exists_mem_finitePoints
  have hr (a : K) (ha : a ∈ T \ S) : f a = r := by
    have hx : (linePoint a).val ∈ Set.range D.j := by
      change _ ∈ Set.range (puncturedAffineLineIncl K S)
      rw [range_puncturedAffineLineIncl, linePoint_open]
      exact (Finset.mem_sdiff.mp ha).2
    exact congrArg Nat.cast ((point_rank D.directImage a).trans
      ((rank_on_open D _ hx ⟨z, hz⟩).trans (rank ⟨z, hz⟩)))
  have hd := Finset.sum_sdiff h (f := f)
  rw [Finset.sum_congr rfl hr, Finset.sum_const, nsmul_eq_mul,
    Finset.card_sdiff_of_subset h, Nat.cast_sub (Finset.card_le_card h)] at hd
  rw [he, hT, ← hd] at hS
  linear_combination -hS

theorem MovingProfile.cut (p : MovingProfile ι F r) (h : S ⊆ T) :
    MovingProfile ι (cutColumn F p.geom.1 h) r := by
  obtain ⟨g, w, d⟩ := columnSheaf_properties _ _ (covers_cut p.geom.1 h) p.geom p.pure p.rank
  exact ⟨g, w, d, euler_cutColumn p.geom.1 h p.rank p.euler⟩

/-- The all-extension trace has a finite expansion in quadratic character sums.
The signed propagation constructs this witness together with the profile. -/
@[no_expose] def MovingExpansion (F : WeilSheaf K 2 (puncturedAffineLine K S)) : Prop :=
  RegularExpansion S F

theorem MovingExpansion.cut (u : MovingExpansion F) (hf : F.IsLisse) (h : S ⊆ T) :
    MovingExpansion (cutColumn F hf h) :=
  ⟨_, RegularExpansion.direct u hf, fun n _ z ↦ column_all _ _ (covers_cut hf h) n z⟩

theorem MovingExpansion.signed_seed [DecidableEq K] (ι : E →+* ℂ) (y : Kˣ) :
    MovingExpansion (markedLegendreSheaf ι y) :=
  (paired_seed ι y).regular

theorem MovingExpansion.mask (u : MovingExpansion F) {Z : Finset K} (hz : Z ⊆ S) :
    MovingExpansion (maskTwistOnPunctured S Z hz F) :=
  (RegularExpansion.masked u hz).1

theorem MovingExpansion.constantTwist (u : MovingExpansion F) (b : Eˣ) :
    MovingExpansion (F.constantTwist b) :=
  RegularExpansion.normalize u b

section Geometry

variable {A B : WeilSheaf K 2 (puncturedAffineLine K T)}

private theorem line_geom {k : Type} [Field k] [Finite k] [Fact (ringChar k ≠ 2)]
    {t : Finset k} {A : WeilSheaf k 2 (puncturedAffineLine k t)} (ha : A.IsLisse)
    (d : ∀ z, Module.finrank E (A.stalk z).carrier = 1) :
    A.IsGeometricallyIrreducible := by
  let := Fintype.ofFinite k
  have : IrreducibleSpace (puncturedAffineLine k t ↘ Spec (.of k)).geometricFiber :=
    (puncturedDatum t A ha).irreducibleSpace_geometricFiber
  obtain ⟨x, hx⟩ := (puncturedAffineLine k t ↘ Spec (.of k)).exists_mem_finitePoints
  exact ProEtale.IsAdicLisseSheaf.isIrreducibleAdicLocalSystem_of_finrank_eq_one ha
    ((puncturedAffineLine k t ↘ Spec (.of k)).geometricFiberPointOfFinitePoint ⟨x, hx⟩)
    (d ⟨x, hx⟩)

/-- The three cohomology groups for a rank-separated pair. -/
def MovingCohomology (G : WeilSheaf K 2 (puncturedAffineLine K T)) (r : ℕ) : Prop :=
  Subsingleton (G.compactlySupportedCohomology 0).carrier ∧
  Subsingleton (G.compactlySupportedCohomology 2).carrier ∧
  Module.finrank E (G.compactlySupportedCohomology 1).carrier = (T.card - 1) * r

private theorem cohomology_of_euler (ha : A.IsLisse)
    (hc : Subsingleton (A.geometricCoinvariants ha).carrier)
    (he : compactlySupportedEulerChar A = (1 - (T.card : ℤ)) * r) :
    MovingCohomology A r := by
  have ht := subsingleton_compactlySupportedCohomology_two_of_subsingleton_coinvariants ha hc
  refine ⟨A.subsingleton_compactlySupportedCohomology_of_notMem ha (by simp), ht, ?_⟩
  rw [compactlySupportedEulerChar_curve ha, Module.finrank_zero_of_subsingleton,
    Nat.cast_zero, zero_sub] at he
  by_cases h : 1 ≤ T.card
  · apply Nat.cast_injective (R := ℤ)
    rw [Nat.cast_mul, Nat.cast_sub h, Nat.cast_one, ← neg_sub, neg_mul, ← he, neg_neg]
  rw [show T.card = 0 by omega] at he ⊢
  simp only [Nat.cast_zero, sub_zero, one_mul] at he
  simp only [Nat.zero_sub, zero_mul]
  omega

theorem moving_tensor_vanishing (ha : A.IsLisse)
    (d : ∀ z, Module.finrank E (A.stalk z).carrier = 1)
    (p : MovingProfile ι B r) (hr : 2 ≤ r) :
    Subsingleton ((A.tensorObj B ha).compactlySupportedCohomology 0).carrier ∧
    Subsingleton ((A.tensorObj B ha).compactlySupportedCohomology 2).carrier := by
  have hb : B.IsLisse := p.geom.1
  have hc := moving_coinvariants (line_geom ha d) p.geom (moving_not_iso_of_rank_ne d
    (fun z ↦ (finrankStalk_dual hb z).trans (p.rank z)) (by omega))
  exact ⟨(A.tensorObj B ha).subsingleton_compactlySupportedCohomology_of_notMem
    (ha.tensorObj hb) (by simp),
    subsingleton_compactlySupportedCohomology_two_of_subsingleton_coinvariants
      (ha.tensorObj hb) hc⟩

end Geometry

attribute [local instance] extensionFintype extensionDecidableEq

section Twists

variable {A B : WeilSheaf K 2 (puncturedAffineLine K T)}

/-- The trace of a split quadratic Kummer line, including a constant twist.
The equality is on every extension, so it survives passage to the Euler characteristic. -/
def QuadraticLine (A : WeilSheaf K 2 (puncturedAffineLine K T)) : Prop :=
  ∃ (Z : Finset K) (hz : Z ⊆ T) (b : Eˣ), ∀ n : ℕ, n ≠ 0 → ∀ x,
    A.traceFunction n x =
      ((maskKummerOnPunctured K 2 T Z hz).constantTwist b).traceFunction n x

theorem quadraticLine_mask {Z : Finset K} (hz : Z ⊆ T) :
    QuadraticLine (maskKummerOnPunctured K 2 T Z hz) := by
  refine ⟨Z, hz, 1, fun n _ x ↦ ?_⟩
  simp [traceFunction_constantTwist]

theorem QuadraticLine.of_quadraticFactor (a : TameEulerChar.quadraticFactor K 2 T A) :
    QuadraticLine A := by
  obtain ⟨b, h⟩ := a
  rcases h with h | ⟨Z, hz, _, ⟨e⟩⟩
  · obtain ⟨e⟩ := h
    refine ⟨∅, Finset.empty_subset _, b, fun n hn x ↦ ?_⟩
    rw [traceFunction_eq_of_iso e, traceFunction_constantTwist, traceFunction_adicConstant,
      traceFunction_constantTwist, traceFunction_maskKummerOnPunctured_extension K 2 _ _ _ hn,
      Finset.prod_empty]
  exact ⟨Z, hz, b, fun n _ x ↦ traceFunction_eq_of_iso e n x⟩

theorem QuadraticLine.dual (a : QuadraticLine A) (ha : A.IsLisse)
    (w : A.IsPunctuallyPureOfWeight ι 0) : QuadraticLine (A.dual ha) := by
  obtain ⟨Z, hz, b, e⟩ := a
  obtain ⟨σ, hσ⟩ := conjugating_aut ι
  refine ⟨Z, hz, Units.map σ.toMonoidHom b, fun n hn x ↦ ?_⟩
  rw [← hσ _ _ (map_traceFunction_dual ha w n x), e n hn x, traceFunction_constantTwist,
    traceFunction_constantTwist, traceFunction_maskKummerOnPunctured_extension K 2 T Z hz hn]
  simp only [map_mul, map_pow, map_prod, map_intCast, Units.coe_map]
  rfl

/-- Twisting costs no Euler characteristic. No irreducibility is required here. -/
theorem QuadraticLine.euler_tensor (a : QuadraticLine A) (ha : A.IsLisse)
    (u : MovingExpansion B) :
    compactlySupportedEulerChar (A.tensorObj B ha) = compactlySupportedEulerChar B := by
  obtain ⟨Z, hz, b, e⟩ := a
  let M := maskTwistOnPunctured T Z hz B
  suffices h : compactlySupportedEulerChar (A.tensorObj B ha) =
      compactlySupportedEulerChar (M.constantTwist b) from
    h.trans ((TameEulerChar.eulerChar_constantTwist M b).trans
      (RegularExpansion.masked u hz).2)
  refine TameRH.eulerChar_galois_congr _ _ (RingEquiv.refl _) fun n hn x ↦ ?_
  rw [RingEquiv.refl_apply, traceFunction_tensorObj, e n hn x, traceFunction_constantTwist,
    traceFunction_constantTwist]
  unfold M maskTwistOnPunctured
  rw [KatzMC.traceFunction_kummerTwist, mul_comm, mul_assoc]
  rfl

/-- Purity identifies the dual term of the real pairing by conjugating both factors. -/
theorem QuadraticLine.euler_tensor_dual (a : QuadraticLine A) (ha : A.IsLisse)
    (wa : A.IsPunctuallyPureOfWeight ι 0) (hb : B.IsLisse)
    (wb : B.IsPunctuallyPureOfWeight ι 0) (u : MovingExpansion B) :
    compactlySupportedEulerChar (A.tensorObj (B.dual hb) ha) =
      compactlySupportedEulerChar B := by
  obtain ⟨σ, hσ⟩ := conjugating_aut ι
  refine Eq.trans ?_ ((a.dual ha wa).euler_tensor ha.dual u)
  refine TameRH.eulerChar_galois_congr _ _ σ fun n _ x ↦ hσ _ _ ?_
  rw [traceFunction_tensorObj, traceFunction_tensorObj, map_mul, map_mul, map_mul,
    map_traceFunction_dual ha wa, map_traceFunction_dual hb wb]
  simp only [starRingEnd_apply, star_star]

/-- Both orientations of the quadratic line on any smaller open. -/
theorem euler_cutColumn_quadratic (hf : F.IsLisse) (h : S ⊆ T)
    (rank : ∀ z, Module.finrank E (F.stalk z).carrier = r)
    (he : compactlySupportedEulerChar F = (1 - (S.card : ℤ)) * r)
    (u : MovingExpansion F) (a : QuadraticLine A) (ha : A.IsLisse)
    (wa : A.IsPunctuallyPureOfWeight ι 0) :
    let G := cutColumn F hf h
    compactlySupportedEulerChar (A.tensorObj G ha) = (1 - (T.card : ℤ)) * r ∧
    compactlySupportedEulerChar ((A.dual ha).tensorObj G ha.dual) = (1 - (T.card : ℤ)) * r := by
  have e := euler_cutColumn hf h rank he
  have v := u.cut hf h
  exact ⟨(a.euler_tensor ha v).trans e, ((a.dual ha wa).euler_tensor ha.dual v).trans e⟩

end Twists

section Betti

variable {A B : WeilSheaf K 2 (puncturedAffineLine K T)}

theorem moving_cohomology_of_profile (a : QuadraticLine A) (ha : A.IsLisse)
    (wa : A.IsPunctuallyPureOfWeight ι 0)
    (d : ∀ z, Module.finrank E (A.stalk z).carrier = 1)
    (p : MovingProfile ι B r) (u : MovingExpansion B) (hr : 2 ≤ r) :
    MovingCohomology (A.tensorObj B ha) r ∧
    MovingCohomology ((A.dual ha).tensorObj B ha.dual) r ∧
    MovingCohomology (A.tensorObj (B.dual p.geom.1) ha) r := by
  have hb : B.IsLisse := p.geom.1
  have h : 1 ≠ r := by omega
  have db (z) := (finrankStalk_dual hb z).trans (p.rank z)
  have da (z) := (finrankStalk_dual ha z).trans (d z)
  have g := line_geom ha d
  exact ⟨cohomology_of_euler (ha.tensorObj hb)
      (moving_coinvariants g p.geom (moving_not_iso_of_rank_ne d db h))
      ((a.euler_tensor ha u).trans p.euler),
    cohomology_of_euler (ha.dual.tensorObj hb)
      (moving_coinvariants (line_geom ha.dual da) p.geom (moving_not_iso_of_rank_ne da db h))
      (((a.dual ha wa).euler_tensor ha.dual u).trans p.euler),
    cohomology_of_euler (ha.tensorObj hb.dual)
      (moving_coinvariants_dual g p.geom (moving_not_iso_of_rank_ne d p.rank h))
      ((a.euler_tensor_dual ha wa hb p.pure u).trans p.euler)⟩

/-- The real pairing averages two equal dimensions. -/
theorem movingBetti_eq_of_profile (a : QuadraticLine A) (ha : A.IsLisse)
    (wa : A.IsPunctuallyPureOfWeight ι 0)
    (d : ∀ z, Module.finrank E (A.stalk z).carrier = 1)
    (p : MovingProfile ι B r) (u : MovingExpansion B) (hr : 2 ≤ r) :
    movingBetti A B ha p.geom.1 = ((T.card - 1 : ℕ) : ℝ) * r := by
  obtain ⟨h, _, k⟩ := moving_cohomology_of_profile a ha wa d p u hr
  unfold movingBetti
  rw [h.2.2, k.2.2, add_self_div_two, Nat.cast_mul]

theorem movingBetti_le_of_profile (a : QuadraticLine A) (ha : A.IsLisse)
    (wa : A.IsPunctuallyPureOfWeight ι 0)
    (d : ∀ z, Module.finrank E (A.stalk z).carrier = 1)
    (p : MovingProfile ι B r) (u : MovingExpansion B) (hr : 2 ≤ r) :
    movingBetti A B ha p.geom.1 ≤ ((T.card - 1 : ℕ) : ℝ) * r :=
  (movingBetti_eq_of_profile a ha wa d p u hr).le

variable [DecidableEq K]

theorem quadraticLine_cut_kummerStart (y : Kˣ) (hl : (kummerStart y).IsLisse)
    (h : ({0, (y : K)} : Finset K) ⊆ T) :
    QuadraticLine (cutColumn (kummerStart y) hl h) := by
  have hy : (y : K) ∈ T := h (by simp)
  refine ⟨{(y : K)}, Finset.singleton_subset_iff.mpr hy, 1, fun n hn x ↦ ?_⟩
  let z := puncturedAffineLinePointsEquiv K T (L n) x
  let e := puncturedAffineLinePointsEquiv K {0, (y : K)} (L n)
  let w := e.symm ⟨z.val, fun a ha ↦ z.property a (h ha)⟩
  have hw := direct_trace hl n w
  have hx : (puncturedAffineLinePointsEquiv K {0, (y : K)} (L n) w).val =
      (puncturedAffineLinePointsEquiv K T (L n) x).val :=
    congrArg Subtype.val (e.apply_symm_apply _)
  rw [hx] at hw
  rw [cutColumn, column_all, hw, kummerStart,
    traceFunction_shiftKummerOnPunctured_extension K 2 _ _ _ hn, hx,
    traceFunction_constantTwist, traceFunction_maskKummerOnPunctured_extension K 2 _ _ _ hn,
    Finset.prod_singleton, Units.val_one, one_pow, one_mul]

end Betti

section Signed

variable [DecidableEq K] {hq : Fintype.card K % 4 = 1}
  {ψ : AddChar K E} {hψ : ψ ≠ 1} {gs : List (List DetLetter)}
  {y : Kˣ} {δ ε : ℝ} {v : Kˣ → ℝ}

open AppendixAMellinMulti

/-- A terminal witness produced by signed propagation, retaining its expansion. -/
structure SignedOutput (ι : E →+* ℂ) (hq : Fintype.card K % 4 = 1)
    {ψ : AddChar K E} (hψ : ψ ≠ 1) (y : Kˣ) (gs : List (List DetLetter))
    {S : Finset K} (F : WeilSheaf K 2 (puncturedAffineLine K S)) (r : ℕ) (δ : ℝ) : Prop where
  chain : SignedMovingChain ι hq hψ y gs S F r δ
  expansion : MovingExpansion F
  marks : ∃ a : K, S = {0, 1, a} ∧ a ∉ punctures K
  rank : r ≤ 2 * 3 ^ gs.length
  cost : δ ≤ movingChainError K gs.length

theorem signed_output_or_drop (ι : E →+* ℂ) (hq : Fintype.card K % 4 = 1)
    (hψ : ψ ≠ 1) (hy : y ≠ 1) (hg : ∀ g ∈ gs, IsMaskPermWord g) :
    ∃ (pre rest : List (List DetLetter)) (S : Finset K)
      (F : WeilSheaf K 2 (puncturedAffineLine K S)) (r : ℕ) (δ : ℝ),
      gs = pre ++ rest ∧ SignedOutput ι hq hψ y rest F r δ ∧ (pre = [] ∨ r < 2) := by
  obtain ⟨pre, rest, a, G, t, e, he, ha, u, c, ht, hd, hp⟩ :=
    signed_suffix ι hq hψ y hy gs hg
  exact ⟨pre, rest, _, G, t, e, he, ⟨c, u.regular, ⟨a, rfl, ha⟩, ht, hd⟩, hp⟩

theorem SignedOutput.common_card (c : SignedOutput ι hq hψ y gs F r δ) (x : Kˣ) :
    (({0, (x : K)} : Finset K) ∪ S).card ≤ 4 := by
  obtain ⟨a, hs, ha⟩ := c.marks
  have hn : (0 : K) ∈ S := by simp [hs]
  have hcard : S.card = 3 := hs ▸ card_marks ha
  rw [Finset.insert_union, Finset.singleton_union, Finset.insert_eq_of_mem
    (Finset.mem_insert_of_mem hn)]
  exact (Finset.card_insert_le _ _).trans_eq (by rw [hcard])

theorem SignedOutput.stage (c : SignedOutput ι hq hψ y gs F r δ) :
    MovingStage ι F r (evalOpenPath K hq (chainPath gs) *ᵥ prepCol (Q) y)
      (2 / Real.sqrt N + 3 / q + movingChainError K gs.length) :=
  ⟨c.chain.profile.geom, c.chain.profile.pure, c.chain.profile.rank,
    (c.chain.l2_error_le (markedColumn_error ι hq y)).trans (add_le_add le_rfl c.cost)⟩

theorem movingBetti_signed_chain_le (c : SignedOutput ι hq hψ y gs F r δ)
    (hr : 2 ≤ r) (x : Kˣ) :
    let A := cutColumn (kummerStart x) (kummerStart_stage ι hq x).geom.1
      (show _ ⊆ _ ∪ S from Finset.subset_union_left)
    let B := cutColumn F c.chain.profile.geom.1
      (show _ ⊆ ({0, (x : K)} : Finset K) ∪ _ from Finset.subset_union_right)
    ∃ (ha : A.IsLisse) (hb : B.IsLisse),
      movingBetti A B ha hb ≤ 3 * r ∧ (3 : ℝ) * r ≤ 6 * 3 ^ gs.length := by
  let p := kummerStart_stage ι hq x
  let s := c.chain.profile
  have hl : ({0, (x : K)} : Finset K) ⊆ {0, (x : K)} ∪ S := Finset.subset_union_left
  have ht : S ⊆ ({0, (x : K)} : Finset K) ∪ S := Finset.subset_union_right
  obtain ⟨g, w, d⟩ := columnSheaf_properties _ _ (covers_cut p.geom.1 hl) p.geom p.pure p.rank
  have h := movingBetti_le_of_profile (quadraticLine_cut_kummerStart x p.geom.1 hl)
    g.1 w d (s.cut ht) (c.expansion.cut s.geom.1 ht) hr
  refine ⟨g.1, (s.cut ht).geom.1, h.trans ?_, ?_⟩
  · gcongr
    exact_mod_cast (show (({0, (x : K)} : Finset K) ∪ S).card - 1 ≤ 3 by
      have := c.common_card x
      omega)
  · exact_mod_cast (show 3 * r ≤ 6 * 3 ^ gs.length by
      have := c.rank
      omega)

/-- Use the actual sheaf at the end of the run. A different sheaf with the same
degree-one trace need not have the expansion or the same Euler characteristic. -/
theorem SignedOutput.pair (c : SignedOutput ι hq hψ y gs F r δ)
    (hr : 2 ≤ r) (x : Kˣ) (p : MovingStage ι F r v ε) :
    PairExit ι (prepCol Uᵀ x) v (1 / q) ε (6 * 3 ^ gs.length * Real.sqrt q / N) := by
  rw [confTorusOp_transpose hq]
  refine .geometric (kummerStart_stage ι hq x) p (by simp) (by omega) ?_
  obtain ⟨a, b, h, k⟩ := movingBetti_signed_chain_le c hr x
  exact ⟨a, b, div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (h.trans k) (Real.sqrt_nonneg _)) (by positivity)⟩

theorem AutomatonRun.pair_signed (c : AutomatonRun ι hq v gs S r (movingTrace ι F) ε)
    (s : SignedOutput ι hq hψ y gs F r δ) (hr : 2 ≤ r) (x : Kˣ) :
    PairExit ι (prepCol Uᵀ x) (evalOpenPath K hq (chainPath gs) *ᵥ v)
      (1 / q) ε (6 * 3 ^ gs.length * Real.sqrt q / N) :=
  s.pair hr x ⟨s.chain.profile.geom, s.chain.profile.pure, s.chain.profile.rank, c.sound.2⟩

theorem signed_chain_pair_unconditional (c : SignedOutput ι hq hψ y gs F r δ)
    (hr : 2 ≤ r) (x : Kˣ) :
    PairExit ι (prepCol Uᵀ x) (evalOpenPath K hq (chainPath gs) *ᵥ prepCol (Q) y)
      (1 / q) (2 / Real.sqrt N + 3 / q + movingChainError K gs.length)
      (6 * 3 ^ gs.length * Real.sqrt q / N) :=
  c.pair hr x c.stage

end Signed

section Trace

open AppendixAMellinMulti

variable [DecidableEq K] {hq : Fintype.card K % 4 = 1}
  {ψ : AddChar K E} {hψ : ψ ≠ 1} {gs : List (List DetLetter)} {y : Kˣ} {δ : ℝ}

/-- A low-rank suffix includes the possibility of a drop on the final step. -/
def SignedRankDrop (ι : E →+* ℂ) (hq : Fintype.card K % 4 = 1)
    {ψ : AddChar K E} (hψ : ψ ≠ 1) (y : Kˣ) (gs : List (List DetLetter)) : Prop :=
  ∃ (pre rest : List (List DetLetter)) (S : Finset K)
    (F : WeilSheaf K 2 (puncturedAffineLine K S)) (r : ℕ) (δ : ℝ),
    gs = pre ++ rest ∧ SignedOutput ι hq hψ y rest F r δ ∧ r < 2

theorem signed_chain_pair_or_drop (ι : E →+* ℂ) (hq : Fintype.card K % 4 = 1)
    (hψ : ψ ≠ 1) (hy : y ≠ 1) (hg : ∀ g ∈ gs, IsMaskPermWord g) :
    SignedRankDrop ι hq hψ y gs ∨
      ∀ x : Kˣ, PairExit ι (prepCol Uᵀ x) (evalOpenPath K hq (chainPath gs) *ᵥ prepCol (Q) y)
        (1 / q) (2 / Real.sqrt N + 3 / q + movingChainError K gs.length)
        (6 * 3 ^ gs.length * Real.sqrt q / N) := by
  obtain ⟨pre, rest, S, G, t, e, eq, c, hp⟩ := signed_output_or_drop ι hq hψ hy hg
  rcases lt_or_ge t 2 with hl | hl
  · exact .inl ⟨pre, rest, S, G, t, e, eq, c, hl⟩
  obtain rfl := hp.resolve_right (not_lt.mpr hl)
  change gs = rest at eq
  subst rest
  exact .inr (signed_chain_pair_unconditional c hl)

omit [Fact (ringChar K ≠ 2)] in
private theorem chain_error_nonneg (n : ℕ) : 0 ≤ movingChainError K n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [movingChainError]
    exact add_nonneg ih (by unfold movingStepError; positivity)

omit [Fact (ringChar K ≠ 2)] in
private theorem signed_norm (hq : Fintype.card K % 4 = 1) (gs : List (List DetLetter)) :
    Quartet.matOpNormLe (evalOpenPath K hq (chainPath gs) * (Q)) 1 := by
  have h := Quartet.matOpNormLe_mul (matOpNormLe_evalOpenPath_uncond hq (chainPath gs))
    (matOpNormLe_hadW hq)
  rwa [normBound_chainPath, one_mul] at h

omit [Fact (ringChar K ≠ 2)] in
private theorem prep_mul (M D : Matrix Kˣ Kˣ ℝ) (x : Kˣ) :
    prepCol (M * D) x = M *ᵥ prepCol D x := by
  funext z
  simp only [prepCol, Matrix.mul_apply, mulVec, dotProduct, Finset.mul_sum,
    mul_left_comm (Real.sqrt N)]

theorem signed_chain_abs_pair_le (c : SignedOutput ι hq hψ y gs F r δ)
    (hr : 2 ≤ r) (x : Kˣ) :
    |npair (prepCol Uᵀ x) (evalOpenPath K hq (chainPath gs) *ᵥ prepCol (Q) y)| ≤
      1 / q + (1 + 1 / q) * (2 / Real.sqrt N + 3 / q + movingChainError K gs.length) +
        6 * 3 ^ gs.length * Real.sqrt q / N := by
  have he := chain_error_nonneg (K := K) gs.length
  exact (signed_chain_pair_unconditional c hr x).bound
    (by rw [confTorusOp_transpose hq]; exact torusL2_prepCol_le (matOpNormLe_confTorusOp hq) x)
    (by rw [← prep_mul]; exact torusL2_prepCol_le (signed_norm hq gs) y)
    (by positivity) (by positivity)

/-- The exceptional set can contain the seed collision and any columns with a low-rank
suffix. All other columns use the explicit geometric bound. -/
theorem signed_chain_trace_le (ι : E →+* ℂ) (hq : Fintype.card K % 4 = 1) (hψ : ψ ≠ 1)
    (hg : ∀ g ∈ gs, IsMaskPermWord g) (bad : Finset Kˣ) (h1 : 1 ∈ bad)
    (high : ∀ y ∉ bad, ¬ SignedRankDrop ι hq hψ y gs) :
    |(U * (evalOpenPath K hq (chainPath gs) * (Q))).trace / N| ≤
      bad.card / N + (1 / q +
        (1 + 1 / q) * (2 / Real.sqrt N + 3 / q + movingChainError K gs.length) +
        6 * 3 ^ gs.length * Real.sqrt q / N) := by
  have he := chain_error_nonneg (K := K) gs.length
  refine abs_trace_of_pair_exits (ι := ι) (matOpNormLe_confTorusOp hq) (signed_norm hq gs)
    bad (by positivity) (by positivity) (by positivity) ?_
  intro y hy
  have hn : y ≠ 1 := fun e ↦ hy (e.symm ▸ h1)
  rw [prep_mul]
  exact (signed_chain_pair_or_drop ι hq hψ hn hg).resolve_left (high y hy) y

end Trace

section Lines

open ProEtale
variable [DecidableEq K] {Z : Finset K}

omit [DecidableEq K] in
theorem MovingProfile.rank_pos (p : MovingProfile ι F r) : 0 < r := by
  obtain ⟨x, hx⟩ := F.exists_nontrivial_stalk_of_not_isZero
    (isIrreducibleLisse_of_geometricallyIrreducible p.geom).2.1
  rw [← p.rank x]
  exact Module.finrank_pos

theorem SignedOutput.rank_one {hq : Fintype.card K % 4 = 1}
    {ψ : AddChar K E} {hψ : ψ ≠ 1} {y : Kˣ} {gs : List (List DetLetter)} {δ : ℝ}
    (c : SignedOutput ι hq hψ y gs F r δ) (h : r < 2) : r = 1 := by
  have := c.chain.profile.rank_pos
  omega

/-- Removing a quadratic character exposes a constant geometric line exactly in
the exceptional case of the cohomological estimate. Keep the arithmetic scalar. -/
theorem rank_one_mask_test (p : MovingProfile ι F 1) (u : MovingExpansion F)
    (hz : Z ⊆ S) :
    (∃ b : Eˣ, ∀ n : ℕ, n ≠ 0 → ∀ x, F.traceFunction n x =
      ((maskKummerOnPunctured K 2 S Z hz).constantTwist b).traceFunction n x) ∨
    (MovingCohomology (maskTwistOnPunctured S Z hz F) 1 ∧
      (0 ∈ S → |∑ x, mask Z (x : Kˣ) * movingTrace ι F x| ≤
        ((S.card - 1 : ℕ) : ℝ) * Real.sqrt q)) := by
  let M := maskTwistOnPunctured S Z hz F
  have hm : M.IsLisse := isLisse_maskTwistOnPunctured _ _ hz p.geom.1
  have w : M.IsPunctuallyPureOfWeight ι 0 :=
    isPunctuallyPureOfWeight_maskTwistOnPunctured _ _ hz p.pure
  by_cases hc : Subsingleton (M.geometricCoinvariants hm).carrier
  · have ht := cohomology_of_euler hm hc ((RegularExpansion.masked u hz).2.trans p.euler)
    refine .inr ⟨ht, fun h0 ↦ ?_⟩
    have h := sum_movingTrace_le h0 hm w hc
    rw [ht.2.2, mul_one] at h
    refine le_trans (le_of_eq (congrArg abs (Finset.sum_congr rfl ?_))) h
    intro x _
    change mask Z x * movingTrace ι F x = movingTrace ι (maskTwistOnPunctured S Z hz F) x
    by_cases hx : (x : K) ∈ S
    · simp [movingTrace, h_raw, hx]
    rw [movingTrace, movingTrace, h_raw, h_raw, dite_eq_left hx, dite_eq_left hx,
      one_mul, one_mul, map_traceFunction_maskTwistOnPunctured, Complex.re_ofReal_mul]
  have : IrreducibleSpace (puncturedAffineLine K S ↘ Spec (.of K)).geometricFiber :=
    (puncturedDatum S F p.geom.1).irreducibleSpace_geometricFiber
  have hi : IsIrreducibleAdicLocalSystem M.obj.carrier :=
    isGeometricallyIrreducible_maskTwistOnPunctured S Z hz p.geom
  obtain ⟨f, hf⟩ := not_forall.mp (mt (coinvariants_of_hom_unit_eq_zero hm) hc)
  have := hi.isIso_of_ne_zero isIrreducibleAdicLocalSystem_unit f hf
  obtain ⟨b, ⟨e⟩⟩ := exists_iso_constantTwist_of_iso_unit (F := M) (asIso f)
  refine .inl ⟨b, fun n hn x ↦ ?_⟩
  have he : M.traceFunction n x = (b : E) ^ n := by
    rw [traceFunction_eq_of_iso e, traceFunction_constantTwist, traceFunction_adicConstant,
      mul_one]
  unfold M maskTwistOnPunctured at he
  rw [KatzMC.traceFunction_kummerTwist] at he
  rw [traceFunction_constantTwist, ← he, maskKummerOnPunctured, mul_right_comm, ← sq]
  rcases kummer_sign (maskToGm K S Z hz) hn x with hs | hs <;> simp [hs]

omit [DecidableEq K] in
/-- A nonzero geometric pairing with a mask determines the line on every extension. -/
theorem quadraticLine_of_mask_h2 (p : MovingProfile ι F 1) (u : MovingExpansion F)
    (hz : Z ⊆ S)
    (h : ¬ Subsingleton ((maskTwistOnPunctured S Z hz F).compactlySupportedCohomology 2).carrier) :
    QuadraticLine F := by
  classical
  obtain ⟨b, hb⟩ := (rank_one_mask_test p u hz).resolve_right fun v ↦ h v.1.2.1
  exact ⟨Z, hz, b, hb⟩

end Lines

section Models

open AppendixAMellinMulti Row5ExactFrozen

variable [DecidableEq K] {v : Kˣ → ℝ} {ε : ℝ} {a : K}

private theorem mask_model {Z : Finset K} (hz : Z ⊆ S)
    (p : MovingStage ι F 1 v ε) {b : Eˣ}
    (h : ∀ n : ℕ, n ≠ 0 → ∀ x, F.traceFunction n x =
      ((maskKummerOnPunctured K 2 S Z hz).constantTwist b).traceFunction n x) :
    ∃ c : ℝ, |c| ≤ 1 ∧
      torusL2 (c • (fun x : Kˣ ↦ mask Z x) - v) ≤ ε + Real.sqrt S.card / Real.sqrt N := by
  have he (x : Kˣ) (hx : (x : K) ∉ S) :
      movingTrace ι F x = (ι b).re * mask Z (x : K) := by
    rw [movingTrace, h_raw, dite_eq_left hx, one_mul, h 1 one_ne_zero,
      traceFunction_constantTwist, pow_one, map_mul,
      map_traceFunction_maskKummerOnPunctured, Complex.mul_re]
    simp
  obtain ⟨c, hc, hval⟩ : ∃ c : ℝ, |c| ≤ 1 ∧
      ∀ x : Kˣ, (x : K) ∉ S → movingTrace ι F x = c * mask Z (x : K) := by
    by_cases hx : ∃ x : Kˣ, (x : K) ∉ S
    · obtain ⟨x, hx⟩ := hx
      refine ⟨_, ?_, he⟩
      have h₁ : |movingTrace ι F x| ≤ 1 := by
        rw [movingTrace, h_raw, dite_eq_left hx, one_mul]
        refine (Complex.abs_re_le_norm _).trans ?_
        simpa [p.rank] using norm_map_traceFunction_le p.pure.hasWeightsAtMost 1
          (puncturedAffineLinePoint K S x hx)
      rw [he x hx] at h₁
      rcases mask_sign (show (x : K) ∉ Z from fun h ↦ hx (hz h)) with h | h <;>
        simpa [h] using h₁
    exact ⟨0, by simp, fun x h ↦ (hx ⟨x, h⟩).elim⟩
  let M := S.preimage (fun x : Kˣ ↦ x.val) Units.val_injective.injOn
  have hm : M.card ≤ S.card := by
    classical
    unfold M
    rw [Finset.card_preimage]
    exact Finset.card_filter_le _ _
  refine ⟨c, hc, (torusL2_restore_sub_le M (s := movingTrace ι F)
    zero_le_one ?_ ?_).trans (add_le_add p.approx ?_)⟩
  · intro x hx
    exact (hval x (fun h ↦ hx (Finset.mem_preimage.mpr h))).symm
  · intro x hx
    have hx' : (x : K) ∈ S := Finset.mem_preimage.mp hx
    rw [movingTrace, h_raw, dite_eq_right (not_not.mpr hx'), sub_zero, Pi.smul_apply,
      smul_eq_mul, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans (abs_mask_le_one _ _)
  · rw [mul_one]
    gcongr

/-- Restore just the omitted torus entries. The real part of the constant twist
is a scalar of absolute value at most one, and need not be positive. -/
theorem QuadraticLine.model (l : QuadraticLine F) (p : MovingStage ι F 1 v ε) :
    ∃ Z ⊆ S, ∃ c : ℝ, |c| ≤ 1 ∧
      torusL2 (c • (fun x : Kˣ ↦ mask Z x) - v) ≤ ε + Real.sqrt S.card / Real.sqrt N := by
  obtain ⟨Z, hz, _, h⟩ := l
  exact ⟨Z, hz, mask_model hz p h⟩

omit [Fact (ringChar K ≠ 2)] in
private theorem small_mask (hq : Fintype.card K % 4 = 1) {Z : Finset K}
    (h : Z = ∅ ∨ Z = {0}) :
    torusL2 (U *ᵥ (fun x : Kˣ ↦ mask Z x)) ≤ 1 / Real.sqrt q := by
  apply torusL2_le_of_abs_le
  intro x
  have ht (z : Kˣ) : U x z = U z x := congrFun (congrFun (confTorusOp_transpose hq) z) x
  rw [mulVec, dotProduct]
  simp_rw [ht]
  rcases h with rfl | rfl
  · simp only [mask, Finset.prod_empty, mul_one, sum_confTorusOp_col hq, abs_neg,
      abs_mul, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _), one_div]
    exact mul_le_of_le_one_right (by positivity) (abs_quadraticChar_le_one _)
  have he : ∑ z : Kˣ, (quadraticChar K ((z : K) * (z.val - x)) : ℝ) = -1 := by
    have e := sum_units_eq_sub (fun z : K ↦ (quadraticChar K (z * (z - x)) : ℝ))
    rw [sum_quadraticChar_mul_sub hq x.ne_zero, zero_mul, quadraticChar_zero,
      Int.cast_zero, sub_zero] at e
    exact e
  simp only [AppendixASheaf.confTorusOp_apply hq, mask, Finset.prod_singleton,
    sub_zero, mul_assoc, ← Finset.mul_sum]
  have eq (z : Kˣ) :
      (quadraticChar K ((z : K) - x) : ℝ) * (quadraticChar K (z : K) : ℝ) =
        (quadraticChar K ((z : K) * (z.val - x)) : ℝ) := by
    rw [map_mul, Int.cast_mul, mul_comm]
  simp_rw [eq]
  rw [he]
  simp [abs_of_nonneg (Real.sqrt_nonneg _)]

omit [Fact (ringChar K ≠ 2)] in
private theorem mask_shape (hq : Fintype.card K % 4 = 1) {Z : Finset K}
    (hz : Z ⊆ ({0, 1, a} : Finset K)) :
    (Z = ∅ ∨ Z = {0}) ∨ ∃ (y : Kˣ) (i j : Bool),
      (fun x : Kˣ ↦ mask Z x) = maskVal K i j * transKummerVec K y := by
  by_cases h : Z ⊆ ({0} : Finset K)
  · exact .inl (Finset.subset_singleton_iff.mp h)
  right
  obtain ⟨y, hy, ht⟩ : ∃ y : Kˣ, (y : K) ∈ Z ∧ Z.erase (y : K) ⊆ punctures K := by
    by_cases ha : a ∈ Z ∧ a ≠ 0
    · refine ⟨Units.mk0 a ha.2, ha.1, fun x hx ↦ ?_⟩
      obtain ⟨hn, hm⟩ := Finset.mem_erase.mp hx
      simpa [mem_punctures_iff, show x ≠ a from hn] using hz hm
    have hs (x : K) (hx : x ∈ Z) : x = 0 ∨ x = 1 := by
      have := hz hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with e | e | rfl
      · exact .inl e
      · exact .inr e
      exact .inl (by_contra fun hn ↦ ha ⟨hx, hn⟩)
    refine ⟨1, ?_, fun x hx ↦ (mem_punctures_iff _).mpr (hs x (Finset.mem_erase.mp hx).2)⟩
    by_contra hn
    exact h fun x hx ↦ Finset.mem_singleton.mpr
      ((hs x hx).resolve_right fun e ↦ hn (show (1 : K) ∈ Z from e ▸ hx))
  let W := Z.erase (y : K)
  obtain ⟨i, j, he⟩ : ∃ i j : Bool, W = maskSet i j := by
    refine ⟨decide (0 ∈ W), decide (1 ∈ W), ?_⟩
    ext x
    have hx : x ∈ W ↔ (x = 0 ∧ 0 ∈ W) ∨ (x = 1 ∧ 1 ∈ W) := by
      constructor
      · intro h
        rcases (mem_punctures_iff _).mp (ht h) with rfl | rfl <;> simp [h]
      · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩) <;> exact h
    rw [hx]
    by_cases h0 : 0 ∈ W <;> by_cases h1 : 1 ∈ W <;>
      simp [h0, h1, maskSet, mem_punctures_iff]
  refine ⟨y, i, j, ?_⟩
  funext x
  rw [mask, ← Finset.mul_prod_erase _ _ hy, show Z.erase (y : K) = _ from he,
    prod_maskSet_eq_maskVal hq, mul_comm]
  rfl

end Models

section Returns

variable [DecidableEq K] {v : Kˣ → ℝ} {ε : ℝ} {a : K}

/-- A point has a separate exit because its normalized norm can be one.
The last alternative retains the mask for the next transition. -/
def RankOneExit (v : Kˣ → ℝ) (ε : ℝ) : Prop :=
  torusL2 (U *ᵥ v) ≤ 1 / Real.sqrt q + ε ∨
  (∃ (y : Kˣ) (c : ℝ), c ≠ 0 ∧ |c| ≤ 1 ∧
    torusL2 (c • transKummerVec K y - v) ≤ ε ∧
    torusL2 (c • prepCol 1 y - U *ᵥ v) ≤ 2 * Real.sqrt N / q + 1 / q + ε) ∨
  ∃ (y : Kˣ) (i j : Bool) (c : ℝ), (i = true ∨ j = true) ∧ c ≠ 0 ∧ |c| ≤ 1 ∧
    torusL2 (c • (maskVal K i j * transKummerVec K y) - v) ≤ ε

omit [Fact (ringChar K ≠ 2)] in
private theorem scale_contract {c : ℝ} (hc : |c| ≤ 1) (w : Kˣ → ℝ) :
    torusL2 (c • w) ≤ torusL2 w := by
  unfold torusL2 torusL2Sq
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (by positivity))
  intro x _
  rw [Pi.smul_apply, smul_eq_mul, mul_pow, ← sq_abs c]
  exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [abs_nonneg c])

omit [Fact (ringChar K ≠ 2)] in
theorem scaled_point_return (hq : Fintype.card K % 4 = 1) (y : Kˣ) {c : ℝ} (hc : |c| ≤ 1)
    (h : torusL2 (c • transKummerVec K y - v) ≤ ε) :
    torusL2 (c • prepCol 1 y - U *ᵥ v) ≤ 2 * Real.sqrt N / q + 1 / q + ε := by
  refine (torusL2_step_sub_le (matOpNormLe_confTorusOp hq)
    (c • transKummerVec K y) _ _).trans ?_
  rw [one_mul, mulVec_smul, ← smul_sub]
  exact add_le_add ((scale_contract hc _).trans (identity_point hq y)) h

omit [Fact (ringChar K ≠ 2)] in
theorem rank_one_exit_of_mask (hq : Fintype.card K % 4 = 1) {Z : Finset K}
    (hz : Z ⊆ ({0, 1, a} : Finset K)) {c : ℝ} (hc : |c| ≤ 1)
    (h : torusL2 (c • (fun x : Kˣ ↦ mask Z x) - v) ≤ ε) : RankOneExit v ε := by
  have hs (w : Kˣ → ℝ) (hw : torusL2 (w - v) ≤ ε)
      (ht : torusL2 (U *ᵥ w) ≤ 1 / Real.sqrt q) : RankOneExit v ε := by
    left
    have hb := torusL2_step_sub_le (matOpNormLe_confTorusOp hq) w 0 v
    rw [zero_sub, torusL2_neg, zero_sub, torusL2_neg, one_mul] at hb
    exact hb.trans (add_le_add ht hw)
  by_cases h0 : c = 0
  · rw [h0, zero_smul] at h
    exact hs 0 h (by simp [torusL2, torusL2Sq])
  rcases mask_shape hq hz with he | ⟨y, i, j, he⟩
  · apply hs _ h
    rw [mulVec_smul]
    exact (scale_contract hc _).trans (small_mask hq he)
  rw [he] at h
  by_cases hij : i = true ∨ j = true
  · exact .inr (.inr ⟨y, i, j, c, hij, h0, hc, h⟩)
  obtain ⟨hi, hj⟩ := not_or.mp hij
  have hm : maskVal K i j = 1 := by ext; simp [maskVal, hi, hj]
  rw [hm, one_mul] at h
  exact .inr (.inl ⟨y, c, h0, hc, h, scaled_point_return hq y hc h⟩)

/-- Once the geometric line has been identified, distinguish a delta after the
next conference step, a retained masked translate and a genuinely small output. -/
theorem QuadraticLine.rank_one_exit (hq : Fintype.card K % 4 = 1) (l : QuadraticLine F)
    (p : MovingStage ι F 1 v ε) (hs : S = {0, 1, a}) :
    RankOneExit v (ε + Real.sqrt S.card / Real.sqrt N) := by
  obtain ⟨Z, hz, c, hc, h⟩ := l.model p
  exact rank_one_exit_of_mask hq (hs ▸ hz : Z ⊆ ({0, 1, a} : Finset K)) hc h

/-- Test all masks at a signed rank-one exit. The last case bounds correlations
only. It makes no small-norm assertion about a line with no quadratic match. -/
theorem signed_rank_one_classification {hq : Fintype.card K % 4 = 1}
    {ψ : AddChar K E} {hψ : ψ ≠ 1} {y : Kˣ} {gs : List (List DetLetter)} {δ : ℝ}
    (c : SignedOutput ι hq hψ y gs F 1 δ) :
    RankOneExit (evalOpenPath K hq (chainPath gs) *ᵥ prepCol (Q) y)
      (2 / Real.sqrt N + 3 / q + movingChainError K gs.length + Real.sqrt 3 / Real.sqrt N) ∨
    ∀ Z ⊆ S, |∑ x, mask Z (x : Kˣ) * movingTrace ι F x| ≤ 2 * Real.sqrt q := by
  obtain ⟨a, hs, ha⟩ := c.marks
  have hd : S.card = 3 := hs ▸ card_marks ha
  by_cases hl : QuadraticLine F
  · left
    simpa only [hd, Nat.cast_ofNat] using hl.rank_one_exit hq c.stage hs
  right
  intro Z hz
  have ht := (rank_one_mask_test c.chain.profile c.expansion hz).resolve_left
    (fun e ↦ hl ⟨Z, hz, e⟩)
  have hb := ht.2 (show (0 : K) ∈ S by simp [hs])
  norm_num [hd] at hb
  exact hb

end Returns

section Terminal

variable [DecidableEq K] {v : Kˣ → ℝ} {ε : ℝ}

/-- At a terminal line one translated character suffices. Either the pairing is
small or the very next conference step returns to that point up to a scalar.
This test also applies to lines with no prior identification of their local characters. -/
theorem rank_one_pair_or_point (hq : Fintype.card K % 4 = 1) (x : Kˣ)
    (p : MovingProfile ι F 1) (u : MovingExpansion F) (hs : 0 ∈ S)
    (h : torusL2 (movingTrace ι F - v) ≤ ε) :
    |npair (transKummerVec K x) v| ≤ ε + S.card * Real.sqrt q / N ∨
    ∃ c : ℝ, |c| ≤ 1 ∧
      torusL2 (c • transKummerVec K x - v) ≤
        ε + 1 / Real.sqrt N + Real.sqrt (insert (x : K) S).card / Real.sqrt N ∧
      torusL2 (c • prepCol 1 x - U *ᵥ v) ≤ 2 * Real.sqrt N / q + 1 / q +
        (ε + 1 / Real.sqrt N + Real.sqrt (insert (x : K) S).card / Real.sqrt N) := by
  let T := insert (x : K) S
  have ht : S ⊆ T := Finset.subset_insert _ _
  have hz : {(x : K)} ⊆ T := Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
  let B := cutColumn F p.geom.1 ht
  have he (z : Kˣ) (hn : z ≠ x) : movingTrace ι B z = movingTrace ι F z := by
    by_cases hm : (z : K) ∈ S
    · have hm' := ht hm
      simp [movingTrace, h_raw, hm, hm']
    exact cut_value ι _ _ z (by simp [T, hm, show (z : K) ≠ x from mt Units.ext hn])
  rcases rank_one_mask_test (p.cut ht) (u.cut p.geom.1 ht) hz with ⟨b, hb⟩ | ⟨_, hsum⟩
  · right
    have hB : torusL2 (movingTrace ι B - v) ≤ ε + 1 / Real.sqrt N := by
      refine (torusL2_restore_sub_le {x} (s := movingTrace ι F) zero_le_one
        (fun z hn ↦ he z (by simpa using hn)) ?_).trans (add_le_add h (by simp))
      intro z hz
      obtain rfl := Finset.mem_singleton.mp hz
      have h0 : (z : K) ∈ T := Finset.mem_insert_self _ _
      rw [movingTrace, movingTrace, h_raw, h_raw, dite_eq_right (not_not.mpr h0),
        zero_sub, abs_neg]
      split
      next hm =>
        rw [one_mul]
        refine (Complex.abs_re_le_norm _).trans ?_
        simpa [p.rank] using norm_map_traceFunction_le p.pure.hasWeightsAtMost 1
          (puncturedAffineLinePoint K S z hm)
      simp
    have d := p.cut ht
    obtain ⟨c, hc, hc'⟩ := mask_model hz (ι := ι) ⟨d.geom, d.pure, d.rank, hB⟩ hb
    have ht' : (fun z : Kˣ ↦ mask {(x : K)} z) = transKummerVec K x := by
      ext
      simp [mask, transKummerVec]
    rw [ht'] at hc'
    exact ⟨c, hc, hc', scaled_point_return hq x hc hc'⟩
  left
  have h₁ : |npair (transKummerVec K x) (movingTrace ι F)| ≤ S.card * Real.sqrt q / N := by
    have eq (z : Kˣ) : transKummerVec K x z * movingTrace ι F z =
        mask {(x : K)} z * movingTrace ι B z := by
      by_cases hzx : z = x
      · simp [hzx, mask, transKummerVec]
      simp [he z hzx, mask, transKummerVec]
    unfold npair
    simp_rw [eq]
    rw [inv_mul_eq_div, abs_div, Nat.abs_cast]
    refine div_le_div_of_nonneg_right ((hsum (ht hs)).trans ?_) (by positivity)
    have hh : T.card - 1 ≤ S.card := Nat.sub_le_iff_le_add.mpr (Finset.card_insert_le _ _)
    gcongr
  have hn : torusL2 (transKummerVec K x) ≤ 1 :=
    torusL2_le_of_abs_le fun z ↦ abs_quadraticChar_le_one ((z : K) - x)
  rw [npair_comm] at h₁ ⊢
  have h₂ : |npair (movingTrace ι F) (transKummerVec K x) - npair v (transKummerVec K x)| ≤ ε :=
    (abs_pairing_sub_le _ _ _).trans ((mul_le_of_le_one_right (torusL2_nonneg _) hn).trans h)
  exact abs_le.mpr (by constructor <;> linarith [abs_le.mp h₁, abs_le.mp h₂])

end Terminal

section Exponential

open AppendixAMellinMulti AppendixAMellinStep

variable [DecidableEq K] {ψ : AddChar K E} {gs : List (List DetLetter)}

omit [Fact (ringChar K ≠ 2)] in
theorem movingChainError_le_exp (hq : Fintype.card K % 4 = 1) (n : ℕ) :
    movingChainError K n ≤ 15 * (3 ^ n - 1) / Real.sqrt q := by
  induction n with
  | zero => simp [movingChainError]
  | succ n ih =>
    have h₂ : Real.sqrt 2 ≤ (3 / 2 : ℝ) := by
      rw [Real.sqrt_le_iff]
      norm_num
    have h := mul_le_mul_of_nonneg_left (two_div_sqrt_card_units_le hq)
      (by positivity : 0 ≤ 9 / 2 * (3 : ℝ) ^ n)
    rw [movingChainError, pow_succ]
    refine (add_le_add ih le_rfl).trans ?_
    unfold movingStepError
    push_cast
    refine (add_le_add le_rfl (add_le_add le_rfl
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ (by positivity))
        (by positivity)))).trans ?_
    have hp : 0 ≤ (3 : ℝ) ^ n / Real.sqrt q := by positivity
    simp only [div_eq_mul_inv] at hp h ⊢
    linarith only [hp, h]

omit [Fact (ringChar K ≠ 2)] in
theorem signed_pair_cost_le_exp (hq : Fintype.card K % 4 = 1) (n : ℕ) :
    1 / q + (1 + 1 / q) * (2 / Real.sqrt N + 3 / q + movingChainError K n) +
      6 * 3 ^ n * Real.sqrt q / N ≤ 42 * 3 ^ n / Real.sqrt q := by
  have hq' := five_le_card hq
  have hu : 1 ≤ Real.sqrt q := Real.one_le_sqrt.mpr (by linarith)
  have hj : Real.sqrt q ≤ q := by
    nlinarith [Real.sq_sqrt (show 0 ≤ q by positivity)]
  have hr : Real.sqrt q / N ≤ 2 / Real.sqrt q := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), Real.mul_self_sqrt (by positivity),
      card_units_real hq]
    linarith
  have h₁ : 1 / q ≤ 1 / Real.sqrt q :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hj
  have h₂ : 1 + 1 / q ≤ 2 := by
    linarith [div_le_one_of_le₀ (show 1 ≤ q by linarith) (by positivity)]
  have h₃ : 3 / q ≤ 3 / Real.sqrt q :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hj
  have he := chain_error_nonneg (K := K) n
  rw [mul_div_assoc (6 * _)]
  refine (add_le_add (add_le_add h₁ (mul_le_mul h₂
    (add_le_add (add_le_add (two_div_sqrt_card_units_le hq) h₃)
      (movingChainError_le_exp hq n)) (by positivity) (by norm_num)))
    (mul_le_mul_of_nonneg_left hr (by positivity))).trans ?_
  field_simp
  linarith

/-- The total cost, including the L² errors, is exponential in the number of steps.
A collision or a rank drop is charged at most one column. -/
theorem signed_chain_trace_exp (ι : E →+* ℂ) (hq : Fintype.card K % 4 = 1) (hψ : ψ ≠ 1)
    (hg : ∀ g ∈ gs, IsMaskPermWord g) :
    let bad := {y : Kˣ | y = 1 ∨ SignedRankDrop ι hq hψ y gs}
    |(U * (evalOpenPath K hq (chainPath gs) * (Q))).trace / N| ≤
      (Nat.card bad : ℝ) / N + 42 * 3 ^ gs.length / Real.sqrt q := by
  classical
  let bad : Finset Kˣ := Finset.univ.filter (fun y ↦ y = 1 ∨ SignedRankDrop ι hq hψ y gs)
  have h := signed_chain_trace_le ι hq hψ hg bad (by simp [bad])
    (fun y hy h ↦ hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, .inr h⟩))
  refine h.trans (add_le_add ?_ (signed_pair_cost_le_exp hq _))
  have e : (↑bad : Set Kˣ) = {y : Kˣ | y = 1 ∨ SignedRankDrop ι hq hψ y gs} := by
    ext
    simp [bad]
  rw [← e, Nat.card_coe_set_eq, Set.ncard_coe_finset]

theorem signed_chain_high (ι : E →+* ℂ) (hq : Fintype.card K % 4 = 1) (hψ : ψ ≠ 1)
    {y : Kˣ} (hy : y ≠ 1) (hg : ∀ g ∈ gs, IsMaskPermWord g)
    (high : ∀ pre rest, gs = pre ++ rest → ∀ (S : Finset K)
      (G : WeilSheaf K 2 (puncturedAffineLine K S)) (t : ℕ) (e : ℝ),
      SignedMovingChain ι hq hψ y rest S G t e → 2 ≤ t) (x : Kˣ) :
    |npair (prepCol Uᵀ x) (evalOpenPath K hq (chainPath gs) *ᵥ prepCol (Q) y)| ≤
      42 * 3 ^ gs.length / Real.sqrt q := by
  obtain ⟨pre, rest, S, G, t, e, eq, c, hp⟩ := signed_output_or_drop ι hq hψ hy hg
  have hr := high pre rest eq S G t e c.chain
  obtain rfl := hp.resolve_right (not_lt.mpr hr)
  change gs = rest at eq
  subst rest
  exact (signed_chain_abs_pair_le c hr x).trans (signed_pair_cost_le_exp hq _)

end Exponential

end Paley.Arithmetic.AppendixAColumnL2
