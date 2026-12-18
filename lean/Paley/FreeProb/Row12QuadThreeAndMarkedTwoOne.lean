/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.Row12SignedBoundaryCommutator
public import Paley.FreeProb.Row12ChebyshevBasisAndMarkedTwoReduction
import all Paley.FreeProb.Row12SignedBoundaryCommutator
import all Paley.FreeProb.Row12SingleMarkPairCancellation
import all Paley.FreeProb.Row12SignedPairCancellation
import all Paley.FreeProb.Row12GrowingShiftedMomentsBridge
import all Paley.FreeProb.Row12ChebyshevBasisAndMarkedTwoReduction
import all Paley.Arithmetic.Toolkit.MultiStepDilatedChains
import all Paley.Arithmetic.Toolkit.DilatedLegendreChains
import all Paley.Arithmetic.NecklaceKatzSealing
import all Paley.Arithmetic.NecklaceLocalFourier
import all Paley.Arithmetic.NecklaceKatzInertia
import all Paley.Arithmetic.NecklaceSealingComplete
import all Paley.Arithmetic.NecklaceTwistedOrigin
import all Paley.Arithmetic.NecklaceMiddleConvStep
import all Paley.Arithmetic.MellinConvSquareLocalMonodromySeal
import all Paley.Arithmetic.MellinMixedMiddle
import all Paley.Arithmetic.MellinParityAndKatzMonodromy
import all Paley.Arithmetic.LegendreIrreducibility
import all Paley.Arithmetic.Toolkit.SymOnePresentedPartner
import all Paley.Arithmetic.LegendreSymPowerEuler
import Mathlib.Tactic

/-!
# Row 12 with one marked pair and three centered vertices

Fix the middle vertex in the unsigned sum and an endpoint in the signed sum.
Both kernels then involve quadratic middle convolution.
A spare puncture outside the chart lets us compare the invariant ranks before
and after convolution by subtracting two local weight identities.

In the unsigned sum the two output sheaves are separated by a quadratic twist at zero.
In the signed sum the dilated Legendre factor kills the stalk at the fixed endpoint.
The test tensor need not be irreducible in the second argument.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.FreeProb.Row12QuadThreeAndMarkedTwoOnePush

open Paley.Arithmetic Paley.Arithmetic.LegendreSymPower
open Finset Filter Topology
open Row12SingleMarkPairCancellationPush
open Paley.Spectral Paley.Quartet

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
local notation "q" => (Fintype.card K : ℝ)
local notation "R" => Real.sqrt q
local notation "V" => legendreV K
local notation "χ" => quadraticChar K
local notation "T" => localSet K
local notation "Ω" S:max => (univ.filter (· ∉ S))

section Geometry

open AlgebraicGeometry CategoryTheory WeilSheaf FiniteField
open TameCurveBound LegendreSheaf QuadraticGauss QuadraticKummer
open AppendixAAdmissible AppendixASheaf AppendixAS3 AppendixAL2 AppendixATameFourier
open AppendixAColumnL2 NecklaceMC NecklaceLocalFourier NecklaceSealing MellinModTwoEuler
open NecklaceTwistedOrigin NecklaceSealingComplete FourierGeom

local notation "E" => PadicAlgCl 2
local notation "L" n:max => galoisExtension K n
attribute [local instance] extensionFintype extensionDecidableEq

variable [Fact (ringChar K ≠ 2)] {S : Finset K} {ι : E →+* ℂ} {ψ : AddChar K E}
  {r t : ℕ} {x b : K}
local notation "Y" => puncturedAffineLine K S
local notation "J" => puncturedAffineLineIncl K S
private abbrev rk (F : WeilSheaf K 2 Y) (a : K) :=
  Module.finrank E (((directImage J).obj F).stalk (linePoint a)).carrier

private abbrev sw (F : WeilSheaf K 2 Y) {a : K} (v : {a} ⊆ S) :=
  rk (maskTwistOnPunctured S {a} v F) a

omit [DecidableEq K] in
private lemma originless (hψ : ψ ≠ 1) {F : WeilSheaf K 2 Y} (p : MovingProfile ι F r)
    (hx : x ∈ S) (hb : b ∈ S) (hne : x ≠ b) (hr : rk F x = r)
    (v : {x} ⊆ S) :
    sw F v = 0 ∧ below ι 1 (((directImage J).obj F).stalk (linePoint x)) = 0 := by
  classical
  obtain ⟨a, ha⟩ := (Y ↘ Spec (.of K)).exists_mem_finitePoints
  let z : (Y).finitePoints := ⟨a, ha⟩
  have aux (D : Finset K) (e : insert b D = S) (hd : b ∉ D) (hu : x ∈ D) :
      sw F v = 0 ∧ below ι 1 (((directImage J).obj F).stalk (linePoint x)) = 0 := by
    subst S
    have h := full_pure hψ hd hu v p.geom.1 p.pure z (by
      rw [point_rank, p.rank]
      exact hr)
    dsimp only at h
    rw [point_rank] at h
    exact h
  exact aux (S.erase b) (insert_erase hb) (notMem_erase _ _) (mem_erase.mpr ⟨hne, hx⟩)

omit [DecidableEq K] in
private lemma sameInfinity (hψ : ψ ≠ 1) (hx : x ∈ S) (hb : b ∈ S) (hne : x ≠ b)
    {F : WeilSheaf K 2 Y} (hl : F.IsLisse) (v : {x} ⊆ S) (w : {b} ⊆ S) :
    Module.finrank E (atInfinity (maskedDatum _ _ v F hl)).carrier =
      Module.finrank E (atInfinity (maskedDatum _ _ w F hl)).carrier := by
  classical
  have aux (D : Finset K) (e : insert b D = S) (hd : b ∉ D) (hu : x ∈ D) :
      Module.finrank E (atInfinity (maskedDatum _ _ v F hl)).carrier =
        Module.finrank E (atInfinity (maskedDatum _ _ w F hl)).carrier := by
    subst S
    exact odd_single hψ hd (singleton_subset_iff.mpr hu) (singleton_nonempty _)
      (by simp) hl w
  exact aux (S.erase b) (insert_erase hb) (notMem_erase _ _) (mem_erase.mpr ⟨hne, hx⟩)

-- The auxiliary puncture b fixes the constant in the comparison of weights.
omit [DecidableEq K] in
private lemma switchRank (hψ : ψ ≠ 1) {F G : WeilSheaf K 2 Y}
    (p : MovingProfile ι F r) (u : Paired F) (hr : 2 ≤ r)
    (d : MovingProfile ι G t) (v : {x} ⊆ S) (hb : b ∈ S) (hne : x ≠ b)
    (hf : rk F b = r) (hg : rk G b = t) (hbal : rk F x + t = rk G x + r)
    {C : ℝ} (h : ∀ a : K, ∀ n : ℕ, n ≠ 0 →
      |‖ι (∑ z, NecklaceSealing.shift a n z *
        (puncturedDatum S F p.geom.1).directImage.affineLineTraceFunction n z)‖ -
        Real.sqrt (Nat.card K : ℝ) ^ n *
          ‖ι ((puncturedDatum S G d.geom.1).directImage.affineLineTraceFunction n
            (algebraMap K (L n) a))‖| ≤ C) :
    sw F v ≤ rk G x := by
  classical
  have hx := singleton_subset_iff.mp v
  have w := singleton_subset_iff.mpr hb
  let D := puncturedDatum S G d.geom.1
  let B (a : K) := below ι 1 (D.directImage.stalk (linePoint a))
  let N (a : K) (e : {a} ⊆ S) := Module.finrank E (atInfinity
    (maskedDatum S _ e F p.geom.1)).carrier
  obtain ⟨z, hz⟩ := (Y ↘ Spec (.of K)).exists_mem_finitePoints
  have eq (a : K) (e : {a} ⊆ S) :
      -(compactlySupportedEulerChar (puncturedDatum S F p.geom.1).directImage) -
        sw F e + rk F a - N a e + B a = (rk G a : ℤ) := by
    have hu := mass_balance (D := D) e p.geom ⟨z, hz⟩
      (hr.trans_eq (p.rank _).symm) p.pure d.pure (h a)
    have he := euler_change e p.geom.1 u.regular
    dsimp only at hu he
    rw [point_rank] at hu
    rw [point_rank, point_rank] at he
    unfold N B sw rk
    change -_ - _ + _ = _ at hu
    convert hu using 1 <;> try rfl
    rw [show compactlySupportedEulerChar (maskedDatum _ _ e F p.geom.1).directImage =
      compactlySupportedEulerChar (puncturedDatum _ F p.geom.1).directImage -
        rk F a + sw F e by exact sub_eq_iff_eq_add.mp he]
    unfold sw rk
    ring
  have hl : B x ≤ rk G x :=
    (Multiset.card_le_card (Multiset.filter_le _ _)).trans_eq (roots_card _)
  have hw : sw F w = 0 := (originless hψ p hb hx hne.symm hf w).1
  have hd : B b = 0 := (originless hψ d hb hx hne.symm hg w).2
  have ht : N x v = N b w := sameInfinity hψ hx hb hne p.geom.1 v w
  have h₁ := eq x v
  have h₂ := eq b w
  omega

omit [DecidableEq K] in
private lemma fourPartner {S : Finset K} {F : WeilSheaf K 2 (puncturedAffineLine K S)}
    (hψ : ψ ≠ 1) (p : MovingProfile ι F r) (u : Paired F) (hr : 2 ≤ r) (hs : S.card = 4) :
    ∃ (P : LisseOnDenseOpen K 2) (G : WeilSheaf K 2 (puncturedAffineLine K S)) (hG : G.IsLisse)
      (t : ℕ), (puncturedDatum S F p.geom.1).IsFourierPartner ψ P ∧
      (gmOpen K : Set _) ⊆ Set.range P.j.base ∧
      P.kummerTwist.IsFourierPartner ψ⁻¹ (puncturedDatum S G hG) ∧
      t + correctionRank P ≤ 4 * r ∧
        MovingProfile ι (G.constantTwist (cyclotomicUnit K 2)) t ∧
      Paired (G.constantTwist (cyclotomicUnit K 2)) := by
  let D := puncturedDatum S F p.geom.1
  obtain ⟨z, hz⟩ := (puncturedAffineLine K S ↘ Spec (.of K)).exists_mem_finitePoints
  let v := (⟨z, hz⟩ : (puncturedAffineLine K S).finitePoints)
  have hl := hr.trans_eq (p.rank v).symm
  obtain ⟨P₁, _, hp, -⟩ := exists_middleConvolution_geometricallyIrreducible
    (D := D) hψ p.geom hl p.pure
  obtain ⟨a, ha⟩ := (P₁.U ↘ Spec (.of K)).exists_mem_finitePoints
  obtain ⟨_, _, red, hred⟩ := u.direct p.geom.1
  obtain ⟨P, ho, ⟨e⟩⟩ := exists_presentation_of_full_rank P₁ (gmOpen K) ⟨a, ha⟩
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
    (D := D) hψ p.geom hm).2, ?_, ?_, ?_⟩, (u.middle hq ho hI).twist _⟩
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
  · exact AppendixAColumnL2.normalized_pure (D := D) ι hψ p.geom p.pure hq hI
  · intro w
    rw [finrank_stalk_constantTwist]
    exact Nat.add_right_cancel ((hb w).trans (hb v).symm)
  · exact (TameEulerChar.eulerChar_constantTwist G _).trans
      (propagate_euler u.regular hψ hq hI ho v (by rw [p.rank, p.euler]))

private abbrev valAt (ι : E →+* ℂ) (F : WeilSheaf K 2 Y) (a : K) (ha : a ∉ S) :=
  ι (F.traceFunction 1 (puncturedAffineLinePoint K S a ha))

-- The input has a full stalk before twisting at x. The output has a large
-- ordinary stalk at x and more ordinary than quadratic invariants at zero.
private structure Output (ι : E →+* ℂ) (x : K) (S : Finset K) (r : ℕ) (f : K → ℝ) where
  G : WeilSheaf K 2 (puncturedAffineLine K S)
  t : ℕ
  prof : MovingProfile ι G t
  paired : Paired G
  size : t ≤ 4 * r
  pos : 0 < rk G x
  gap : ∀ v : {(0 : K)} ⊆ S, sw G v < rk G 0
  phase : ℂ
  unit : ‖phase‖ = 1
  bound : ∀ y, |f y| ≤ 16 * r
  error : ∀ y (hy : y ∉ S), ‖phase * valAt ι G y hy - f y‖ ≤ 24 * r / R

omit [DecidableEq K] in
private lemma twistRk {F : WeilSheaf K 2 Y}
    (v : {x} ⊆ S) : sw (maskTwistOnPunctured S {x} v F) v = rk F x := by
  have e := (KatzMC.kummerTwist_involutive (maskToGm K S {x} v) F).some
  exact (nonempty_equiv_stalk_of_iso ((directImage J).mapIso e)
    (linePoint x)).some.toLinearEquiv.finrank_eq

omit [DecidableEq K] in
private lemma unchanged {F : WeilSheaf K 2 Y} (hl : F.IsLisse)
    {Z : Finset K} (v : Z ⊆ S) (hn : Z.Nonempty) (hx : x ∉ Z) :
    rk (maskTwistOnPunctured S Z v F) x = rk F x := by
  have he := outside_mask v hn hl hx
  rw [point_rank, point_rank] at he
  exact he

private def inner (x : K) (S : Finset K) (f : K → ℝ) (y : K) :=
  convOp (fun z ↦ mask {x} z * if z ∉ S then f z else 0) y

set_option maxHeartbeats 750000 in
-- Both transforms and their stalks have several definitionally equal presentations.
private lemma makeOutput (hψ : ψ ≠ 1) {B : Finset K} (hs : B.card = 3)
    (hb : b ∉ B) (hx : x ∈ B) (ho : (0 : K) ∈ B) (hr : 2 ≤ r)
    {A : WeilSheaf K 2 (puncturedAffineLine K (insert b B))} {f : K → ℝ}
    (p : Column ι A r f) (hA : rk A x = r) (hB : rk A b = r)
    {c : K} (hc : c ∉ insert b B) :
    Nonempty (Output ι x (insert b B) r (inner x (insert b B) f)) := by
  let D := insert b B
  have hxb : x ≠ b := fun e ↦ hb (e ▸ hx)
  have h0b : (0 : K) ≠ b := fun e ↦ hb (e ▸ ho)
  have v : {x} ⊆ D := singleton_subset_iff.mpr (mem_insert_of_mem hx)
  let F := maskTwistOnPunctured D {x} v A
  have hf := p.twist v
  have euler := pairedEuler hf.geom.1 hf.rank hf.paired hc
  rw [compactlySupportedEulerChar_adicConstant_puncturedAffineLine] at euler
  have m : MovingProfile ι F r := ⟨hf.geom, hf.pure, hf.rank, euler⟩
  have hcard : D.card = 4 := by rw [card_insert_of_notMem hb, hs]
  obtain ⟨P, G, hG, t, hp, hfull, hi, ht, d, u⟩ :=
    fourPartner hψ m hf.paired hr hcard
  let H := G.constantTwist (cyclotomicUnit K 2)
  let W := puncturedDatum D G hG
  let U := puncturedDatum D F m.geom.1
  obtain ⟨z, hz⟩ := (puncturedAffineLine K D ↘ Spec (.of K)).exists_mem_finitePoints
  let a : (puncturedAffineLine K D).finitePoints := ⟨z, hz⟩
  have bal (y : K) : rk F y + t = rk H y + r := by
    have j := NecklaceSealing.rank_open hf.paired.regular hψ hp hi hfull a
    have k := rank_balance (D := U) hψ (hf.paired.regular.direct m.geom.1)
      hp hi hfull (linePoint y)
    have l : rk H y = lineRank W y := by
      have he := normal_rank (W := W) y
      rw [point_rank, point_rank] at he
      exact he
    have he : Module.finrank E (G.stalk a).carrier = t :=
      (finrank_stalk_constantTwist G (cyclotomicUnit K 2) a).symm.trans (d.rank a)
    rw [he, m.rank] at j
    change lineRank W y + originRank P.kummerTwist = rk F y + originRank P at k
    omega
  have hbf : rk F b = r :=
    (unchanged p.geom.1 v (singleton_nonempty _) (by simpa using hxb.symm)).trans hB
  have hbh : rk H b = t := by have := bal b; omega
  have hv := pure_fourierPartner (D := U) hψ
    (isIrreducibleLisse_of_geometricallyIrreducible m.geom) m.pure hp
  rw [zero_add] at hv
  have he : r ≤ rk H x := by
    have h := switchRank hψ m hf.paired hr d v (mem_insert_self _ _) hxb hbf hbh
      (bal x) (fun y _ hn ↦ input_shift (D := U) hψ hp hi hfull hv y hn)
    rwa [show sw F v = r from (twistRk (F := A) v).trans hA] at h
  have zero : rk F x = 0 := by
    have ha := pairedEuler p.geom.1 p.rank p.paired hc
    rw [compactlySupportedEulerChar_adicConstant_puncturedAffineLine] at ha
    exact (originless hψ (show MovingProfile ι A r from ⟨p.geom, p.pure, p.rank, ha⟩)
      (mem_insert_of_mem hx) (mem_insert_self _ _) hxb hA v).1
  have hrt : r < t := by have := bal x; omega
  refine ⟨H, t, d, u, by omega, by omega, ?_, gaussPhase ι ψ,
    norm_gaussPhase hψ ι, ?_, ?_⟩
  · intro w
    have j := switchRank hψ d u (by omega) m w (mem_insert_self _ _) h0b hbh hbf
      (bal 0).symm (fun y _ hn ↦ output_shift (D := U) hψ hp hi hfull hv y hn)
    have := bal 0
    exact j.trans_lt (by omega)
  · intro y
    have j := regular_step_bound_of_partners (r := 2 * r) (B := B) (y := b)
      (hF := p.geom.1) (hZ := v) hψ p.pure hp hi ((p.rank a).le.trans (by omega))
      (by omega) (show ‖(1 : ℂ)‖ = 1 by simp) y
    have raw (z : K) : h_raw ι A z 1 = if z ∉ D then f z else 0 := by
      unfold h_raw
      split
      next hz' => rw [p.value _ hz', one_mul, Complex.ofReal_re]
      next => rfl
    simp only [raw, hs] at j
    have hm := abs_h_mc_le («E» := W) hψ d.pure a y
    change _ ≤ (Module.finrank E (H.stalk a).carrier : ℝ) at hm
    rw [d.rank] at hm
    have hq : 1 ≤ R := Real.one_le_sqrt.mpr (by
      exact_mod_cast (show 1 ≤ Fintype.card K from Fintype.card_pos))
    have tri (u v : ℝ) : |u| ≤ |u - v| + |v| := by
      simpa using abs_add_le (u - v) v
    refine (tri _ _).trans ((add_le_add j hm).trans ?_)
    have hlt : (t : ℝ) ≤ 4 * r := by exact_mod_cast show t ≤ 4 * r by omega
    apply le_trans (add_le_add (div_le_self (by positivity) hq) hlt)
    push_cast
    linarith
  intro y hy
  let g := gaussPhase ι ψ * valAt ι H y hy
  have estimate (s : ℂ) (hs' : ‖s‖ = 1) :
      |convOp (fun z ↦ mask {x} z * h_raw ι A z s) y - (s * g).re| ≤ 12 * r / R := by
    have j := regular_step_bound_of_partners (r := 2 * r) (B := B) (y := b)
      (hF := p.geom.1) (hZ := v) hψ p.pure hp hi ((p.rank a).le.trans (by omega)) (by omega) hs' y
    rw [h_mc_eq_normalize, mul_assoc, hs] at j
    have hv' : lineValue (KatzMC.normalize W) y =
        H.traceFunction 1 (puncturedAffineLinePoint K D y hy) :=
      lineValue_puncturedDatum (F := H) d.geom.1 _ hy
    rw [hv'] at j
    refine j.trans (le_of_eq ?_)
    push_cast
    ring
  have raw (s : ℂ) (z : K) :
      h_raw ι A z s = if z ∉ D then (s * (f z : ℂ)).re else 0 := by
    unfold h_raw
    split
    next hz' => rw [p.value _ hz']
    next => rfl
  have re := estimate 1 (by simp)
  have im := estimate Complex.I Complex.norm_I
  simp only [raw, one_mul, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, zero_mul, one_mul, sub_zero, ite_self, mul_zero, zero_sub,
    neg_neg, convOp, sum_const_zero] at re im
  refine (Complex.norm_le_abs_re_add_abs_im (g - (inner x D f y : ℂ))).trans ?_
  rw [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero,
    abs_sub_comm, inner]
  unfold convOp
  have j := add_le_add re im
  exact j.trans_eq (by ring)

open scoped ComplexConjugate
open ProEtale

-- The test need not be simple. A nonzero map would give a monomorphism
-- after a constant twist, hence a rank inequality at every boundary point.
omit [DecidableEq K] in
private lemma noMap {A B : WeilSheaf K 2 Y} (ha : A.IsGeometricallyIrreducible)
    (hb : B.IsLisse) (h : rk B x < rk A x) : Subsingleton (A.obj.carrier ⟶ B.obj.carrier) := by
  have : IrreducibleSpace (Y ↘ Spec (.of K)).geometricFiber :=
    (puncturedDatum S A ha.1).irreducibleSpace_geometricFiber
  refine subsingleton_of_forall_eq 0 fun i ↦ ?_
  by_contra hi
  let hl : A.IsLisse := ha.1
  let M := (A.dual hl).tensorObj B hl.dual
  obtain ⟨e⟩ := nonempty_iso_dual_dual A hl
  let u : M.obj ≅ ProEtaleWeilSheaf.ihom K 2 Y A.obj B.obj :=
    ProEtaleWeilSheaf.ihomMapIsoLeft ((ObjectProperty.ι _).mapIso e) _
  have := MellinMultConv.hom_sections A.obj B.obj M u i hi
  obtain ⟨a, he⟩ := Module.End.exists_eigenvalue M.globalSections.frobeniusEnd
  let c := Units.mk0 a (FrobeniusModule.ne_zero_of_hasEigenvalue he)
  obtain ⟨z, hz⟩ := he.exists_hasEigenvector
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff] at hz
  let g := homOfGlobalSection M c z hz.1
  have hg : g ≠ 0 := homOfGlobalSection_ne_zero M c z hz.1 hz.2
  have h' : g.hom ≫ u.hom ≠ 0 := fun hn ↦ hg (ObjectProperty.hom_ext _
    ((cancel_mono u.hom).mp (hn.trans Limits.zero_comp.symm)))
  obtain ⟨f, hf⟩ := MellinMultConv.twisted_hom A B c _ h'
  have hn : (carrierFunctor K 2 Y).map f ≠ 0 := by
    rw [← Functor.map_zero (carrierFunctor K 2 Y)]
    exact (carrierFunctor K 2 Y).map_injective.ne hf
  have hj : IsIrreducibleAdicLocalSystem A.obj.carrier := ha
  have hm : Mono f := (carrierFunctor K 2 Y).mono_of_mono_map
    (hj.mono_of_ne_zero (G := (B.constantTwist c⁻¹).obj.carrier)
      hb.constantTwist f.hom.hom.f hn)
  have le := finrankStalk_le_of_mono ((directImage J).map f) (linePoint x)
  obtain ⟨j⟩ := nonempty_equiv_stalk_of_iso (directImageConstantTwistIso J B c⁻¹) (linePoint x)
  exact h.not_ge (le.trans_eq (j.toLinearEquiv.finrank_eq.trans
    (finrank_stalk_constantTwist _ _ _)))

omit [DecidableEq K] [Fintype K] in
private lemma vanishTop [Finite K] {A B : WeilSheaf K 2 Y} (hl : A.IsLisse)
    (hb : B.IsLisse) (h : Subsingleton (A.obj.carrier ⟶ B.obj.carrier)) :
    Subsingleton ((A.tensorObj (B.dual hb) hl).geometricCoinvariants
      (hl.tensorObj hb.dual)).carrier := by
  obtain ⟨d⟩ := nonempty_iso_dual_dual B hb
  let e : B.obj.carrier ≅ ((B.dual hb).dual hb.dual).obj.carrier :=
    (carrierFunctor K 2 Y).mapIso d
  have hh : Subsingleton (A.obj.carrier ⟶ ((B.dual hb).dual hb.dual).obj.carrier) :=
    (Iso.homCongr (Iso.refl A.obj.carrier) e.symm).injective.subsingleton
  exact AppendixAColumnL2.coinvariants_of_hom_dual (F := A) (G := B.dual hb) hl hb.dual hh

set_option maxHeartbeats 500000 in
-- Unfold the geometric coinvariants and transport through biduality.
private lemma pairingBound {A B : WeilSheaf K 2 Y} (ha : MovingProfile ι A r)
    (hu : Paired A) (hb : B.IsLisse) (hw : B.IsPunctuallyPureOfWeight ι 0)
    (hr : ∀ z, Module.finrank E (B.stalk z).carrier = t) (hv : Paired B)
    (h : rk B x < rk A x) (hs : S.card = 4) {c : K} (hc : c ∉ S)
    {f g : K → ℂ} (hf : ∀ y (hy : y ∉ S), f y = valAt ι A y hy)
    (hg : ∀ y (hy : y ∉ S), g y = valAt ι B y hy) :
    ‖∑ y ∈ Ω S, f y * conj (g y)‖ ≤ 3 * r * t * R := by
  let hl : A.IsLisse := ha.geom.1
  let D := A.tensorObj (B.dual hb) hl
  have hd : D.IsLisse := hl.tensorObj hb.dual
  have hp : D.IsPunctuallyPureOfWeight ι 0 := by
    simpa only [neg_zero, add_zero] using ha.pure.tensorObj hl (hw.dual hb)
  have ht (z) : Module.finrank E (D.stalk z).carrier = r * t := by
    rw [KatzMC.finrank_stalk_tensorObj, ha.rank]
    exact congrArg (r * ·) ((finrankStalk_dual hb z).trans (hr z))
  have he : Paired D := by
    obtain ⟨_, u, e⟩ := hu
    obtain ⟨_, v, d⟩ := pairedDual hb hw hv
    exact ⟨_, v.mul u, fun n hn y ↦ by rw [traceFunction_tensorObj, d n hn, e n hn]⟩
  have hz : Subsingleton (D.geometricCoinvariants hd).carrier :=
    vanishTop hl hb (noMap ha.geom hb h)
  have j := norm_sum_puncturedAffineLine_le_of_eulerChar
    (card_pos.mp (show 0 < S.card by omega)) hd hz hp (pairedEuler hd ht he hc)
  rw [hs, Nat.card_eq_fintype_card, zero_add, ← Real.sqrt_eq_rpow,
    show 4 + 1 - 2 = 3 by rfl, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc] at j
  refine le_trans (le_of_eq (congrArg norm (sum_congr rfl fun y hy ↦ ?_))) j
  have h' := (mem_filter.mp hy).2
  rw [dite_eq_left h', traceFunction_tensorObj, map_mul, map_traceFunction_dual hb hw,
    hf y h', hg y h', mul_comm]

section Tensor

open Scheme Scheme.FiniteEtale WeilGroup NecklaceKatzInertia

private lemma fixedZero {G M N : Type} [Group G] [AddCommGroup M] [Module E M]
    [AddCommGroup N] [Module E N] [FiniteDimensional E M] [FiniteDimensional E N]
    (σ : Representation E G M) (ρ : Representation E G N) (I : Subgroup G)
    (hm : Module.finrank E (fixed σ I) = Module.finrank E M)
    (hn : Module.finrank E (fixed ρ I) = 0) :
    Module.finrank E (fixed (σ.dual.linHom ρ) I) = 0 := by
  have ht : fixed σ I = ⊤ := Submodule.eq_top_of_finrank_eq hm
  rw [Module.finrank_zero_iff] at hn ⊢
  refine subsingleton_of_forall_eq 0 fun f ↦ Subtype.ext ?_
  ext v
  have hh : ∀ g : I, σ.dual g v = v := by
    intro g
    ext w
    have hw : w ∈ fixed σ I := ht.symm ▸ Submodule.mem_top
    exact congrArg v (show σ (g.val)⁻¹ w = w from hw g⁻¹)
  have h : f.val v ∈ fixed ρ I := fun g ↦ by
    change ρ g (f.val v) = f.val v
    rw [fixed_hom ρ σ.dual I f g v, hh]
  exact congrArg Subtype.val (Subsingleton.elim (⟨_, h⟩ : fixed ρ I) 0)

omit [DecidableEq K] in
private lemma tensorZero {A F : WeilSheaf K 2 Y} (hx : x ∈ S) (hA : A.IsLisse)
    (hF : F.IsLisse) (hr : ∀ a, Module.finrank E (A.stalk a).carrier = rk A x)
    (hf : rk F x = 0) : rk (A.tensorObj F hA) x = 0 := by
  obtain ⟨z, hz⟩ := (Y ↘ Spec (.of K)).exists_mem_finitePoints
  let a : (Y).finitePoints := ⟨z, hz⟩
  let j := J
  have : SmoothOfRelativeDimension 1 (affineLine K ↘ Spec (.of K)) := by
    simpa using AffineSpace.smoothOfRelativeDimension_over PUnit.{1} (Spec (.of K))
  have := SmoothOfRelativeDimension.smooth 1 (affineLine K ↘ Spec (.of K))
  have : GeometricallyConnected (affineLine K ↘ Spec (.of K)) :=
    GeometricallyConnected.of_geometricallyIrreducible _
  have : IsCurve (affineLine K ↘ Spec (.of K)) :=
    { krullDim_le_one := by
        exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension
          (affineLine K ↘ Spec (.of K)) 1 }
  have : IsCurve (puncturedAffineLine K S ↘ Spec (.of K)) :=
    { krullDim_le_one := by
        exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension
          (puncturedAffineLine K S ↘ Spec (.of K)) 1 }
  have : ConnectedSpace Y :=
    GeometricallyConnected.connectedSpace_of_subsingleton (Y ↘ Spec (.of K))
  have : Smooth (Y ↘ Spec (.of K)) := SmoothOfRelativeDimension.smooth 1 _
  have : Smooth (Y ↘ Spec (.of K)).geometricFiberToAlgebraicClosure :=
    MorphismProperty.of_isPullback (P := @Smooth) (IsPullback.of_hasPullback _ _)
      (SmoothOfRelativeDimension.smooth 1 (Y ↘ Spec (.of K)))
  have := IsRegular.of_smooth (Y ↘ Spec (.of K)).geometricFiberToAlgebraicClosure
  have : ConnectedSpace (Y ↘ Spec (.of K)).geometricFiber :=
    GeometricallyConnected.geometrically_connectedSpace (f := Y ↘ Spec (.of K))
      (Scheme.specAlgebraicClosure K).hom (Y ↘ Spec (.of K)).geometricFiberProj
      (Y ↘ Spec (.of K)).geometricFiberToAlgebraicClosure (IsPullback.of_hasPullback _ _)
  obtain ⟨s⟩ := (Y ↘ Spec (.of K)).nonempty_algebraicClosure_point
  obtain ⟨GU, _, _⟩ := exists_isFundamentalGroup s
  obtain ⟨GC, _, _⟩ := exists_isFundamentalGroup (s ≫ j)
  obtain ⟨e, I, Φ, dim, _, tensor, real⟩ :=
    simultaneous j s GU (Iso.refl _) GC (linePoint x) (missing hx) a
  let M := ObjectProperty.FullSubcategory (fun F : WeilSheaf K 2 Y ↦ F.IsLisse)
  let l : M := ⟨A, hA⟩
  let f : M := ⟨F, hF⟩
  let ρ := (e.functor.obj f).obj.ρ
  let σ := (e.functor.obj l).obj.ρ
  have := (e.functor.obj l).property.1
  have := (e.functor.obj f).property.1
  have hu := fixedZero σ ρ I
    ((real l).choose.finrank_eq.symm.trans ((hr a).symm.trans (dim l).symm))
    ((real f).choose.finrank_eq.symm.trans hf)
  have h := (real _).transport ((tensor l f).some.trans
    (Representation.Equiv.tprodEquivLinHomOfDual (Representation.Equiv.refl σ.dual)))
  exact h.choose.finrank_eq.trans hu

end Tensor

private lemma factorColumn (hq : Fintype.card K % 4 = 1) {a : Kˣ}
    (h₀ : (0 : K) ∈ S) (ha : a.val ∈ S) (hs : χ a.val = 1)
    {F : WeilSheaf K 2 Y} (hF : F.IsLisse) (h : MellinMultConv.FactorTrace ι F a)
    {n : ℕ} (hn : n ≠ 0) (z : (Y ↘ Spec (.of K)).fieldPoints (L n)) :
    F.traceFunction n z =
      (maskTwistOnPunctured S {a.val} (singleton_subset_iff.mpr ha)
        (col ι a h₀ ha 1)).traceFunction n z := by
  let y := (puncturedAffineLinePointsEquiv K S (L n) z).val
  have hy := (puncturedAffineLinePointsEquiv K S (L n) z).property
  let b := algebraMap K (L n) a.val
  have hb : b ≠ 0 := (map_ne_zero _).mpr a.ne_zero
  have ht : ∀ t ∈ punctures K, y / b ≠ algebraMap K (L n) t := by
    intro t ht
    rw [ne_eq, div_eq_iff hb]
    rcases (mem_punctures_iff _).mp ht with rfl | rfl
    · simpa using hy 0 h₀
    · simpa [b] using hy a ha
  let e := puncturedAffineLinePointsEquiv K (punctures K) (L n)
  let w := e.symm ⟨_, ht⟩
  let hl : (normSymPower (K := K) ι 1).IsLisse := (dilatedLegendreDatum ι a 1).lisse
  have hv := direct_trace hl n w
  rw [show puncturedAffineLinePointsEquiv K _ _ w = _ from e.apply_symm_apply _] at hv
  have he := dilateDatum_trace a (puncturedDatum _ _ hl) n (y / b)
  rw [show algebraMap K (L n) a.val * (y / b) = y from mul_div_cancel₀ _ hb] at he
  have hy' : y ≠ 0 := by simpa using hy 0 h₀
  let c := Units.mk0 y hy'
  have hd : χ a.val = 1 := hs
  have hh : quadraticChar (L n) b = 1 := (quadraticChar_one_iff_isSquare hb).mpr
    (((quadraticChar_one_iff_isSquare a.ne_zero).mp hd).map (algebraMap K (L n)))
  have hd' : quadraticChar (L n) (1 - y / b) = quadraticChar (L n) (y - b) := by
    rw [← mul_one (quadraticChar _ (1 - y / b)), ← hh, ← map_mul,
      show (1 - y / b) * b = b - y by field_simp, Basic.quadraticChar_sub_comm
        (MellinMultConv.normLift_card hq hn)]
  rw [← direct_trace hF n z]
  refine (h n hn c).trans ?_
  rw [maskTwistOnPunctured, KatzMC.traceFunction_kummerTwist]
  erw [traceFunction_maskKummerOnPunctured_extension K 2 S {a.val}
    (singleton_subset_iff.mpr ha) hn, prod_singleton]
  rw [col, column_all, dilatedLegendreDatum, he, hv, normSymPower,
    traceFunction_constantTwist, AppendixASymOne.trace_leg hn, AppendixASymOne.coord,
    show puncturedAffineLinePointsEquiv K _ _ w = _ from e.apply_symm_apply _,
    Units.val_pow_eq_pow_val, pow_one]
  rw [Units.val_div_eq_div_val, MellinMultConv.signed]
  change _ * ((quadraticChar (L n) (1 - y / b) : E) *
    AppendixASymOne.legFn (y / b)) = (quadraticChar (L n) (y - b) : E) * _
  rw [hd', mul_left_comm]

private def mark (i : ℕ) (z : K) := u (i + 1) (V z)

private lemma input (ι : E →+* ℂ) (ho : ({0, 1} : Finset K) ⊆ S)
    (hx : x ∉ ({0, 1} : Finset K)) (hb : b ∉ ({0, 1} : Finset K))
    {Z : Finset K} (hz : Z ⊆ ({0, 1} : Finset K)) (i : ℕ) :
    ∃ A : WeilSheaf K 2 Y, Column ι A (i + 2) (fun z ↦ mask Z z * mark i z) ∧
      rk A x = i + 2 ∧ rk A b = i + 2 := by
  have h₀ : (0 : K) ∈ S := ho (by simp)
  have h₁ : (1 : Kˣ).val ∈ S := ho (by simp)
  let A := col ι 1 h₀ h₁ (i + 1)
  have p : Column ι A (i + 2) (mark i) := by
    have hv := column ι h₀ h₁ (i + 1)
    simp only [Units.val_one, div_one] at hv
    exact hv
  have full (y : K) (hy : y ∉ ({0, 1} : Finset K)) : rk A y = i + 2 := by
    simp only [mem_insert, mem_singleton, not_or] at hy
    let a := Units.mk0 y hy.1
    have hn : a ≠ 1 := fun e ↦ hy.2 (congrArg Units.val e)
    obtain ⟨e⟩ := recoverCol _ (covers ι h₀ h₁ (i + 1))
    exact (nonempty_equiv_stalk_of_iso e (linePoint y)).some.toLinearEquiv.finrank_eq.symm.trans
      (rank_other ι hn (i + 1))
  rcases Z.eq_empty_or_nonempty with rfl | h
  · exact ⟨A, by simpa [mask] using p, full _ hx, full _ hb⟩
  have v := hz.trans ho
  exact ⟨_, p.twist v, (unchanged p.geom.1 v h (mt (@hz x) hx)).trans (full _ hx),
    (unchanged p.geom.1 v h (mt (@hz b) hb)).trans (full _ hb)⟩

private lemma signedColumn (ι : E →+* ℂ) (hq : Fintype.card K % 4 = 1)
    (h₀ : (0 : K) ∈ S) (hx : x ∈ S) (hx' : x ≠ 1) (hs : χ x = 1) :
    ∃ F : WeilSheaf K 2 Y, Column ι F 2 (fun y ↦ (χ (y - x) : ℝ) * -V (y / x)) ∧
      rk F x = 0 := by
  let a := Units.mk0 x (nz hs)
  have hn : a ≠ 1 := fun e ↦ hx' (congrArg Units.val e)
  obtain ⟨F, hg, hp, hr, hf, he, -⟩ := MellinMultConv.dilated ι hq S a 1 hn
    (insert_subset h₀ (singleton_subset_iff.mpr hx))
  have h := (column ι h₀ (a := a) hx 1).twist (singleton_subset_iff.mpr hx)
  have ht := @factorColumn K _ _ _ _ S ι hq a h₀ hx hs F hg.1 hf
  refine ⟨F, ⟨hg, hp, hr, ?_, ?_⟩, he⟩
  · obtain ⟨_, hu, hv⟩ := h.paired
    exact ⟨_, hu, fun n hn' z ↦ (ht hn' z).trans (hv n hn' z)⟩
  · intro y hy
    erw [ht one_ne_zero, h.value, uOne, mask, prod_singleton]
    rfl

private lemma productError {f g : ℝ} {z w : ℂ} {a b c : ℝ}
    (hf : |f| ≤ 16 * a) (hw : ‖w‖ ≤ 4 * b)
    (he : ‖z - f‖ ≤ 24 * a / c) (hd : ‖w - g‖ ≤ 24 * b / c) :
    ‖((f * g : ℝ) : ℂ) - z * conj w‖ ≤ 480 * a * b / c := by
  rw [Complex.ofReal_mul, show (f : ℂ) * g - z * conj w =
    (f : ℂ) * conj ((g : ℂ) - w) + ((f : ℂ) - z) * conj w by
      rw [map_sub, Complex.conj_ofReal]; ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, RCLike.norm_conj,
    RCLike.norm_conj, norm_sub_rev, norm_sub_rev (f : ℂ)]
  exact (add_le_add (mul_le_mul hf hd (norm_nonneg _) ((abs_nonneg _).trans hf))
    (mul_le_mul he hw (norm_nonneg _) ((norm_nonneg _).trans he))).trans_eq (by ring)

private lemma test {f g : K → ℝ} (p : Output ι x S r f)
    {B : WeilSheaf K 2 Y} (hl : B.IsLisse) (hw : B.IsPunctuallyPureOfWeight ι 0)
    {s : ℕ} (hr : ∀ z, Module.finrank E (B.stalk z).carrier = t) (hv : Paired B)
    (ht : t ≤ 4 * s) {d : K} (h : rk B d < rk p.G d) (hs : S.card = 4) {c : K} (hc : c ∉ S)
    {a : ℂ} (ha : ‖a‖ = 1)
    (hg : ∀ y (hy : y ∉ S), ‖a * valAt ι B y hy - g y‖ ≤ 24 * s / R) :
    |∑ y ∈ Ω S, f y * g y| ≤ 528 * r * s * R := by
  let z := fun y ↦ if hy : y ∉ S then valAt ι p.G y hy else 0
  let w := fun y ↦ if hy : y ∉ S then valAt ι B y hy else 0
  have h₁ : ‖∑ y ∈ Ω S, (p.phase * z y) * conj (a * w y)‖ ≤ 48 * r * s * R := by
    have j := pairingBound p.prof p.paired hl hw hr hv h hs hc (f := z) (g := w)
      (fun _ hy ↦ dite_eq_left hy) (fun _ hy ↦ dite_eq_left hy)
    simp_rw [map_mul, mul_mul_mul_comm p.phase _ (conj a), ← mul_sum]
    rw [norm_mul, norm_mul, p.unit, RCLike.norm_conj, ha, one_mul, one_mul]
    refine j.trans ((show 3 * (p.t : ℝ) * t * R ≤ 3 * (4 * r) * (4 * s) * R by
      have ht' : (t : ℝ) ≤ 4 * s := by exact_mod_cast ht
      have hr' : (p.t : ℝ) ≤ 4 * r := by exact_mod_cast p.size
      gcongr).trans_eq (by ring))
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sum]
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add
    (show _ ≤ (Ω S).card • (480 * r * s / R) from ?_) h₁).trans ?_)
  · rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans (sum_le_card_nsmul _ _ (480 * r * s / R) ?_)
    intro y hy
    have hy' := (mem_filter.mp hy).2
    dsimp only [w, z]
    rw [dite_eq_left hy', dite_eq_left hy']
    refine productError (p.bound y) ?_ (p.error y hy') (hg y hy')
    rw [norm_mul, ha, one_mul]
    have j := norm_map_traceFunction_le hw.hasWeightsAtMost 1 (puncturedAffineLinePoint K S y hy')
    rw [hr, zero_div, Real.rpow_zero, one_pow, mul_one] at j
    exact j.trans (by exact_mod_cast ht)
  · rw [nsmul_eq_mul]
    have hk : ((Ω S).card : ℝ) ≤ q := by exact_mod_cast card_le_univ _
    apply le_trans (add_le_add (mul_le_mul_of_nonneg_right hk (by positivity)) le_rfl)
    apply le_of_eq
    have hh := Real.sq_sqrt (show 0 ≤ q by positivity)
    field_simp
    nlinarith [congrArg (fun t ↦ (r : ℝ) * s * t) hh]

omit [DecidableEq K] in
private lemma pairedTensor {A F : WeilSheaf K 2 Y} (hl : A.IsLisse)
    (ha : Paired A) (hf : Paired F) : Paired (A.tensorObj F hl) := by
  obtain ⟨_, j, hj⟩ := ha
  obtain ⟨_, k, hk⟩ := hf
  exact ⟨_, k.mul j, fun n hn z ↦ by rw [traceFunction_tensorObj, hj n hn, hk n hn]⟩

private lemma signedSum (hq : Fintype.card K % 4 = 1) {f g : K → ℝ} (p : Output ι x S r f)
    {A : WeilSheaf K 2 Y} (u : Column ι A t g) (hu : rk A x = t)
    (ho : (0 : K) ∈ S) (hx : x ∈ S) (hx' : x ≠ 1) (he : χ x = 1)
    (hs : S.card = 4) {c : K} (hc : c ∉ S) :
    |∑ y ∈ Ω S, f y * (χ (y - x) * -V (y / x) * g y)| ≤ 528 * r * t * R := by
  obtain ⟨F, v, hv⟩ := signedColumn ι hq ho hx hx' he
  let hA : A.IsLisse := u.geom.1
  let B := A.tensorObj F hA
  have hl : B.IsLisse := (show A.IsLisse from u.geom.1).tensorObj v.geom.1
  have hw : B.IsPunctuallyPureOfWeight ι 0 := by
    simpa only [add_zero] using u.pure.tensorObj u.geom.1 v.pure
  have hr (z) : Module.finrank E (B.stalk z).carrier = t * 2 := by
    unfold B
    rw [KatzMC.finrank_stalk_tensorObj, u.rank, v.rank]
  have hb : Paired B := pairedTensor hA u.paired v.paired
  have h : rk B x < rk p.G x := by
    rw [tensorZero hx u.geom.1 v.geom.1 (fun z ↦ (u.rank z).trans hu.symm) hv]
    exact p.pos
  refine test p hl hw hr hb (by omega) h hs hc (a := 1) (by simp) ?_
  intro y hy
  unfold B
  rw [one_mul, valAt, traceFunction_tensorObj, map_mul, v.value, u.value,
    Complex.ofReal_mul (_ * _), sub_self, norm_zero]
  positivity

private lemma unsignedHalf {f g : K → ℝ} (p : Output ι x S r f) (u : Output ι x S t g)
    (ho : (0 : K) ∈ S) (hs : S.card = 4) {c : K} (hc : c ∉ S)
    (h : rk u.G 0 ≤ rk p.G 0) :
    |∑ y ∈ Ω S, f y * ((χ y : ℝ) * g y)| ≤ 528 * r * t * R := by
  have v := singleton_subset_iff.mpr ho
  have m := isGeometricallyIrreducible_maskTwistOnPunctured _ _ v u.prof.geom
  refine test p m.1 (isPunctuallyPureOfWeight_maskTwistOnPunctured _ _ v u.prof.pure)
    (fun z ↦ (finrank_stalk_maskTwistOnPunctured _ _ v u.G z).trans (u.prof.rank z))
    (u.paired.mask _ v) u.size ((u.gap v).trans_le h) hs hc u.unit ?_
  intro y hy
  rw [valAt, map_traceFunction_maskTwistOnPunctured, mask, prod_singleton, sub_zero,
    Complex.ofReal_mul, mul_left_comm, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (Row5FiniteFieldChart.abs_quadraticChar_le_one y)).trans (u.error y hy)

private lemma unsignedSum {f g : K → ℝ} (p : Output ι x S r f) (u : Output ι x S t g)
    (ho : (0 : K) ∈ S) (hs : S.card = 4) {c : K} (hc : c ∉ S) :
    |∑ y, f y * ((χ y : ℝ) * g y)| ≤ 1552 * r * t * R := by
  let a := fun y ↦ f y * ((χ y : ℝ) * g y)
  have h : |∑ y ∈ Ω S, a y| ≤ 528 * r * t * R := by
    rcases le_total (rk u.G 0) (rk p.G 0) with h | h
    · exact unsignedHalf p u ho hs hc h
    simpa only [a, mul_comm, mul_left_comm, mul_assoc] using unsignedHalf u p ho hs hc h
  have d : |∑ y ∈ S, a y| ≤ 1024 * r * t * R := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul S (fun y ↦ |a y|)
      (16 * (r : ℝ) * (16 * t))
      (fun y _ ↦ ?_)).trans ?_)
    · dsimp only [a]
      rw [abs_mul, abs_mul]
      exact mul_le_mul (p.bound y) ((mul_le_of_le_one_left (abs_nonneg _)
        (Row5FiniteFieldChart.abs_quadraticChar_le_one y)).trans (u.bound y))
        (by positivity) (by positivity)
    · rw [hs, nsmul_eq_mul, Nat.cast_ofNat]
      refine le_trans (le_of_eq (by ring)) (le_mul_of_one_le_right (by positivity) ?_)
      exact Real.one_le_sqrt.mpr (by
        exact_mod_cast (show 1 ≤ Fintype.card K from Fintype.card_pos))
  change |∑ y, a y| ≤ _
  rw [← sum_filter_add_sum_filter_not univ (· ∈ S) a]
  have he : univ.filter (· ∈ S) = S := by ext; simp
  rw [he]
  exact (abs_add_le ..).trans ((add_le_add d h).trans_eq (by ring))

open Row12SignedBoundaryCommutatorPush (ch ell block)

omit [Fact (ringChar K ≠ 2)] in
private lemma innerEq (x : K) (S : Finset K) (f : K → ℝ) (y : K) :
    inner x S f y = ∑ z ∈ Ω S, ch (y - z) * ch (z - x) * f z / R := by
  rw [inner, convOp, mul_sum, sum_filter]
  refine sum_congr rfl fun z _ ↦ ?_
  simp only [mask, prod_singleton, ch]
  split <;> ring

private def kernel (s : Bool) (x y z : K) : ℝ :=
  if s then ch (y - x) * V (y / x) * ch (z - x) * ch (y - z) / R
  else ch (y - x) * ch (z - x) * ell y z / q

omit [Fact (ringChar K ≠ 2)] in
private lemma expandUnsigned (x : K) (S : Finset K) (f g : K → ℝ) :
    (∑ y ∈ Ω S, ∑ z ∈ Ω S, g y * f z * kernel false x y z) =
      ∑ w, inner x S f w * (ch w * inner x S g w) := by
  simp only [kernel, Bool.false_eq_true, ↓reduceIte, ell, block, innerEq, mul_sum, sum_mul,
    sum_div]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro z _
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun y _ ↦ sum_congr rfl fun w _ ↦ ?_
  field_simp
  rw [Real.sq_sqrt (by positivity)]

omit [Fact (ringChar K ≠ 2)] in
private lemma expandSigned (x : K) (S : Finset K) (f g : K → ℝ) :
    (∑ y ∈ Ω S, ∑ z ∈ Ω S, g y * f z * kernel true x y z) =
      -(∑ y ∈ Ω S, inner x S f y * (ch (y - x) * -V (y / x) * g y)) := by
  simp only [kernel, ↓reduceIte, innerEq, sum_mul, ← sum_neg_distrib]
  refine sum_congr rfl fun y _ ↦ sum_congr rfl fun z _ ↦ ?_
  ring

private lemma curve (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K)
    (hx : x ∉ ({0, 1} : Finset K)) (he : χ x = 1) (hb : b ∉ ({0, 1, x} : Finset K))
    {Z W : Finset K} (hz : Z ⊆ ({0, 1} : Finset K)) (hw : W ⊆ ({0, 1} : Finset K))
    (s : Bool) (i j : ℕ) :
    let D := insert b ({0, 1, x} : Finset K)
    |∑ y ∈ Ω D, ∑ z ∈ Ω D, mask Z y * mark i y * (mask W z * mark j z) *
      kernel s x y z| ≤ 1552 * ((i : ℝ) + 2) * (j + 2) * R := by
  intro D
  let B : Finset K := {0, 1, x}
  have hsub : ({0, 1} : Finset K) ⊆ D := by
    exact insert_subset (by simp [D]) (singleton_subset_iff.mpr (by simp [D]))
  have hne : b ∉ ({0, 1} : Finset K) := by simp at hb; simp [hb]
  have hx' : x ≠ 1 := by simpa using (show x ∉ ({1} : Finset K) from
    fun h ↦ hx (mem_insert_of_mem h))
  have hx0 := nz he
  have hn : B.card = 3 := by simp [B, hx0.symm, hx'.symm]
  have hs : D.card = 4 := (card_insert_of_notMem hb).trans (congrArg (· + 1) hn)
  obtain ⟨c, _, hc⟩ := exists_mem_notMem_of_card_lt_card
    (show D.card < (univ : Finset K).card by rw [card_univ, hs]; omega)
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  obtain ⟨ψ, hψ⟩ := AddChar.exists_ne_one_of_isAlgClosed K E (by
    rw [ringChar.eq_zero]
    exact (CharP.char_is_prime K (ringChar K)).ne_zero.symm)
  have ho : (0 : K) ∈ B := by simp [B]
  have hm : x ∈ B := by simp [B]
  obtain ⟨A, p, ha, ha'⟩ := input ι hsub hx hne hz i
  obtain ⟨F, u, hf, hf'⟩ := input ι hsub hx hne hw j
  obtain ⟨v⟩ := makeOutput hψ hn hb hm ho (by omega) u hf hf' hc
  cases s
  · obtain ⟨w⟩ := makeOutput hψ hn hb hm ho (by omega) p ha ha' hc
    rw [expandUnsigned]
    refine (unsignedSum v w (mem_insert_of_mem ho) hs hc).trans_eq ?_
    push_cast
    ring
  · rw [expandSigned, abs_neg]
    refine (signedSum hq v p ha (mem_insert_of_mem ho) (mem_insert_of_mem hm) hx' he hs hc).trans ?_
    push_cast
    rw [mul_right_comm (528 : ℝ)]
    gcongr
    norm_num

end Geometry

open AppendixAS3
open Row12SignedBoundaryCommutatorPush (ch ell block ptReg)
open Row12CenteredCycleExpansionPush Row12GrowingShiftedMomentsBridge
open Row12SecondMomentPush Row12FromOpenWordBridge ChartToOpenPathComparison
open FiveFaceCliqueBridge TwoCopiesRowLimitBridge Row12TwoCopyOperatorBridge
open Row12SpectralTailAndAnchorBridge Row12IndependentMarkBridge Row12DistinctTripleRepair
open CliqueFrameArithmeticBridge QuartetFreeMoments Row10AndRow7OpenWordBridge
open Row12BothEdgesCancellationPush Row12ChebyshevBasisAndMarkedTwoReductionPush
open Polynomial AmalgamatedCentering

private lemma localize {b : K} (hb : χ b = -1) (x : T) (f : K → ℝ) (hx : f x.val = 0)
    {C : ℝ} (h : ∀ Z ⊆ ({0, 1} : Finset K),
      |∑ y ∈ Ω({b, 0, 1, x.val} : Finset K), mask Z y * f y| ≤ C) :
    |∑ y : T, f y.val| ≤ C := by
  let S : Finset K := {b, 0, 1, x.val}
  let M (Z : Finset K) := ∑ y ∈ Ω S, mask Z y * f y
  have eq : (∑ y : T, f y.val) = ∑ y ∈ (Ω S).filter (· ∈ T), f y := by
    rw [sum_coe_sort]
    symm
    refine sum_subset (fun y hy ↦ (mem_filter.mp hy).2) ?_
    intro y hy hn
    obtain ⟨h₀, h₁⟩ := (mem_filter.mp hy).2
    have e : y ∈ S := by
      by_contra he
      exact hn (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, he⟩, hy⟩)
    simp only [S, mem_insert, mem_singleton] at e
    rcases e with rfl | rfl | rfl | e
    · rw [hb] at h₀
      norm_num at h₀
    · simp at h₀
    · simp at h₁
    · exact e.symm ▸ hx
  have he : 4 * (∑ y : T, f y.val) = M ∅ + M {0} + M {1} + M {0, 1} := by
    unfold M
    rw [eq, sum_filter, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun y hy ↦ ?_
    have hn := (mem_filter.mp hy).2
    simp only [S, mem_insert, mem_singleton, not_or] at hn
    rcases quadraticChar_dichotomy hn.2.1 with h₁ | h₁ <;>
      rcases quadraticChar_dichotomy (sub_ne_zero.mpr hn.2.2.1) with h₂ | h₂ <;>
        simp only [mask, prod_empty, prod_singleton, prod_insert
          (show (0 : K) ∉ ({1} : Finset K) by simp), localSet, mem_filter,
          mem_univ, sub_zero, h₁, h₂] <;> norm_num
    ring
  have h₀ : |M ∅| ≤ C := h _ (empty_subset _)
  have h₁ : |M {0}| ≤ C := h _ (by simp)
  have h₂ : |M {1}| ≤ C := h _ (by simp)
  have h₃ : |M {0, 1}| ≤ C := h _ Subset.rfl
  rw [abs_le] at h₀ h₁ h₂ h₃ ⊢
  constructor <;> linarith only [he, h₀, h₁, h₂, h₃]

private lemma onChart (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K)
    (x : T) (s : Bool) (i j : ℕ) :
    |∑ y : T, ∑ z : T, mark i y.val * mark j z.val * kernel s x.val y.val z.val| ≤
      1552 * ((i : ℝ) + 2) * (j + 2) * R := by
  have hk := Basic.ringChar_ne_two_of_card_mod_four hq
  let _ : Fact (ringChar K ≠ 2) := ⟨hk⟩
  obtain ⟨b, hb⟩ := quadraticChar_exists_neg_one hk
  have hx := (ptReg x).2
  have hn : x.val ∉ ({0, 1} : Finset K) := by simp [nz hx, (ptReg x).1]
  have he : b ∉ ({0, 1, x.val} : Finset K) := by
    simp only [mem_insert, mem_singleton]
    rintro (rfl | rfl | rfl) <;> norm_num [hx] at hb
  let S : Finset K := {b, 0, 1, x.val}
  apply localize hb x (fun y ↦ ∑ z : T, mark i y * mark j z.val * kernel s x.val y z.val)
  · cases s <;> simp [kernel, ch]
  intro Z hz
  simp only [mul_sum]
  rw [sum_comm]
  apply localize hb x (fun z ↦ ∑ y ∈ Ω S, mask Z y *
    (mark i y * mark j z * kernel s x.val y z))
  · cases s <;> simp [kernel, ch]
  intro W hw
  simp only [mul_sum]
  rw [sum_comm]
  refine le_trans (le_of_eq (congrArg abs ?_)) (curve hq h13 hn hx he hz hw s i j)
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

open Row12SignedBoundaryCommutatorPush (edgeEq csub permV localEntry markBound
  markMax_centeredCheb_le)
open Row12SignedPairCancellationPush (edge anchors edge_perm)
private def valueAt (i : ℕ) (x : T) := (centeredCheb i).val.eval (vertexV K x)

private lemma valueBound (hq : Fintype.card K % 4 = 1) (i : ℕ) (x : T) :
    |valueAt i x| ≤ i + (2 : ℝ) :=
  (markBound hq _ x).trans (markMax_centeredCheb_le i)

private lemma onChart' (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K)
    (x : T) (s : Bool) (i j : ℕ) :
    |∑ y : T, ∑ z : T, valueAt i y * valueAt j z * kernel s x.val y.val z.val| ≤
      1552 * ((i : ℝ) + 2) * (j + 2) * R := by
  have hm (m : ℕ) (y : T) : mark m y.val = (-1) ^ (m + 1) * valueAt m y := by
    rw [mark, u, valueAt, vertexV_eq_legendreV hq]
    change _ = _ * (chebUPoly (m + 1)).eval _
    rw [chebUPoly_eval, chebUHalf]
  have h := onChart hq h13 x s i j
  simp only [hm, mul_mul_mul_comm ((-1 : ℝ) ^ (i + 1)) _ ((-1 : ℝ) ^ (j + 1)),
    mul_assoc, ← mul_sum, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at h
  simpa only [mul_assoc, ← mul_sum] using h

private lemma ellRatio (x y : T) : ell x.val y.val / q = V (y.val / x.val) / R := by
  rw [legendreV, div_div, Real.mul_self_sqrt (by positivity)]
  congr 1
  have hx := nz (ptReg x).2
  symm
  refine Fintype.sum_equiv (Equiv.mulRight₀ _ hx) _ _ fun t ↦ ?_
  rw [Equiv.mulRight₀_apply, show t * x.val - x.val = (t - 1) * x.val by ring,
    show t * x.val - y.val = (t - y.val / x.val) * x.val by field_simp]
  simp only [ch, map_mul, (ptReg x).2, mul_one, Int.cast_mul]

private def term (s : Bool) (a b : Fin 3) (i j k : ℕ) (x y z : T) :=
  valueAt i x * valueAt j y * valueAt k z * (if s then edge x y else 1) *
    Row12SignedPairCancellationPush.anchor a b x y * edge y z * edge z x / R

private lemma unsignedEntry (hq : Fintype.card K % 4 = 1) (i j k : ℕ) (x y z : T) :
    term false 0 1 i j k x y z = valueAt k z *
      (valueAt i x * valueAt j y * kernel false z.val x.val y.val) := by
  simp only [term, kernel, Bool.false_eq_true, ↓reduceIte, edgeEq hq, (anchors hq x y).1,
    csub hq z.val x.val]
  rw [mul_div_assoc (_ * _) (ell _ _), ellRatio]
  ring

private lemma signedEntry (hq : Fintype.card K % 4 = 1) (i j k : ℕ) (x y z : T) :
    term true 0 1 i j k x y z = valueAt i x *
      (valueAt j y * valueAt k z * kernel true x.val y.val z.val) := by
  simp only [term, kernel, ↓reduceIte, edgeEq hq, (anchors hq x y).1, csub hq x.val y.val]
  ring

local notation "N" => (Fintype.card (localSet K) : ℝ)
private def size (i j k : ℕ) : ℝ := (i + 2 : ℝ) * (j + 2 : ℝ) * (k + 2 : ℝ)

private lemma fullBound (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K)
    (s : Bool) (i j k : ℕ) :
    |(∑ x : T, ∑ y : T, ∑ z : T, term s 0 1 i j k x y z) / N| ≤ 1552 * size i j k * R := by
  cases s
  · have e : (∑ x : T, ∑ y : T, ∑ z : T, term false 0 1 i j k x y z) =
        ∑ z : T, valueAt k z *
          ∑ x : T, ∑ y : T, valueAt i x * valueAt j y * kernel false z.val x.val y.val := by
      simp only [unsignedEntry hq, mul_sum]
      conv_rhs => rw [sum_comm]
      exact sum_congr rfl fun _ _ ↦ sum_comm
    rw [e]
    apply averageBound hq h13
    intro z
    rw [abs_mul]
    refine (mul_le_mul (valueBound hq k z) (onChart' hq h13 z false i j)
      (abs_nonneg _) (by positivity)).trans_eq ?_
    unfold size
    ring
  · simp only [signedEntry hq, ← mul_sum]
    apply averageBound hq h13
    intro x
    rw [abs_mul]
    have h := onChart' hq h13 x true j k
    -- Only the outer mark needs a pointwise bound.
    refine (mul_le_mul (valueBound hq i x) h (abs_nonneg _) (by positivity)).trans_eq ?_
    unfold size
    ring

private lemma diagonalBound (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K)
    (s : Bool) (i j k : ℕ) :
    |(∑ x : T, ∑ z : T, term s 0 1 i j k x x z) / N| ≤ size i j k * R := by
  let _ : Fact (ringChar K ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
  have hp : 0 ≤ size i j k := by unfold size; positivity
  apply averageBound hq h13
  intro x
  have ht (z : T) : |term s 0 1 i j k x x z| ≤ size i j k / q := by
    have he (a b : T) : |edge a b| ≤ 1 := by
      rw [edgeEq hq]
      exact Row5FiniteFieldChart.abs_quadraticChar_le_one _
    have hf : |if s then edge x x else (1 : ℝ)| ≤ 1 := by
      split
      · exact he _ _
      · simp
    rw [term, (anchors hq x x).1, div_self (nz (ptReg x).2),
      AppendixASheaf.legendreV_one]
    simp only [abs_div, abs_mul, abs_neg, abs_one, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hi := valueBound hq i x
    have hj := valueBound hq j x
    have hk := valueBound hq k z
    have hy := he x z
    have hz := he z x
    apply le_trans (b := size i j k * 1 * (1 / R) * 1 * 1 / R)
    · unfold size
      gcongr
    · rw [mul_one, mul_one, mul_one, ← mul_div_assoc, mul_one, div_div,
        Real.mul_self_sqrt (by positivity)]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun z _ ↦ ht z).trans ?_)
  rw [sum_const, card_univ, nsmul_eq_mul]
  have hn : N ≤ q := by rw [Fintype.card_coe]; exact_mod_cast card_le_univ _
  apply le_trans (mul_le_mul_of_nonneg_right hn (by positivity))
  rw [mul_div_cancel₀ _ (by positivity)]
  exact le_mul_of_one_le_right hp (Real.one_le_sqrt.mpr (by
    exact_mod_cast (show 1 ≤ Fintype.card K from Fintype.card_pos)))

private def part (K : Type) [Field K] [Fintype K] [DecidableEq K] (s : Bool)
    (a b : Fin 3) (i j k : ℕ) :=
  (∑ x : localSet K, ∑ y : localSet K, ∑ z : localSet K,
    if x = y then 0 else term s a b i j k x y z) / Fintype.card (localSet K)

private lemma partPerm (hq : Fintype.card K % 4 = 1) (s : Bool) (σ : Equiv.Perm (Fin 3))
    (i j k : ℕ) : part K s (σ 0) (σ 1) i j k = part K s 0 1 i j k := by
  let e := Equiv.ofBijective (permLocal hq σ)
    (Finite.injective_iff_bijective.mp (Row5FiniteFieldChart.permLocal_injective hq σ))
  unfold part
  refine congrArg (fun t : ℝ ↦ t / N) ?_
  symm
  refine Fintype.sum_equiv e _ _ fun x ↦ Fintype.sum_equiv e _ _ fun y ↦
    Fintype.sum_equiv e _ _ fun z ↦ ?_
  simp only [e.injective.eq_iff]
  simp only [term, valueAt, edge, e, Equiv.ofBijective_apply, permV hq, edge_perm hq,
    Row12SignedPairCancellationPush.rotate hq]

private lemma partBound (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K)
    (s : Bool) (i j k : ℕ) : |part K s 0 1 i j k| ≤ 1553 * size i j k * R := by
  have eq : part K s 0 1 i j k = (∑ x : T, ∑ y : T, ∑ z : T, term s 0 1 i j k x y z) / N -
      (∑ x : T, ∑ z : T, term s 0 1 i j k x x z) / N := by
    rw [part, ← sub_div, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun x _ ↦ ?_
    rw [← sum_erase_add _ _ (mem_univ x), ← sum_erase_add _ (fun y : T ↦
      ∑ z : T, term s 0 1 i j k x y z) (mem_univ x)]
    simp only [↓reduceIte, sum_const_zero, add_zero, add_sub_cancel_right]
    exact sum_congr rfl fun y hy ↦ sum_congr rfl fun _ _ ↦
      ite_eq_right (Ne.symm (mem_erase.mp hy).1)
  rw [eq]
  exact (abs_sub ..).trans ((add_le_add (fullBound hq h13 s i j k)
    (diagonalBound hq h13 s i j k)).trans_eq (by ring))

private lemma traceParts (hq : Fintype.card K % 4 = 1) (s : Bool) (i j k : ℕ) :
    evaluate K (.markedTwo (if s then 1 else 0) (centeredCheb i) (centeredCheb j)
      (centeredCheb k)) =
    (part K s 0 1 i j k + part K s 0 2 i j k + part K s 1 2 i j k) / (4 * q) := by
  rw [evaluate, value, pairing, normTrace, Matrix.trace, sandwich, part, part, part,
    ← add_div, ← add_div, div_right_comm]
  congr 1
  simp only [← sum_add_distrib, sum_div]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [D, D, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.mul_apply, mul_sum]
  refine sum_congr rfl fun z _ ↦ ?_
  rw [D, Matrix.mul_diagonal, localEntry hq, localEntry hq]
  by_cases h : x = y
  · cases s <;> simp [h, opBb, opB0, opB1]
  simp only [ite_eq_right h, term, edgeEq hq, valueAt, Row12SignedPairCancellationPush.anchor,
    refMark, opBb, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, opB1, opB0,
    Matrix.of_apply, projConfR_some_some hq, ch]
  cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> field_simp <;>
    rw [Real.sq_sqrt (by positivity)] <;> ring

/-- The two choices of the sign have a common bound, uniform in all three degrees. -/
theorem abs_markedTwo_le (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K)
    (s : Bool) (i j k : ℕ) :
    |evaluate K (.markedTwo (if s then 1 else 0) (centeredCheb i) (centeredCheb j)
      (centeredCheb k))| ≤
      4659 * ((i : ℝ) + 2) * (j + 2) * (k + 2) / (4 * Real.sqrt (Fintype.card K)) := by
  have h := partBound hq h13 s i j k
  have e := partPerm hq s (Equiv.swap 1 2) i j k
  have d := partPerm hq s (Equiv.swap 0 1 * Equiv.swap 1 2) i j k
  change part K s 0 2 i j k = _ at e
  change part K s 1 2 i j k = _ at d
  rw [traceParts hq, e, d, abs_div, abs_of_pos (by positivity : 0 < 4 * q)]
  have ht := (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add h h)) h)
  refine (div_le_div_of_nonneg_right ht (by positivity : 0 ≤ 4 * q)).trans_eq ?_
  unfold size
  field_simp
  rw [Real.sq_sqrt (by positivity)]
  ring

theorem abs_markedTwo_one_le (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K)
    (i j k : ℕ) :
    |evaluate K (.markedTwo 1 (centeredCheb i) (centeredCheb j) (centeredCheb k))| ≤
      (4659 / 4 * ((i : ℝ) + 2) * (j + 2) * (k + 2)) / Real.sqrt (Fintype.card K) := by
  exact (abs_markedTwo_le hq h13 true i j k).trans_eq (by ring)

theorem abs_quadThree_le (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K)
    (i j k : ℕ) :
    |quadThree K (centeredCheb i) (centeredCheb j) (centeredCheb k)| ≤
      (4659 / 4 * ((i : ℝ) + 2) * (j + 2) * (k + 2) +
        fourCost (centeredCheb i) (centeredCheb j) (centeredCheb k)) /
          Real.sqrt (Fintype.card K) := by
  have he := abs_markedTwo_zero_sub_quadThree_le hq h13
    (centeredCheb i) (centeredCheb j) (centeredCheb k)
  have h := abs_markedTwo_le hq h13 false i k j
  have tri (a b : ℝ) : |b| ≤ |a| + |a - b| := by simpa using abs_sub a (a - b)
  exact (tri _ _).trans ((add_le_add h he).trans_eq (by ring))

variable (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]

theorem tendsto_quadThree (hq : ∀ n, Fintype.card (F n) % 4 = 1)
    (hgrow : Tendsto (fun n => Fintype.card (F n)) atTop atTop) (i j k : ℕ) :
    Tendsto (fun n => quadThree (F n) (centeredCheb i) (centeredCheb j) (centeredCheb k))
      atTop (𝓝 0) :=
  Row12ChebyshevBasisAndMarkedTwoReductionPush.decay F hgrow _ fun n hn =>
    abs_quadThree_le (hq n) hn i j k

theorem tendsto_markedTwo_one (hq : ∀ n, Fintype.card (F n) % 4 = 1)
    (hgrow : Tendsto (fun n => Fintype.card (F n)) atTop atTop) (i j k : ℕ) :
    Vanishes F (.markedTwo 1 (centeredCheb i) (centeredCheb j) (centeredCheb k)) :=
  Row12ChebyshevBasisAndMarkedTwoReductionPush.decay F hgrow _ fun n hn =>
    abs_markedTwo_one_le (hq n) hn i j k

end Paley.FreeProb.Row12QuadThreeAndMarkedTwoOnePush
