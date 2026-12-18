/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.FiniteGaloisEulerChar
public import Paley.Arithmetic.GeneralKummerAndMellinSheaf
public import Paley.Arithmetic.TameEulerChar
public import WeilConjectures.AlgebraicGeometry.Curve.DivisorDegree
public import WeilConjectures.AlgebraicGeometry.Curve.DivisorPullback
public import WeilConjectures.AlgebraicGeometry.Modules.PullbackFreeGenerator
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import WeilConjectures.WeilSheaf.GrothendieckLefschetz
import WeilConjectures.WeilSheaf.TraceTriangleAdditivity
import WeilConjectures.ZetaLinearAlgebra.TracePowVanishing
import Mathlib.NumberTheory.JacobiSum.Basic

/-!
# Euler characteristics of Kummer lines and finite monodromy twists

Over finite extensions the norm is onto. Thus every nontrivial Kummer line on
the multiplicative group has zero trace sum in all positive degrees.
Excision then computes the Euler characteristic on the Legendre base.
The Jacobi sum product for inverse characters also treats the quadratic twist.

Grothendieck–Lefschetz expresses the global trace sums as finite linear combinations of
powers of nonzero scalars. The positive exponents determine the value at zero, which is
the compactly supported Euler characteristic. This proves invariance under coefficient
conjugation without a continuity hypothesis.

For a finite cover of smooth proper curves, the map on differentials has order `e - 1`
where the ramification index `e` is nonzero in the ground field. The degree of its zero
divisor gives tame Riemann–Hurwitz. Removing the boundary then cancels the ramification
terms by the degree formula for the pullback of a point.

For the finite-monodromy formula, the cover comes with its cyclic quotients and a deck
action on cohomology compatible with their pushforwards (`IsDeckAction`). We construct
the Artin lines by character projectors and evaluate Frobenius on their stalks. Their
Euler characteristics give the Fourier coefficients used by `FiniteGaloisEulerChar`.
The final theorem uses a realization of the twist by invariant subspaces, and tame
compactifications of the cyclic quotients.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

universe u v

open CategoryTheory Limits AlgebraicGeometry WeilSheaf

namespace Paley.Arithmetic.TameRH

open TameCurveBound TameEulerChar QuadraticKummer MellinSheaf LegendreSheaf

attribute [local instance 1100] CategoryTheory.instOverClass

section Kummer

variable (k : Type u) [Field k] [Finite k] (l : ℕ) [Fact l.Prime] [Fact (ringChar k ≠ l)]
  (η : MulChar k (PadicAlgCl l))

local notation "B" => Spec (CommRingCat.of k)
local notation "M" => gmScheme k
local notation "Kη" => kummerSheaf k l η

omit [Finite k] [Fact (ringChar k ≠ l)] in
private lemma norm_character_ne_one {L : Type u} [Field L] [Algebra k L] [Finite L]
    (hne : η ≠ 1) : ∃ a : Lˣ, η (Algebra.norm k (a : L)) ≠ 1 := by
  obtain ⟨b, hb⟩ := MulChar.ne_one_iff.mp hne
  obtain ⟨a, ha⟩ := FiniteField.unitsMap_norm_surjective k L b
  exact ⟨a, by rw [← ha] at hb; exact hb⟩

/-- All positive power traces on the middle cohomology vanish by orthogonality. -/
theorem finrank_h1_kummerSheaf_gm_eq_zero (hne : η ≠ 1) :
    Module.finrank (PadicAlgCl l) ((Kη).compactlySupportedCohomology 1).carrier = 0 := by
  classical
  have : IsAffine M := (isAffineOpen_top (affineLine k)).basicOpen _
  have : SmoothOfRelativeDimension 1 (M ↘ B) :=
    AffineSpace.smoothOfRelativeDimension_one_of_isOpenImmersion (gmOpen k).ι
  let H := (Kη).compactlySupportedCohomology 1
  refine LinearMap.finrank_eq_zero_of_trace_pow_eq_zero H.frobeniusEnd
    (LinearEquiv.isUnit_det' H.frobenius) fun n hn ↦ ?_
  let L := FiniteField.galoisExtension k n
  have : Finite L := Module.finite_of_finite k
  let := Fintype.ofFinite L
  obtain ⟨a, ha⟩ := norm_character_ne_one k l η (L := L) hne
  apply neg_eq_zero.mp
  refine (sum_traceFunction_eq_neg_trace_h1 (isLisse_kummerSheaf k l η)
    (subsingleton_geometricCoinvariants_kummerSheaf k l η hne) hn).symm.trans ?_
  rw [← finsum_comp_equiv (gmPointsEquiv k L).symm, finsum_eq_sum_of_fintype]
  change ∑ x : Lˣ, (Kη).traceFunction n (gmPoint k n x) = 0
  simp_rw [traceFunction_kummerSheaf_extension k l η hn]
  apply (mul_left_cancel₀ (sub_ne_zero.mpr ha))
  rw [sub_mul, one_mul, mul_zero, sub_eq_zero, Finset.mul_sum]
  simpa only [Equiv.coe_mulLeft, Units.val_mul, map_mul] using
    Equiv.sum_comp (Equiv.mulLeft a) (fun x : Lˣ ↦ η (Algebra.norm k (x : L)))

omit [Finite k] in
private lemma gmOpen_eq : gmOpen k = puncturedAffineLineOpen k {0} := by
  simp [gmOpen, puncturedAffineLineOpen, puncturePolynomial]

/-- The multiplicative group has Euler characteristic zero for every Kummer line. -/
theorem eulerChar_kummerSheaf_gm : compactlySupportedEulerChar (Kη) = 0 := by
  by_cases h : η = 1
  · subst η
    obtain ⟨e⟩ := nonempty_iso_kummerSheaf_one k l
    have hi : Set.range (affineLineSection k 0) = (Set.range (gmOpen k).ι)ᶜ := by
      rw [range_affineLineSection, Scheme.Opens.range_ι, gmOpen_eq]
    have he := compactlySupportedEulerChar_openClosed (gmOpen k).ι (affineLineSection k 0)
      hi (adicConstant k l (affineLine k))
    rw [compactlySupportedEulerChar_adicConstant_affineLine,
      compactlySupportedEulerChar_congr (upperStarAdicConstantIso (l := l) (gmOpen k).ι),
      compactlySupportedEulerChar_spec] at he
    rw [compactlySupportedEulerChar_congr e]
    have hr := rationalStalkRank_adicConstant k l 0
    unfold rationalStalkRank at hr
    rw [hr] at he
    simpa only [Nat.cast_one, add_eq_right] using he.symm
  have : IsAffine M := (isAffineOpen_top (affineLine k)).basicOpen _
  have : SmoothOfRelativeDimension 1 (M ↘ B) :=
    AffineSpace.smoothOfRelativeDimension_one_of_isOpenImmersion (gmOpen k).ι
  have := subsingleton_compactlySupportedCohomology_two_kummerSheaf k l η h
  rw [compactlySupportedEulerChar_curve (isLisse_kummerSheaf k l η),
    Module.finrank_zero_of_subsingleton, finrank_h1_kummerSheaf_gm_eq_zero k l η h, sub_self]

omit [Finite k] in
private lemma parameterMap_comp :
    parameterMap k ≫ (gmOpen k).ι = puncturedAffineLineIncl k (punctures k) := by
  rw [parameterMap, gmOfUnit_ι]
  refine AffineSpace.hom_ext ?_ fun _ ↦ ?_
  · rw [affineLine.homOfSection, AffineSpace.homOfVector_over, comp_over]
  rw [affineLine.homOfSection, AffineSpace.homOfVector_appTop_coord]
  rfl

/-- Restricting to the Legendre base removes the rank-one stalk at one. -/
theorem eulerChar_parameterLine : compactlySupportedEulerChar (parameterLine k l η) = -1 := by
  classical
  let f := (gmOpen k).ι
  have hj : parameterMap k ≫ f = puncturedAffineLineIncl k (punctures k) := parameterMap_comp k
  have : IsOpenImmersion (parameterMap k ≫ f) := by rw [hj]; infer_instance
  have := IsOpenImmersion.of_comp (parameterMap k) f
  have hr : Set.range (affineLineSection k 1) ⊆ Set.range f := by
    rw [show Set.range f = Set.range (puncturedAffineLineIncl k {0}) by
      rw [range_puncturedAffineLineIncl, ← gmOpen_eq]; exact Scheme.Opens.range_ι _]
    exact range_affineLineSection_subset k (by simp)
  let i := IsOpenImmersion.lift f (affineLineSection k 1) hr
  have hi : i ≫ f = affineLineSection k 1 := IsOpenImmersion.lift_fac _ _ _
  have : i.IsOver B := by
    constructor
    change i ≫ f ≫ affineLine k ↘ B = _
    rw [← Category.assoc, hi, comp_over]
  have hij : Set.range i = (Set.range (parameterMap k))ᶜ := by
    have pre {Y : Scheme.{u}} (p : Y ⟶ M) : Set.range p = f ⁻¹' Set.range (p ≫ f) := by
      change Set.range p = f ⁻¹' Set.range (f ∘ p)
      rw [Set.range_comp, Set.preimage_image_eq _ f.isOpenEmbedding.injective]
    have hr' : Set.range (puncturedAffineLineIncl k (punctures k)) =
        (Set.range (affineLineSection k 1))ᶜ ∩ Set.range f := by
      rw [range_affineLineSection, compl_compl, range_puncturedAffineLineIncl,
        show Set.range f = (puncturedAffineLineOpen k {0} : Set (affineLine k)) by
          rw [← gmOpen_eq]; exact Scheme.Opens.range_ι _]
      simp only [puncturedAffineLineOpen, puncturePolynomial, punctures, Finset.prod_cons,
        Finset.prod_singleton, Scheme.basicOpen_mul]
      exact Set.inter_comm _ _
    rw [pre i, pre (parameterMap k), hi, hj, hr']
    ext y
    simp
  refine (eulerChar_open_puncture_sub (parameterMap k) i hij (Kη)).trans ?_
  rw [finrank_stalk_kummerSheaf, eulerChar, eulerChar_kummerSheaf_gm, Nat.cast_one, zero_sub]

end Kummer

section Interpolation

variable {E : Type*} [Field E]

/-- A finite linear combination of powers of nonzero scalars. -/
private def PowerSum (f : ℕ → E) : Prop :=
  ∃ s : Multiset (E × Eˣ), ∀ n, f n = (s.map fun a ↦ a.1 * (a.2 : E) ^ n).sum

namespace PowerSum

variable {f g : ℕ → E}

private lemma zero : PowerSum fun _ ↦ (0 : E) := ⟨0, by simp⟩

private lemma term (c : E) {x : E} (hx : x ≠ 0) : PowerSum fun n ↦ c * x ^ n :=
  ⟨{(c, Units.mk0 x hx)}, by simp⟩

private lemma add (hf : PowerSum f) (hg : PowerSum g) : PowerSum fun n ↦ f n + g n := by
  obtain ⟨s, hs⟩ := hf
  obtain ⟨t, ht⟩ := hg
  exact ⟨s + t, by simp [hs, ht]⟩

private lemma mul_const (hf : PowerSum f) (c : E) : PowerSum fun n ↦ c * f n := by
  obtain ⟨s, hs⟩ := hf
  refine ⟨s.map (fun a ↦ (c * a.1, a.2)), fun n ↦ ?_⟩
  simp only [hs, Multiset.map_map, Function.comp_apply, mul_assoc, Multiset.sum_map_mul_left]

private lemma sub (hf : PowerSum f) (hg : PowerSum g) : PowerSum fun n ↦ f n - g n := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hf.add (hg.mul_const (-1))

private lemma sum {ι : Type*} (s : Finset ι) (t : ι → ℕ → E)
    (ht : ∀ i, PowerSum (t i)) : PowerSum fun n ↦ ∑ i ∈ s, t i n := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (E := E))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (ht i).add ih

private lemma map (hf : PowerSum f) (σ : E ≃+* E) : PowerSum fun n ↦ σ (f n) := by
  obtain ⟨s, hs⟩ := hf
  refine ⟨s.map (fun a ↦ (σ a.1, Units.map σ.toMonoidHom a.2)), fun n ↦ ?_⟩
  simp [hs, map_multiset_sum, Multiset.map_map, Function.comp_def]

/-- Applying the shift minus one eigenvalue eliminates a summand. The shift is
invertible on each exponential, so the recurrence also determines the zeroth term. -/
private lemma zero_at_zero (hf : PowerSum f) (h : ∀ n, n ≠ 0 → f n = 0) : f 0 = 0 := by
  obtain ⟨s, hs⟩ := hf
  induction s using WellFounded.induction (measure Multiset.card).wf generalizing f with
  | h s ih =>
    induction s using Multiset.induction_on with
    | empty => simp [hs]
    | cons a s _ =>
      let t := s.map fun b ↦ (b.1 * ((b.2 : E) - a.2), b.2)
      have ht : t.card < (a ::ₘ s).card := by simp [t]
      have he := ih t ht (f := fun n ↦ f (n + 1) - (a.2 : E) * f n)
        (fun n hn ↦ by simp [h _ hn, h _ (Nat.succ_ne_zero n)]) (by
          intro n
          rw [hs, hs]
          simp only [t, Multiset.map_cons, Multiset.sum_cons, Multiset.map_map,
            Function.comp_apply]
          have aux (b : E × Eˣ) :
              b.1 * ((b.2 : E) - a.2) * (b.2 : E) ^ n =
              b.1 * (b.2 : E) ^ (n + 1) - (a.2 : E) * (b.1 * (b.2 : E) ^ n) := by ring
          simp_rw [aux]
          rw [Multiset.sum_map_sub, Multiset.sum_map_mul_left]
          ring)
      simpa only [h 1 one_ne_zero, zero_sub, neg_eq_zero, mul_eq_zero,
        Units.ne_zero, false_or] using he

private lemma eq_at_zero (hf : PowerSum f) (hg : PowerSum g)
    (h : ∀ n, n ≠ 0 → f n = g n) : f 0 = g 0 :=
  sub_eq_zero.mp ((hf.sub hg).zero_at_zero fun n hn ↦ sub_eq_zero.mpr (h n hn))

private lemma trace [IsAlgClosed E] {V : Type*} [AddCommGroup V] [Module E V]
    [FiniteDimensional E V] (F : Module.End E V) (hF : IsUnit F.det) :
    PowerSum fun n ↦ LinearMap.trace E V (F ^ n) := by
  simp_rw [LinearMap.trace_pow_eq_sum_pow_roots_charpoly]
  have h := LinearMap.zero_notMem_roots_charpoly hF
  generalize F.charpoly.roots = s at h ⊢
  induction s using Multiset.induction_on with
  | empty => simpa using (zero (E := E))
  | cons a s ih =>
    simp only [Multiset.mem_cons, not_or] at h
    simp only [Multiset.map_cons, Multiset.sum_cons]
    simpa only [one_mul] using (term 1 (Ne.symm h.1)).add (ih h.2)

end PowerSum

end Interpolation

section Traces

variable {k : Type u} [Field k] [Finite k] {l : ℕ} [Fact l.Prime] [Fact (ringChar k ≠ l)]
  {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsSeparated (X ↘ Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))] [QuasiCompact (X ↘ Spec (.of k))]

/-- Include exponent zero in the global side of Grothendieck–Lefschetz. -/
def frobeniusSum (F : WeilSheaf k l X) (n : ℕ) : PadicAlgCl l :=
  ∑ᶠ i : ℤ, (i.negOnePow : ℤ) • LinearMap.trace (PadicAlgCl l) _
    ((F.compactlySupportedCohomology i).frobeniusEnd ^ n)

theorem frobeniusSum_zero (F : WeilSheaf k l X) :
    frobeniusSum F 0 = (compactlySupportedEulerChar F : PadicAlgCl l) := by
  symm
  refine ((Int.castAddHom (PadicAlgCl l)).map_finsum_of_injective
    Int.cast_injective _).trans (finsum_congr fun i ↦ ?_)
  simp only [Int.coe_castAddHom, Int.cast_mul, Int.cast_natCast, pow_zero,
    LinearMap.trace_one, zsmul_eq_mul]

theorem frobeniusSum_eq_sum_traceFunction (F : WeilSheaf k l X) {n : ℕ} (hn : n ≠ 0) :
    frobeniusSum F n = ∑ᶠ x : (X ↘ Spec (.of k)).fieldPoints (FiniteField.galoisExtension k n),
      F.traceFunction n x := by
  have h := WeilComplex.sum_trace_compactlySupportedCohomology_eq_sum_traceFunction
    (toComplex.obj F) hn
  simp_rw [WeilComplex.traceFunction_toComplex] at h
  exact h

private lemma powerSum_frobeniusSum (F : WeilSheaf k l X) : PowerSum (frobeniusSum F) := by
  obtain ⟨s, hs⟩ := WeilComplex.exists_finset_subsingleton_compactlySupportedCohomology
    (toComplex.obj F)
  let t (i : ℤ) (n : ℕ) := (i.negOnePow : ℤ) • LinearMap.trace (PadicAlgCl l) _
    ((F.compactlySupportedCohomology i).frobeniusEnd ^ n)
  have eq : frobeniusSum F = fun n ↦ ∑ i ∈ s, t i n := by
    funext n
    refine finsum_eq_sum_of_support_subset _ (fun i hi ↦ ?_)
    by_contra h
    have : Subsingleton (F.compactlySupportedCohomology i).carrier := hs i h
    exact hi (by simp only [LinearMap.trace_eq_zero_of_subsingleton, smul_zero])
  rw [eq]
  refine PowerSum.sum s t fun i ↦ ?_
  let H := F.compactlySupportedCohomology i
  simp only [t, zsmul_eq_mul]
  exact (PowerSum.trace H.frobeniusEnd (LinearEquiv.isUnit_det' H.frobenius)).mul_const _

/-- Coefficient conjugation preserves the Euler characteristic. It suffices that
the sums of the local traces be conjugate over every finite extension. -/
theorem eulerChar_eq_of_conjugate_trace_sums (F G : WeilSheaf k l X)
    (σ : PadicAlgCl l ≃+* PadicAlgCl l)
    (h : ∀ n : ℕ, n ≠ 0 →
      σ (∑ᶠ x, F.traceFunction n x) = ∑ᶠ x, G.traceFunction n x) :
    compactlySupportedEulerChar F = compactlySupportedEulerChar G := by
  apply Int.cast_injective (α := PadicAlgCl l)
  have he := ((powerSum_frobeniusSum F).map σ).eq_at_zero (powerSum_frobeniusSum G)
    (fun n hn ↦ by rw [frobeniusSum_eq_sum_traceFunction F hn,
      frobeniusSum_eq_sum_traceFunction G hn, h n hn])
  simpa only [frobeniusSum_zero, map_intCast] using he

/-- A local form of Galois invariance for Weil sheaves, with no continuity
assumption on the automorphism of the coefficient field. -/
theorem eulerChar_galois_congr (F G : WeilSheaf k l X) (σ : PadicAlgCl l ≃+* PadicAlgCl l)
    (h : ∀ (n : ℕ), n ≠ 0 → ∀ x, σ (F.traceFunction n x) = G.traceFunction n x) :
    compactlySupportedEulerChar F = compactlySupportedEulerChar G := by
  refine eulerChar_eq_of_conjugate_trace_sums F G σ fun n hn ↦ ?_
  exact (σ.toRingHom.toAddMonoidHom.map_finsum_of_injective σ.injective _).trans
    (finsum_congr (h n hn))

end Traces

section Jacobi

open scoped ProEtale
open ProEtale

private lemma PowerSum.mul {E : Type*} [Field E] {f g : ℕ → E}
    (hf : PowerSum f) (hg : PowerSum g) : PowerSum fun n ↦ f n * g n := by
  obtain ⟨s, hs⟩ := hf
  simp_rw [hs]
  clear hs
  induction s using Multiset.induction_on with
  | empty => simpa using (PowerSum.zero (E := E))
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, add_mul]
    refine PowerSum.add ?_ ih
    obtain ⟨t, ht⟩ := hg
    refine ⟨t.map (fun b ↦ (a.1 * b.1, a.2 * b.2)), fun n ↦ ?_⟩
    dsimp only
    rw [ht, ← Multiset.sum_map_mul_left, Multiset.map_map]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun b _ ↦ ?_)
    simp only [Function.comp_apply, Units.val_mul, mul_pow]
    ring

variable (k : Type u) [Field k] [Finite k] (l : ℕ) [Fact l.Prime] [Fact (ringChar k ≠ l)]
  (η ξ : MulChar k (PadicAlgCl l))

local notation "B" => Spec (CommRingCat.of k)
local notation "Y" => legendreBase k
local notation "L" n => FiniteField.galoisExtension k n

/-- A Kummer character of the parameter times a Kummer character of its complement. -/
def jacobiLine : WeilSheaf k l Y :=
  (parameterLine k l η).tensorObj ((upperStar (complementMap k)).obj (kummerSheaf k l ξ))
    (isLisse_parameterLine k l η)

private lemma jacobi_nonpos : compactlySupportedEulerChar (jacobiLine k l η ξ) ≤ 0 := by
  let F := jacobiLine k l η ξ
  have hF : F.IsLisse :=
    (isLisse_parameterLine k l η).tensorObj ((isLisse_kummerSheaf k l ξ).upperStar _)
  let := Fintype.ofFinite k
  have : IrreducibleSpace (Y ↘ B).geometricFiber :=
    (NecklaceMC.puncturedDatum _ _ hF).irreducibleSpace_geometricFiber
  obtain ⟨x, hx⟩ := (Y ↘ B).exists_mem_finitePoints
  let y : (Y).finitePoints := ⟨x, hx⟩
  have hr : Module.finrank (PadicAlgCl l) (F.stalk y).carrier = 1 := by
    unfold F
    rw [jacobiLine, KatzMC.finrank_stalk_tensorObj, parameterLine,
      finrank_stalk_upperStar, finrank_stalk_upperStar, finrank_stalk_kummerSheaf,
      finrank_stalk_kummerSheaf, one_mul]
  have hI : IsIrreducibleAdicLocalSystem F.obj.carrier :=
    IsAdicLisseSheaf.isIrreducibleAdicLocalSystem_of_finrank_eq_one hF
      ((Y ↘ B).geometricFiberPointOfFinitePoint y) hr
  let A := AdicSheaf.unit l (Y ↘ B).geometricFiber
  by_cases h : ∃ f : F.obj.carrier ⟶ A, f ≠ 0
  · obtain ⟨f, hf⟩ := h
    have := hI.isIso_of_ne_zero isIrreducibleAdicLocalSystem_unit f hf
    obtain ⟨b, ⟨e⟩⟩ := exists_iso_constantTwist_of_iso_unit (F := F) (asIso f)
    change eulerChar F ≤ 0
    rw [eulerChar_of_iso e, eulerChar_constantTwist, eulerChar,
      compactlySupportedEulerChar_adicConstant_puncturedAffineLine]
    simp [punctures]
  have : Subsingleton (F.obj.carrier ⟶ A) :=
    subsingleton_of_forall_eq 0 fun f ↦ Classical.byContradiction fun hf ↦ h ⟨f, hf⟩
  let G := F.dual hF
  have : Subsingleton (A ⟶ G.obj.carrier) := by
    let e : (A ⟶ (Mod.ihom F.obj.carrier).obj A) ≃ (F.obj.carrier ⟶ A) :=
      Mod.transposeEquiv.trans (Iso.homCongr (Iso.refl _) (Mod.ihomRegularIso.app A))
    exact e.injective.subsingleton
  have : Subsingleton G.globalSections.carrier :=
    (bijective_globalSectionOfModHom G.obj.carrier).surjective.subsingleton
  have hcoinv : Subsingleton (F.geometricCoinvariants hF).carrier := by
    change Subsingleton (Module.Dual (PadicAlgCl l) G.globalSections.carrier)
    infer_instance
  have := subsingleton_compactlySupportedCohomology_two_of_subsingleton_coinvariants hF hcoinv
  change compactlySupportedEulerChar F ≤ 0
  rw [compactlySupportedEulerChar_curve hF, Module.finrank_zero_of_subsingleton]
  omega

private def normChar (K : Type u) [Field K] [Algebra k K] [Module.Finite k K] :
    MulChar K (PadicAlgCl l) :=
  letI : IsLocalHom (Algebra.norm k (S := K)) :=
    ⟨fun _ ha ↦ isUnit_iff_ne_zero.mpr (mt Algebra.norm_eq_zero_iff.mpr ha.ne_zero)⟩
  η.compLocalHom (Algebra.norm k)

omit [Finite k] [Fact (ringChar k ≠ l)] in
private lemma normChar_ne_one {K : Type u} [Field K] [Algebra k K] [Finite K]
    [Module.Finite k K] (h : η ≠ 1) : normChar k l η K ≠ 1 :=
  MulChar.ne_one_iff.mpr (norm_character_ne_one k l η h)

private lemma trace_kummer {n : ℕ} (hn : n ≠ 0) (x : (gmScheme k ↘ B).fieldPoints (L n)) :
    (kummerSheaf k l η).traceFunction n x =
      normChar k l η (L n) (gmPointsEquiv k (L n) x).val := by
  obtain ⟨a, rfl⟩ := (gmPointsEquiv k (L n)).symm.surjective x
  rw [Equiv.apply_symm_apply]
  exact traceFunction_kummerSheaf_extension k l η hn a

private lemma jacobi_trace {n : ℕ} (hn : n ≠ 0) [Fintype (L n)] :
    frobeniusSum (jacobiLine k l η ξ) n =
      jacobiSum (normChar k l η (L n)) (normChar k l ξ (L n)) := by
  classical
  let e := puncturedAffineLinePointsEquiv k (punctures k) (L n)
  let f (x : L n) := normChar k l η (L n) x * normChar k l ξ (L n) (1 - x)
  rw [frobeniusSum_eq_sum_traceFunction _ hn, ← finsum_comp_equiv e.symm,
    finsum_eq_sum_of_fintype]
  calc
    _ = ∑ x : {x : L n // ∀ s ∈ punctures k, x ≠ algebraMap k (L n) s}, f x.val := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hx : (Scheme.ΓSpecIso (.of (L n))).hom.hom
          ((e.symm x).val.appTop (parameter k)) = x.val :=
        congrArg Subtype.val (e.apply_symm_apply x)
      rw [jacobiLine, traceFunction_tensorObj, parameterLine, traceFunction_upperStar,
        traceFunction_upperStar, trace_kummer k l ξ hn, trace_kummer k l η hn, mul_comm,
        gmPointsEquiv_val, gmPointsEquiv_val, Scheme.Hom.mapFieldPoints_coe,
        Scheme.Hom.mapFieldPoints_coe, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop,
        CommRingCat.comp_apply, CommRingCat.comp_apply, parameterMap, complementMap,
        gmOfUnit_coord, gmOfUnit_coord, map_sub, map_one, map_sub, map_one, hx]
    _ = ∑ x : L n, f x := by
      rw [← Finset.sum_subtype (Finset.univ.filter
        (fun x : L n ↦ ∀ a ∈ punctures k, x ≠ algebraMap k (L n) a)) (by simp)]
      refine Finset.sum_filter_of_ne fun x _ hx a ha ↦ ?_
      simp only [punctures, Finset.mem_cons, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> intro he <;> apply hx <;> simp [f, he, MulChar.map_zero]
    _ = _ := rfl

omit [Fact (ringChar k ≠ l)] [Finite k] in
private lemma normChar_inv {K : Type u} [Field K] [Algebra k K] [Module.Finite k K] :
    normChar k l η⁻¹ K = (normChar k l η K)⁻¹ := by
  ext1 x
  simp only [normChar, MulChar.compLocalHom_apply, MulChar.inv_apply_eq_inv']

omit [Fact (ringChar k ≠ l)] [Finite k] in
private lemma normChar_one {K : Type u} [Field K] [Algebra k K] [Module.Finite k K] :
    normChar k l 1 K = 1 := by
  ext1 x
  change (1 : MulChar k (PadicAlgCl l)) (Algebra.norm k (x : K)) = _
  rw [MulChar.one_apply (x.isUnit.map _), MulChar.one_apply_coe]

open Classical in
private lemma jacobi_product (hξ : ξ ≠ 1) (n : ℕ) (hn : n ≠ 0) :
    frobeniusSum (jacobiLine k l η ξ) n * frobeniusSum (jacobiLine k l η⁻¹ ξ⁻¹) n =
      (if η = 1 ∨ η * ξ = 1 then 1 else (Nat.card k : PadicAlgCl l)) ^ n := by
  classical
  have : Finite (L n) := Module.finite_of_finite k
  let := Fintype.ofFinite (L n)
  have h := normChar_ne_one k l ξ (K := L n) hξ
  rw [jacobi_trace k l η ξ hn, jacobi_trace k l η⁻¹ ξ⁻¹ hn, normChar_inv, normChar_inv]
  by_cases hη : η = 1
  · rw [ite_eq_left (Or.inl hη), hη, normChar_one, inv_one, jacobiSum_one_nontrivial h,
      jacobiSum_one_nontrivial (inv_ne_one.mpr h), one_pow, neg_mul_neg, one_mul]
  have h' := normChar_ne_one k l η (K := L n) hη
  by_cases hp : η * ξ = 1
  · rw [ite_eq_left (Or.inr hp), eq_inv_of_mul_eq_one_right hp, normChar_inv,
      jacobiSum_nontrivial_inv h', jacobiSum_nontrivial_inv (inv_ne_one.mpr h'),
      neg_mul_neg, ← MulChar.mul_apply, mul_inv_cancel,
      MulChar.one_apply (isUnit_one.neg), one_pow]
  have hne : normChar k l η (L n) * normChar k l ξ (L n) ≠ 1 :=
    normChar_ne_one k l (η * ξ) (K := L n) hp ∘ fun he ↦ by
      rw [← he]
      ext1
      rfl
  have hc : ringChar (PadicAlgCl l) ≠ ringChar (L n) := by
    simpa only [ringChar.eq_zero] using (CharP.ringChar_ne_zero_of_finite (L n)).symm
  rw [ite_eq_right (not_or.mpr ⟨hη, hp⟩), jacobiSum_mul_jacobiSum_inv hc h' h hne,
    ← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := k),
    FiniteField.finrank_galoisExtension k n hn, Nat.cast_pow]

/-- The inverse characters give a second Jacobi sum whose product with the first
is a pure power. At exponent zero the product is one, and the sign is forced. -/
theorem eulerChar_jacobiLine (hξ : ξ ≠ 1) :
    compactlySupportedEulerChar (jacobiLine k l η ξ) = -1 := by
  classical
  let q : PadicAlgCl l := if η = 1 ∨ η * ξ = 1 then 1 else Nat.card k
  have hq : q ≠ 0 := by
    unfold q
    split
    · exact one_ne_zero
    · exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hs : PowerSum fun n ↦ q ^ n := by simpa using PowerSum.term 1 hq
  have he := ((powerSum_frobeniusSum (jacobiLine k l η ξ)).mul
    (powerSum_frobeniusSum (jacobiLine k l η⁻¹ ξ⁻¹))).eq_at_zero hs (jacobi_product k l η ξ hξ)
  rw [frobeniusSum_zero, frobeniusSum_zero, pow_zero, ← Int.cast_mul, ← Int.cast_one] at he
  exact (Int.eq_one_or_neg_one_of_mul_eq_one (Int.cast_injective he)).resolve_left
    (ne_of_lt (lt_of_le_of_lt (jacobi_nonpos k l η ξ) zero_lt_one))

/-- The quadratic line at the complementary parameter is a special Jacobi line. -/
theorem eulerChar_parameterLine_quad [Fact (ringChar k ≠ 2)] :
    compactlySupportedEulerChar ((parameterLine k l η).tensorObj
      (quadraticKummerPullback l (complementMap k)) (isLisse_parameterLine k l η)) = -1 := by
  classical
  let := Fintype.ofFinite k
  let χ := (quadraticChar k).ringHomComp (Int.castRingHom (PadicAlgCl l))
  have hχ : χ ≠ 1 := (MulChar.ringHomComp_ne_one_iff (RingHom.injective_int _)).mpr
    (quadraticChar_ne_one Fact.out)
  obtain ⟨e⟩ := nonempty_iso_kummerSheaf_quadratic (K := k) l
  refine Eq.trans ?_ (eulerChar_jacobiLine k l η χ hχ)
  refine eulerChar_galois_congr _ _ (RingEquiv.refl _) fun n _ x ↦ ?_
  rw [RingEquiv.refl_apply, jacobiLine, traceFunction_tensorObj, traceFunction_tensorObj,
    quadraticKummerPullback, traceFunction_upperStar, traceFunction_upperStar]
  exact congrArg (· * _) (traceFunction_eq_of_iso e.symm _ _)

end Jacobi

section Parameters

open Scheme Scheme.Modules Opposite IsLocalRing
open scoped KaehlerDifferential

variable {k : Type u} [Field k] {X : Scheme.{u}} {x : X}

/-- Spread a factorization of germs to an affine neighbourhood, keeping track
of the germ of the leading coefficient. -/
private lemma spread {U W : X.Opens} (hu : x ∈ U) (hw : x ∈ W)
    (t : Γ(X, U)) (s : Γ(X, W)) (a : X.presheaf.stalk x) (n : ℕ)
    (h : X.presheaf.germ U x hu t = a * X.presheaf.germ W x hw s ^ n) :
    ∃ (V : X.affineOpens) (hv : x ∈ V.val) (i : V.val ≤ U) (j : V.val ≤ W)
      (c : Γ(X, V.val)), X.presheaf.germ V.val x hv c = a ∧
        X.presheaf.map (homOfLE i).op t = c * X.presheaf.map (homOfLE j).op s ^ n := by
  obtain ⟨T, ht, b, hb⟩ := X.presheaf.exists_germ_eq a
  have hx : x ∈ T ⊓ W := ⟨ht, hw⟩
  let b' := X.presheaf.map (homOfLE (inf_le_left : T ⊓ W ≤ T)).op b
  let s' := X.presheaf.map (homOfLE (inf_le_right : T ⊓ W ≤ W)).op s
  have he : X.presheaf.germ U x hu t = X.presheaf.germ _ x hx (b' * s' ^ n) := by
    rw [map_mul, map_pow, X.presheaf.germ_res_apply, X.presheaf.germ_res_apply, hb, h]
  obtain ⟨R, hr, i, j, e⟩ := X.presheaf.germ_eq x hu hx _ _ he
  obtain ⟨V, hv, hV, hle⟩ := exists_isAffineOpen_mem_and_subset hr
  refine ⟨⟨V, hv⟩, hV, hle.trans (leOfHom i), hle.trans ((leOfHom j).trans inf_le_right),
    X.presheaf.map (homOfLE (hle.trans ((leOfHom j).trans inf_le_left))).op b,
    (X.presheaf.germ_res_apply _ _ _ _).trans hb, ?_⟩
  have e' := congrArg (X.presheaf.map (homOfLE hle).op) e
  simp only [map_mul, map_pow, b', s', Scheme.presheaf_map_map_apply] at e'
  erw [Scheme.presheaf_map_map_apply, Scheme.presheaf_map_map_apply,
    Scheme.presheaf_map_map_apply] at e'
  exact e'

variable (b : X ⟶ Spec (.of k))

private lemma irreducible_of_free {U : X.Opens} (hx : x ∈ U) (s : Γ(X, U))
    (hs : ¬ IsUnit (X.presheaf.germ U x hx s)) (hd : IsFreeGenerator (b.sectionsD U s)) :
    Irreducible (X.presheaf.germ U x hx s) := by
  refine ⟨hs, ?_⟩
  intro a c hac
  obtain ⟨W, hw, t, ht⟩ := X.presheaf.exists_germ_eq c
  obtain ⟨V, hv, i, j, r, hr, he⟩ := spread hx hw s t a 1 (by rw [pow_one, ht, hac])
  let t' := X.presheaf.map (homOfLE j).op t
  let e := b.sectionsD V.val (X.presheaf.map (homOfLE i).op s)
  have he' : IsFreeGenerator e := by
    unfold e
    rw [b.sectionsD_map]
    exact hd.map i
  obtain ⟨u, hu⟩ := he'.exists_smul_eq (b.sectionsD V.val t')
  obtain ⟨v, hv'⟩ := he'.exists_smul_eq (b.sectionsD V.val r)
  have h1 : r * u + t' * v = 1 := by
    apply he'.smul_left_injective
    change (r * u + t' * v) • e = (1 : Γ(X, V.val)) • e
    rw [add_smul, mul_smul, mul_smul, hu, hv', one_smul, ← b.sectionsD_mul]
    unfold e
    rw [he, pow_one]
  have h2 := congrArg (X.presheaf.germ V.val x hv) h1
  simp only [map_add, map_mul, map_one, hr, t', X.presheaf.germ_res_apply, ht] at h2
  by_contra! hn
  exact (maximalIdeal (X.presheaf.stalk x)).one_notMem (by
    rw [← h2]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hn.1) (Ideal.mul_mem_right _ _ hn.2))

private lemma exists_d_unit {U : X.Opens} (hU : IsAffineOpen U)
    {e : Γ(b.relativeDifferentials, U)} (he : IsFreeGenerator e)
    (m : Ideal Γ(X, U)) [m.IsPrime] :
    ∃ t : Γ(X, U), he.coeff (b.sectionsD U t) ∉ m := by
  let := (b.specStructureMap U).hom.toAlgebra
  let φ := b.kaehlerSectionsEquiv U rfl hU
  by_contra! h
  have key (w : Ω[Γ(X, U)⁄k]) : he.coeff (φ w) ∈ m := by
    have hw : w ∈ Submodule.span Γ(X, U) (Set.range (KaehlerDifferential.D k Γ(X, U))) :=
      (KaehlerDifferential.span_range_derivation k Γ(X, U)).symm ▸ Submodule.mem_top
    induction hw using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨t, rfl⟩ := hv
      unfold φ
      rw [Scheme.Hom.kaehlerSectionsEquiv_D]
      exact h t
    | zero => rw [map_zero, he.coeff_zero]; exact m.zero_mem
    | add _ _ _ _ h₁ h₂ => rw [map_add, he.coeff_add]; exact m.add_mem h₁ h₂
    | smul a v _ hv =>
      rw [LinearEquiv.map_smul, he.coeff_smul_left]
      exact m.mul_mem_left _ hv
  have h1 := key (φ.symm ((1 : Γ(X, U)) • e))
  rw [LinearEquiv.apply_symm_apply, he.coeff_smul_self] at h1
  exact m.one_notMem h1

/-- A local parameter whose differential freely generates the canonical bundle. -/
theorem exists_d_parameter [IsAlgClosed k] [X.Over (Spec (.of k))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))] (hx : IsClosed {x}) :
    ∃ (U : X.Opens) (hu : x ∈ U) (s : Γ(X, U)),
      Irreducible (X.presheaf.germ U x hu s) ∧
        IsFreeGenerator ((X ↘ Spec (.of k)).sectionsD U s) := by
  let p := X ↘ Spec (.of k)
  have := SmoothOfRelativeDimension.smooth 1 p
  have := Scheme.Hom.isInvertible_relativeDifferentials p
  obtain ⟨U, hu, -, e, he⟩ := exists_isFreeGenerator p.relativeDifferentials
    (x := x) (W := ⊤) trivial
  let m := (U.property.primeIdealOf ⟨x, hu⟩).asIdeal
  have hm : m.IsMaximal := U.property.primeIdealOf_isMaximal_of_isClosed ⟨x, hu⟩ hx
  obtain ⟨t, ht⟩ := exists_d_unit p U.property he m
  let : Algebra k Γ(X, U.val) := (p.specStructureMap U.val).hom.toAlgebra
  have := smooth_sections (k := k) U.property rfl
  let : Field (Γ(X, U.val) ⧸ m) := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing k (Γ(X, U.val) ⧸ m)
  obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral
    (k := k) (K := Γ(X, U.val) ⧸ m)).2 (Ideal.Quotient.mk m t)
  let s := t - p.specStructureMap U.val c
  have hs : ¬ IsUnit (X.presheaf.germ U.val x hu s) := by
    rw [← X.mem_basicOpen s x hu, U.property.mem_basicOpen_iff_notMem_primeIdealOf ⟨x, hu⟩ s]
    apply not_not.mpr
    change s ∈ m
    unfold s
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    exact hc.symm
  let r := he.coeff (p.sectionsD U.val t)
  have hr : x ∈ X.basicOpen r :=
    (U.property.mem_basicOpen_iff_notMem_primeIdealOf ⟨x, hu⟩ r).mpr ht
  let i := X.basicOpen_le r
  have hd : IsFreeGenerator (p.sectionsD (X.basicOpen r)
      (X.presheaf.map (homOfLE i).op s)) := by
    have hr' : IsUnit (X.presheaf.map (homOfLE i).op r) := X.toRingedSpace.isUnit_res_basicOpen r
    have h : p.sectionsD U.val s = r • e := by
      unfold s r
      rw [map_sub, p.sectionsD_specStructureMap, sub_zero, he.coeff_smul]
    rw [p.sectionsD_map, h, Scheme.Modules.map_smul]
    exact (he.map i).units_smul hr'.unit
  refine ⟨_, hr, _, irreducible_of_free p hr _ ?_ hd, hd⟩
  rw [X.presheaf.germ_res_apply]
  exact hs

end Parameters

section Ramification

open Scheme Scheme.Modules MonoidalCategory Opposite IsLocalRing

variable {k : Type u} [Field k] {X Y : Scheme.{u}}
  (f : X ⟶ Y) (b : Y ⟶ Spec (.of k))

/-- Local parameters for ramification of index `n + 1`. The coordinates
have freely generating differentials on their respective neighbourhoods.
The leading coefficient is a unit in the stalk. -/
def ParameterAt (x : X) (n : ℕ) : Prop :=
  ∃ (V : Y.Opens) (hv : f x ∈ V) (t : Γ(Y, V))
    (U : X.affineOpens) (hx : x ∈ U.val) (h : U.val ≤ f ⁻¹ᵁ V) (s a : Γ(X, U.val)),
    maximalIdeal (Y.presheaf.stalk (f x)) = Ideal.span {Y.presheaf.germ V (f x) hv t} ∧
    IsFreeGenerator (b.sectionsD V t) ∧
    Irreducible (X.presheaf.germ U.val x hx s) ∧
    IsFreeGenerator ((f ≫ b).sectionsD U.val s) ∧
    IsUnit (X.presheaf.germ U.val x hx a) ∧
    f.appLE V U.val h t = a * s ^ (n + 1)

/-- A ramification chart with index invertible in the source stalk. -/
def TameAt (x : X) (n : ℕ) : Prop :=
  ParameterAt f b x n ∧ IsUnit ((n : X.presheaf.stalk x) + 1)

/-- Pullback of differentials along the cover. -/
def differential :
    (Modules.pullback f).obj b.relativeDifferentials ⟶ (f ≫ b).relativeDifferentials :=
  ((pullbackPushforwardAdjunction f).homEquiv _ _).symm
    ((b.relativeDifferentialsHomEquiv _).symm (b.pushforwardDerivation f))

private lemma differential_apply (V : Y.Opens) (t : Γ(Y, V)) :
    (differential f b).app (f ⁻¹ᵁ V)
      (((pullbackPushforwardAdjunction f).unit.app b.relativeDifferentials).app V
        (b.sectionsD V t)) = (f ≫ b).sectionsD (f ⁻¹ᵁ V) (f.app V t) := by
  have h := (pullbackPushforwardAdjunction f).homEquiv_apply
    b.relativeDifferentials (f ≫ b).relativeDifferentials (differential f b)
  rw [differential, Equiv.apply_symm_apply] at h
  have he := congrArg (fun φ ↦ Modules.Hom.app φ V (b.sectionsD V t)) h.symm
  simp only [Modules.Hom.comp_app, pushforward_map_app] at he
  exact he.trans (b.pushforwardDerivation_desc_app_d f V t)

private lemma d_power (U : Y.Opens) (s : Γ(Y, U)) (n : ℕ) :
    b.sectionsD U (s ^ (n + 1)) = (((n : Γ(Y, U)) + 1) * s ^ n) • b.sectionsD U s := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ _ (n + 1), b.sectionsD_mul, ih, smul_smul, ← add_smul]
    congr 1
    push_cast
    ring

private lemma d_local (U : Y.Opens) (a s c : Γ(Y, U)) (n : ℕ)
    (hc : c • b.sectionsD U s = b.sectionsD U a) :
    b.sectionsD U (a * s ^ (n + 1)) =
      ((a * (n + 1) + s * c) * s ^ n) • b.sectionsD U s := by
  rw [b.sectionsD_mul, d_power, ← hc, smul_smul, smul_smul, ← add_smul]
  congr 1
  ring

private lemma leading_unit {R : Type*} [CommRing R] [IsLocalRing R]
    {s a : R} (hs : Irreducible s) (ha : IsUnit a) {n : ℕ} (hn : IsUnit ((n : R) + 1))
    (c : R) : IsUnit (a * (n + 1) + s * c) := by
  have hz : residue R s = 0 := not_ne_iff.mp (mt (residue_ne_zero_iff_isUnit s).mp hs.not_isUnit)
  rw [← residue_ne_zero_iff_isUnit, map_add, map_mul _ s, hz, zero_mul, add_zero]
  exact (residue_ne_zero_iff_isUnit _).mpr (ha.mul hn)

variable [AlgebraicGeometry.IsIntegral X] [IsLocallyNoetherian X]

private lemma order_of_unit_mul_pow {x : X} (hx : Order.coheight x = 1)
    [IsDiscreteValuationRing (X.presheaf.stalk x)] {s a : X.presheaf.stalk x}
    (hs : Irreducible s) (ha : IsUnit a) (n : ℕ) :
    X.ord (algebraMap (X.presheaf.stalk x) X.functionField (a * s ^ n)) x = n := by
  let j := algebraMap (X.presheaf.stalk x) X.functionField
  have hj := IsFractionRing.injective (X.presheaf.stalk x) X.functionField
  have he : j (a * s ^ n) ≠ 0 :=
    (map_ne_zero_iff j hj).mpr (mul_ne_zero ha.ne_zero (pow_ne_zero _ hs.ne_zero))
  have : Ring.KrullDimLE 1 (X.presheaf.stalk x) := krullDimLE_of_coheight_le hx.le
  rw [ord_eq_iff hx he]
  change Ring.ordFrac (X.presheaf.stalk x) (j (a * s ^ n)) = _
  rw [map_mul, map_pow, map_mul, map_pow, Ring.ordFrac_of_isUnit ha,
    Ring.ordFrac_irreducible hs, one_mul]
  simp
  rfl

variable [SmoothOfRelativeDimension 1 (f ≫ b)]

/-- The exponent in a parameter chart computes the intrinsic index of the cover. -/
theorem ParameterAt.ramificationIndex {x : X} (hx : IsClosed {x}) {n : ℕ}
    (h : ParameterAt f b x n) :
    f.ramificationIndex x = (n : ℤ) + 1 := by
  obtain ⟨V, hv, t, U, hu, hi, s, a, ht, -, hs, -, ha, he⟩ := h
  have h₁ := coheight_eq_one_of_isClosed (f ≫ b) hx
  have := isDiscreteValuationRing_stalk_of_coheight_eq_one (f ≫ b) h₁
  let t₀ := Classical.epsilon fun z ↦ maximalIdeal (Y.presheaf.stalk (f x)) = Ideal.span {z}
  have ht₀ : maximalIdeal (Y.presheaf.stalk (f x)) = Ideal.span {t₀} :=
    Classical.epsilon_spec (p := fun z ↦ maximalIdeal (Y.presheaf.stalk (f x)) =
      Ideal.span {z}) ⟨_, ht⟩
  have hcomp : f.stalkMap x (Y.presheaf.germ V (f x) hv t) =
      X.presheaf.germ U.val x hu a * X.presheaf.germ U.val x hu s ^ (n + 1) := by
    rw [← map_pow, ← map_mul, ← he, Scheme.Hom.germ_stalkMap_apply,
      Scheme.Hom.appLE, CommRingCat.comp_apply, X.presheaf.germ_res_apply]
  have hspan := congrArg (Ideal.map (f.stalkMap x).hom) (ht.symm.trans ht₀)
  simp only [Ideal.map_span, Set.image_singleton] at hspan
  obtain ⟨v, hv'⟩ := Ideal.span_singleton_eq_span_singleton.mp hspan
  change _ * v.val = f.stalkMap x t₀ at hv'
  rw [hcomp, mul_right_comm] at hv'
  unfold Scheme.Hom.ramificationIndex
  rw [← hv', order_of_unit_mul_pow h₁ hs (ha.mul v.isUnit)]
  push_cast
  rfl

theorem TameAt.ramificationIndex {x : X} (hx : IsClosed {x}) {n : ℕ} (h : TameAt f b x n) :
    f.ramificationIndex x = (n : ℤ) + 1 :=
  ParameterAt.ramificationIndex f b hx h.1

variable [SmoothOfRelativeDimension 1 b]

local instance omegaInvertible :
    SheafOfModules.IsInvertible.{u, u, u} (f ≫ b).relativeDifferentials :=
  Scheme.Hom.isInvertible_relativeDifferentials _

local instance omegaPullInvertible :
    SheafOfModules.IsInvertible.{u, u, u} ((Modules.pullback f).obj b.relativeDifferentials) := by
  have := Scheme.Hom.isInvertible_relativeDifferentials b
  have := Modules.IsInvertible.of_sheafOfModules b.relativeDifferentials
  exact Modules.IsInvertible.sheafOfModules_isInvertible _

/-- The local equation gives a generator of the zero ideal of the differential.
Its leading factor is a unit precisely because the index survives in the residue field. -/
theorem TameAt.order_differential {x : X} (hx : IsClosed {x}) {n : ℕ}
    (h : TameAt f b x n) :
    differential f b ≠ 0 ∧ (differential f b).zeroLocus.ordAt x = n := by
  obtain ⟨⟨V, hv, t, U, hu, hi, s, a, -, ht, hs, hd, ha, he⟩, hn⟩ := h
  have h₁ := coheight_eq_one_of_isClosed (f ≫ b) hx
  have := isDiscreteValuationRing_stalk_of_coheight_eq_one (f ≫ b) h₁
  have hgen := (ht.pullback_unit_app f).map hi
  obtain ⟨c, hc⟩ := hd.exists_smul_eq ((f ≫ b).sectionsD U.val a)
  let r : Γ(X, U.val) := (a * (n + 1) + s * c) * s ^ n
  have hi' : (differential f b).zeroLocus.ideal U = Ideal.span {r} := by
    apply Modules.Hom.ideal_zeroLocus _ U hgen hd
    erw [Modules.Hom.app_presheaf_map (differential f b) (homOfLE hi),
      differential_apply, ← Scheme.Hom.sectionsD_map]
    change (f ≫ b).sectionsD U.val (f.appLE V U.val hi t) = _
    rw [he]
    exact d_local (f ≫ b) U.val a s c n hc
  let j := X.presheaf.germ U.val x hu
  have hr : j r = (j a * (n + 1) + j s * j c) * j s ^ n := by
    simp only [r, map_mul, map_add, map_natCast, map_one, map_pow]
  have hu' := leading_unit hs ha hn (j c)
  constructor
  · intro hzero
    rw [(Modules.Hom.zeroLocus_eq_bot_iff _).mpr hzero] at hi'
    have hz : r = 0 := Ideal.span_singleton_eq_bot.mp (by simpa using hi'.symm)
    rw [hz, map_zero] at hr
    exact mul_ne_zero hu'.ne_zero (pow_ne_zero n hs.ne_zero) hr.symm
  · have : Nonempty U.val := ⟨⟨x, hu⟩⟩
    rw [IdealSheafData.ordAt_eq _ hu hi', ← algebraMap_germ_eq_germToFunctionField X hu, hr]
    exact order_of_unit_mul_pow h₁ hs hu' n

end Ramification

section Intrinsic

open Scheme Scheme.Modules IsLocalRing

variable {k : Type u} [Field k] [IsAlgClosed k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
  [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
  [SmoothOfRelativeDimension 1 (Y ↘ Spec (.of k))]
  [IsLocallyNoetherian X] (f : X ⟶ Y) [f.IsOver (Spec (.of k))] [IsFinite f]

local notation "B" => Spec (CommRingCat.of k)

/-- The usual tame index condition suffices for the local differential calculation.
The two parameters can be chosen independently before shrinking the source. -/
theorem tameAt_of_index_ne_zero {x : X} (hx : IsClosed {x})
    (htame : (f.ramificationIndex x : k) ≠ 0) :
    ∃ n, TameAt f (Y ↘ B) x n := by
  have hx' := coheight_eq_one_of_isClosed (X ↘ B) hx
  have := isDiscreteValuationRing_stalk_of_coheight_eq_one (X ↘ B) hx'
  have hy := f.isClosed_singleton_apply hx
  have hy' := coheight_eq_one_of_isClosed (Y ↘ B) hy
  have := isDiscreteValuationRing_stalk_of_coheight_eq_one (Y ↘ B) hy'
  obtain ⟨V, hv, t, ht, dt⟩ := exists_d_parameter (k := k) hy
  obtain ⟨W, hw, s, hs, ds⟩ := exists_d_parameter (k := k) hx
  have hm := (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp ht
  let u := Y.presheaf.germ V (f x) hv t
  have hne : f.stalkMap x u ≠ 0 := by
    intro hz
    let u₀ := Classical.epsilon fun z ↦ maximalIdeal (Y.presheaf.stalk (f x)) = Ideal.span {z}
    have hm' : maximalIdeal (Y.presheaf.stalk (f x)) = Ideal.span {u₀} :=
      Classical.epsilon_spec (p := fun z ↦ maximalIdeal (Y.presheaf.stalk (f x)) =
        Ideal.span {z}) ⟨_, hm⟩
    obtain ⟨c, hc⟩ := Ideal.span_singleton_eq_span_singleton.mp (hm.symm.trans hm')
    have h0 : f.stalkMap x u₀ = 0 := by
      rw [← hc, map_mul, hz, zero_mul]
    apply htame
    unfold Scheme.Hom.ramificationIndex
    rw [h0, map_zero, Scheme.ord_zero]
    exact Int.cast_zero
  obtain ⟨m, a, ha⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hne hs
  cases m with
  | zero =>
    rw [pow_zero, mul_one] at ha
    exact (ht.not_isUnit (isUnit_of_map_unit (f.stalkMap x).hom u (ha.symm ▸ a.isUnit))).elim
  | succ n =>
    have ht' : x ∈ f ⁻¹ᵁ V := hv
    obtain ⟨U, hu, i, j, c, hc, he⟩ := spread ht' hw (f.app V t) s a.val (n + 1)
      (by unfold u at ha; rw [Scheme.Hom.germ_stalkMap_apply] at ha; exact ha)
    have h : ParameterAt f (Y ↘ B) x n := by
      refine ⟨V, hv, t, U, hu, i, X.presheaf.map (homOfLE j).op s, c, hm, dt, ?_, ?_, ?_, he⟩
      · rw [X.presheaf.germ_res_apply]
        exact hs
      · rw [comp_over, Scheme.Hom.sectionsD_map]
        exact ds.map j
      · rw [hc]; exact a.isUnit
    have : SmoothOfRelativeDimension 1 (f ≫ Y ↘ B) := by rw [comp_over]; infer_instance
    have hidx := ParameterAt.ramificationIndex f (Y ↘ B) hx h
    let φ := (X.presheaf.germ U.val x hu).hom.comp ((X ↘ B).specStructureMap U.val).hom
    have hn := (isUnit_iff_ne_zero.mpr htame).map φ
    rw [hidx, map_intCast, Int.cast_add, Int.cast_natCast, Int.cast_one] at hn
    exact ⟨n, h, hn⟩

end Intrinsic

section Degrees

open Scheme MonoidalCategory
open scoped AlgebraicGeometry.Scheme.Modules

variable {k : Type u} [Field k] [IsAlgClosed k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
  [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
  [IsProper (X ↘ Spec (.of k))] [IsProper (Y ↘ Spec (.of k))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
  [SmoothOfRelativeDimension 1 (Y ↘ Spec (.of k))]
  (f : X ⟶ Y) [f.IsOver (Spec (.of k))] [IsFinite f] [Surjective f]

local notation "B" => Spec (CommRingCat.of k)
local notation "pX" => X ↘ B
local notation "pY" => Y ↘ B
local notation "d" => f.finrank (genericPoint Y)

private lemma pullback_positive (M : Y.Modules) [M.IsInvertible] (h : 0 < M.degree k) :
    ((Modules.pullback f).obj M).degree k = d * M.degree k := by
  have := SmoothOfRelativeDimension.smooth 1 (pY)
  have : GlobalSectionsBijective k Y := .of_isSepClosed
  have e := Scheme.Hom.degree_pullback (pX) (pY) f (comp_over f B) M (isAmple_of_degree_pos M h)
  rw [Scheme.Hom.degree_eq_degree_of_topologicalKrullDim_eq_one _ (by
    simpa using topologicalKrullDim_eq_of_smoothOfRelativeDimension (pX) 1),
    Scheme.Hom.degree_eq_degree_of_topologicalKrullDim_eq_one _ (by
    simpa using topologicalKrullDim_eq_of_smoothOfRelativeDimension (pY) 1)] at e
  exact e

/-- Twisting by a large multiple of a point extends the ample pullback formula
to every line bundle, in particular the canonical bundle in genus zero or one. -/
theorem degree_pullback_line (M : Y.Modules) [M.IsInvertible] :
    ((Modules.pullback f).obj M).degree k = d * M.degree k := by
  classical
  have : CompactSpace Y := (quasiCompact_iff_compactSpace (pY)).mp inferInstance
  obtain ⟨y, -, hy⟩ := (isClosed_univ (X := Y)).exists_closed_singleton Set.univ_nonempty
  let n := (M.degree k).natAbs + 1
  let E : closedPoints Y →₀ ℕ := Finsupp.single ⟨y, hy⟩ n
  let N := (Divisor.idealSheaf E).toModulesᵛ
  have : N.IsInvertible := (Divisor.isInvertible_idealSheaf (pY) E).isInvertible_dual_toModules
  have hN : N.degree k = n := by
    unfold N
    rw [Divisor.degree_dual_toModules_idealSheaf, Finsupp.sum_single_index (by simp),
      degreeOver_eq_one_of_isAlgClosed hy, Nat.cast_one, mul_one]
  have h₁ : 0 < N.degree k := by rw [hN]; unfold n; omega
  have h₂ : 0 < (M ⊗ₘ N).degree k := by rw [Modules.degree_tensorObj, hN]; unfold n; omega
  have he := pullback_positive f _ h₂
  obtain ⟨e⟩ := Modules.nonempty_pullback_tensorObj_iso f M N
  rw [Modules.degree_congr k e, Modules.degree_tensorObj, Modules.degree_tensorObj,
    pullback_positive f N h₁, mul_add] at he
  exact add_right_cancel he

variable [IsLocallyNoetherian X]

/-- Tame Riemann–Hurwitz over an algebraically closed field. The sum is over
closed points. Its finite support comes from the zero scheme of the differential. -/
theorem tame_riemannHurwitz
    (htame : ∀ x : closedPoints X, (f.ramificationIndex x.val : k) ≠ 0) :
    2 * ((pX).genus : ℤ) - 2 = (d : ℤ) * (2 * ((pY).genus : ℤ) - 2) +
      ∑ᶠ x : closedPoints X, (f.ramificationIndex x.val - 1) := by
  have ht (x : closedPoints X) := tameAt_of_index_ne_zero f x.property (htame x)
  have : CompactSpace X := (quasiCompact_iff_compactSpace (pX)).mp inferInstance
  have : AlgebraicGeometry.IsNoetherian X := ⟨⟩
  have : SmoothOfRelativeDimension 1 (f ≫ pY) := by rw [comp_over]; infer_instance
  have := SmoothOfRelativeDimension.smooth 1 (pX)
  have := SmoothOfRelativeDimension.smooth 1 (pY)
  have : GlobalSectionsBijective k X := .of_isSepClosed
  have : GlobalSectionsBijective k Y := .of_isSepClosed
  have := Scheme.Hom.isInvertible_relativeDifferentials (pY)
  have := Modules.IsInvertible.of_sheafOfModules (pY).relativeDifferentials
  have := omegaPullInvertible f (pY)
  have := omegaInvertible f (pY)
  let φ := differential f (pY)
  have hφ : φ ≠ 0 := by
    obtain ⟨x, -, hx⟩ := (isClosed_univ (X := X)).exists_closed_singleton Set.univ_nonempty
    obtain ⟨_, h⟩ := ht ⟨x, hx⟩
    exact (TameAt.order_differential f (pY) hx h).1
  have hi := Modules.Hom.isInvertible_zeroLocus hφ
  obtain ⟨E, hE⟩ := hi.exists_eq_idealSheaf (pX)
  obtain ⟨e⟩ := Modules.Hom.nonempty_iso_dual_toModules_tensorObj φ hi
  have := hi.isInvertible_dual_toModules
  have he := Modules.degree_congr k e
  rw [Modules.degree_tensorObj, degree_pullback_line, hE, comp_over,
    degree_relativeDifferentials, degree_relativeDifferentials,
    Divisor.degree_dual_toModules_idealSheaf] at he
  have hsum : (∑ᶠ x : closedPoints X, (f.ramificationIndex x.val - 1)) =
      E.sum fun x n ↦ (n : ℤ) * (pX).degreeOver x.val := by
    have hr (x : closedPoints X) : f.ramificationIndex x.val - 1 = (E x : ℤ) := by
      obtain ⟨n, hn⟩ := ht x
      have ho := (TameAt.order_differential f (pY) x.property hn).2
      have heq := hE
      unfold φ at heq
      rw [heq, Divisor.ordAt_idealSheaf (pX)] at ho
      rw [TameAt.ramificationIndex f (pY) x.property hn, add_sub_cancel_right, ho]
    have hd (x : closedPoints X) : (pX).degreeOver x.val = 1 :=
      degreeOver_eq_one_of_isAlgClosed x.property
    simp_rw [hr, Finsupp.sum, hd, Nat.cast_one, mul_one]
    exact finsum_eq_sum_of_support_subset _ fun x hx ↦
      Finsupp.mem_support_iff.mpr fun hz ↦ hx (by simp [hz])
  rw [hsum, genus_eq_arithmeticGenus, genus_eq_arithmeticGenus, add_comm (_ * _)]
  exact he

/-- Removing all points over the punctures cancels the ramification contribution. -/
theorem punctured_genus [Flat f] (BX : Finset (closedPoints X)) (BY : Finset (closedPoints Y))
    (hB : ∀ x : closedPoints X,
      x ∈ BX ↔ (⟨f x.val, f.isClosed_singleton_apply x.property⟩ : closedPoints Y) ∈ BY)
    (ht : ∀ x : closedPoints X, (f.ramificationIndex x.val : k) ≠ 0 ∧
      (x ∉ BX → f.ramificationIndex x.val = 1)) :
    2 - 2 * ((pX).genus : ℤ) - BX.card =
      (d : ℤ) * (2 - 2 * ((pY).genus : ℤ) - BY.card) := by
  classical
  have : SmoothOfRelativeDimension 1 (f ≫ pY) := by rw [comp_over]; infer_instance
  let p : closedPoints X → closedPoints Y := fun x ↦
    ⟨f x.val, f.isClosed_singleton_apply x.property⟩
  choose n hn using fun x : closedPoints X ↦ tameAt_of_index_ne_zero f x.property (ht x).1
  have he (x : closedPoints X) : f.ramificationIndex x.val = ((n x + 1 : ℕ) : ℤ) := by
    rw [TameAt.ramificationIndex f (pY) x.property (hn x), Nat.cast_add, Nat.cast_one]
  refine FiniteGaloisEulerChar.punctured_eulerChar_of_riemannHurwitz _ _ _ BX BY p
    (fun x ↦ n x + 1) (fun x hx ↦ (hB x).mp hx) ?_ ?_
  · intro y hy
    apply Nat.cast_injective (R := ℤ)
    let D := Divisor.pullback f (Finsupp.single y (1 : ℤ))
    have hD (x : closedPoints X) :
        D x = if p x = y then ((n x + 1 : ℕ) : ℤ) else 0 := by
      rw [show D x = Finsupp.single y (1 : ℤ) (p x) * f.ramificationIndex x.val from
        Divisor.pullback_apply f _ x, Finsupp.single_apply, he]
      simp [eq_comm]
    have hdeg : Divisor.degree X D = d := by
      rw [Divisor.degree_pullback_single (k := k), mul_one]
    have hsub : D.support ⊆ BX := by
      intro x hx
      have h := Finsupp.mem_support_iff.mp hx
      rw [hD] at h
      have heq : p x = y := by by_contra hne; simp [hne] at h
      exact (hB x).mpr (heq.symm ▸ hy : p x ∈ BY)
    rw [← hdeg, Divisor.degree_apply, Finsupp.sum,
      Finset.sum_subset hsub (fun x _ hx ↦ Finsupp.notMem_support_iff.mp hx),
      Nat.cast_sum, Finset.sum_filter]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [hD]
  · rw [tame_riemannHurwitz f (fun x ↦ (ht x).1)]
    congr 1
    rw [finsum_eq_sum_of_support_subset _ (s := BX)]
    · exact Finset.sum_congr rfl fun x _ ↦ by rw [he]
    intro x hx
    by_contra hn'
    exact hx (sub_eq_zero.mpr ((ht x).2 hn'))

end Degrees

section Punctures

open Scheme

variable (k : Type u) [Field k]

local notation "B" => Spec (CommRingCat.of k)
local notation "Ω" => AlgebraicClosure k
local notation "S" => Spec (CommRingCat.of (AlgebraicClosure k))

/-- A smooth proper model and its finite boundary. -/
structure PuncturedModel (U : Scheme.{u}) [U.Over B] where
  C : Scheme.{u}
  Z : Scheme.{u}
  [overC : C.Over B]
  [overZ : Z.Over B]
  [proper : IsProper (C ↘ B)]
  [smooth : SmoothOfRelativeDimension 1 (C ↘ B)]
  [connected : GeometricallyConnected (C ↘ B)]
  [finite : IsFinite (Z ↘ B)]
  j : U ⟶ C
  i : Z ⟶ C
  [overJ : j.IsOver B]
  [overI : i.IsOver B]
  [openJ : IsOpenImmersion j]
  [closedI : IsClosedImmersion i]
  boundary : Set.range i = (Set.range j)ᶜ

attribute [local instance] PuncturedModel.overC PuncturedModel.overZ PuncturedModel.proper
  PuncturedModel.smooth PuncturedModel.connected PuncturedModel.finite PuncturedModel.overJ
  PuncturedModel.overI PuncturedModel.openJ PuncturedModel.closedI

variable {k}
variable {U V : Scheme.{u}} [U.Over (Spec (.of k))] [V.Over (Spec (.of k))]

namespace PuncturedModel

variable (P : PuncturedModel k U)

/-- The smooth proper curve after extending scalars to the algebraic closure. -/
abbrev curve : Scheme.{u} :=
  Limits.pullback (P.C ↘ B) (Spec.map (CommRingCat.ofHom (algebraMap k Ω)))

/-- The inclusion of the geometric boundary in the proper curve. -/
def boundaryMap : (P.Z ↘ B).geometricFiber ⟶ P.curve :=
  Scheme.Hom.geometricFiberMap P.i (comp_over P.i B)

private lemma boundary_finset :
    ∃ T : Finset (closedPoints P.curve),
      (∀ x : closedPoints P.curve, x ∈ T ↔ x.val ∈ Set.range P.boundaryMap) ∧
      T.card = Nat.card (P.Z ↘ B).geometricFiber := by
  classical
  let z := P.Z ↘ B
  have : IsFinite z.geometricFiberToAlgebraicClosure :=
    inferInstanceAs (IsFinite (pullback.snd z (Scheme.specAlgebraicClosure k).hom))
  obtain ⟨_, _⟩ := finite_and_discreteTopology_of_isFinite z.geometricFiberToAlgebraicClosure
  have h : IsClosedImmersion P.boundaryMap :=
    Scheme.Hom.geometricFiberMap_of_isStableUnderBaseChange (P := @IsClosedImmersion) P.i
      (comp_over P.i B) P.closedI
  let := Fintype.ofFinite z.geometricFiber
  let e : z.geometricFiber ↪ closedPoints P.curve :=
    ⟨fun x ↦ ⟨P.boundaryMap x, P.boundaryMap.isClosed_singleton_apply
      (isClosed_discrete {x})⟩,
      fun _ _ he ↦ (IsClosedImmersion.isClosedEmbedding P.boundaryMap).injective
        (congrArg Subtype.val he)⟩
  refine ⟨Finset.univ.map e, fun x ↦ ?_, ?_⟩
  · simp only [Finset.mem_map, Finset.mem_univ, true_and, Set.mem_range]
    exact exists_congr fun _ ↦ ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩
  rw [Finset.card_map, Finset.card_univ, ← Nat.card_eq_fintype_card]

theorem integral : AlgebraicGeometry.IsIntegral P.curve := by
  have := SmoothOfRelativeDimension.smooth 1 (P.C ↘ B)
  have := GeometricallyIntegral.of_smooth_of_geometricallyConnected (P.C ↘ B)
  exact GeometricallyIntegral.geometrically_isIntegral (f := P.C ↘ B)
    _ _ _ (.of_hasPullback _ _)

private lemma genus [IsProper (P.curve ↘ S)] [SmoothOfRelativeDimension 1 (P.curve ↘ S)] :
    (P.curve ↘ S).genus = (P.C ↘ B).genus := by
  rw [genus_eq_arithmeticGenus, genus_eq_arithmeticGenus]
  exact arithmeticGenus_pullback (k := k) (X := P.C) Ω

end PuncturedModel

/-- A finite cover of the geometric compactifications, with all ramification at
the boundary. The ramification indices must be prime to the characteristic. -/
structure TameCover (P : PuncturedModel k V) (Q : PuncturedModel k U) where
  f : P.curve ⟶ Q.curve
  [overF : f.IsOver S]
  [finite : IsFinite f]
  [flat : Flat f]
  [surj : Surjective f]
  boundary : ∀ x : P.curve, x ∈ Set.range P.boundaryMap ↔ f x ∈ Set.range Q.boundaryMap
  tame :
    have := P.integral
    have := smoothOfRelativeDimension_baseChange (k := k) (X := P.C) Ω 1
    have := LocallyOfFiniteType.isLocallyNoetherian (P.curve ↘ S)
    ∀ x : closedPoints P.curve, (f.ramificationIndex x.val : Ω) ≠ 0 ∧
      (x.val ∉ Set.range P.boundaryMap → f.ramificationIndex x.val = 1)

attribute [local instance] TameCover.overF TameCover.finite TameCover.flat TameCover.surj

/-- Geometric degree of the extension to proper curves. -/
def TameCover.degree {P : PuncturedModel k V} {Q : PuncturedModel k U} (π : TameCover P Q) : ℕ :=
  have := Q.integral
  π.f.finrank (genericPoint Q.curve)

/-- Multiplicativity for the restriction of a tame cover to the punctured curves.
The degree is the rank at the generic point of the geometric target. -/
theorem TameCover.eulerChar [Finite k] (l : ℕ) [Fact l.Prime]
    [Fact (ringChar k ≠ l)] [IsSeparated (V ↘ B)] [LocallyOfFiniteType (V ↘ B)]
    [QuasiCompact (V ↘ B)] [IsSeparated (U ↘ B)] [LocallyOfFiniteType (U ↘ B)]
    [QuasiCompact (U ↘ B)] {P : PuncturedModel k V} {Q : PuncturedModel k U}
    (π : TameCover P Q) :
    compactlySupportedEulerChar (adicConstant k l V) =
      (π.degree : ℤ) *
        compactlySupportedEulerChar (adicConstant k l U) := by
  have := P.integral
  have := Q.integral
  have := smoothOfRelativeDimension_baseChange (k := k) (X := P.C) Ω 1
  have := smoothOfRelativeDimension_baseChange (k := k) (X := Q.C) Ω 1
  have := isProper_baseChange (k := k) (X := P.C) Ω
  have := isProper_baseChange (k := k) (X := Q.C) Ω
  have := LocallyOfFiniteType.isLocallyNoetherian (P.curve ↘ S)
  obtain ⟨BX, hX, hBX⟩ := P.boundary_finset
  obtain ⟨BY, hY, hBY⟩ := Q.boundary_finset
  have he := punctured_genus (k := Ω) π.f BX BY
    (fun x ↦ (hX x).trans ((π.boundary x.val).trans
      (hY ⟨_, π.f.isClosed_singleton_apply x.property⟩).symm)) (fun x ↦ by
      exact ⟨(π.tame x).1, fun hx ↦ (π.tame x).2 (mt (hX x).mpr hx)⟩)
  rw [P.genus, Q.genus, hBX, hBY, ← eulerChar_constant_puncturedCurve k l P.C P.j P.i P.boundary,
    ← eulerChar_constant_puncturedCurve k l Q.C Q.j Q.i Q.boundary] at he
  exact he

/-- The geometric map on the open curves is the restriction of the map on
the compactifications, with the indicated open immersions. -/
def TameCover.Extends {P : PuncturedModel k V} {Q : PuncturedModel k U}
    (π : TameCover P Q) (p : V ⟶ U) [p.IsOver B] : Prop :=
  IsPullback (Scheme.Hom.geometricFiberMap P.j (comp_over P.j B))
    (Scheme.Hom.geometricFiberMap p (comp_over p B)) π.f
    (Scheme.Hom.geometricFiberMap Q.j (comp_over Q.j B))

/-- The geometric degree agrees with the finite flat rank at every point of the open. -/
theorem TameCover.degree_eq {P : PuncturedModel k V} {Q : PuncturedModel k U}
    (π : TameCover P Q) (p : V ⟶ U) [p.IsOver B] [IsFinite p] [Flat p]
    (he : π.Extends p) (y : U) : π.degree = p.finrank y := by
  have := Q.integral
  obtain ⟨x, hx, -⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := U ↘ B) (g := (Scheme.specAlgebraicClosure k).hom)
    y (IsLocalRing.closedPoint Ω) (Subsingleton.elim _ _)
  change (U ↘ B).geometricFiberProj x = y at hx
  subst y
  have := π.flat
  have := π.finite
  have h := Scheme.Hom.finrank_of_isPullback _ _ π.f _ he x
  have h' := Scheme.Hom.finrank_of_isPullback _ _ _ _
    (Scheme.Hom.isPullback_geometricFiberMap p (comp_over p B)).flip x
  refine Eq.trans ?_ (h.symm.trans h')
  exact π.f.isLocallyConstant_finrank.apply_eq_of_preconnectedSpace _ _

/-- Tame multiplicativity for a finite étale map of open curves. -/
theorem eulerChar_tame_finiteEtaleCover_eq_deg_mul [Finite k] (l : ℕ) [Fact l.Prime]
    [Fact (ringChar k ≠ l)] [IsSeparated (V ↘ B)] [LocallyOfFiniteType (V ↘ B)]
    [QuasiCompact (V ↘ B)] [IsSeparated (U ↘ B)] [LocallyOfFiniteType (U ↘ B)]
    [QuasiCompact (U ↘ B)] (p : V ⟶ U) [p.IsOver B] [IsFinite p] [Etale p]
    {P : PuncturedModel k V} {Q : PuncturedModel k U} (π : TameCover P Q)
    (he : π.Extends p) (y : U) :
    compactlySupportedEulerChar (adicConstant k l V) =
      (p.finrank y : ℤ) * compactlySupportedEulerChar (adicConstant k l U) := by
  rw [← π.degree_eq p he y, π.eulerChar l]

end Punctures

section Cyclotomic

/-- Extend an automorphism by acting on the coefficients of the polynomial
ring of a transcendence basis, then extending to the algebraic closure. -/
private theorem extend_aut {A E : Type*} [Field A] [Field E] [IsAlgClosed E] [Algebra A E]
    (σ : A ≃+* A) : ∃ τ : E ≃+* E, ∀ a, τ (algebraMap A E a) = algebraMap A E (σ a) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis A E
  let v := fun i : s ↦ (i : E)
  let R := Algebra.adjoin A (Set.range v)
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis v hs
  let e := hs.1.aevalEquiv
  let φ := e.symm.toRingEquiv.trans ((MvPolynomial.mapEquiv s σ).trans e.toRingEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv E E φ, fun a ↦ ?_⟩
  have he : φ (algebraMap A R a) = algebraMap A R (σ a) := by
    change e (MvPolynomial.mapEquiv _ σ (e.symm (algebraMap A _ a))) = _
    rw [AlgEquiv.commutes, MvPolynomial.algebraMap_eq, MvPolynomial.mapEquiv_apply,
      MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
    rfl
  rw [IsScalarTower.algebraMap_apply A R E a, IsAlgClosure.equivOfEquiv_algebraMap,
    he, ← IsScalarTower.algebraMap_apply]

/-- Every coprime change of a primitive root is induced by a field automorphism.
The ambient coefficient field need not be algebraic over the rationals. -/
theorem exists_aut_primitive_pow {E : Type*} [Field E] [CharZero E] [IsAlgClosed E]
    {m : ℕ} (hm : 0 < m) {ζ : E} (hζ : IsPrimitiveRoot ζ m) {r : ℕ} (hr : r.Coprime m) :
    ∃ σ : E ≃+* E, σ ζ = ζ ^ r := by
  let A := algebraicClosure ℚ E
  let z : A := ⟨ζ, mem_algebraicClosure_iff'.mpr ((hζ.isIntegral hm).tower_top)⟩
  have hz : IsPrimitiveRoot z m :=
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap A E) hζ (algebraMap A E).injective
  have : NeZero (m : ℚ) := ⟨Nat.cast_ne_zero.mpr hm.ne'⟩
  have hi := Polynomial.cyclotomic.irreducible_rat hm
  have hc : IsConjRoot ℚ (z ^ r) z :=
    ((hz.pow_of_coprime r hr).minpoly_eq_cyclotomic_of_irreducible hi).symm.trans
      (hz.minpoly_eq_cyclotomic_of_irreducible hi)
  obtain ⟨σ, hσ⟩ := hc.exists_algEquiv
  obtain ⟨τ, hτ⟩ := extend_aut (E := E) σ.toRingEquiv
  exact ⟨τ, (hτ z).trans ((congrArg (algebraMap A E) hσ).trans (map_pow _ _ _))⟩

end Cyclotomic

open scoped ProEtale

/-- A finite étale torsor. The additive notation agrees with the translation
and character projector conventions in the pro-étale library. -/
structure AbelianCover (k₀ D : Type u) [Field k₀] [AddCommGroup D] [Finite D]
    (V Z : Scheme.{u}) [V.Over (Spec (.of k₀))] [Z.Over (Spec (.of k₀))] where
  p : V ⟶ Z
  [overP : p.IsOver (Spec (.of k₀))]
  [finite : IsFinite p]
  [etale : Etale p]
  [surj : Surjective p]
  τ : D → (V ≅ V)
  [overDeck : ∀ g, (τ g).hom.IsOver (Spec (.of k₀))]
  comp : ∀ g, (τ g).hom ≫ p = p
  zero : (τ 0).hom = 𝟙 V
  add : ∀ g h, (τ (g + h)).hom = (τ g).hom ≫ (τ h).hom
  split : ProEtale.IsTorsorSplit p τ comp

namespace AbelianCover

attribute [local instance] overP finite etale surj overDeck

variable {k₀ D : Type u} [Field k₀] [Finite k₀] [AddCommGroup D] [Finite D]
  {V Z : Scheme.{u}} [V.Over (Spec (.of k₀))] [Z.Over (Spec (.of k₀))]
  (A : AbelianCover k₀ D V Z) (l : ℕ) [Fact l.Prime]

-- Generalize the translation and evaluation argument of GeneralKummerAndMellinSheaf
-- from the Lang map to any finite abelian torsor.
local notation "base₀" => Spec (CommRingCat.of k₀)
local notation "π₀" => A.p
local notation "πg" => Scheme.Hom.geometricFiberMap A.p (comp_over A.p base₀)
local notation "τg" => geometricTorsorAut k₀ A.τ
local notation "hτg" => geometricTorsorAut_comp k₀ A.p A.τ A.comp

omit [Finite k₀] in
private lemma geometric_add (g h : D) :
    (τg (g + h)).hom = (τg g).hom ≫ (τg h).hom := by
  simp only [Scheme.Hom.geometricFiberMapIso_hom]
  rw [← Scheme.Hom.geometricFiberMap_comp]
  exact Scheme.Hom.geometricFiberMap_congr (A.add g h) _ _

local instance etale_geom : Etale πg :=
  Scheme.Hom.geometricFiberMap_of_isStableUnderBaseChange (P := @Etale) π₀ _
    (A.etale)

local instance surj_geom : Surjective πg :=
  Scheme.Hom.geometricFiberMap_of_isStableUnderBaseChange (P := @Surjective) π₀ _
    (A.surj)

local instance finite_geom : IsFinite πg :=
  Scheme.Hom.geometricFiberMap_of_isStableUnderBaseChange (P := @IsFinite) π₀ _
    (A.finite)

omit [Finite k₀] in
private lemma geometric_split : ProEtale.IsTorsorSplit πg τg hτg :=
  A.split.of_isPullback (Scheme.Hom.isPullback_geometricFiberMap π₀ _).flip
    _ hτg fun g ↦ Scheme.Hom.geometricFiberMap_comp_geometricFiberProj _
      (comp_over (A.τ g).hom _)

open ProEtaleWeilSheaf

/-- The action of a deck transformation on the pushforward of the constant sheaf. -/
abbrev deckMap (g : D) :=
  ProEtaleWeilSheaf.torsorTranslation (k₀ := k₀) (l := l) π₀ A.τ A.comp g

lemma deckMap_comp (g h : D) :
    deckMap A l g ≫ deckMap A l h = deckMap A l (g + h) :=
  Endofunctor.IsoAlgebra.hom_ext
    (ProEtale.torsorTranslation_comp πg τg hτg (geometric_add A) g h)

private lemma gal_card_ne : (Nat.card D : PadicAlgCl l) ≠ 0 :=
  Nat.cast_ne_zero.mpr Nat.card_pos.ne'

variable (χ : AddChar D (PadicAlgCl l))

local notation "A₀" => ProEtaleWeilSheaf.torsorPushforward k₀ l π₀
local notation "e₀" => ProEtaleWeilSheaf.torsorIdempotent (k₀ := k₀) (l := l) π₀
  A.τ A.comp χ

private lemma projector_deck (g : D) :
    e₀ ≫ deckMap A l g = ProEtaleWeilSheaf.smulEnd (χ g) _ ≫ e₀ := by
  let := Fintype.ofFinite D
  rw [torsorIdempotent, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Fintype.sum_equiv (Equiv.addRight g) _ _ fun h ↦ ?_
  rw [Equiv.coe_addRight, Category.assoc, deckMap_comp, ← Category.assoc,
    smulEnd_smulEnd, mul_assoc, ← AddChar.map_add_eq_mul, neg_add, add_assoc,
    neg_add_cancel, add_zero]

variable [Fact (ringChar k₀ ≠ l)] [LocallyOfFiniteType (Z ↘ Spec (.of k₀))]

/-- Pushforward of the constant sheaf under the given cover. -/
abbrev pushforward : WeilSheaf k₀ l Z :=
  (WeilSheaf.lowerStar π₀).obj (WeilSheaf.adicConstant k₀ l _)

local notation "P₀" => pushforward A l

/-- The character projector on the pushforward. -/
def projector : P₀ ⟶ P₀ := ObjectProperty.homMk e₀

lemma projector_comp :
    projector A l χ ≫ projector A l χ = projector A l χ :=
  ObjectProperty.hom_ext _ (comp_torsorIdempotent π₀ A.τ A.comp
    χ (gal_card_ne (D := D) l) e₀ (projector_deck A l χ))

/-- The Artin line of a character. -/
def artinLine : WeilSheaf k₀ l Z := image (projector A l χ)

local notation "K₀" => artinLine A l χ

/-- Inclusion of the character summand. -/
def inclusion : K₀ ⟶ P₀ := image.ι (projector A l χ)

/-- Projection onto the character summand. -/
def projection : P₀ ⟶ K₀ := factorThruImage (projector A l χ)

@[reassoc]
lemma projection_inclusion :
    projection A l χ ≫ inclusion A l χ = projector A l χ := image.fac _

@[reassoc]
lemma inclusion_projection : inclusion A l χ ≫ projection A l χ = 𝟙 _ := by
  unfold inclusion projection artinLine
  rw [← cancel_epi (factorThruImage (projector A l χ)),
    ← cancel_mono (image.ι (projector A l χ)), Category.comp_id, ← Category.assoc,
    image.fac, Category.assoc, image.fac, projector_comp]

theorem isLisse_artinLine : (K₀).IsLisse := by
  have h : (P₀).IsLisse := WeilSheaf.IsLisse.lowerStar_of_finite_etale π₀
    (WeilSheaf.isLisse_adicConstant k₀ l _)
  exact ProEtale.IsAdicLisseSheaf.of_retract
    ⟨(inclusion A l χ).hom.hom.f, (projection A l χ).hom.hom.f,
      congrArg (fun f ↦ f.hom.hom.f) (inclusion_projection A l χ)⟩ h

theorem inclusion_deck (g : D) :
    (inclusion A l χ).hom ≫ deckMap A l g =
      ProEtaleWeilSheaf.smulEnd (χ g) _ ≫ (inclusion A l χ).hom := by
  let i : (K₀).obj ⟶ A₀ := (inclusion A l χ).hom
  have hi : i ≫ e₀ = i := by
    have h : inclusion A l χ ≫ projector A l χ = inclusion A l χ := by
      rw [← projection_inclusion, ← Category.assoc, inclusion_projection, Category.id_comp]
    exact congrArg (fun f ↦ f.hom) h
  change i ≫ _ = _ ≫ i
  conv_lhs => rw [← hi, Category.assoc, projector_deck, ← Category.assoc,
    ← ProEtaleWeilSheaf.smulEnd_comp, Category.assoc, hi]

open ProEtale Opposite

section Evaluation

variable {Z W : Scheme.{u}} (π : W ⟶ Z) {G : Type u} [AddCommGroup G] [Finite G]
  (τ : G → (W ≅ W)) (ht : ∀ g, (τ g).hom ≫ π = π)

omit [AddCommGroup G] in
private lemma locallyConstant_index {T : Scheme.{u}} (v : T ⟶ W)
    (split : IsTorsorSplit π τ ht) :
    IsLocallyConstant (torsorIndex π τ ht v split) := by
  refine IsLocallyConstant.comp_continuous ?_
    (torsorHomeomorph π τ ht v split).symm.continuous
  refine IsLocallyConstant.iff_isOpen_fiber.2 fun c ↦ ?_
  convert isOpen_range_sigmaMk (σ := fun _ : G ↦ T) (i := c)
  ext ⟨d, x⟩
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_range]
  constructor
  · rintro rfl
    exact ⟨x, rfl⟩
  · rintro ⟨y, hy⟩
    exact (congrArg Sigma.fst hy).symm

set_option maxHeartbeats 600000 in
-- Identify the pulled back counit with restriction to the diagonal.
omit [Finite G] in
private lemma eval_app [WeaklyEtale π] (h0 : (τ 0).hom = 𝟙 _)
    (e : (π)_*ᵃ[l].obj (AdicSheaf.unit l W) ⟶ (π)_*ᵃ[l].obj (AdicSheaf.unit l W))
    (U : W.ProEt) :
    ((upperStarIsoLocalizationRestriction (WeilCoefficients.{u} l) π
        inferInstance).inv.app _ ≫
      ((π)^*ᵃ[l].map e ≫ (adicUpperStarLowerStarAdjunction l π).counit.app _).hom).hom.app
        (op U) =
      e.hom.hom.app (op (Scheme.ProEt.mk (U.hom ≫ π))) ≫
        (adicFunctionsPresheaf l).map (torsorSection π τ ht U.hom 0).op := by
  have h₂ := (upperStarLowerStarAdjunction (WeilCoefficients.{u} l)
    π).leftAdjointUniq_hom_app_counit
      (localizationRestrictionLowerStarAdjunction (WeilCoefficients.{u} l) π
        inferInstance) (adicConstantSheaf l _)
  rw [Mod.comp_hom', adicUpperStar_map_hom,
    adicUpperStarLowerStarAdjunction_counit_app_hom_eq]
  erw [← Category.assoc, ← (upperStarIsoLocalizationRestriction
      (WeilCoefficients.{u} l) π inferInstance).inv.naturality, Category.assoc]
  erw [← h₂, Iso.inv_hom_id_app_assoc]
  have hd : torsorSection π τ ht U.hom 0 =
      (pullback.lift (𝟙 U.left) U.hom (by simp) : U.left ⟶ pullback (U.hom ≫ π) π) := by
    apply pullback.hom_ext <;> simp [h0]
  rw [hd]
  rfl

set_option maxHeartbeats 900000 in
-- Extend by zero from the identity sheet and apply the character projector.
/-- Evaluation at the identity sheet on the character summand is surjective. -/
private lemma projector_surjective [WeaklyEtale π] (split : IsTorsorSplit π τ ht)
    (h0 : (τ 0).hom = 𝟙 _) (χ : AddChar G (PadicAlgCl l)) (U : W.ProEt) :
    Function.Surjective (ModuleCat.Hom.hom (((upperStarIsoLocalizationRestriction
      (WeilCoefficients.{u} l) π inferInstance).inv.app _ ≫
      ((π)^*ᵃ[l].map (ProEtale.torsorIdempotent l π τ ht χ) ≫
        (adicUpperStarLowerStarAdjunction l π).counit.app _).hom).hom.app (op U))) := by
  classical
  rw [eval_app l π τ ht h0]
  let := Fintype.ofFinite G
  let V := Scheme.ProEt.mk (U.hom ≫ π)
  rintro ⟨y⟩
  change PadicAlgCl.locallyFiniteFunctions l U.left at y
  let d (g : G) : PadicAlgCl l := if g = 0 then Nat.card G else 0
  let r := torsorIndex π τ ht U.hom split
  have hr := (locallyConstant_index π τ ht U.hom split).comp d
  let δ : PadicAlgCl.locallyFiniteFunctions l (pullback (U.hom ≫ π) π : Scheme.{u}) :=
    ⟨⟨d ∘ r, hr.continuous⟩, fun z ↦ by
      refine ⟨Set.univ, Filter.univ_mem, ?_⟩
      apply Module.Finite.span_of_finite
      exact (Set.finite_range d).subset (by rintro _ ⟨x, -, rfl⟩; exact ⟨r x, rfl⟩)⟩
  let p := pullback.fst (U.hom ≫ π) π
  let f := δ * (⟨_, PadicAlgCl.comp_mem_locallyFiniteFunctions y.property
    ⟨p, p.continuous⟩⟩ : PadicAlgCl.locallyFiniteFunctions l (pullback (U.hom ≫ π) π : Scheme.{u}))
  refine ⟨ULift.up f, ULift.ext (Subtype.ext (ContinuousMap.ext fun x ↦ ?_))⟩
  let z := torsorSection π τ ht U.hom 0 x
  have hsum {M B : AdicSheaf l Z} (s : Finset G) (a : G → (M ⟶ B)) (U) :
      (∑ g ∈ s, a g).hom.hom.app U = ∑ g ∈ s, (a g).hom.hom.app U := by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
  have hdown {M : Type u} [AddCommMonoid M] (s : Finset G) (a : G → ULift.{u + 1} M) :
      (∑ g ∈ s, a g).down = ∑ g ∈ s, (a g).down := map_sum AddEquiv.ulift a s
  change (ModuleCat.Hom.hom ((ProEtale.torsorIdempotent l π τ ht χ).hom.hom.app (op V))
    (ULift.up f)).down.val z = y.val x
  dsimp only [ProEtale.torsorIdempotent]
  erw [hsum, ModuleCat.hom_sum, LinearMap.sum_apply, hdown, AddSubmonoidClass.coe_finsetSum,
    FunLike.coe_sum, Finset.sum_apply]
  have hg (g : G) (b : PadicAlgCl l) :
      (ModuleCat.Hom.hom ((AdicSheaf.smul (ULift.up b) _ ≫
        ProEtale.torsorTranslation l π τ ht g).hom.hom.app (op V))
        (ULift.up f)).down.val z = b * (d g * y.val x) := by
    change (ModuleCat.Hom.hom ((ProEtale.torsorTranslation l π τ ht g).hom.hom.app (op V))
      (ULift.up.{u + 1} b • ULift.up.{u + 1} f)).down.val z = _
    rw [ProEtale.torsorTranslation_hom_app]
    let m := pullback.map (U.hom ≫ π) π (U.hom ≫ π) π (𝟙 _) (τ g).hom (𝟙 _)
      (by simp) (by simp [ht])
    have hm : torsorSection π τ ht U.hom 0 ≫ m = torsorSection π τ ht U.hom g := by
      apply pullback.hom_ext <;> simp [m, torsorSection, h0]
    change b * (d (r (m z)) * y.val (pullback.fst (U.hom ≫ π) π (m z))) = _
    unfold z r
    have hz : m (torsorSection π τ ht U.hom 0 x) = torsorSection π τ ht U.hom g x :=
      congrArg (fun i ↦ i x) hm
    erw [hz, torsorIndex_torsorSection, torsorSection_fst_apply]
  simp_rw [hg]
  change ∑ g : G, (Nat.card G : PadicAlgCl l)⁻¹ * χ (-g) * (d g * y.val x) = y.val x
  simp [d]

private lemma epi_projector [WeaklyEtale π] (split : IsTorsorSplit π τ ht)
    (h0 : (τ 0).hom = 𝟙 _) (χ : AddChar G (PadicAlgCl l)) :
    Epi ((π)^*ᵃ[l].map (ProEtale.torsorIdempotent l π τ ht χ) ≫
      (adicUpperStarLowerStarAdjunction l π).counit.app _) := by
  constructor
  intro T f g h
  have he := congrArg (fun m ↦ m.hom) h
  simp only [Mod.comp_hom'] at he
  have h' := (upperStarIsoLocalizationRestriction (WeilCoefficients.{u} l) π
    inferInstance).inv.app _ ≫= he
  erw [← Category.assoc, ← Category.assoc] at h'
  apply Mod.hom_ext
  ext ⟨U⟩ : 3
  ext x
  obtain ⟨y, rfl⟩ := projector_surjective l π τ ht split h0 χ U x
  exact congrArg (fun m ↦ (m.hom.app (op U)).hom y) h'

end Evaluation

local notation "C₀" => WeilSheaf.adicConstant k₀ l V

local notation "U₀" => AdicSheaf.unit l (Scheme.Hom.geometricFiber (V ↘ base₀))
local notation "ε₀" =>
  NatTrans.app (Adjunction.counit (adicUpperStarLowerStarAdjunction l πg)) U₀

omit [Fact (ringChar k₀ ≠ l)] [Finite k₀] [LocallyOfFiniteType (Z ↘ base₀)] in
/-- On an eigensheaf, evaluation on one sheet determines all evaluations. -/
private lemma mono_eval {M : AdicSheaf l (Z ↘ base₀).geometricFiber}
    (i : M ⟶ (πg)_*ᵃ[l].obj U₀) [Mono i]
    (he : ∀ g, i ≫ ProEtale.torsorTranslation l πg τg hτg g =
      AdicSheaf.smul (ULift.up (χ g)) _ ≫ i) :
    Mono ((πg)^*ᵃ[l].map i ≫ ε₀) := by
  have hev (g : D) : (πg)^*ᵃ[l].map i ≫ torsorEval l πg τg hτg g =
      ((πg)^*ᵃ[l].map i ≫ ε₀) ≫ AdicSheaf.smul (ULift.up (χ g)) U₀ := by
    rw [torsorEval, ← Functor.map_comp_assoc, he, Functor.map_comp,
      AdicSheaf.adicUpperStar_map_smul, Category.assoc, AdicSheaf.smul_comp]
  constructor
  intro T f g h
  apply (cancel_mono ((πg)^*ᵃ[l].map i)).mp
  refine Mod.hom_ext _ _ (torsorEval_hom_ext πg τg hτg (geometric_split A) fun c ↦ ?_)
  rw [← Mod.comp_hom', ← Mod.comp_hom', Category.assoc, Category.assoc g, hev,
    ← Category.assoc, ← Category.assoc g, h]

private lemma mono_adjoint :
    Mono ((πg)^*ᵃ[l].map (inclusion A l χ).hom.hom.f ≫ ε₀) := by
  let i : (K₀).obj.carrier ⟶ (πg)_*ᵃ[l].obj U₀ := (inclusion A l χ).hom.hom.f
  have hi : Mono i :=
    (IsSplitMono.mk' ⟨(projection A l χ).hom.hom.f,
      congrArg (fun f ↦ f.hom.hom.f) (inclusion_projection A l χ)⟩).mono
  exact mono_eval A l χ i fun g ↦
    congrArg (fun f ↦ f.hom.f) (inclusion_deck A l χ g)

/-- Pulling the Artin line back to the torsor trivializes it by evaluation. -/
theorem isIso_adjoint :
    IsIso ((πg)^*ᵃ[l].map (inclusion A l χ).hom.hom.f ≫ ε₀) := by
  have := mono_adjoint A l χ
  have h0 : (τg 0).hom = 𝟙 _ := by
    apply Scheme.Hom.geometricFiber_hom_ext
    · rw [Scheme.Hom.geometricFiberMapIso_hom,
        Scheme.Hom.geometricFiberMap_comp_geometricFiberProj, Category.id_comp,
        A.zero, Category.comp_id]
    · simp
  have hp := epi_projector l πg τg hτg (geometric_split A) h0 χ
  have he : (projection A l χ).hom.hom.f ≫ (inclusion A l χ).hom.hom.f =
      ProEtale.torsorIdempotent l πg τg hτg χ :=
    (congrArg (fun f ↦ f.hom.hom.f) (projection_inclusion A l χ)).trans
      (torsorIdempotent_hom_f π₀ A.τ A.comp χ)
  erw [← he, Functor.map_comp, Category.assoc] at hp
  have hp' : Epi ((πg)^*ᵃ[l].map (projection A l χ).hom.hom.f ≫
      (πg)^*ᵃ[l].map (inclusion A l χ).hom.hom.f ≫ ε₀) := hp
  have := epi_of_epi ((πg)^*ᵃ[l].map (projection A l χ).hom.hom.f)
    ((πg)^*ᵃ[l].map (inclusion A l χ).hom.hom.f ≫ ε₀)
  exact isIso_of_mono_of_epi _

section Transport

-- The transport calculation follows WeilConjectures.WeilSheaf.ArtinSchreierTrace.
-- Here evaluation is the adjoint of the inclusion of the character summand.
private abbrev counitHom :=
  (ProEtale.upperStarLowerStarAdjunction (WeilCoefficients.{u} l) πg).counit.app
    (ProEtale.adicConstantSheaf l _)

private def translationHom (c : D) :
    (πg)_*[WeilCoefficients.{u} l].obj (adicConstantSheaf l _) ⟶
      (πg)_*[WeilCoefficients.{u} l].obj (adicConstantSheaf l _) :=
  (πg)_*[WeilCoefficients.{u} l].map (adicConstantSheafToLowerStar l (τg c).hom) ≫
    (ProEtale.lowerStarComp _ (τg c).hom πg).hom.app (adicConstantSheaf l _) ≫
    (ProEtale.lowerStarCongr _ (hτg c)).hom.app (adicConstantSheaf l _)

omit [Fact (ringChar k₀ ≠ l)] [Finite k₀] [LocallyOfFiniteType (Z ↘ base₀)] in
private lemma counit_deck (c : D) :
    (ProEtale.upperStarComp _ (τg c).hom πg).hom.app
        ((πg)_*[WeilCoefficients.{u} l].obj (ProEtale.adicConstantSheaf l _)) ≫
        ((τg c).hom)^*[WeilCoefficients.{u} l].map
          (counitHom A l) ≫
        ProEtale.upperStarAdicConstantSheafHom l (τg c).hom =
      (ProEtale.upperStarCongr _
          (hτg c)).hom.app
          ((πg)_*[WeilCoefficients.{u} l].obj (ProEtale.adicConstantSheaf l _)) ≫
        (πg)^*[WeilCoefficients.{u} l].map (translationHom A l c) ≫
        counitHom A l := by
  apply ((ProEtale.upperStarLowerStarAdjunction (WeilCoefficients.{u} l)
    ((τg c).hom ≫ πg)).homEquiv _ _).injective
  have h₁ : ProEtale.upperStarAdicConstantSheafHom l (τg c).hom =
      ((τg c).hom)^*[WeilCoefficients.{u} l].map
        (ProEtale.adicConstantSheafToLowerStar l (τg c).hom) ≫
        (ProEtale.upperStarLowerStarAdjunction _
          (τg c).hom).counit.app _ :=
    Adjunction.homEquiv_counit _ _ _ _
  have e₁ := ProEtale.homEquiv_upperStarFactor_hom_app_comp_counit
    (rfl : (τg c).hom ≫ πg = _)
    ((πg)_*[WeilCoefficients.{u} l].obj (ProEtale.adicConstantSheaf l _))
    (ProEtale.adicConstantSheaf l _)
    (counitHom A l ≫
      ProEtale.adicConstantSheafToLowerStar l (τg c).hom)
  rw [ProEtale.upperStarFactor_rfl, Functor.map_comp, Category.assoc, ← h₁] at e₁
  simp only [Functor.id_obj] at e₁
  rw [e₁, ProEtale.homEquiv_upperStarCongr_hom_app_comp]
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_unit]
  have tri : (ProEtale.upperStarLowerStarAdjunction (WeilCoefficients.{u} l) πg).unit.app _ ≫
      (πg)_*[WeilCoefficients.{u} l].map (counitHom A l) = 𝟙 _ :=
    (ProEtale.upperStarLowerStarAdjunction (WeilCoefficients.{u} l) πg).right_triangle_components _
  rw [Functor.map_comp, Category.assoc, reassoc_of% tri, tri]
  simp only [Functor.id_obj, Category.comp_id, translationHom, Category.assoc,
    ProEtale.lowerStarCongr,
    eqToIso.hom, eqToHom_app, eqToHom_trans,
    eqToHom_refl]
  rw [← ProEtale.lowerStarComp_trans_lowerStarCongr, ProEtale.lowerStarCongr_rfl, Iso.trans_refl]

private abbrev inclusionHom :
    (K₀).obj.carrier.X ⟶ (πg)_*[WeilCoefficients.{u} l].obj (adicConstantSheaf l _) :=
  (inclusion A l χ).hom.hom.f.hom

private def evalHom :
    (πg)^*[WeilCoefficients.{u} l].obj (K₀).obj.carrier.X ⟶ adicConstantSheaf l _ :=
  (πg)^*[_].map (inclusionHom A l χ) ≫ counitHom A l

private lemma evalHom_frobenius :
    (ProEtale.upperStarComp _
      (V ↘ base₀).geometricGaloisFrobenius.asIso.hom
      πg).hom.app (K₀).obj.carrier.X ≫
        ((V ↘ base₀).geometricGaloisFrobenius.asIso.hom)^*[_].map
          (evalHom A l χ) ≫
        (WeilSheaf.adicConstant k₀ l V).frobeniusStr =
      (ProEtale.upperStarCongr _ (Scheme.Hom.geometricFiberMap_comp_geometricGaloisFrobenius
          (π₀) (comp_over _ _)).symm).hom.app
          (K₀).obj.carrier.X ≫
        (ProEtale.upperStarComp _ πg
          (Z ↘ base₀).geometricGaloisFrobenius.asIso.hom).hom.app
          (K₀).obj.carrier.X ≫
        (πg)^*[_].map (K₀).frobeniusStr ≫
        evalHom A l χ := by
  exact WeilSheaf.map_comp_lowerStar_counit_frobeniusStr_compatible π₀ (F := C₀) (G := K₀)
    (inclusionHom A l χ) (WeilSheaf.frobeniusStr_naturality (inclusion A l χ))

set_option maxHeartbeats 700000 in
-- Compare pullback on modules and on their underlying sheaves.
private lemma evalHom_deck (c : D) :
    (ProEtale.upperStarComp _ (τg c).hom πg).hom.app
        (K₀).obj.carrier.X ≫
        ((τg c).hom)^*[_].map
          (evalHom A l χ) ≫
        ProEtale.upperStarAdicConstantSheafHom l (τg c).hom =
      (ProEtale.upperStarCongr _
          (hτg c)).hom.app
          (K₀).obj.carrier.X ≫
        evalHom A l χ ≫ (ULift.up (χ c) • 𝟙 _) := by
  let i : (K₀).obj.carrier ⟶ (πg)_*ᵃ[l].obj U₀ := (inclusion A l χ).hom.hom.f
  let j : (K₀).obj.carrier.X ⟶ (πg)_*[WeilCoefficients.{u} l].obj
      (ProEtale.adicConstantSheaf l _) := i.hom
  have n₁ := ProEtale.upperStarComp_hom_app_comp_map_map (A := WeilCoefficients.{u} l)
    (τg c).hom πg j
  have n₂ := ProEtale.upperStarCongr_hom_app_comp_map (A := WeilCoefficients.{u} l)
    (hτg c)
    j
  have he : i ≫ ProEtale.torsorTranslation l πg τg hτg c =
      AdicSheaf.smul (ULift.up (χ c)) _ ≫ i :=
    congrArg (fun f ↦ f.hom.f) (inclusion_deck A l χ c)
  have hd : (πg)^*ᵃ[l].map i ≫ torsorEval l πg τg hτg c =
      ((πg)^*ᵃ[l].map i ≫ ε₀) ≫ AdicSheaf.smul (ULift.up (χ c)) U₀ := by
    rw [torsorEval, ← Functor.map_comp_assoc, he, Functor.map_comp,
      AdicSheaf.adicUpperStar_map_smul, Category.assoc, AdicSheaf.smul_comp]
  have hd' := congrArg (fun f ↦ f.hom) hd
  rw [Mod.comp_hom', Mod.comp_hom', AdicSheaf.smul_hom, adicUpperStar_map_hom,
    torsorEval, Mod.comp_hom', adicUpperStar_map_hom,
    adicUpperStarLowerStarAdjunction_counit_app_hom_eq] at hd'
  have e : evalHom A l χ = (πg)^*[WeilCoefficients.{u} l].map j ≫ counitHom A l := rfl
  rw [e, Functor.map_comp, Category.assoc, reassoc_of% n₁, counit_deck,
    ← reassoc_of% n₂]
  rw [adjoint_hom πg i, ProEtale.torsorTranslation_hom,
    ProEtale.adicConstantSheafLowerStarIso_inv] at hd'
  exact congrArg (fun m ↦ (ProEtale.upperStarCongr (WeilCoefficients.{u} l)
    (hτg c)).hom.app (K₀).obj.carrier.X ≫ m) hd'

private lemma cancel_transport {C : Type*} [Category* C] {A B D E : C}
    {a : A ⟶ B} {b : B ⟶ D} {c : A ⟶ E} {d : E ⟶ D} {e : D ⟶ E}
    {f : A ⟶ A} {g : E ⟶ E} {p : B = A} {q : A = B}
    (h₁ : a ≫ b = c ≫ d) (h₂ : b ≫ e = eqToHom p ≫ c ≫ g)
    (h₃ : d ≫ e = 𝟙 _) (h₄ : f ≫ eqToHom q = a) : f ≫ c ≫ g = c := by
  have k := h₁ =≫ e
  rw [Category.assoc, Category.assoc, h₃, Category.comp_id, h₂, ← h₄, Category.assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at k
  exact k

private lemma cancel_factor {C : Type*} [Category* C] {A B : C}
    {f : A ⟶ A} {i : A ⟶ B} {g h : B ⟶ B}
    (h₁ : f ≫ i ≫ g = i) (h₂ : g ≫ h = 𝟙 _) : f ≫ i = i ≫ h := by
  have k := h₁ =≫ h
  rwa [Category.assoc, Category.assoc, h₂, Category.comp_id] at k

private theorem local_frobenius {n : ℕ} (hn : 1 ≤ n)
    (t : Spec (.of (AlgebraicClosure k₀)) ⟶
      (V ↘ base₀).geometricFiber) (d : D)
    (hX : (specGeometricFrobenius k₀ ^ n).asIso.hom ≫ t =
      (t ≫ (τg d).hom) ≫
        ((V ↘ base₀).geometricGaloisFrobenius ^ n).asIso.hom)
    (hs : (t ≫ πg) ≫
        ((Z ↘ base₀).geometricGaloisFrobenius ^ n).asIso.hom =
      (specGeometricFrobenius k₀ ^ n).asIso.hom ≫ (t ≫ πg)) :
    ((K₀).stalkAt (t ≫ πg) n hs).frobeniusEnd =
        χ (-d) • LinearMap.id ∧
      Module.finrank (PadicAlgCl l)
        ((K₀).stalkAt (t ≫ πg) n hs).carrier = 1 := by
  have hiso : IsIso (evalHom A l χ) := by
    have hi := isIso_adjoint A l χ
    have he : evalHom A l χ = ((πg)^*ᵃ[l].map (inclusion A l χ).hom.hom.f ≫ ε₀).hom :=
      (adjoint_hom πg (inclusion A l χ).hom.hom.f).symm
    rw [he]
    exact (AdicSheaf.forget _).map_isIso ((πg)^*ᵃ[l].map (inclusion A l χ).hom.hom.f ≫ ε₀)
  -- the Frobenius, through the trivialisation
  have hY : (specGeometricFrobenius k₀ ^ n).asIso.hom ≫ (t ≫ πg) =
      ((t ≫ (τg d).hom) ≫ πg) ≫
        ((Z ↘ base₀).geometricGaloisFrobenius ^ n).asIso.hom := by
    rw [Category.assoc t, hτg d, hs]
  have h₁ := WeilSheaf.globalSectionsTransport_frobeniusPowStr_comp_stalkObjHomOfUpperStar
    (φ := π₀) (G := WeilSheaf.adicConstant k₀ l V)
    (θ := evalHom A l χ)
    (evalHom_frobenius A l χ) n hn hX hY
  -- moving back along the translation `σ̄_d`
  have hR : 𝟙 _ ≫ (t ≫ (τg d).hom) =
      t ≫ (τg d).hom := Category.id_comp _
  have p' : (t ≫ (τg d).hom) ≫ πg = t ≫ πg := by
    rw [Category.assoc, hτg d]
  have h'' : (𝟙 _ ≫ (Iso.refl (Spec (.of (AlgebraicClosure k₀)))).hom) ≫
      ((t ≫ (τg d).hom) ≫ πg) =
      t ≫ ((τg d).hom ≫ πg) := by
    simp
  have hτ : 𝟙 _ ≫ (Iso.refl (Spec (.of (AlgebraicClosure k₀)))).hom =
      (Iso.refl (Spec (.of (AlgebraicClosure k₀)))).hom := Category.id_comp _
  have h₂ : WeilSheaf.stalkObjHomOfUpperStar (π₀)
      (C₀) (evalHom A l χ)
      (t ≫ (τg d).hom) ≫
      ProEtale.globalSectionsTransport _ hR (ProEtale.upperStarAdicConstantSheafHom l
        (τg d).hom) =
      eqToHom (congrArg (fun s ↦ (Sheaf.Γ _ _).obj ((s)^*[WeilCoefficients.{u} l].obj
        (K₀).obj.carrier.X)) p') ≫
        WeilSheaf.stalkObjHomOfUpperStar (π₀)
          (C₀) (evalHom A l χ) t ≫
          (ULift.up (χ d) • 𝟙 _) := by
    refine (ProEtale.globalSectionsTransport_comp _ _ hR h'' (evalHom A l χ)
      (ProEtale.upperStarAdicConstantSheafHom l (τg d).hom)).trans ?_
    rw [ProEtale.globalSectionsTransport_congr _ _
        (hτg d) _ _
        (evalHom_deck A l χ d),
      ProEtale.globalSectionsTransport_congr_left _ _ hτ,
      ← ProEtale.eqToHom_comp_globalSectionsTransport _ (Category.id_comp (t ≫ πg)) p']
    exact congrArg (_ ≫ ·) (WeilSheaf.globalSectionsTransport_comp_smul
      (X := Z) (N := (C₀).obj.carrier)
      (Category.id_comp (t ≫ πg)) (evalHom A l χ) (ULift.up (χ d)))
  -- the Frobenius of the stalks of `ℚ̄_ℓ` is trivial
  have h₃ : ProEtale.globalSectionsTransport _ hX
      ((C₀).frobeniusPowStr n) ≫
      ProEtale.globalSectionsTransport _ hR (ProEtale.upperStarAdicConstantSheafHom l
        (τg d).hom) = 𝟙 _ := by
    rw [WeilSheaf.frobeniusPowStr_adicConstant k₀ l V n hn]
    exact ProEtale.globalSectionsTransport_comp_globalSectionsTransport_eq_id hX hR
  have p : t ≫ πg = (t ≫ (τg d).hom) ≫ πg := p'.symm
  have h₄ := ProEtale.globalSectionsTransport_comp_eqToHom hs.symm hY p
    ((K₀).frobeniusPowStr n)
  set st := WeilSheaf.stalkObjHomOfUpperStar (π₀)
    (C₀) (evalHom A l χ) t
  have : IsIso st :=
    @WeilSheaf.isIso_stalkObjHomOfUpperStar k₀ _ _ l _ _ _ _ _ _
      π₀ _ K₀ C₀ (evalHom A l χ) hiso t
  have key : ProEtale.globalSectionsTransport _ hs.symm
      ((K₀).frobeniusPowStr n) ≫ st ≫
        (ULift.up (χ d) • 𝟙 _) = st := by
    exact cancel_transport h₁ h₂ h₃ h₄
  have hc : (ULift.up (χ d) • 𝟙 ((C₀).stalkObj t)) ≫
      (ULift.up (χ (-d)) • 𝟙 _) = 𝟙 _ := by
    have h1 : ULift.up (χ d) * ULift.up (χ (-d)) = (1 : ULift.{u + 1} (PadicAlgCl l)) :=
      ULift.ext ((AddChar.map_add_eq_mul χ d (-d)).symm.trans
        (by rw [add_neg_cancel, AddChar.map_zero_eq_one]; rfl))
    rw [Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul, h1, one_smul]
  have e₁ := cancel_factor key hc
  have hT : ProEtale.globalSectionsTransport _ hs.symm
      ((K₀).frobeniusPowStr n) =
      ULift.up (χ (-d)) • 𝟙 _ :=
    (cancel_mono st).1 (e₁.trans (by
      erw [Linear.comp_smul, Linear.smul_comp, Category.comp_id]))
  refine ⟨?_, ?_⟩
  · rw [WeilSheaf.frobeniusEnd_stalkAt, hT]
    rfl
  · exact (WeilCoefficients.linearEquivOfIso (asIso st)).finrank_eq.trans
      (ProEtale.finrank_globalSections_upperStar_adicConstantSheaf t)

private theorem local_trace {n : ℕ} (hn : 1 ≤ n)
    {s : Spec (.of (AlgebraicClosure k₀)) ⟶
      (Z ↘ base₀).geometricFiber}
    (hs : s ≫ ((Z ↘ base₀).geometricGaloisFrobenius ^ n).asIso.hom =
      (specGeometricFrobenius k₀ ^ n).asIso.hom ≫ s)
    (t : Spec (.of (AlgebraicClosure k₀)) ⟶
      (V ↘ base₀).geometricFiber) (ht : t ≫ πg = s) (d : D)
    (hX : (specGeometricFrobenius k₀ ^ n).asIso.hom ≫ t =
      (t ≫ (τg d).hom) ≫
        ((V ↘ base₀).geometricGaloisFrobenius ^ n).asIso.hom) :
    LinearMap.trace (PadicAlgCl l) _
      ((K₀).stalkAt s n hs).frobeniusEnd = χ (-d) := by
  subst ht
  obtain ⟨h₁, h₂⟩ := local_frobenius A l χ hn t d hX hs
  rw [h₁, map_smul, LinearMap.trace_id, h₂, Nat.cast_one, smul_eq_mul, mul_one]

end Transport

omit [AddCommGroup D] in
private lemma exists_sheet {X W Y : Scheme.{u}} [Subsingleton X] [Nonempty X]
    {p : W ⟶ Y} {τ : D → (W ≅ W)} {ht : ∀ d, (τ d).hom ≫ p = p}
    (h : IsTorsorSplit p τ ht) {a b : X ⟶ W} (hab : a ≫ p = b ≫ p) :
    ∃ d, a ≫ (τ d).hom = b := by
  let e := Sigma.desc (torsorSection p τ ht a)
  have : IsIso e := isIso_sigmaDesc_torsorSection p τ ht a h
  let t := pullback.lift (f := a ≫ p) (g := p) (𝟙 X) b (by rw [Category.id_comp, hab])
  obtain ⟨d, f, hf⟩ := exists_comp_sigmaι_eq_of_subsingleton (t ≫ inv e)
  have he : f ≫ torsorSection p τ ht a d = t := by
    have r := hf =≫ e
    rw [Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id] at r
    exact (congrArg (f ≫ ·) (Sigma.ι_comp_desc (torsorSection p τ ht a) d).symm).trans r
  have hf' := he =≫ pullback.fst _ _
  simp only [Category.assoc, torsorSection_fst, Category.comp_id, t, pullback.lift_fst] at hf'
  exact ⟨d, by simpa only [hf', Category.id_comp, torsorSection_snd, t, pullback.lift_snd]
    using he =≫ pullback.snd _ _⟩

/-- A single sheet displacement determines the traces for every character. -/
theorem exists_traceFunction_eq
    {n : ℕ} (hn : n ≠ 0)
    (x : (Z ↘ base₀).fieldPoints (FiniteField.galoisExtension k₀ n)) :
    ∃ d : D, ∀ ψ : AddChar D (PadicAlgCl l), (A.artinLine l ψ).traceFunction n x = ψ d := by
  have : Finite (FiniteField.galoisExtension k₀ n) := Module.finite_of_finite k₀
  have : Subsingleton (Spec (.of (AlgebraicClosure k₀))) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum (AlgebraicClosure k₀)))
  have hs := Scheme.Hom.geometricFiberPoint_fieldPoints_comp_geometricGaloisFrobenius_pow
    (Z ↘ base₀) n IsAlgClosed.lift x
  obtain ⟨t, ht⟩ := exists_comp_eq_of_weaklyEtale πg
    ((Z ↘ base₀).geometricFiberPoint IsAlgClosed.lift x.val x.property) ((πg).surjective _)
  let e := ((V ↘ base₀).geometricGaloisFrobenius ^ n).asIso
  let b := (specGeometricFrobenius k₀ ^ n).asIso.hom ≫ t
  have he : t ≫ πg = (b ≫ e.inv) ≫ πg := by
    apply (cancel_mono ((Z ↘ base₀).geometricGaloisFrobenius ^ n).asIso.hom).mp
    rw [ht, hs, ← ht, Category.assoc (b ≫ _),
      Scheme.Hom.geometricFiberMap_comp_geometricGaloisFrobenius_pow]
    change _ = (b ≫ e.inv) ≫ e.hom ≫ _
    rw [Category.assoc b, Iso.inv_hom_id_assoc]
    exact (Category.assoc _ _ _).symm
  obtain ⟨d, hd⟩ := exists_sheet (geometric_split A) he
  refine ⟨-d, fun ψ ↦ local_trace A l ψ (Nat.one_le_iff_ne_zero.mpr hn) hs t ht d ?_⟩
  rw [hd]
  change b = (b ≫ e.inv) ≫ e.hom
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

end AbelianCover

section Cohomology

variable {k : Type u} [Field k] [Finite k] {l : ℕ} [Fact l.Prime] [Fact (ringChar k ≠ l)]
  {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsSeparated (X ↘ Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))] [QuasiCompact (X ↘ Spec (.of k))]

local notation "E" => PadicAlgCl l

private abbrev hcFunctor (k : Type u) [Field k] [Finite k] (l : ℕ) [Fact l.Prime]
    [Fact (ringChar k ≠ l)] (X : Scheme.{u}) [X.Over (Spec (.of k))]
    [IsSeparated (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    [QuasiCompact (X ↘ Spec (.of k))] (i : ℤ) :=
  WeilSheaf.toComplex ⋙ WeilComplex.derivedLowerShriek k l (X ↘ Spec (.of k)) ⋙
    WeilComplex.homologySheaf i ⋙ globalSectionsFunctor k l (Spec (.of k)) ⋙
      WeilCoefficients.toModuleCat l

/-- The linear map on compactly supported cohomology induced by a sheaf map. -/
def hcMap {F G : WeilSheaf k l X} (f : F ⟶ G) (i : ℤ) :
    (F.compactlySupportedCohomology i).carrier →ₗ[E]
      (G.compactlySupportedCohomology i).carrier :=
  WeilComplex.compactlySupportedCohomologyMap (toComplex.map f) i

private lemma hcMap_comp {F G H : WeilSheaf k l X} (f : F ⟶ G) (g : G ⟶ H) (i : ℤ) :
    hcMap (f ≫ g) i = hcMap g i ∘ₗ hcMap f i := by
  exact (congrArg ModuleCat.Hom.hom ((hcFunctor k l X i).map_comp f g)).trans
    (ModuleCat.hom_comp _ _)

private lemma hcMap_id (F : WeilSheaf k l X) (i : ℤ) :
    hcMap (𝟙 F) i = LinearMap.id := by
  exact (congrArg ModuleCat.Hom.hom ((hcFunctor k l X i).map_id F)).trans ModuleCat.hom_id

private lemma hcMap_trace {F G : WeilSheaf k l X} (j : F ⟶ G) (p : G ⟶ F) (hj : j ≫ p = 𝟙 F)
    (i : ℤ) : LinearMap.trace E _ (hcMap (p ≫ j) i) =
      (Module.finrank E (F.compactlySupportedCohomology i).carrier : E) := by
  rw [hcMap_comp, LinearMap.trace_comp_comm', ← hcMap_comp, hj, hcMap_id, LinearMap.trace_id]

theorem eulerChar_curve (F : WeilSheaf k l X) (hX : topologicalKrullDim X ≤ 1) :
    compactlySupportedEulerChar F =
      (Module.finrank E (F.compactlySupportedCohomology 0).carrier : ℤ) -
      (Module.finrank E (F.compactlySupportedCohomology 1).carrier : ℤ) +
      (Module.finrank E (F.compactlySupportedCohomology 2).carrier : ℤ) := by
  unfold compactlySupportedEulerChar
  rw [finsum_eq_sum_of_support_subset _ (s := {0, 1, 2})]
  · have hneg : (2 : ℤ).negOnePow = 1 := by decide
    simp [hneg]
    ring
  intro i hi
  by_contra h
  change i ∉ ({0, 1, 2} : Finset ℤ) at h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  have := subsingleton_compactlySupportedCohomology_of_krullDim_le_one hX F
    (r := i) (by omega)
  exact hi (by simp only [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero])

end Cohomology

section Descent

open scoped IsMulCommutative
open FiniteGaloisEulerChar

variable {k : Type u} [Field k] [Finite k] {l : ℕ} [Fact l.Prime] [Fact (ringChar k ≠ l)]
  {V Z : Scheme.{u}} [V.Over (Spec (.of k))] [IsSeparated (V ↘ Spec (.of k))]
  [LocallyOfFiniteType (V ↘ Spec (.of k))] [QuasiCompact (V ↘ Spec (.of k))]
  [Z.Over (Spec (.of k))] [IsSeparated (Z ↘ Spec (.of k))]
  [LocallyOfFiniteType (Z ↘ Spec (.of k))] [QuasiCompact (Z ↘ Spec (.of k))]
  {G : Type u} [Group G] [Fintype G]

local notation "E" => PadicAlgCl l
local notation "H" i => FrobeniusModule.carrier
  (WeilSheaf.compactlySupportedCohomology (adicConstant k l V) i)

/-- The action of a group algebra element on the pushforward, by translations. -/
def AbelianCover.deckSum {D : Type u} [AddCommGroup D] [Finite D] (A : AbelianCover k D V Z)
    (a : D → E) : A.pushforward l ⟶ A.pushforward l :=
  letI := Fintype.ofFinite D
  ObjectProperty.homMk (∑ d, ProEtaleWeilSheaf.smulEnd (a d) _ ≫ A.deckMap l d)

/-- Compatibility of the action on the cohomology of the cover with finite pushforward.
In each degree the identification intertwines the group algebra actions. -/
def IsDeckAction (ρ : ∀ i : ℤ, G →* Module.End E (H i)) (g : G)
    (A : AbelianCover k (Additive (Subgroup.zpowers g)) V Z) : Prop :=
  ∀ i : ℤ, ∃ e : ((A.pushforward l).compactlySupportedCohomology i).carrier ≃ₗ[E] (H i),
    ∀ a : Additive (Subgroup.zpowers g) → E,
      e.conj (hcMap (A.deckSum a) i) =
        ∑ x : Subgroup.zpowers g, a (Additive.ofMul x) • ρ i x.val

variable (ρ : ∀ i : ℤ, G →* Module.End (PadicAlgCl l)
    ((adicConstant k l V).compactlySupportedCohomology i).carrier) (g : G)
  (A : AbelianCover k (Additive (Subgroup.zpowers g)) V Z)

/-- The projectors give a trace formula on each individual cohomology group. -/
theorem finrank_artinLine (hρ : IsDeckAction (l := l) (k := k) (V := V) ρ g A)
    (χ : AddChar (Additive (Subgroup.zpowers g)) E) (i : ℤ) :
    (Module.finrank E ((A.artinLine l χ).compactlySupportedCohomology i).carrier : E) =
      (orderOf g : E)⁻¹ * ∑ x : Subgroup.zpowers g,
        χ (-Additive.ofMul x) * LinearMap.trace E (H i) (ρ i x.val) := by
  obtain ⟨e, he⟩ := hρ i
  have hp := he (fun d ↦ (Nat.card (Additive (Subgroup.zpowers g)) : E)⁻¹ * χ (-d))
  change e.conj (hcMap (A.projector l χ) i) = _ at hp
  rw [← hcMap_trace _ _ (A.inclusion_projection l χ), A.projection_inclusion,
    ← LinearMap.trace_conj' _ e, hp, map_sum, Finset.mul_sum]
  have hc : Nat.card (Additive (Subgroup.zpowers g)) = orderOf g := Nat.card_zpowers g
  simp only [hc, map_smul, smul_eq_mul, mul_assoc]

/-- A multiplicative character on a cyclic subgroup, in additive notation. -/
def deckChar {K : Type*} [Field K] {C : Type*} [Group C] (χ : C →* Kˣ) :
    AddChar (Additive C) K where
  toFun x := χ x.toMul
  map_zero_eq_one' := by change (χ 1 : K) = 1; simp
  map_add_eq_mul' x y := by change (χ (x.toMul * y.toMul) : K) = _; simp

private lemma deckChar_neg {K : Type*} [Field K] {C : Type*} [Group C] (χ : C →* Kˣ)
    (x : C) : deckChar χ (-Additive.ofMul x) = (χ x : K)⁻¹ := by
  change (χ x⁻¹ : K) = _
  simp

/-- The Fourier transform of the virtual deck character is the Euler characteristic
of the Artin line times the order of the cyclic subgroup. -/
theorem cyclicFourier_eq_eulerChar (hρ : IsDeckAction (l := l) ρ g A)
    (hZ : topologicalKrullDim Z ≤ 1) {ζ : E} (hζ : IsPrimitiveRoot ζ (orderOf g)) (a : ℕ) :
    cyclicFourier ζ (fun j : Fin (orderOf g) ↦
      alternatingTrace (ρ 0) (ρ 1) (ρ 2) (g ^ j.val)) a =
      (orderOf g : E) *
        (compactlySupportedEulerChar (A.artinLine l (deckChar (cyclicChar g hζ a))) : E) := by
  rw [eulerChar_curve _ hZ, Int.cast_add, Int.cast_sub]
  simp only [Int.cast_natCast, finrank_artinLine ρ g A hρ, ← mul_sub, ← mul_add,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  have hm : (orderOf g : E) ≠ 0 := Nat.cast_ne_zero.mpr (orderOf_pos g).ne'
  rw [mul_inv_cancel_left₀ hm, ← Equiv.sum_comp (finEquivZPowers (isOfFinOrder_of_finite g))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hx : deckChar (cyclicChar g hζ a)
      (-Additive.ofMul ((finEquivZPowers (isOfFinOrder_of_finite g)) j)) =
      ζ⁻¹ ^ (a * j.val) := by
    rw [deckChar_neg, inv_pow]
    exact congrArg Inv.inv (cyclicChar_pow g hζ a j.val)
  rw [hx]
  rfl

private lemma finrank_trivial_artinLine (hρ : IsDeckAction (l := l) ρ g A) (i : ℤ) :
    Module.finrank E ((A.artinLine l 1).compactlySupportedCohomology i).carrier =
      Module.finrank E (invariantsSubmodule ((ρ i).comp (Subgroup.zpowers g).subtype)) := by
  classical
  apply Nat.cast_injective (R := E)
  rw [finrank_artinLine ρ g A hρ, finrank_invariants_eq_avg_trace]
  simp only [one_apply, one_mul, Fintype.card_zpowers,
    MonoidHom.comp_apply, Subgroup.subtype_apply]

/-- For the trivial character, descent computes the cohomological Euler characteristic
of the quotient. -/
theorem subgroupInvariantsEulerChar_eq (hρ : IsDeckAction (l := l) ρ g A)
    (hZ : topologicalKrullDim Z ≤ 1) :
    subgroupInvariantsEulerChar (Subgroup.zpowers g) (ρ 0) (ρ 1) (ρ 2) =
      compactlySupportedEulerChar (adicConstant k l Z) := by
  refine Eq.trans (b := compactlySupportedEulerChar (A.artinLine l 1)) ?_ ?_
  · rw [eulerChar_curve _ hZ, subgroupInvariantsEulerChar]
    simp only [finrank_trivial_artinLine ρ g A hρ]
  · refine eulerChar_galois_congr _ _ (RingEquiv.refl _) fun n hn x ↦ ?_
    obtain ⟨d, hd⟩ := A.exists_traceFunction_eq l hn x
    rw [RingEquiv.refl_apply, hd, one_apply, traceFunction_adicConstant]

omit [IsSeparated (V ↘ Spec (.of k))] [LocallyOfFiniteType (V ↘ Spec (.of k))]
  [QuasiCompact (V ↘ Spec (.of k))] in
/-- Cyclotomic conjugation of the character gives conjugate trace functions. -/
theorem eulerChar_artinLine_coprime_pow {C : Type u} [Group C] [Finite C] (g : C)
    (A : AbelianCover k (Additive (Subgroup.zpowers g)) V Z)
    {ζ : E} (hζ : IsPrimitiveRoot ζ (orderOf g))
    (a r : ℕ) (hr : r.Coprime (orderOf g)) :
    compactlySupportedEulerChar (A.artinLine l (deckChar (cyclicChar g hζ (r * a)))) =
      compactlySupportedEulerChar (A.artinLine l (deckChar (cyclicChar g hζ a))) := by
  obtain ⟨σ, hσ⟩ := exists_aut_primitive_pow (orderOf_pos g) hζ hr
  symm
  refine eulerChar_galois_congr _ _ σ fun n hn x ↦ ?_
  obtain ⟨d, hd⟩ := A.exists_traceFunction_eq l hn x
  rw [hd, hd]
  change σ (cyclicChar g hζ a d.toMul : E) = (cyclicChar g hζ (r * a) d.toMul : E)
  simp only [cyclicChar, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_pow_eq_pow_val,
    Units.val_mk0, map_pow, hσ, ← pow_mul, Nat.mul_assoc]

end Descent

section Quotients

open scoped IsMulCommutative
open ProEtale

/-- A torsor has constant rank, computed after splitting over a residue field. -/
theorem finrank_of_torsor {X Y : Scheme.{u}} (p : X ⟶ Y) [IsFinite p] [Flat p] [Surjective p]
    {D : Type u} [Finite D] (τ : D → (X ≅ X)) (ht : ∀ d, (τ d).hom ≫ p = p)
    (hs : IsTorsorSplit p τ ht) (y : Y) : p.finrank y = Nat.card D := by
  classical
  let := Fintype.ofFinite D
  obtain ⟨x, rfl⟩ := p.surjective y
  let K := X.residueField x
  let v := X.fromSpecResidueField x
  let z : Spec K := IsLocalRing.closedPoint _
  let e := Sigma.desc (torsorSection p τ ht v)
  have : IsIso e := isIso_sigmaDesc_torsorSection p τ ht v hs
  have hy : (v ≫ p) z = p x := by rw [Scheme.Hom.comp_apply, X.fromSpecResidueField_apply]
  have he : e ≫ pullback.fst (v ≫ p) p = Sigma.desc (fun _ : D ↦ 𝟙 (Spec K)) := by
    refine Sigma.hom_ext _ _ fun d ↦ ?_
    simp [e, torsorSection_fst, K]
  rw [← hy, ← Scheme.Hom.finrank_pullback_fst p (v ≫ p) z,
    ← Scheme.Hom.finrank_comp_left_of_isIso e, he]
  have : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap K (D → K)))) := by
    simp only [IsFinite.SpecMap_iff, ConcreteCategory.hom_ofHom, RingHom.finite_algebraMap]
    infer_instance
  change (Sigma.desc (fun _ : D ↦ 𝟙 (Spec (.of K)))).finrank z = _
  rw [← sigmaSpec_comp_Spec_map_algebraMap D K, Scheme.Hom.finrank_comp_left_of_isIso,
    Scheme.Hom.finrank_SpecMap_algebraMap, Module.rankAtStalk_eq_finrank_of_free,
    Module.finrank_pi, Nat.card_eq_fintype_card]
  rfl

/-- A finite étale Galois cover with a specified right action of the deck group. -/
structure GaloisCover (k G : Type u) [Field k] [Group G] [Fintype G]
    (V U : Scheme.{u}) [V.Over (Spec (.of k))] [U.Over (Spec (.of k))] where
  π : V ⟶ U
  [overπ : π.IsOver (Spec (.of k))]
  [finite : IsFinite π]
  [etale : Etale π]
  [surj : Surjective π]
  τ : G → (V ≅ V)
  comp : ∀ g, (τ g).hom ≫ π = π
  mul : ∀ g h, (τ (g * h)).hom = (τ g).hom ≫ (τ h).hom
  split : IsTorsorSplit π τ comp

variable {k G : Type u} [Field k] [Group G] [Fintype G]
  {V U : Scheme.{u}} [V.Over (Spec (.of k))] [U.Over (Spec (.of k))]
  (π : GaloisCover k G V U)

/-- A factorization through the quotient by the subgroup generated by `g`. -/
structure CyclicQuotient (g : G) where
  Z : Scheme.{u}
  [overZ : Z.Over (Spec (.of k))]
  [sep : IsSeparated (Z ↘ Spec (.of k))]
  [ft : LocallyOfFiniteType (Z ↘ Spec (.of k))]
  [qc : QuasiCompact (Z ↘ Spec (.of k))]
  torsor : AbelianCover k (Additive (Subgroup.zpowers g)) V Z
  q : Z ⟶ U
  [overQ : q.IsOver (Spec (.of k))]
  [finite : IsFinite q]
  [etale : Etale q]
  factor : torsor.p ≫ q = π.π
  deck : ∀ d, torsor.τ d = π.τ d.toMul.val

attribute [local instance] GaloisCover.etale GaloisCover.finite GaloisCover.surj
  AbelianCover.etale AbelianCover.finite AbelianCover.surj CyclicQuotient.overZ
  CyclicQuotient.sep CyclicQuotient.ft CyclicQuotient.qc CyclicQuotient.overQ
  CyclicQuotient.etale CyclicQuotient.finite

variable {π} {g : G}

theorem CyclicQuotient.degree (R : CyclicQuotient π g) (u : U) :
    R.q.finrank u = Fintype.card G / orderOf g := by
  have h := Scheme.Hom.finrank_comp_of_forall_finrank_eq R.torsor.p R.q
    (finrank_of_torsor _ _ _ R.torsor.split) u
  have hc : Nat.card (Additive (Subgroup.zpowers g)) = orderOf g := Nat.card_zpowers g
  rw [R.factor, finrank_of_torsor _ _ _ π.split, hc, Nat.card_eq_fintype_card] at h
  rw [h, Nat.mul_div_cancel_left _ (orderOf_pos g)]

private lemma CyclicQuotient.dim [SmoothOfRelativeDimension 1 (U ↘ Spec (.of k))]
    (R : CyclicQuotient π g) : topologicalKrullDim R.Z ≤ 1 := by
  have : SmoothOfRelativeDimension 1 (R.Z ↘ Spec (.of k)) := by
    rw [← comp_over R.q (Spec (.of k))]
    exact inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (R.q ≫ U ↘ Spec (.of k)))
  simpa using topologicalKrullDim_le_of_smoothOfRelativeDimension (R.Z ↘ Spec (.of k)) 1

end Quotients

section FiniteMonodromy

open FiniteGaloisEulerChar
open scoped IsMulCommutative

attribute [local instance] CyclicQuotient.overZ CyclicQuotient.sep CyclicQuotient.ft
  CyclicQuotient.qc CyclicQuotient.overQ CyclicQuotient.etale CyclicQuotient.finite

variable {k G : Type u} [Field k] [Finite k] [Group G] [Fintype G]
  {l : ℕ} [Fact l.Prime] [Fact (ringChar k ≠ l)]
  {V U : Scheme.{u}} [V.Over (Spec (.of k))]
  [IsSeparated (V ↘ Spec (.of k))] [LocallyOfFiniteType (V ↘ Spec (.of k))]
  [QuasiCompact (V ↘ Spec (.of k))]
  [U.Over (Spec (.of k))] [IsSeparated (U ↘ Spec (.of k))]
  [LocallyOfFiniteType (U ↘ Spec (.of k))] [QuasiCompact (U ↘ Spec (.of k))]

local notation "E" => PadicAlgCl l
local notation "H" i => FrobeniusModule.carrier
  (WeilSheaf.compactlySupportedCohomology (adicConstant k l V) i)

/-- A finite-monodromy twist realized on the indicated stalk. The deck action
is identified on each cyclic pushforward. The only Euler characteristic input
is multiplicativity for the constant sheaf on the cyclic quotients. -/
theorem eulerChar_finiteGaloisTwist_eq_rank_mul [SmoothOfRelativeDimension 1 (U ↘ Spec (.of k))]
    (π : GaloisCover k G V U) (R : ∀ g, CyclicQuotient π g)
    (ρ : ∀ i : ℤ, G →* Module.End E (H i))
    (hρ : ∀ g, IsDeckAction (l := l) ρ g (R g).torsor)
    (F : WeilSheaf k l U) (x : U.finitePoints)
    (W : G →* Module.End E (F.stalk x).carrier)
    (hF : ∀ i, Nonempty ((F.compactlySupportedCohomology i).carrier ≃ₗ[E]
      invariantsSubmodule (tensorRep W (ρ i))))
    (hcyc : ∀ g, compactlySupportedEulerChar (adicConstant k l (R g).Z) =
      ((Fintype.card G / orderOf g : ℕ) : ℤ) * compactlySupportedEulerChar (adicConstant k l U)) :
    compactlySupportedEulerChar F = (Module.finrank E (F.stalk x).carrier : ℤ) *
      compactlySupportedEulerChar (adicConstant k l U) := by
  have hdim : topologicalKrullDim U ≤ 1 := by
    simpa using topologicalKrullDim_le_of_smoothOfRelativeDimension (U ↘ Spec (.of k)) 1
  rw [eulerChar_curve _ hdim, (hF 0).some.finrank_eq, (hF 1).some.finrank_eq,
    (hF 2).some.finrank_eq]
  refine twistedEulerChar_eq_rank_mul_of_cyclic_data W (ρ 0) (ρ 1) (ρ 2) _ ?_ ?_
  · intro g ζ hζ a r hr
    have e := cyclicFourier_eq_eulerChar ρ g (R g).torsor (hρ g) (R g).dim hζ
    rw [cyclicFourier_mod hζ, e, e, eulerChar_artinLine_coprime_pow g (R g).torsor hζ a r hr]
  · intro g
    exact (subgroupInvariantsEulerChar_eq ρ g (R g).torsor (hρ g) (R g).dim).trans (hcyc g)

/-- Tame Grothendieck–Ogg–Shafarevich on the punctured affine line for a
finite-monodromy realization. Tameness is tested on the ramification indices
of the compactified cyclic quotients. There is no Euler characteristic hypothesis. -/
theorem eulerChar_tame_finiteMonodromy_puncturedAffineLine (S : Finset k)
    (π : GaloisCover k G V (puncturedAffineLine k S)) (R : ∀ g, CyclicQuotient π g)
    (ρ : ∀ i : ℤ, G →* Module.End E (H i))
    (hρ : ∀ g, IsDeckAction (l := l) ρ g (R g).torsor)
    (F : WeilSheaf k l (puncturedAffineLine k S)) (x : (puncturedAffineLine k S).finitePoints)
    (W : G →* Module.End E (F.stalk x).carrier)
    (hF : ∀ i, Nonempty ((F.compactlySupportedCohomology i).carrier ≃ₗ[E]
      invariantsSubmodule (tensorRep W (ρ i))))
    (P : ∀ g, PuncturedModel k (R g).Z) (Q : PuncturedModel k (puncturedAffineLine k S))
    (f : ∀ g, TameCover (P g) Q) (he : ∀ g, (f g).Extends (R g).q) :
    compactlySupportedEulerChar F =
      (Module.finrank E (F.stalk x).carrier : ℤ) * (1 - (S.card : ℤ)) := by
  rw [← compactlySupportedEulerChar_adicConstant_puncturedAffineLine k l S]
  refine eulerChar_finiteGaloisTwist_eq_rank_mul π R ρ hρ F x W hF fun g ↦ ?_
  rw [eulerChar_tame_finiteEtaleCover_eq_deg_mul l (R g).q (f g) (he g) x.val, (R g).degree]

end FiniteMonodromy

end Paley.Arithmetic.TameRH
