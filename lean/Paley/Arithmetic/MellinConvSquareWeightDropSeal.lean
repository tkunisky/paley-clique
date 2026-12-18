/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinFourthAxisAndMonodromy
public import Paley.Arithmetic.MellinHigherNegativeMass
public import Paley.Arithmetic.FourierGeometricIrred
public import WeilConjectures.WeilSheaf.FiniteLength
public import WeilConjectures.DeligneLaumon.Reduction.MixedLisseOpen
import all Paley.Arithmetic.MellinRawCurvePerversity
import all Paley.Arithmetic.MellinUniformRankBounds
import all Paley.Arithmetic.MellinMixedMiddle
import all Paley.Arithmetic.MellinFourthAxisAndMonodromy
import all Paley.Arithmetic.MellinParityAndKatzMonodromy
import all Paley.Arithmetic.MellinMultConv
import all Paley.Arithmetic.MellinHigherDegree
import all Paley.Arithmetic.MellinSealing
import all Paley.Arithmetic.MellinDegreeFourAndOpen
import all Paley.Arithmetic.MellinEvenAxisAndCrossSign
import all Paley.Arithmetic.MellinCubicGoodTwistExclusion
import all Paley.Arithmetic.NecklaceKatzSealing
import all Paley.Arithmetic.LegendreIrreducibility
import all Paley.Arithmetic.MellinModTwoEuler
import all Paley.Arithmetic.MellinCubicUnconditional
import WeilConjectures.WeilSheaf.ExtensionByZero
import WeilConjectures.DeligneLaumon.AffineLine.ConstantTwist
import WeilConjectures.EtaleCohomology.Purity.RealSheaves.WeilFundamentalRepresentationSections
import WeilConjectures.SixFunctors.ProEtale.Adic.LisseMonodromyIrreducible
import WeilConjectures.SixFunctors.ProEtale.Adic.LisseMonodromyExtension
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta
import WeilConjectures.EtaleCohomology.Purity.RealSheaves.BoundaryStalkInvariantsUnconditional
import WeilConjectures.EtaleCohomology.Purity.RealSheaves.BoundaryPurity
import WeilConjectures.FieldTheory.TameLaurentSeries
import WeilConjectures.RingTheory.ProEtale.WeaklyEtaleFiber
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Boundary weight drops in the convolution square

We refine the argument with two tensor squares in `MellinCubicUnconditional`.
The drop is at most the codimension of the inertia invariants. Equality with
the generic rank minus one thus forces a one-dimensional boundary stalk.

For the signed Legendre convolution square, every degree-one stalk off the
identity has rank eight and the same weight multiplicities. At the identity
the eigenvalue $q^{-2}$ occurs at least three times. If the ranks off the
identity at weights $-4,-2,-1$ are $2,2,4$, a pure weight $-1$ factor must
supply one of these roots. The full drop then forces geometric irreducibility.

The weight bounds at a single point per odd prime remain a hypothesis of
`pure_mellin_law_of_convSquare_weights`. At a rational point they are equivalent
to the eight power sums in `ConvSquareEightTraces`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

open AlgebraicGeometry
namespace Paley.Arithmetic.MellinMultConv
local notation "E" => PadicAlgCl 2
local notation "pt" k:max => Spec (CommRingCat.of k)
section Chain
open TensorProduct Module
open scoped TensorProduct

section Drop

section Linear

variable {V : Type} [AddCommGroup V] [Module E V] {G : Type} [Group G]
  (ρ : Representation E G V)

-- A chain of length j + 1 has j independent terms in the range.
private lemma chain_rank [FiniteDimensional E V] (A : End E V)
    {j : ℕ} {w : V} (hn : (A ^ j) w ≠ 0) (hz : (A ^ (j + 1)) w = 0) :
    j ≤ finrank E (LinearMap.range A) := by
  cases j with
  | zero => exact Nat.zero_le _
  | succ j =>
    let R := LinearMap.range A
    let T := A.restrict (p := R) (fun x _ ↦ LinearMap.mem_range_self A x)
    let u : R := ⟨A w, LinearMap.mem_range_self A w⟩
    have he (n : ℕ) : ((T ^ n) u).val = (A ^ (n + 1)) w := by
      induction n with
      | zero => simp [u]
      | succ n ih =>
        rw [pow_succ', mul_apply_eq_comp, pow_succ' A (n + 1), mul_apply_eq_comp, ← ih]
        rfl
    by_contra! h
    have hu : u ∈ LinearMap.ker (T ^ (j + 1)) :=
      LinearMap.mem_ker.mpr (Subtype.ext ((he _).trans hz))
    have hv := End.ker_pow_le_ker_pow_finrank T _ hu
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show finrank E R ≤ j from Nat.le_of_lt_succ h)
    apply hn
    rw [← he, hm, add_comm, pow_add, mul_apply_eq_comp, LinearMap.mem_ker.mp hv, map_zero]
    rfl

-- Separate the bottom vector from the next image. The separating functional,
-- extended by averaging, supplies a chain for the contragredient action.
private lemma pair_roots_rank [FiniteDimensional E V] (t F : G) (Q : ℕ) (H I : Subgroup G)
    (htI : t ∈ I) (hI : ∀ g ∈ I, F⁻¹ * g * F ∈ I)
    (hIplus : ∀ g ∈ I, F * g * F⁻¹ ∈ I)
    (ht : ∀ g ∈ H, t⁻¹ * g * t ∈ H) (ht' : ∀ g ∈ H, t * g * t⁻¹ ∈ H)
    (hF : ∀ g ∈ H, F⁻¹ * g * F ∈ H) (hQ : (F * t ^ Q)⁻¹ * (t * F) ∈ H)
    (P : End E V) (c : E) (hc : c ≠ 0)
    (hp : ∀ x, ∀ g ∈ H, ρ g (P x) = P x)
    (hp' : ∀ x, ∀ g ∈ H, P (ρ g x) = P x)
    (hpc : ∀ x, (∀ g ∈ H, ρ g x = x) → P x = c • x)
    (hpt : ∀ x, P (ρ t x) = ρ t (P x))
    (gen : ∀ y, (ρ.tprod ρ) t y = y → (∀ g ∈ H, (ρ.tprod ρ) g y = y) →
      ∀ g ∈ I, (ρ.tprod ρ) g y = y)
    (gen' : ∀ y, (ρ.dual.tprod ρ.dual) t y = y →
      (∀ g ∈ H, (ρ.dual.tprod ρ.dual) g y = y) →
      ∀ g ∈ I, (ρ.dual.tprod ρ.dual) g y = y)
    (v : V) (hv : ∀ g ∈ H, ρ g v = v) (hv' : ρ t v = v) (hne : v ≠ 0)
    (a : E) (ha : ρ F v = a • v) :
    ∃ j : ℕ, j + finrank E (Representation.invariants (ρ.comp I.subtype)) ≤ finrank E V ∧
      let b := a ^ 2 * (Q : E) ^ j
      (∃ y, (∀ g ∈ I, (ρ.tprod ρ) g y = y) ∧ y ≠ 0 ∧ (ρ.tprod ρ) F y = b • y) ∧
      (∃ y, (∀ g ∈ I, (ρ.dual.tprod ρ.dual) g y = y) ∧ y ≠ 0 ∧
        (ρ.dual.tprod ρ.dual) F⁻¹ y = b • y) := by
  let S := Representation.invariants (ρ.comp H.subtype)
  let A := ρ t - 1
  let B := ρ t⁻¹ - 1
  have hs : v ∈ S := fun g ↦ hv _ g.property
  have hz : A v = 0 := sub_eq_zero.mpr hv'
  obtain ⟨j, w, l, hw, hw', hl, hz'⟩ := maximal_lift A S hs hne hz
  have hm (u : G) (hu : ∀ g ∈ H, u⁻¹ * g * u ∈ H) (x : V) (hx : x ∈ S) :
      ρ u x ∈ S := by
    intro g
    change ρ g.val (ρ u x) = _
    have he : ρ (u⁻¹ * g.val * u) x = x := hx ⟨_, hu _ g.property⟩
    rw [← rep_mul, show g.val * u = u * (u⁻¹ * g.val * u) by group, rep_mul, he]
  have hr (x : V) (hx : x ∈ S) : ρ t (ρ F x) = ρ F ((ρ t ^ Q) x) := by
    have hh : ρ ((F * t ^ Q)⁻¹ * (t * F)) x = x := hx ⟨_, hQ⟩
    rw [← map_pow, ← rep_mul, ← rep_mul, ← mul_inv_cancel_left (F * t ^ Q) (t * F),
      rep_mul, hh]
  have he (n : ℕ) : (A ^ j) (ρ (F ^ n) w) =
      ((Q : E) ^ j) ^ n • a ^ n • v := by
    rw [map_pow, delta_pow _ _ Q (hm t ht) (hm F hF) hr j w hw (by rw [hw', hv']),
      hw', fixed_eigen_pow _ ha]
  have hzero : (A ^ (j + 1)) w = 0 := by rw [pow_succ', mul_apply_eq_comp, hw', hz]
  have hzero' (r : ℕ) (hr' : r ≠ 0) : (A ^ j) ((B ^ r) w) = 0 := by
    have hc' : Commute A B :=
      ((show Commute (ρ t) (ρ t⁻¹) by
        unfold Commute SemiconjBy
        rw [← map_mul, ← map_mul, mul_inv_cancel, inv_mul_cancel]).sub_left
          (Commute.one_left _)).sub_right (Commute.one_right _)
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr'
    have hh : B v = 0 := by
      change ρ t⁻¹ v - v = 0
      rw [← hv', ← rep_mul, inv_mul_cancel, map_one, one_apply_eq_self, hv', sub_self]
    rw [← mul_apply_eq_comp, (hc'.pow_pow _ _).eq, mul_apply_eq_comp, hw',
      pow_succ, mul_apply_eq_comp, hh, map_zero]
  have hle : (Representation.invariants (ρ.comp I.subtype)) ≤ LinearMap.ker A :=
    fun _ hx ↦ LinearMap.mem_ker.mpr (sub_eq_zero.mpr (hx ⟨t, htI⟩))
  refine ⟨j, (Nat.add_le_add (chain_rank A (by rwa [hw']) hzero)
    (Submodule.finrank_mono hle)).trans_eq (LinearMap.finrank_range_add_finrank_ker A), ?_, ?_⟩
  · let f := l.comp (A ^ j)
    have ho := chain_orbit ρ t F H I hI ht ht' gen w (fun g hg ↦ hw ⟨g, hg⟩) j hzero
    obtain ⟨y, hy, hne', he'⟩ := orbit_root _ _ _ ho (dualDistrib E V V (f ⊗ₜ[E] l))
      (a ^ 2 * (Q : E) ^ j) _ (mul_ne_zero hl hl) (by
        intro n
        rw [← map_pow, coeff_chain, hw']
        · rw [LinearMap.comp_apply, he]
          simp only [map_smul, smul_eq_mul, map_pow ρ,
            fixed_eigen_pow _ ha]
          ring
        intro r hr'
        have h1 := hzero' r hr'
        have h2 := delta_mem _ (hm t⁻¹ (by simpa using ht')) hw r
        change l ((A ^ j) (ρ (F ^ n) ((B ^ r) w))) = 0
        rw [map_pow, delta_pow _ _ Q (hm t ht) (hm F hF) hr j _ h2
          (by rw [h1, map_zero]), h1, map_zero, smul_zero, map_zero])
    exact ⟨y, fun g hg ↦ hy ⟨g, hg⟩, hne', he'⟩
  let f := l.comp P
  have hfv : f v ≠ 0 := by
    simp only [f, LinearMap.comp_apply, hpc v hv, map_smul, smul_eq_mul]
    exact mul_ne_zero hc hl
  have hfd : ((ρ.dual t⁻¹ - 1) ^ (j + 1)) f = 0 := by
    ext u
    rw [dual_diff, inv_inv]
    have hpu (i : ℕ) : P ((A ^ i) u) = (A ^ i) (P u) := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
        simp only [A, LinearMap.sub_apply, one_apply_eq_self, map_sub, hpt] at ih ⊢
        rw [ih]
    exact (congrArg l (hpu _)).trans (hz' _ (fun g ↦ hp _ _ g.property))
  have hfg (g : G) (hg : g ∈ H) : ρ.dual g f = f := by
    ext x
    exact congrArg l (hp' x _ (H.inv_mem hg))
  have hI' (g : G) (hg : g ∈ I) : F⁻¹⁻¹ * g * F⁻¹ ∈ I := by
    rw [inv_inv]
    exact hIplus g hg
  have ho := chain_orbit ρ.dual t⁻¹ F⁻¹ H I hI' (by simpa using ht') (by simpa using ht)
    (fun y hy ↦ gen' y (by
      rw [← hy, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one,
        one_apply_eq_self, hy])) f hfg j hfd
  let e := Dual.eval E V
  obtain ⟨y, hy, hne', he'⟩ := orbit_root ((ρ.dual.tprod ρ.dual) F⁻¹) _
    (chain ρ.dual t⁻¹ f j) ho (dualDistrib E (Dual E V) (Dual E V) (e v ⊗ₜ[E] e w))
    (a ^ 2 * (Q : E) ^ j) _ (mul_ne_zero hfv hfv) (by
      intro n
      rw [← map_pow, coeff_chain]
      · change f (ρ ((F⁻¹ ^ n)⁻¹) v) *
          (((ρ.dual t⁻¹ - 1) ^ j) f) (ρ ((F⁻¹ ^ n)⁻¹) w) = _
        rw [dual_diff, inv_inv, inv_pow, inv_inv, he, map_pow, fixed_eigen_pow _ ha]
        simp only [map_smul, smul_eq_mul]
        ring
      intro r hr'
      change (((ρ.dual t⁻¹⁻¹ - 1) ^ r) f) (ρ ((F⁻¹ ^ n)⁻¹) v) = 0
      rw [inv_inv, dual_diff, inv_pow, inv_inv, map_pow, fixed_eigen_pow _ ha, map_smul]
      have hh : ρ t⁻¹ v = v := by
        rw [← hv', ← rep_mul, inv_mul_cancel, map_one, one_apply_eq_self, hv']
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr'
      simp [pow_succ, mul_apply_eq_comp, hh])
  exact ⟨y, fun g hg ↦ hy ⟨g, hg⟩, hne', he'⟩

end Linear

/-! ## From tame generators to Frobenius eigenvalues -/

section TameAction

open IsLocalRing
open scoped Topology

variable {G V : Type} [Group G] [AddCommGroup V] [Module E V] [FiniteDimensional E V]
  {R L Ω : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [HenselianLocalRing R] [IsSepClosed (ResidueField R)]
  [Field L] [Algebra R L] [IsFractionRing R L] [Field Ω] [Algebra L Ω]
  [Algebra R Ω] [IsScalarTower R L Ω] [IsGalois L Ω] [IsSepClosed Ω]

private lemma tame_roots_rank {π : R} (hp : Irreducible π)
    (h2 : (2 : ResidueField R) ≠ 0) (h2' : (2 : Ω) ≠ 0)
    (Q : ℕ) (σ : Ω ≃+* Ω) (hσ : σ (algebraMap R Ω π) = algebraMap R Ω π)
    (hζ : ∀ (n : ℕ) (z : Ω), z ^ (2 ^ n) = 1 → σ (z ^ Q) = z)
    (F : G) (I : Subgroup G) (f : Gal(Ω/L) →* G) (hf : f.range = I)
    (hI : ∀ g ∈ I, F * g * F⁻¹ ∈ I)
    (hc : ∀ g : Gal(Ω/L), ∃ u : Gal(Ω/L), f u = F⁻¹ * f g * F ∧
      ∀ x, σ (u x) = g (σ x))
    (ρ : Representation E G V)
    (hl : ∀ (l : Dual E V) (x : V), Continuous fun g ↦ l (ρ (f g) x))
    (hl₁ : ∀ (l : Dual E (V ⊗[E] V)) (x : V ⊗[E] V),
      Continuous fun g ↦ l ((ρ.tprod ρ) (f g) x))
    (hl₂ : ∀ (l : Dual E (Dual E V ⊗[E] Dual E V)) x,
      Continuous fun g ↦ l ((ρ.dual.tprod ρ.dual) (f g) x))
    (v : V) (hv : ∀ g ∈ I, ρ g v = v) (hne : v ≠ 0) (a : E) (ha : ρ F v = a • v) :
    ∃ j : ℕ, j + finrank E (Representation.invariants (ρ.comp I.subtype)) ≤ finrank E V ∧
      let b := a ^ 2 * (Q : E) ^ j
      (∃ y, (∀ g ∈ I, (ρ.tprod ρ) g y = y) ∧ y ≠ 0 ∧ (ρ.tprod ρ) F y = b • y) ∧
      (∃ y, (∀ g ∈ I, (ρ.dual.tprod ρ.dual) g y = y) ∧ y ≠ 0 ∧
        (ρ.dual.tprod ρ.dual) F⁻¹ y = b • y) := by
  let p := algebraMap R Ω π
  have hp0 : p ≠ 0 := by
    rw [show p = _ from IsScalarTower.algebraMap_apply R L Ω π]
    exact (map_ne_zero _).mpr ((map_ne_zero_iff _ (IsFractionRing.injective R L)).mpr hp.ne_zero)
  have hfix (g : Gal(Ω/L)) : g p = p := by
    rw [show p = _ from IsScalarTower.algebraMap_apply R L Ω π, AlgEquiv.commutes]
  let D : Subgroup Gal(Ω/L) :=
    { carrier := {g | ∀ (n : ℕ) (x : Ω), x ^ (2 ^ n) = p → g x = x}
      one_mem' := fun _ _ _ ↦ rfl
      mul_mem' := fun {g h} hg hh n x hx ↦ by rw [AlgEquiv.mul_apply, hh n x hx, hg n x hx]
      inv_mem' := fun {g} hg n x hx ↦ by
        rw [AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq, hg n x hx] }
  have hcl : IsClosed (D : Set Gal(Ω/L)) := by
    change IsClosed {g : Gal(Ω/L) | ∀ (n : ℕ) (x : Ω), x ^ (2 ^ n) = p → g x = x}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun _ ↦ isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦
      WeilGroup.isClosed_setOf_algEquiv_apply_eq _ _
  have : CompactSpace D := isCompact_iff_compactSpace.mp hcl.isCompact
  have hfin := finite_odd_image ((ρ.comp f).comp D.subtype)
    (fun l x ↦ (hl l x).comp continuous_subtypeVal) (by
      intro g U hu
      rw [nhds_subtype] at hu
      obtain ⟨W, hw, hw'⟩ := Filter.mem_comap.mp hu
      obtain ⟨m, hm, he⟩ := odd_powers L Ω hp h2 g.val g.property W hw
      exact ⟨m, hm, hw' (show g ^ m ∈ Subtype.val ⁻¹' W from he)⟩)
  let H := D.map f
  have hfi : (ρ '' (H : Set G)).Finite := hfin.subset (by
    rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    exact ⟨⟨g, hg⟩, rfl⟩)
  have hsub : H ≤ I := hf ▸ Subgroup.map_le_range f D
  have hnorm (g : Gal(Ω/L)) : ∀ y ∈ H, f g * y * (f g)⁻¹ ∈ H := by
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨g * u * g⁻¹, ?_, by rw [map_mul, map_mul, map_inv]⟩
    intro n x hx
    have he : (g⁻¹) x ^ (2 ^ n) = p := by rw [← map_pow, hx, hfix]
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hu n _ he, AlgEquiv.aut_inv,
      AlgEquiv.apply_symm_apply]
  obtain ⟨t, ht⟩ := tame_generator L Ω hp h2 h2'
  have gen {U : Type} [AddCommGroup U] [Module E U] (s : Representation E G U)
      (hs : ∀ (l : Dual E U) x, Continuous fun g ↦ l (s (f g) x))
      (y : U) (hy : s (f t) y = y) (hy' : ∀ u ∈ H, s u y = y) :
      ∀ g ∈ I, s g y = y := by
    rw [← hf]
    rintro _ ⟨g, rfl⟩
    obtain ⟨u, hu, he⟩ := ht g
    have hd : u⁻¹ * g ∈ D := by
      intro n x hx
      rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq, he n x hx]
    have hsu : s (f u) y = y := by
      apply sub_eq_zero.mp
      apply (Module.forall_dual_apply_eq_zero_iff E _).mp
      intro l
      rw [map_sub, sub_eq_zero]
      refine closure_minimal ?_ (isClosed_eq (hs l y) continuous_const) hu
      rintro _ ⟨i, rfl⟩
      change l (s (f (t ^ i)) y) = l y
      rw [map_pow, map_pow, fixed_pow _ hy]
    have hhy := hy' _ ⟨_, hd, rfl⟩
    rw [← mul_inv_cancel_left u g, map_mul, map_mul, mul_apply_eq_comp, hhy, hsu]
  have h' := hnorm t⁻¹
  rw [map_inv, inv_inv] at h'
  obtain ⟨P, c, hc', hp₁, hp₂, hp₃, hp₄⟩ := averaging ρ H hfi (f t) h'
  refine pair_roots_rank ρ (f t) F Q H I (hf ▸ ⟨t, rfl⟩) ?_ hI h' (hnorm t) ?_ ?_
    P c hc' hp₁ hp₂ hp₃ hp₄
    (gen _ hl₁) (@gen (Dual E V ⊗[E] Dual E V) _ _ (ρ.dual.tprod ρ.dual) hl₂)
    v (fun g hg ↦ hv _ (hsub hg))
    (hv _ (hf ▸ show f t ∈ f.range from ⟨t, rfl⟩))
    hne a ha
  · rw [← hf]
    rintro _ ⟨g, rfl⟩
    obtain ⟨u, hu, -⟩ := hc g
    exact ⟨u, hu⟩
  · rintro _ ⟨g, hg, rfl⟩
    obtain ⟨u, hu, he⟩ := hc g
    refine ⟨u, ?_, hu⟩
    intro n x hx
    exact σ.injective ((he x).trans (hg n _ (by rw [← map_pow, hx]; exact hσ)))
  obtain ⟨u, hu, he⟩ := hc t
  refine ⟨(t ^ Q)⁻¹ * u, ?_, by rw [map_mul, map_inv, map_pow, hu]; group⟩
  intro n x hx
  rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq]
  have hx0 : x ≠ 0 := fun h ↦ hp0 (by rw [← hx, h, zero_pow (by positivity)])
  let z := t x / x
  have hz : z ^ (2 ^ n) = 1 := by
    rw [div_pow, ← map_pow, hx, hfix, div_self hp0]
  have hfz (a : Ω) (ha : a ^ (2 ^ n) = 1) : t a = a := by
    obtain ⟨w, hw⟩ := HenselianLocalRing.exists_isPrimitiveRoot (A := R) (N := 2 ^ n)
      (by push_cast; exact pow_ne_zero _ h2)
    have hι : Function.Injective (algebraMap R Ω) := by
      rw [IsScalarTower.algebraMap_eq R L Ω]
      exact (algebraMap L Ω).injective.comp (IsFractionRing.injective _ _)
    obtain ⟨i, -, hi⟩ := (hw.map_of_injective hι).eq_pow_of_pow_eq_one ha
    rw [← hi, map_pow, IsScalarTower.algebraMap_apply R L Ω, AlgEquiv.commutes]
  have hpow (i : ℕ) : (t ^ i) x = z ^ i * x := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, hfz z hz,
        pow_succ, mul_assoc, show z * x = t x from div_mul_cancel₀ _ hx0]
  have hr : t (σ x / x) = σ x / x := hfz _ (by
    rw [div_pow, ← map_pow, hx, hσ, div_self hp0])
  apply σ.injective
  rw [he, hpow, map_mul, hζ n z hz]
  calc
    t (σ x) = t ((σ x / x) * x) := by rw [div_mul_cancel₀ _ hx0]
    _ = z * σ x := by rw [map_mul, hr]; unfold z; ring

end TameAction

/-! ## The inertia group of a missing point of a curve -/

open CategoryTheory PreGaloisCategory Scheme Scheme.FiniteEtale WeilGroup WeilSheaf

section Geometry

variable {K : Type} [Field K] [Finite K] [Fact (ringChar K ≠ 2)]

section Inertia

variable {A k Ω G V : Type} [CommRing A] [IsDedekindDomain A] [Field k] [Field Ω]
  [Algebra A k] [IsFractionRing A k] [Algebra k Ω] [Algebra A Ω] [IsScalarTower A k Ω]
  [_root_.IsGalois k Ω] [IsSepClosed Ω] [Group G] [AddCommGroup V] [Module E V]
  [FiniteDimensional E V] (m : Ideal A) [m.IsMaximal] [PerfectField m.ResidueField]
  (P : Ideal (integralClosure A Ω)) [P.IsMaximal] [P.LiesOver m]

local notation "L" => IntermediateField.fixedField (P.inertia Gal(Ω/k))

set_option Elab.async false in
omit [Finite K] in
private lemma inertia_roots_rank [hh : IsStrictlyHenselianLocalRing (Ideal.inertiaInvariants k P)]
    (hm : m ≠ ⊥) (ε : K →+* A) (h2' : (2 : Ω) ≠ 0) (Q : ℕ) (σ : Gal(Ω/k))
    (hζ : ∀ (n : ℕ) (z : Ω), z ^ (2 ^ n) = 1 → σ (z ^ Q) = z)
    (F : G) (I : Subgroup G) (f : Gal(Ω/L) →* G) (hf : f.range = I)
    (hI : ∀ g ∈ I, F * g * F⁻¹ ∈ I)
    (hc : ∀ g : Gal(Ω/L), ∃ u : Gal(Ω/L), f u = F⁻¹ * f g * F ∧
      ∀ x, σ (u x) = g (σ x))
    (ρ : Representation E G V)
    (hl : ∀ (l : Dual E V) (x : V), Continuous fun g ↦ l (ρ (f g) x))
    (hl₁ : ∀ (l : Dual E (V ⊗[E] V)) (x : V ⊗[E] V),
      Continuous fun g ↦ l ((ρ.tprod ρ) (f g) x))
    (hl₂ : ∀ (l : Dual E (Dual E V ⊗[E] Dual E V)) x,
      Continuous fun g ↦ l ((ρ.dual.tprod ρ.dual) (f g) x))
    (v : V) (hv : ∀ g ∈ I, ρ g v = v) (hne : v ≠ 0) (a : E) (ha : ρ F v = a • v) :
    ∃ j : ℕ, j + finrank E (Representation.invariants (ρ.comp I.subtype)) ≤ finrank E V ∧
      let b := a ^ 2 * (Q : E) ^ j
      (∃ y, (∀ g ∈ I, (ρ.tprod ρ) g y = y) ∧ y ≠ 0 ∧ (ρ.tprod ρ) F y = b • y) ∧
      (∃ y, (∀ g ∈ I, (ρ.dual.tprod ρ.dual) g y = y) ∧ y ≠ 0 ∧
        (ρ.dual.tprod ρ.dual) F⁻¹ y = b • y) := by
  have hhen := hh.toHenselianLocalRing
  have hloc := hhen.toIsLocalRing
  obtain ⟨r, hr, hr0, hp⟩ := uniformizer k m P (Ω := Ω) hm
  have hd := local_dvr k m P (Ω := Ω) hr hp
  let R := Ideal.inertiaInvariants k P
  let _ : Algebra R L := inferInstance
  have := Ideal.isLocalization_away_inertiaInvariants k m P hr hr0
  have : IsFractionRing R L :=
    IsFractionRing.of_semifield_isLocalization (Submonoid.powers (algebraMap A R r)) L
  let _ : Algebra R Ω := (Ideal.inertiaInvariantsToField k P).toRingHom.toAlgebra
  have : IsScalarTower R L Ω :=
    IsScalarTower.of_algebraMap_eq (R := R) (S := L) (A := Ω) fun _ ↦ rfl
  have : _root_.IsGalois L Ω := .mk
  have hσ : σ (algebraMap R Ω (algebraMap A R r)) =
      algebraMap R Ω (algebraMap A R r) := by
    rw [show algebraMap R Ω (algebraMap A R r) = algebraMap A Ω r from
      (Ideal.inertiaInvariantsToField k P).commutes r,
      IsScalarTower.algebraMap_apply A k Ω, AlgEquiv.commutes]
  have h2 := odd_field ((IsLocalRing.residue R).comp ((algebraMap A R).comp ε))
  have hres := tame_roots_rank (R := R) (G := G) (V := V) (Ω := Ω) («L» := L)
    (π := algebraMap A R r) hp.irreducible h2 h2' Q σ.toRingEquiv hσ hζ F I f hf hI hc
    ρ hl hl₁ hl₂ v hv hne a ha
  exact hres

end Inertia

variable {C U : Scheme.{0}} [C.Over (pt K)] [U.Over (pt K)]
  [IsCurve (C ↘ pt K)] [GeometricallyConnected (C ↘ pt K)] [ConnectedSpace C]
  [AlgebraicGeometry.IsIntegral C] [SmoothOfRelativeDimension 1 (C ↘ pt K)]
  [Smooth (C ↘ pt K)] [IsCurve (U ↘ pt K)] [GeometricallyConnected (U ↘ pt K)]
  [ConnectedSpace U] (j : U ⟶ C) [IsOpenImmersion j] [Nonempty U]
  [j.IsOver (pt K)] (sU : Spec (.of (AlgebraicClosure K)) ⟶ U)
  (GU : Type) [Group GU] [TopologicalSpace GU] [IsTopologicalGroup GU] [CompactSpace GU]
  [∀ P, MulAction GU ((fiber sU).obj P)] [IsFundamentalGroup (fiber sU) GU]
  {sC : Spec (.of (AlgebraicClosure K)) ⟶ C} (τ : fiber (sU ≫ j) ≅ fiber sC)
  (GC : Type) [Group GC] [TopologicalSpace GC] [IsTopologicalGroup GC] [CompactSpace GC]
  [∀ P, MulAction GC ((fiber sC).obj P)] [IsFundamentalGroup (fiber sC) GC]

local notation "Ω" => SeparableClosure (Scheme.functionField C)
local notation "WU" => ofFundamentalGroup (U ↘ pt K) sU GU
local notation "BD" => boundaryDatum (p := C ↘ pt K) j sU GU (comp_over j _) τ GC

set_option Elab.async false in
set_option maxHeartbeats 230000 in
-- Compare the two presentations of the inertia action.
private lemma local_roots_rank (z : ↥((Set.range j.base)ᶜ))
    {V : Type} [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    (ρ : Representation E (WU).carrier V) (hl : (WU).IsLisse 2 ρ) (v : V)
    (hv : ∀ g ∈ (BD).inertia z, ρ g v = v) (hne : v ≠ 0) (a : E)
    (ha : ρ ((BD).residueFrobenius z) v = a • v) :
    ∃ i : ℕ, i + finrank E ((BD).boundaryStalk 2 ρ z) ≤ finrank E V ∧
      let b := a ^ 2 * ((C ↘ pt K).residueCard z.val : E) ^ i
      (∃ y, (∀ g ∈ (BD).inertia z, (ρ.tprod ρ) g y = y) ∧ y ≠ 0 ∧
        (ρ.tprod ρ) ((BD).residueFrobenius z) y = b • y) ∧
      (∃ y, (∀ g ∈ (BD).inertia z, (ρ.dual.tprod ρ.dual) g y = y) ∧ y ≠ 0 ∧
        (ρ.dual.tprod ρ.dual) ((BD).residueFrobenius z)⁻¹ y = b • y) := by
  let c := boundaryChart (p := C ↘ pt K) j z
  have hW := c.isAffineOpen
  have := isDedekindDomain_of_isAffineOpen (C ↘ pt K) hW
  have : IsFractionRing Γ(C, c.W) C.functionField :=
    functionField_isFractionRing_of_isAffineOpen C c.W hW
  have := c.isMaximal_ideal
  have : Finite (C.residueField z.val) := boundary_subset_finitePoints (p := C ↘ pt K) j z.property
  have := c.finite_quotient
  have hh := isStrictlyHenselianLocalRing_inertiaInvariants_of_isAffineOpen hW c.point
  have hm : c.ideal ≠ ⊥ := fun e ↦ c.ϖ_ne_zero z.property (by simpa [e] using c.ϖ_mem)
  let L := IntermediateField.fixedField (c.point.inertia Gal(Ω/C.functionField))
  let σ := boundaryFrobeniusLift (p := C ↘ pt K) j sU GU τ GC z
  let e := genericEmb (U ↘ pt K) j
  have h2' := odd_field (e.comp (algebraMap K _))
  have hζ := roots_frob e σ.toRingEquiv ((C ↘ pt K).degreeOver z.val)
    (genericEmb_galois j sU GU σ _
      (mem_weilGroup_boundaryFrobeniusLift j sU GU (comp_over j _) τ GC z))
  let d := (AlgEquiv.restrictScalarsHom C.functionField : Gal(Ω/L) →* Gal(Ω/C.functionField))
  have hd (g : Gal(Ω/L)) : d g ∈ c.point.inertia Gal(Ω/C.functionField) := by
    rw [← Ideal.fixingSubgroup_fixedField_inertia]
    exact (L.fixingSubgroupEquiv.symm g).property
  let f : Gal(Ω/L) →* weilGroup (U ↘ pt K) sU GU :=
    { toFun g := ⟨_, genericGaloisMap_mem_weilGroup_of_mem_inertia j sU GU τ GC z (hd g)⟩
      map_one' := Subtype.ext (Prod.ext (map_one ((genericGaloisMap j sU GU).comp d)) rfl)
      map_mul' g h := Subtype.ext (Prod.ext
        (map_mul ((genericGaloisMap j sU GU).comp d) g h) rfl) }
  have hf : f.range = (BD).inertia z := by
    apply le_antisymm
    · rintro _ ⟨g, rfl⟩
      exact mk_mem_boundaryInertia j sU GU z (hd g) _
    · intro g hg
      obtain ⟨⟨u, hu, he⟩, hdeg⟩ := hg
      rw [← Ideal.fixingSubgroup_fixedField_inertia] at hu
      exact ⟨L.fixingSubgroupEquiv ⟨u, hu⟩, Subtype.ext (Prod.ext he hdeg.symm)⟩
  let F : weilGroup (U ↘ pt K) sU GU := (BD).residueFrobenius z
  have hI (g : weilGroup (U ↘ pt K) sU GU) (hg : g ∈ (BD).inertia z) :
      F * g * F⁻¹ ∈ (BD).inertia z := by
    rw [← (BD).normalizes_inertia z]
    exact ⟨g, hg, rfl⟩
  have hc (g : Gal(Ω/L)) : ∃ u : Gal(Ω/L), f u = F⁻¹ * f g * F ∧
      ∀ x, σ (u x) = g (σ x) := by
    have hs := boundaryFrobeniusLift_mem_stabilizer (p := C ↘ pt K) j sU GU τ GC z
    have hu := Ideal.conj_mem_inertia (inv_mem hs) (hd g)
    rw [inv_inv, ← Ideal.fixingSubgroup_fixedField_inertia] at hu
    refine ⟨L.fixingSubgroupEquiv ⟨_, hu⟩, Subtype.ext (Prod.ext ?_ ?_), fun x ↦ ?_⟩
    · change genericGaloisMap j sU GU (σ⁻¹ * d g * σ) = _
      rw [map_mul, map_mul, map_inv]
      rfl
    · change (1 : Multiplicative ℤ) = (F.val.2)⁻¹ * 1 * F.val.2
      simp
    · change σ ((σ⁻¹ * d g * σ) x) = _
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]
      rfl
  have hcont : Continuous (fun g ↦
      (⟨f g, (BD).inertia_le z (by rw [← hf]; exact ⟨g, rfl⟩)⟩ : (WU).deg.ker)) :=
    ((continuous_path (L := L) (genericPointLift j) (genericPath j sU) GU).prodMk
      (continuous_const (y := Multiplicative.ofAdd (0 : ℤ)))).subtype_mk _ |>.subtype_mk _
  have h0 (l : Dual E V) (x : V) : Continuous fun g ↦ l (ρ (f g) x) := by
    have h := (hl.continuous_apply l x).comp hcont
    exact h
  have h1 (l : Dual E (V ⊗[E] V)) (x) : Continuous fun g ↦ l ((ρ.tprod ρ) (f g) x) := by
    have h := ((hl.tprod hl).continuous_apply l x).comp hcont
    exact h
  have h2b (l : Dual E (Dual E V ⊗[E] Dual E V)) (x) :
      Continuous fun g ↦ l ((ρ.dual.tprod ρ.dual) (f g) x) := by
    have h := ((hl.dual.tprod hl.dual).continuous_apply l x).comp hcont
    exact h
  have hres := inertia_roots_rank (A := Γ(C, c.W)) (k := C.functionField) («Ω» := Ω)
    (G := (WU).carrier) (V := V) (hh := hh) c.ideal c.point hm
    (sectionsStructHom (k₀ := K) hW) h2' ((C ↘ pt K).residueCard z.val)
    σ hζ ((BD).residueFrobenius z) ((BD).inertia z) f hf hI hc ρ h0 h1 h2b v hv hne a ha
  exact hres

end Geometry
section Bounds

variable {K : Type} [Field K] [Finite K] [Fact (ringChar K ≠ 2)]
  {C U : Scheme.{0}} [C.Over (pt K)] [U.Over (pt K)]
  [IsCurve (C ↘ pt K)] [GeometricallyConnected (C ↘ pt K)]
  [SmoothOfRelativeDimension 1 (C ↘ pt K)] [IsCurve (U ↘ pt K)]
  (j : U ⟶ C) [IsOpenImmersion j] [QuasiCompact j] [Nonempty U] [j.IsOver (pt K)]
  {W : WeilGroup (U ↘ pt K)} {W' : WeilGroup (C ↘ pt K)} (D : BoundaryDatum j W W')
  (ι : E →+* ℂ)

local notation "Sh" => ObjectProperty.FullSubcategory (fun F : WeilSheaf K 2 U ↦ F.IsLisse)
local notation "Reps" => ObjectProperty.FullSubcategory (W.isLisseRep 2)

variable (e : ObjectProperty.FullSubcategory (fun F : WeilSheaf K 2 U ↦ F.IsLisse) ≌
    ObjectProperty.FullSubcategory (W.isLisseRep 2))
  (hst : ∀ (A : ObjectProperty.FullSubcategory (fun F : WeilSheaf K 2 U ↦ F.IsLisse))
      (x : U.finitePoints),
    ∃ f : (A.obj.stalk x).carrier ≃ₗ[E] (e.functor.obj A).obj.V,
      ∀ v, f ((A.obj.stalk x).frobenius v) =
        (e.functor.obj A).obj.ρ (W.frobenius x) (f v))
  (hbd : ∀ (A : ObjectProperty.FullSubcategory (fun F : WeilSheaf K 2 U ↦ F.IsLisse))
      (z : ↥((Set.range j.base)ᶜ)) (x : C.finitePoints), x.val = z.val →
    ∃ f : (((directImage j).obj A.obj).stalk x).carrier ≃ₗ[E]
        D.boundaryStalk 2 (e.functor.obj A).obj.ρ z,
      ∀ v, (f ((((directImage j).obj A.obj).stalk x).frobenius v) :
          (e.functor.obj A).obj.V) =
        (e.functor.obj A).obj.ρ (D.residueFrobenius z) (f v))

set_option Elab.async false in
include hst hbd in
private lemma shift_rep_rank (hj : Dense (Set.range j.base))
    (x : C.finitePoints) (hx : x.val ∉ Set.range j.base)
    {V : Type} [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    (ρ : Representation E W.carrier V) (hl : W.IsLisse 2 ρ) (w : ℝ)
    (hp : W.IsPunctuallyPure 2 ρ ι w) (a : E) (ha : a ≠ 0)
    (v : V) (hv : ∀ g ∈ D.inertia ⟨x.val, hx⟩, ρ g v = v) (hn : v ≠ 0)
    (he : ρ (D.residueFrobenius ⟨x.val, hx⟩) v = a • v)
    (hr : let z : ↥((Set.range j.base)ᶜ) := ⟨x.val, hx⟩
      ∀ {V : Type} [AddCommGroup V] [Module E V] [FiniteDimensional E V]
        (ρ : Representation E W.carrier V), W.IsLisse 2 ρ → ∀ v,
        (∀ g ∈ D.inertia z, ρ g v = v) → v ≠ 0 → ρ (D.residueFrobenius z) v = a • v →
        ∃ i : ℕ, i + finrank E (D.boundaryStalk 2 ρ z) ≤ finrank E V ∧
          let b := a ^ 2 * ((C ↘ pt K).residueCard x.val : E) ^ i
          (∃ y, (∀ g ∈ D.inertia z, (ρ.tprod ρ) g y = y) ∧ y ≠ 0 ∧
            (ρ.tprod ρ) (D.residueFrobenius z) y = b • y) ∧
          (∃ y, (∀ g ∈ D.inertia z, (ρ.dual.tprod ρ.dual) g y = y) ∧ y ≠ 0 ∧
            (ρ.dual.tprod ρ.dual) (D.residueFrobenius z)⁻¹ y = b • y)) :
    ∃ i : ℕ, i + finrank E (D.boundaryStalk 2 ρ ⟨x.val, hx⟩) ≤ finrank E V ∧
      ‖ι a‖ ^ 2 = ((C ↘ pt K).residueCard x.val : ℝ) ^ (w - i) := by
  let z : ↥((Set.range j.base)ᶜ) := ⟨x.val, hx⟩
  obtain ⟨i, hi, ⟨y, hy, hy', hby⟩, ⟨t, ht, ht', hbt⟩⟩ := hr ρ hl v hv hn he
  have hq : 0 < (C ↘ pt K).residueCard x.val := by
    have : Finite (C.residueField x.val) := C.mem_finitePoints.mp x.property
    rw [show (C ↘ pt K).residueCard x.val = C.pointNorm x.val from
      (Scheme.Hom.pointNorm_eq_pow_degreeOver _ x.property).symm]
    exact Nat.card_pos
  refine ⟨i, hi, norm_eq_shift ι _ hq w i a ha ?_ ?_⟩
  · exact tensor_bound j D ι e hst hbd hj x hx ρ hl hp _ y hy hy' hby
  · exact tensor_bound j D ι e hst hbd hj x hx (V := Dual E V) ρ.dual hl.dual
      (hp.dual ι) _ t ht ht'
      (reverse_eigen (V := Dual E V ⊗[E] Dual E V) (ρ.dual.tprod ρ.dual) (D.residueFrobenius z)
        (a ^ 2 * ((C ↘ pt K).residueCard x.val : E) ^ i) t ht' hbt)
omit [Fact (ringChar K ≠ 2)] [GeometricallyConnected (C ↘ pt K)]
  [SmoothOfRelativeDimension 1 (C ↘ pt K)] [QuasiCompact j] [j.IsOver (pt K)] in
private lemma transfer_boundary (z : ↥((Set.range j.base)ᶜ)) {V : Type} [AddCommGroup V]
    [Module E V] (ρ : Representation E W.carrier V) {X : FrobeniusModule.{1, 0} E}
    (f : X.carrier ≃ₗ[E] D.boundaryStalk 2 ρ z)
    (hf : ∀ u, (f (X.frobenius u)).val = ρ (D.residueFrobenius z) (f u))
    (a : E) (ha : X.frobeniusEnd.HasEigenvalue a) :
    ∃ v, (∀ g ∈ D.inertia z, ρ g v = v) ∧ v ≠ 0 ∧ ρ (D.residueFrobenius z) v = a • v := by
  obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
  have hv' : ∀ g ∈ D.inertia z, ρ g (f v) = f v :=
    fun g hg ↦ (f v).property ⟨g, hg⟩
  have hn : (f v).val ≠ 0 := fun he ↦ hv.2 (f.map_eq_zero_iff.mp (Subtype.ext he))
  have he : ρ (D.residueFrobenius z) (f v) = a • (f v).val := by
    rw [← hf]
    change (f (X.frobeniusEnd v)).val = _
    rw [hv.apply_eq_smul, map_smul]
    rfl
  exact ⟨_, hv', hn, he⟩

set_option Elab.async false in
include hst hbd in
private lemma weight_of_roots_rank (hj : Dense (Set.range j.base))
    (x : C.finitePoints) (hx : x.val ∉ Set.range j.base)
    (G : WeilSheaf K 2 U) (hl : G.IsLisse) (w : ℝ) (hw : G.IsPunctuallyPureOfWeight ι w)
    (a : E) (ha : (((directImage j).obj G).stalk x).frobeniusEnd.HasEigenvalue a)
    (hr : let z : ↥((Set.range j.base)ᶜ) := ⟨x.val, hx⟩
      ∀ {V : Type} [AddCommGroup V] [Module E V] [FiniteDimensional E V]
        (ρ : Representation E W.carrier V), W.IsLisse 2 ρ → ∀ v,
        (∀ g ∈ D.inertia z, ρ g v = v) → v ≠ 0 → ρ (D.residueFrobenius z) v = a • v →
        ∃ i : ℕ, i + finrank E (D.boundaryStalk 2 ρ z) ≤ finrank E V ∧
          let b := a ^ 2 * ((C ↘ pt K).residueCard x.val : E) ^ i
          (∃ y, (∀ g ∈ D.inertia z, (ρ.tprod ρ) g y = y) ∧ y ≠ 0 ∧
            (ρ.tprod ρ) (D.residueFrobenius z) y = b • y) ∧
          (∃ y, (∀ g ∈ D.inertia z, (ρ.dual.tprod ρ.dual) g y = y) ∧ y ≠ 0 ∧
            (ρ.dual.tprod ρ.dual) (D.residueFrobenius z)⁻¹ y = b • y)) :
    ∀ u : U.finitePoints, ∃ i : ℕ, i < finrank E (G.stalk u).carrier ∧
      i + finrank E (((directImage j).obj G).stalk x).carrier ≤ finrank E (G.stalk u).carrier ∧
      ‖ι a‖ ^ 2 = ((C ↘ pt K).residueCard x.val : ℝ) ^ (w - i) := by
  let z : ↥((Set.range j.base)ᶜ) := ⟨x.val, hx⟩
  let A : Sh := ⟨G, hl⟩
  let B := e.functor.obj A
  have := B.property.1
  obtain ⟨f, hf⟩ := hbd A z x rfl
  obtain ⟨v, hv', hn, he⟩ := transfer_boundary j D z B.obj.ρ f hf a ha
  have hρ := B.property.2
  have hp := pure_rep ι e hst A hw
  have h0 := FrobeniusModule.ne_zero_of_hasEigenvalue ha
  obtain ⟨i, hi, hwt⟩ :=
    shift_rep_rank j D ι e hst hbd hj x hx B.obj.ρ hρ w hp a h0 v hv' hn he hr
  intro u
  obtain ⟨g, -⟩ := hst A u
  have hrk : i + finrank E (((directImage j).obj G).stalk x).carrier ≤
      finrank E (G.stalk u).carrier := by
    rw [f.finrank_eq, g.finrank_eq]
    exact hi
  obtain ⟨y, hy⟩ := ha.exists_hasEigenvector
  have : Nontrivial (((directImage j).obj G).stalk x).carrier := ⟨y, 0, hy.2⟩
  exact ⟨i, Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right finrank_pos) hrk, hrk, hwt⟩

end Bounds

end Drop

section Curves

open Module CategoryTheory PreGaloisCategory Scheme Scheme.FiniteEtale WeilGroup WeilSheaf

variable {K : Type} [Field K] [Finite K] [Fact (ringChar K ≠ 2)] (ι : E →+* ℂ)

set_option Elab.async false in
set_option maxHeartbeats 220000 in
-- Instantiate the curve and its two fundamental groups.
/-- The drop is at most the codimension of the boundary stalk in the generic stalk. -/
theorem boundary_stalk_weight_drop_lt_rank {U C : Scheme.{0}} [U.Over (pt K)] [C.Over (pt K)]
    [SmoothOfRelativeDimension 1 (C ↘ pt K)] [GeometricallyConnected (C ↘ pt K)]
    [LocallyOfFiniteType (C ↘ pt K)] [IsSeparated (C ↘ pt K)] [QuasiCompact (C ↘ pt K)]
    (j : U ⟶ C) [IsOpenImmersion j] [QuasiCompact j] [j.IsOver (pt K)]
    (hj : Dense (Set.range j.base)) {G : WeilSheaf K 2 U} (hl : G.IsLisse)
    {w : ℝ} (hw : G.IsPunctuallyPureOfWeight ι w)
    (x : C.finitePoints) (hx : x.val ∉ Set.range j.base)
    (a : E) (ha : (((directImage j).obj G).stalk x).frobeniusEnd.HasEigenvalue a) :
    ∀ u : U.finitePoints, ∃ i : ℕ, i < finrank E (G.stalk u).carrier ∧
      i + finrank E (((directImage j).obj G).stalk x).carrier ≤ finrank E (G.stalk u).carrier ∧
      ‖ι a‖ ^ 2 = ((C ↘ pt K).residueCard x.val : ℝ) ^ (w - i) := by
  have : IsDominant j := ⟨hj⟩
  have : Smooth (C ↘ pt K) := SmoothOfRelativeDimension.smooth 1 _
  have : ConnectedSpace C := GeometricallyConnected.connectedSpace_of_subsingleton (C ↘ pt K)
  have : Nonempty U := j.denseRange.nonempty_iff.2 inferInstance
  have := LocallyOfFiniteType.isLocallyNoetherian (C ↘ pt K)
  have := IsRegular.of_smooth (C ↘ pt K)
  have : AlgebraicGeometry.IsIntegral C := IsRegular.isIntegral C
  have : IsCurve (C ↘ pt K) :=
    { krullDim_le_one := by
        exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension (C ↘ pt K) 1 }
  have hjp : j ≫ (C ↘ pt K) = U ↘ pt K := comp_over j _
  have : GeometricallyConnected (U ↘ pt K) := by
    rw [← hjp]
    have : GeometricallyIrreducible (C ↘ pt K) := .of_smooth_of_geometricallyConnected _
    have : Surjective (j ≫ (C ↘ pt K)) :=
      ⟨fun _ ↦ ⟨Nonempty.some inferInstance, Subsingleton.elim _ _⟩⟩
    infer_instance
  have : ConnectedSpace U := GeometricallyConnected.connectedSpace_of_subsingleton (U ↘ pt K)
  have : IsCurve (U ↘ pt K) := by
    rw [← hjp]
    have : SmoothOfRelativeDimension 1 (j ≫ (C ↘ pt K)) :=
      inferInstanceAs (SmoothOfRelativeDimension (0 + 1) _)
    exact { krullDim_le_one := by
              exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension
                (j ≫ (C ↘ pt K)) 1 }
  obtain ⟨sU⟩ := (U ↘ pt K).nonempty_algebraicClosure_point
  obtain ⟨GU, _, _⟩ := exists_isFundamentalGroup sU
  obtain ⟨GC, _, _⟩ := exists_isFundamentalGroup (sU ≫ j)
  let τ := Iso.refl (fiber (sU ≫ j))
  obtain ⟨e, hst, hbd⟩ :=
    exists_equivalence_isLisse_stalk_directImage_boundaryStalk_eq_invariants
      (l := 2) j sU GU τ GC
  refine weight_of_roots_rank j (boundaryDatum j sU GU hjp τ GC) ι e hst hbd hj x hx G hl w hw
    a ha ?_
  intro _ V _ _ _ ρ hρ v hv hn he
  exact local_roots_rank j sU GU τ GC ⟨x.val, hx⟩ ρ hρ v hv hn a he

end Curves
end Chain

open CategoryTheory Limits WeilSheaf

section Exact

variable {K : Type} [Field K] [Finite K] [Fact (ringChar K ≠ 2)]
  {X U : Scheme.{0}} [X.Over (pt K)] [U.Over (pt K)] [LocallyOfFiniteType (X ↘ pt K)]

local notation "roots" F:max x:max =>
  Polynomial.roots (LinearMap.charpoly (FrobeniusModule.frobeniusEnd (WeilSheaf.stalk F x)))

private lemma roots_add (x : X.finitePoints) {A B : WeilSheaf K 2 X} (i : A ⟶ B) [inst : Mono i] :
    roots B x = roots A x + roots (cokernel i) x := by
  let p := X ↘ pt K
  let s := p.geometricFiberPointOfFinitePoint x
  let d := p.degreeOver x.val
  have hs := p.geometricFiberPointOfFinitePoint_comp_geometricGaloisFrobenius_pow x
  let S := ShortComplex.mk i (cokernel.π i) (cokernel.condition i)
  have h : S.Exact := ShortComplex.exact_cokernel i
  have he := FrobeniusModule.charpoly_frobeniusEnd_eq_mul
    (M' := A.stalkAt s d hs) (M := B.stalkAt s d hs) (M'' := (cokernel i).stalkAt s d hs)
    (stalkAtMap s d hs i) (stalkAtMap s d hs (cokernel.π i))
    (stalkAtMap_frobenius s d hs i) (stalkAtMap_frobenius s d hs (cokernel.π i))
    (injective_stalkAtMap s d hs i) (surjective_stalkAtMap s d hs (cokernel.π i))
    (LinearMap.exact_iff.mpr (range_stalkAtMap_eq_ker h s d hs).symm)
  exact (congrArg Polynomial.roots he).trans (Polynomial.roots_mul
    (mul_ne_zero (LinearMap.charpoly_monic _).ne_zero (LinearMap.charpoly_monic _).ne_zero))

private lemma roots_mono (x : X.finitePoints) {A B : WeilSheaf K 2 X} (i : A ⟶ B) [inst : Mono i] :
    roots A x ≤ roots B x := by
  rw [roots_add x i]
  exact Multiset.le_add_right _ _

private lemma mono_desc_map {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] (T : C ⥤ D) [T.IsRightAdjoint] [T.PreservesZeroMorphisms]
    (S : ShortComplex C) (h : S.Exact) [Mono S.f] :
    Mono (cokernel.desc (S.map T).f (S.map T).g (S.map T).zero) :=
  (h.map_of_mono_of_preservesKernel T inferInstance inferInstance).mono_cokernelDesc

/-- Left exactness of ordinary direct image bounds every root multiplicity,
including the multiplicities of repeated roots. -/
theorem boundary_stalk_roots_le_add (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
    [j.IsOver (pt K)] [LocallyOfFiniteType (U ↘ pt K)] (x : X.finitePoints)
    {A B : WeilSheaf K 2 U} (i : A ⟶ B) [inst : Mono i] :
    roots ((directImage j).obj B) x ≤
      roots ((directImage j).obj A) x + roots ((directImage j).obj (cokernel i)) x := by
  let T := lowerStar (k₀ := K) (l := 2) j
  have : T.IsRightAdjoint := (upperStarLowerStarAdjunction j).isRightAdjoint
  let S := ShortComplex.mk i (cokernel.π i) (cokernel.condition i)
  have h : S.Exact := ShortComplex.exact_cokernel i
  have hm : Mono S.f := inferInstanceAs (Mono i)
  have hx := mono_desc_map T S h
  exact (roots_add x (T.map i)).le.trans
    (add_le_add le_rfl (roots_mono x
      (cokernel.desc (S.map T).f (S.map T).g (S.map T).zero) (inst := hx)))

end Exact

open WeilComplex
open Filter Topology FiniteField MellinSheaf MellinModTwoEuler NecklaceSealing
open QuadraticKummer LegendreSymPower

attribute [local instance] extensionFintype extensionDecidableEq
attribute [local instance 1100] CategoryTheory.instOverClass
attribute [local instance] gm_dense torus_smooth

variable {K : Type} [Field K] [Fintype K] [Fact (ringChar K ≠ 2)] (ι : E →+* ℂ)

local notation "q" => Fintype.card K
local notation "L" n:max => galoisExtension K n
local notation "G" => gmScheme K
local notation "π₀" => G ↘ pt K
local notation "one₀" => finitePointOfFieldPoint (gmBasePoint K 1)
local notation "SqRaw" => rawProduct K ι 2 0 0
local notation "H" i:max => Functor.obj (homologySheaf i) SqRaw
local notation "rk" i:max x:max =>
  Module.finrank E (FrobeniusModule.carrier (WeilSheaf.stalk (H i) x))

private lemma square_vanish (hq : q % 4 = 1) (i : ℤ) (hi : i ≠ 1) (hi' : i ≠ 2) :
    IsZero (H i) := by
  rcases lt_or_gt_of_ne hi with hl | hl
  · exact (rawProduct_lower_and_compact ι hq 2 0 0).1.1 i (by norm_num; omega)
  exact (isCurvePerverseLE_rawProduct ι hq 2 0 0).1 i (by norm_num; omega)

private lemma square_trace (hq : q % 4 = 1) (n : ℕ) (y : (π₀).fieldPoints (L n)) :
    (SqRaw).traceFunction n y = (H 2).traceFunction n y - (H 1).traceFunction n y := by
  have hs (i : ℤ) (hi : i ∉ ({1, 2} : Finset ℤ)) : IsZero (H i) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    exact square_vanish ι hq i hi.1 hi.2
  rw [WeilComplex.traceFunction_eq_sum _ _ hs]
  norm_num [show (2 : ℤ).negOnePow = 1 by decide, sub_eq_neg_add]

local notation "α₀" => (q : E)⁻¹ ^ 2

private lemma id_trace (hq : q % 4 = 1) {n : ℕ} (hn : n ≠ 0) :
    (SqRaw).traceFunction n (gmPoint K n 1) =
      1 - 2 * ((q : E)⁻¹) ^ n - 3 * α₀ ^ n := by
  have he := normLift_card hq hn
  have : Fact (ringChar (L n) ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four he⟩
  apply ι.injective
  refine (square_extension ι hn _ _ (ext_legendre ι hn) 1).trans ?_
  change trace ι (multConv (legendreKernel (L n) 2 ι)
    (multConv (legendreKernel (L n) 2 ι) (unitComplex (L n) 2))) 1 = _
  rw [trace_multConv, trace_multConv, trace_unitComplex, conv_delta]
  simp only [conv, one_mul, trace_legendreKernel_inv ι he, ← sq, sum_sq_trace_legendreKernel,
    ext_card hn, Nat.cast_pow, map_sub, map_mul, map_one, map_ofNat, map_pow, map_inv₀,
    map_natCast]
  have hq0 : (q : ℂ) ≠ 0 := by positivity
  rw [← pow_mul ((q : ℂ)⁻¹), mul_comm 2 n, pow_mul]
  simp only [inv_pow]
  field_simp

open scoped Classical in
/-- The negative coefficient at weight minus four forces three copies of the very
same eigenvalue in degree one, even before removing possible cancellations. -/
theorem convSquare_id_weight_negFour_ge_three (hq : q % 4 = 1) :
    3 ≤ ((WeilSheaf.stalk (H 1) one₀).frobeniusEnd.charpoly.roots).count α₀ := by
  let S := ((H 1).stalk one₀).frobeniusEnd.charpoly.roots
  let T := ((H 2).stalk one₀).frobeniusEnd.charpoly.roots
  let D : Multiset E := {(q : E)⁻¹} + {(q : E)⁻¹} + {α₀} + {α₀} + {α₀}
  have hp (n : ℕ) (hn : 0 < n) : LegendreIrred.powers (S + {1}) n =
      LegendreIrred.powers (T + D) n := by
    have ht := id_trace ι hq hn.ne'
    rw [square_trace ι hq, WeilSheaf.traceFunction_eq_trace, WeilSheaf.traceFunction_eq_trace,
      finitePoint_one, degree_one, Nat.div_one, LinearMap.trace_pow_eq_sum_pow_roots_charpoly,
      LinearMap.trace_pow_eq_sum_pow_roots_charpoly] at ht
    simp only [LegendreIrred.powers, S, T, D, Multiset.map_add, Multiset.sum_add,
      Multiset.map_singleton, Multiset.sum_singleton, one_pow]
    linear_combination -ht
  have hc := LegendreIrred.count_eq_of_powers hp (x := α₀) (by positivity)
  have hne : α₀ ≠ 1 := by
    intro hh
    rw [inv_pow, inv_eq_one] at hh
    have h : q ^ 2 = 1 := by exact_mod_cast hh
    have := Fintype.one_lt_card (α := K)
    nlinarith
  simp only [D, Multiset.count_add, Multiset.count_singleton, hne, ite_false, ite_true] at hc
  change 3 ≤ S.count α₀
  omega

/-! ## A full drop and geometric irreducibility -/

local notation "roots" F:max x:max =>
  Polynomial.roots (LinearMap.charpoly (FrobeniusModule.frobeniusEnd (WeilSheaf.stalk F x)))

section AtOne

variable {U : (gmScheme K).Opens} [QuasiCompact (Scheme.Opens.ι U)]
local notation "Bd" A:max => Functor.obj (WeilSheaf.directImage (k₀ := K) (l := 2) U.ι) A
local notation "BR" A:max => roots (Bd A) one₀
local notation "Sh" => WeilSheaf K 2 U.toScheme

private lemma drop_at_one (hd : Dense (U : Set (gmScheme K))) (hx : (one₀).val ∉ U)
    {A : Sh} (hl : A.IsLisse) {w : ℝ} (hp : A.IsPunctuallyPureOfWeight ι w)
    (u : U.toScheme.finitePoints) (h : α₀ ∈ BR A) :
    ∃ i : ℕ, w - i = -4 ∧ i < A.finrankStalk u ∧
      i + (Bd A).finrankStalk one₀ ≤ A.finrankStalk u := by
  let D : LisseOnDenseOpen K 2 := ⟨G, (gmOpen K).ι, _, isLisse_adicConstant K 2 _⟩
  have : GeometricallyConnected π₀ := D.geometricallyConnected
  obtain ⟨i, hi, hle, he⟩ := boundary_stalk_weight_drop_lt_rank ι U.ι
    (by rwa [Scheme.Opens.range_ι]) hl hp one₀ (by rwa [Scheme.Opens.range_ι]) α₀
    ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr
      (Polynomial.isRoot_of_mem_roots h)) u
  refine ⟨i, ?_, hi, hle⟩
  rw [Scheme.Hom.residueCard, degree_one, pow_one, Nat.card_eq_fintype_card, map_pow, map_inv₀,
    map_natCast, norm_pow, norm_inv, Complex.norm_natCast] at he
  have hq : (1 : ℝ) < q := by exact_mod_cast Fintype.one_lt_card
  apply (Real.strictMono_rpow_of_base_gt_one hq).injective
  dsimp only
  rw [← he, Real.rpow_neg (by positivity), Real.rpow_ofNat]
  ring

private lemma boundary_line {A : Sh} (hl : A.IsIrreducibleLisse)
    (hd : Dense (U : Set (gmScheme K))) (h : α₀ ∈ BR A) (hr : (Bd A).finrankStalk one₀ ≤ 1) :
    A.IsGeometricallyIrreducible := by
  have : IsDominant U.ι := ⟨by rwa [DenseRange, Scheme.Opens.range_ι]⟩
  let D : LisseOnDenseOpen K 2 := ⟨U, U.ι ≫ (gmOpen K).ι, A, hl.1⟩
  apply (FourierGeom.isGeometricallyIrreducible_iff_no_constantTwist (D := D) hl).mpr
  intro b e
  let M := (Bd A).stalk one₀
  have ha := (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr
    (Polynomial.isRoot_of_mem_roots h)
  obtain ⟨f⟩ := nonempty_equiv_stalk_of_iso
    ((WeilSheaf.directImage (k₀ := K) (l := 2) U.ι).mapIso e.symm ≪≫
      directImageConstantTwistIso U.ι A b) one₀
  obtain ⟨g⟩ := (Bd A).nonempty_equiv_stalk_constantTwist b one₀
  have hb := (f.trans g).symm.hasEigenvalue
    ((FrobeniusModule.hasEigenvalue_frobeniusEnd_rescale_iff (pow_ne_zero _ b.ne_zero) α₀).mpr ha)
  rw [degree_one, pow_one] at hb
  have hc : (b : E) * α₀ ∈ BR A :=
    (Polynomial.mem_roots M.frobeniusEnd.charpoly_monic.ne_zero).mpr
      ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mp hb)
  have hr' : (BR A).card = 1 := le_antisymm ((LinearMap.card_roots_charpoly _).le.trans hr)
    (Multiset.card_pos_iff_exists_mem.mpr ⟨_, h⟩)
  obtain ⟨a, he⟩ := Multiset.card_eq_one.mp hr'
  rw [he, Multiset.mem_singleton] at h hc
  exact Units.ext (mul_right_cancel₀ (by positivity : α₀ ≠ 0)
    (hc.trans (h.symm.trans (one_mul _).symm)))

/-- A rank-four pure piece which supplies the missing root is geometrically simple.
The proof works over the ground field because the identity is rational. -/
theorem convSquare_leading_geometricallyIrreducible
    (hd : Dense (U : Set (gmScheme K))) (hx : (one₀).val ∉ U)
    {A : Sh} (hl : A.IsLisse) (hp : A.IsPunctuallyPureOfWeight ι (-1))
    (u : U.toScheme.finitePoints) (hr : A.finrankStalk u ≤ 4) (h : α₀ ∈ BR A) :
    A.finrankStalk u = 4 ∧ A.IsGeometricallyIrreducible := by
  have force (F : Sh) (hf : F.IsLisse) (hw : F.IsPunctuallyPureOfWeight ι (-1))
      (he : α₀ ∈ BR F) :
      4 ≤ F.finrankStalk u ∧ 3 + (Bd F).finrankStalk one₀ ≤ F.finrankStalk u := by
    obtain ⟨i, hi, hlt, hle⟩ := drop_at_one ι hd hx hf hw u he
    have hi' : i = 3 := by exact_mod_cast (show (i : ℝ) = 3 by linarith)
    omega
  obtain ⟨ha, he⟩ := force A hl hp h
  refine ⟨le_antisymm hr ha, boundary_line ?_ hd h (by omega)⟩
  have : IsDominant U.ι := ⟨by rwa [DenseRange, Scheme.Opens.range_ι]⟩
  let D : LisseOnDenseOpen K 2 := ⟨U, U.ι ≫ (gmOpen K).ι, A, hl⟩
  have : IrreducibleSpace (U.toScheme ↘ pt K).geometricFiber :=
    D.irreducibleSpace_geometricFiber
  refine ⟨hl, fun hz ↦ ?_, fun F i hi hf ↦ ?_⟩
  · have := subsingleton_stalk_of_isZero hz u
    exact absurd (Module.finrank_zero_of_subsingleton (R := E) (M := (A.stalk u).carrier))
      (ne_of_gt (lt_of_lt_of_le (by decide) ha))
  by_cases hz : IsZero F
  · exact Or.inl hz
  right
  have hq := hf.cokernel hl i
  by_contra hn
  have hq' : ¬ IsZero (cokernel i) := by
    intro hzero
    have := Preadditive.epi_of_isZero_cokernel i hzero
    have := abelian_balanced (A := Sh)
    exact hn (isIso_of_mono_of_epi i)
  rcases Multiset.mem_add.mp (Multiset.mem_of_le (boundary_stalk_roots_le_add U.ι one₀ i) h)
    with h₁ | h₂
  · exact (finrankStalk_lt_of_mono i u (hq.nontrivial_stalk hq' u)).not_ge
      (hr.trans (force F hf (hp.of_mono i) h₁).1)
  exact (finrankStalk_cokernel_lt i u (hf.nontrivial_stalk hz u)).not_ge
    (hr.trans (force _ hq (hp.of_epi (cokernel.π i)) h₂).1)

end AtOne

/-! ## Multiplicities on a lisse open -/

section Filtration

section Counts

omit [Fintype K]
variable [Finite K]

/-- Number of Frobenius roots of a specified real weight, counted with multiplicity. -/
def stalkWeightMultiplicity {X : Scheme.{0}} [X.Over (pt K)]
    (A : WeilSheaf K 2 X) (u : X.finitePoints) (w : ℝ) : ℕ :=
  ((roots A u).filter fun a ↦ ‖ι a‖ = ((X ↘ pt K).residueCard u.val : ℝ) ^ (w / 2)).card

/-- The expected ranks in degree one, in the normalization of the signed kernel. -/
def convSquareWeightRank (w : ℝ) : ℕ :=
  if w = -1 then 4 else if w = -2 ∨ w = -4 then 2 else 0

variable {U : (gmScheme K).Opens} [QuasiCompact (Scheme.Opens.ι U)]
local notation "Sh" => WeilSheaf K 2 U.toScheme
local notation "Bd" A:max => Functor.obj (WeilSheaf.directImage (k₀ := K) (l := 2) U.ι) A
local notation "BR" A:max => roots (Bd A) one₀
local notation "J" A:max =>
  values ι (Functor.obj (WeilSheaf.extensionByZero (k₀ := K) (l := 2) U.ι) A)
local notation "N" => stalkWeightMultiplicity ι

omit [QuasiCompact (Scheme.Opens.ι U)] in
private lemma multiplicity_pure {A : Sh} (u : U.toScheme.finitePoints)
    {v : ℝ} (hp : A.IsPunctuallyPureOfWeight ι v) :
    N A u v = A.finrankStalk u := by
  unfold stalkWeightMultiplicity
  rw [Multiset.filter_eq_self.mpr, LinearMap.card_roots_charpoly]
  exact fun a ha ↦ hp u a ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr
    (Polynomial.isRoot_of_mem_roots ha))

omit [QuasiCompact (Scheme.Opens.ι U)] in
private lemma multiplicity_add {A F : Sh} (i : A ⟶ F) [Mono i] (u : U.toScheme.finitePoints)
    (w : ℝ) : N F u w = N A u w + N (cokernel i) u w := by
  simp only [stalkWeightMultiplicity, roots_add u i, Multiset.filter_add, Multiset.card_add]

private lemma open_values_add {A F : Sh} (i : A ⟶ F) [Mono i] :
    J F = J A + J (cokernel i) := by
  funext n y
  by_cases h : y ∈ Set.range (U.ι.mapFieldPoints (L n))
  · obtain ⟨z, rfl⟩ := h
    simp only [values, Pi.add_apply, traceFunction_extensionByZero_mapFieldPoints]
    exact congrFun (congrFun (values_add ι i) n) z
  rw [Scheme.Hom.mem_range_mapFieldPoints_iff_of_isOpenImmersion] at h
  simp only [values, Pi.add_apply, traceFunction_extensionByZero_of_notMem U.ι _ _ _ h,
    map_zero, add_zero]

private lemma small_lower {A : Sh} (ha : A.HasWeightsAtMost ι (-2)) :
    smallEnergy (J A) := by
  have hpos : 0 < Nat.card K := Nat.card_pos
  obtain ⟨C, -, hc⟩ := energy_bound ι _ (WeilSheaf.HasWeightsAtMost.extensionByZero U.ι ha)
  refine ⟨C, fun n hn ↦ ?_⟩
  have h := hc n (Nat.one_le_iff_ne_zero.mpr hn)
  rw [show (-2 + 1 : ℝ) = -1 by norm_num, mul_neg_one, Real.rpow_neg (by positivity),
    Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm] at h
  exact h

private lemma pure_alternatives (hd : Dense (U : Set (gmScheme K))) (u : U.toScheme.finitePoints)
    {A : Sh} (hl : A.IsLisse) {w : ℝ} (hp : A.IsPunctuallyPureOfWeight ι w)
    (hb : ∀ v, N A u v ≤ convSquareWeightRank v) :
    A.HasWeightsAtMost ι (-2) ∨ w = -1 ∧ 0 < N A u (-1) := by
  by_cases hz : IsZero A
  · exact .inl (isPunctuallyPureOfWeight_of_isZero hz (-2)).hasWeightsAtMost
  have : IsDominant U.ι := ⟨by rwa [DenseRange, Scheme.Opens.range_ι]⟩
  let D : LisseOnDenseOpen K 2 := ⟨U, U.ι ≫ (gmOpen K).ι, A, hl⟩
  have : IrreducibleSpace (U.toScheme ↘ pt K).geometricFiber :=
    D.irreducibleSpace_geometricFiber
  have := hl.nontrivial_stalk hz u
  have hn : 0 < N A u w := by rw [multiplicity_pure ι u hp]; exact Module.finrank_pos
  have h := hn.trans_le (hb w)
  by_cases he : w = -1
  · exact .inr ⟨he, he ▸ hn⟩
  simp only [convSquareWeightRank, he, ite_false] at h
  split at h
  · exact .inl (hp.hasWeightsAtMost.mono (by rcases ‹w = -2 ∨ w = -4› with rfl | rfl <;>
      norm_num))
  omega

private lemma no_leading (hd : Dense (U : Set (gmScheme K))) (u : U.toScheme.finitePoints)
    {F : Sh} (hf : (isLissePunctuallyPure ι).filtrationClosure F)
    (hb : ∀ w, N F u w ≤ convSquareWeightRank w) (hz : N F u (-1) = 0) :
    smallEnergy (J F) := by
  induction hf with
  | of_isZero h =>
    exact small_lower ι (isPunctuallyPureOfWeight_of_isZero h (-2)).hasWeightsAtMost
  | @of_mono A F i hm _ hi ih =>
    obtain ⟨hl, w, hp⟩ := hi
    simp only [multiplicity_add ι i] at hb hz
    rw [open_values_add ι i]
    refine small_add (ih (fun v ↦ (Nat.le_add_right _ _).trans (hb v)) (by omega)) ?_
    rcases pure_alternatives ι hd u hl hp
        (fun v ↦ (Nat.le_add_left _ _).trans (hb v)) with h | h
    · exact small_lower ι h
    exact (h.2.not_ge ((Nat.le_add_left _ _).trans hz.le)).elim

end Counts

variable {U : (gmScheme K).Opens} [QuasiCompact (Scheme.Opens.ι U)]
local notation "Sh" => WeilSheaf K 2 U.toScheme
local notation "Bd" A:max => Functor.obj (WeilSheaf.directImage (k₀ := K) (l := 2) U.ι) A
local notation "BR" A:max => roots (Bd A) one₀
local notation "J" A:max =>
  values ι (Functor.obj (WeilSheaf.extensionByZero (k₀ := K) (l := 2) U.ι) A)
local notation "N" => stalkWeightMultiplicity ι

open Classical in
private lemma pure_excess (hd : Dense (U : Set (gmScheme K))) (hx : (one₀).val ∉ U)
    (u : U.toScheme.finitePoints) {A : Sh} (hl : A.IsLisse)
    {w : ℝ} (hp : A.IsPunctuallyPureOfWeight ι w)
    (hb : ∀ v, N A u v ≤ convSquareWeightRank v)
    (he : N A u (-4) < (BR A).count α₀) :
    w = -1 ∧ N A u (-1) = 4 ∧ A.IsGeometricallyIrreducible := by
  have ha := Multiset.count_pos.mp ((Nat.zero_le _).trans_lt he)
  obtain ⟨i, hi, hlt, hr⟩ := drop_at_one ι hd hx hl hp u ha
  have hw := hb w
  rw [multiplicity_pure ι u hp] at hw
  have he' : w ≠ -4 := by
    rintro rfl
    have hle := Multiset.count_le_card α₀ (BR A)
    rw [LinearMap.card_roots_charpoly] at hle
    rw [multiplicity_pure ι u hp] at he
    exact (he.not_ge (hle.trans ((Nat.le_add_left _ _).trans hr)))
  have h : w = -1 := by
    unfold convSquareWeightRank at hw
    split at hw
    · assumption
    split at hw
    · have h₂ : w = -2 := (show w = -2 ∨ w = -4 from by assumption).resolve_right he'
      have : i = 2 := by exact_mod_cast (show (i : ℝ) = 2 by linarith)
      omega
    omega
  subst w
  norm_num [convSquareWeightRank] at hw
  rw [multiplicity_pure ι u hp]
  exact ⟨rfl, convSquare_leading_geometricallyIrreducible ι hd hx hl hp u hw ha⟩

open Classical in
private lemma extract_leading (hd : Dense (U : Set (gmScheme K))) (hx : (one₀).val ∉ U)
    (u : U.toScheme.finitePoints) {F : Sh} (hf : (isLissePunctuallyPure ι).filtrationClosure F)
    (hb : ∀ w, N F u w ≤ convSquareWeightRank w)
    (he : N F u (-4) < (BR F).count α₀) :
    N F u (-1) = 4 ∧ ∃ A : Sh, A.IsGeometricallyIrreducible ∧
      A.IsPunctuallyPureOfWeight ι (-1) ∧ A.finrankStalk u = 4 ∧ smallEnergy (J F - J A) := by
  induction hf with
  | of_isZero hz =>
    have hz' := (WeilSheaf.directImage (k₀ := K) (l := 2) U.ι).map_isZero hz
    have h := Multiset.count_pos.mp ((Nat.zero_le _).trans_lt he)
    exact (not_hasEigenvalue_stalk_of_isZero hz' one₀ _
      ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr
        (Polynomial.isRoot_of_mem_roots h))).elim
  | @of_mono T F i hm ht hi ih =>
    obtain ⟨hl, w, hp⟩ := hi
    simp only [multiplicity_add ι i] at hb he ⊢
    have ha := Multiset.le_iff_count.mp (boundary_stalk_roots_le_add U.ι one₀ i) α₀
    rw [Multiset.count_add] at ha
    have ht' (v) := (Nat.le_add_right _ _).trans (hb v)
    have hc' (v) := (Nat.le_add_left _ _).trans (hb v)
    have h₁ := hb (-1)
    norm_num [convSquareWeightRank] at h₁
    rw [open_values_add ι i]
    rcases lt_or_ge (N T u (-4)) ((BR T).count α₀) with h | h
    · obtain ⟨hr, A, hg, hw, hr', hs⟩ := ih ht' h
      refine ⟨by omega, A, hg, hw, hr', ?_⟩
      rw [add_sub_right_comm]
      apply small_add hs
      rcases pure_alternatives ι hd u hl hp hc' with h | h
      · exact small_lower ι h
      rw [hr] at h₁
      exact (h.2.not_ge (Nat.le_of_add_le_add_left (h₁.trans_eq (Nat.add_zero _).symm))).elim
    have h' : N (cokernel i) u (-4) < (BR (cokernel i)).count α₀ :=
      lt_of_add_lt_add_left ((he.trans_le ha).trans_le (Nat.add_le_add_right h _))
    obtain ⟨hw, hr, hg⟩ := pure_excess ι hd hx u hl hp hc' h'
    refine ⟨h₁.antisymm (hr.ge.trans (Nat.le_add_left _ _)), cokernel i, hg, hw ▸ hp,
      (multiplicity_pure ι u (show (cokernel i).IsPunctuallyPureOfWeight ι (-1) by
        exact hw ▸ hp)).symm.trans hr, ?_⟩
    have h₀ := Nat.eq_zero_of_le_zero (Nat.le_of_add_le_add_right
      (h₁.trans_eq (hr.symm.trans (Nat.zero_add _).symm)))
    have hcancel : J T + J (cokernel i) - J (cokernel i) = J T := add_sub_cancel_right _ _
    rw [hcancel]
    exact no_leading ι hd u ht ht' h₀

end Filtration

/-! ## Specialization of the square -/

section Specialization

variable {U : (gmScheme K).Opens} [QuasiCompact (Scheme.Opens.ι U)]

omit [Fintype K] in
private lemma clean_dense_mono [Finite K] (F : WeilSheaf K 2 G) (hf : Clean F)
    (hd : Dense (U : Set (gmScheme K))) :
    ∃ f : F ⟶ (WeilSheaf.directImage U.ι).obj ((WeilSheaf.upperStar U.ι).obj F),
      Mono f := by
  have : IsDominant U.ι := ⟨by rwa [DenseRange, Scheme.Opens.range_ι]⟩
  let adj := upperStarLowerStarAdjunction (k₀ := K) (l := 2) U.ι
  let f := adj.unit.app F
  have : Mono ((WeilSheaf.upperStar U.ι).map f) := mono_unit_map adj F
  have : Mono f := Preadditive.mono_of_isZero_kernel _ (hf _ (kernel.ι f) inferInstance
    (support_finite_of_isZero_upperStar_of_dense U.ι U.ι.denseRange _
      ((isZero_kernel_of_mono _).of_iso (PreservesKernel.iso (WeilSheaf.upperStar U.ι) f))))
  exact ⟨f, inferInstance⟩

private lemma square_mono (hq : q % 4 = 1) (hd : Dense (U : Set (gmScheme K))) :
    ∃ f : H 1 ⟶ (WeilSheaf.directImage U.ι).obj ((WeilSheaf.upperStar U.ι).obj (H 1)),
      Mono f :=
  clean_dense_mono (H 1) (rawProduct_lower_and_compact ι hq 2 0 0).1.2 hd

open Classical in
/-- The identity multiplicity survives passage to any dense open. -/
theorem convSquare_boundary_weight_negFour_ge_three (hq : q % 4 = 1)
    (hd : Dense (U : Set (gmScheme K))) :
    3 ≤ (roots ((WeilSheaf.directImage U.ι).obj
      ((WeilSheaf.upperStar U.ι).obj (H 1))) one₀).count α₀ := by
  obtain ⟨f, hm⟩ := square_mono ι hq hd
  exact (convSquare_id_weight_negFour_ge_three ι hq).trans
    (Multiset.le_iff_count.mp (roots_mono one₀ f) _)

end Specialization

section Transport

omit [Fintype K]
variable [Finite K] {U : (gmScheme K).Opens} [QuasiCompact (Scheme.Opens.ι U)]
local notation "Sh" => WeilSheaf K 2 U.toScheme
local notation "Bd" A:max => Functor.obj (WeilSheaf.directImage (k₀ := K) (l := 2) U.ι) A

private lemma extend_weights (hd : Dense (U : Set (gmScheme K))) (x : (G).finitePoints)
    (hx : x.val ∉ U) (u : U.toScheme.finitePoints)
    {A : Sh} (hl : A.IsLisse) {v : ℝ} (hp : A.IsPunctuallyPureOfWeight ι v) :
    (Bd A).finrankStalk x ≤ A.finrankStalk u ∧
      ((Bd A).finrankStalk x = A.finrankStalk u →
        ((Bd A).stalk x).IsPureOfWeight ι ((π₀).residueCard x.val) v) := by
  let D : LisseOnDenseOpen K 2 := ⟨G, (gmOpen K).ι, _, isLisse_adicConstant K 2 _⟩
  have : GeometricallyConnected π₀ := D.geometricallyConnected
  have h (a) (ha : ((Bd A).stalk x).frobeniusEnd.HasEigenvalue a) :=
    boundary_stalk_weight_drop_lt_rank ι U.ι (by rwa [Scheme.Opens.range_ι]) hl hp x
      (by rwa [Scheme.Opens.range_ι]) a ha u
  constructor
  · by_cases hz : (Bd A).finrankStalk x = 0
    · exact hz.le.trans (Nat.zero_le _)
    have := Module.finrank_pos_iff.mp (Nat.pos_of_ne_zero hz)
    obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue ((Bd A).stalk x).frobeniusEnd
    obtain ⟨i, -, hi, -⟩ := h a ha
    exact (Nat.le_add_left _ _).trans hi
  intro he a ha
  obtain ⟨i, -, hi, hw⟩ := h a ha
  unfold finrankStalk at he
  have : i = 0 := by omega
  rw [this, Nat.cast_zero, sub_zero] at hw
  apply (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp
  rw [hw, ← Real.rpow_mul_natCast (by positivity)]
  norm_num

private lemma pure_count {M : FrobeniusModule.{1} E} {Q : ℕ} {v : ℝ}
    (hq : (1 : ℝ) < Q) (hp : M.IsPureOfWeight ι Q v) (w : ℝ) :
    (M.frobeniusEnd.charpoly.roots.filter
      (fun a ↦ ‖ι a‖ = (Q : ℝ) ^ (w / 2))).card =
        if v = w then Module.finrank E M.carrier else 0 := by
  have hv (a) (ha : a ∈ M.frobeniusEnd.charpoly.roots) := hp a
    ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr (Polynomial.isRoot_of_mem_roots ha))
  split
  · subst w
    rw [Multiset.filter_eq_self.mpr hv, LinearMap.card_roots_charpoly]
  rename_i hn
  rw [Multiset.filter_eq_nil.mpr, Multiset.card_zero]
  intro a ha he
  have := (Real.strictMono_rpow_of_base_gt_one hq).injective ((hv a ha).symm.trans he)
  exact hn (by linarith)

private lemma rank_sandwich {a b c d e f : ℕ}
    (h : a ≤ b + c) (h₁ : b ≤ d) (h₂ : c ≤ e) (h₃ : f = d + e) :
    a ≤ f ∧ (a = f → b + c ≤ a ∧ b = d ∧ c = e) := by omega

private lemma full_specialization (hd : Dense (U : Set (gmScheme K))) (x : (G).finitePoints)
    (hx : x.val ∉ U) (u : U.toScheme.finitePoints)
    {F : Sh} (hf : (isLissePunctuallyPure ι).filtrationClosure F) :
    (Bd F).finrankStalk x ≤ F.finrankStalk u ∧
      ((Bd F).finrankStalk x = F.finrankStalk u →
        ∀ w, stalkWeightMultiplicity ι (Bd F) x w = stalkWeightMultiplicity ι F u w) := by
  induction hf with
  | @of_isZero F hz =>
    have hz' := (WeilSheaf.directImage (k₀ := K) (l := 2) U.ι).map_isZero hz
    have h₁ := subsingleton_stalk_of_isZero hz u
    have h₂ := subsingleton_stalk_of_isZero hz' x
    have hz₁ : roots F u = 0 := Multiset.card_eq_zero.mp
      ((LinearMap.card_roots_charpoly _).trans Module.finrank_zero_of_subsingleton)
    have hz₂ : roots (Bd F) x = 0 := Multiset.card_eq_zero.mp
      ((LinearMap.card_roots_charpoly _).trans Module.finrank_zero_of_subsingleton)
    simp [finrankStalk, stalkWeightMultiplicity, hz₁, hz₂, Module.finrank_zero_of_subsingleton]
  | @of_mono A F i hm _ hi ih =>
    obtain ⟨hl, v, hp⟩ := hi
    obtain ⟨hc, hv⟩ := extend_weights ι hd x hx u hl hp
    have he := boundary_stalk_roots_le_add U.ι x i
    have ha := Multiset.card_le_card he
    rw [Multiset.card_add, LinearMap.card_roots_charpoly, LinearMap.card_roots_charpoly,
      LinearMap.card_roots_charpoly] at ha
    have hr := congrArg Multiset.card (roots_add u i)
    rw [Multiset.card_add, LinearMap.card_roots_charpoly, LinearMap.card_roots_charpoly,
      LinearMap.card_roots_charpoly] at hr
    obtain ⟨hle, hh⟩ := rank_sandwich ha ih.1 hc hr
    refine ⟨hle, fun h w ↦ ?_⟩
    obtain ⟨he₁, he₂, he₃⟩ := hh h
    have he' := Multiset.eq_of_le_of_card_le he (by
      rw [Multiset.card_add, LinearMap.card_roots_charpoly, LinearMap.card_roots_charpoly,
        LinearMap.card_roots_charpoly]
      exact he₁)
    have hb : stalkWeightMultiplicity ι (Bd (cokernel i)) x w =
        stalkWeightMultiplicity ι (cokernel i) u w := by
      have hv' := pure_count ι (by exact_mod_cast WeilSheaf.one_lt_residueCard x) (hv he₃) w
      have hp' := pure_count ι (by exact_mod_cast WeilSheaf.one_lt_residueCard u) (hp u) w
      exact hv'.trans ((congrArg (fun r : ℕ ↦ if v = w then r else 0) he₃).trans hp'.symm)
    refine Eq.trans ?_ ((congrArg₂ Nat.add (ih.2 he₂ w) hb).trans
      (multiplicity_add ι i u w).symm)
    unfold stalkWeightMultiplicity
    rw [he', Multiset.filter_add, Multiset.card_add]
    rfl

end Transport

/-! ## Rank and moment calculations

The rank, Plancherel and Schur calculations here follow
`MellinFourthMomentSealPush` and keep the two modules independently checkable.
-/

/-- Specialization bounds every stalk, even where degree two might contribute. -/
private theorem rawProduct_square_rank_le (hq : q % 4 = 1) (y : (G).finitePoints) :
    rk 1 y ≤ 8 := by
  have : IsNoetherian G := isNoetherian_of_locallyOfFiniteType π₀
  obtain ⟨U, hd, hl⟩ := exists_dense_isLisse_upperStar (H 1)
  have : IsDominant U.ι := ⟨by rwa [DenseRange, Scheme.Opens.range_ι]⟩
  have hu := isCurvePerverseLE_rawProduct ι hq 2 0 0
  obtain ⟨a, ha⟩ := away U hd _ (hu.2.insert one₀)
  rw [Set.mem_insert_iff, not_or] at ha
  have he := (rawProduct_lower_and_compact ι hq 2 0 0).1
  refine (rank_at_open U.ι (H 1) he.2 hl a y).trans_eq
    (rank_closed ι 2 0 0 _ ha.1 ?_)
  intro i hi
  by_cases h : i = 2
  · subst i
    exact not_nontrivial_iff_subsingleton.mp ha.2
  exact subsingleton_stalk_of_isZero (square_vanish ι hq i hi h) _

/-- At each closed point away from one the two stalk dimensions differ by eight. -/
private lemma square_euler (hq : q % 4 = 1) (y : (G).finitePoints) (hy : y ≠ one₀) :
    (rk 2 y : ℤ) - rk 1 y = -8 := by
  let d := (π₀).degreeOver y.val
  have hd : d ≠ 0 := (π₀).degreeOver_ne_zero y.property
  obtain ⟨z, hz⟩ := (π₀).exists_fieldPoints_base_eq_of_degreeOver_dvd hd y.property dvd_rfl
  let x := gmPointsEquiv K (L d) z
  have hx : finitePointOfFieldPoint (gmPoint K d x) = y := by
    rw [show gmPoint K d x = z from (gmPointsEquiv K _).symm_apply_apply _]
    exact Subtype.ext hz
  have hx' : x ≠ 1 := by
    intro he
    apply hy
    rw [← hx, he, ← finitePoint_lift (1 : Kˣ) d]
    simp [liftUnit]
  have : Fact (ringChar (L d) ≠ 2) := ⟨by rw [← Algebra.ringChar_eq K]; exact Fact.out⟩
  have s (i : ℤ) := Series.trace (R := ⊤) ((H i).stalk y) (fun _ _ ↦ trivial)
  obtain ⟨ht, h₀⟩ := series_at (rawProduct (L d) ι 2 0 0) x
  have h := ((s 2).add ((s 1).scale (-1))).dilate 2 |>.eq_zero (ht.dilate 2) <| by
    intro i hi
    let r := 2 * i
    have hr : r ≠ 0 := mul_ne_zero (by decide) hi
    obtain ⟨e, he⟩ := extension_equiv (k := K) hd r hr
    let v := (Units.mapEquiv e.toMulEquiv).symm (liftUnit r x)
    have hv := gm_point_tower x e he
    rw [hx] at hv
    have hp := tower_raw ι hd hr (even_two_mul i) e 2 0 0 v
    rw [show Units.mapEquiv e.toMulEquiv v = liftUnit r x from
      (Units.mapEquiv e.toMulEquiv).apply_symm_apply _] at hp
    rw [← hp, extFn, square_trace ι hq, WeilSheaf.traceFunction_eq_trace,
      WeilSheaf.traceFunction_eq_trace, hv, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd),
      neg_one_mul, sub_eq_add_neg]
  rw [mul_zero, h₀, stalkEulerAt_rawProduct_of_ne_one ι 2 0 0 hx', pow_zero, pow_zero,
    LinearMap.trace_one, LinearMap.trace_one, neg_one_mul, ← sub_eq_add_neg] at h
  norm_num at h
  exact_mod_cast h

/-- The full convolution has rank eight in degree one off the identity.
This includes its lower weights. -/
theorem convSquare_stalk_off_one (hq : q % 4 = 1) (y : (G).finitePoints)
    (hy : y ≠ one₀) :
    rk 1 y = 8 ∧ ∀ i : ℤ, i ≠ 1 → Subsingleton (((H i).stalk y).carrier) := by
  have he := square_euler ι hq y hy
  have hb := rawProduct_square_rank_le ι hq y
  refine ⟨by omega, fun i hi ↦ ?_⟩
  by_cases ht : i = 2
  · subst i
    exact Module.finrank_zero_iff.mp (by omega : rk 2 y = 0)
  exact subsingleton_stalk_of_isZero (square_vanish ι hq i hi ht) _

/-! ## Plancherel and the identity contribution -/

open Finset (sum_congr univ sum_erase_add mem_univ mem_erase sum_sub_distrib sum_le_sum
  mul_sum sum_add_distrib)

private def squareValues (n : ℕ) (x : (L n)ˣ) : ℂ :=
  ι ((SqRaw).traceFunction n (gmPoint K n x))

private lemma square_transform (hq : q % 4 = 1) {n : ℕ} (hn : n ≠ 0)
    (η : MulChar (L n) ℂ) :
    mellinTransform (squareValues (K := K) ι n) η =
      (((mellinSignedSum (L n) (normLift_card hq hn) η).re ^ 2 : ℝ) : ℂ) := by
  have hf := normLift_card hq hn
  have : Fact (ringChar (L n) ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hf⟩
  have he : squareValues (K := K) ι n = trace ι (rawProduct (L n) ι 2 0 0) :=
    funext (square_extension ι hn _ _ (ext_legendre ι hn))
  rw [he, mellinTransform_rawProduct, mellinTransform_phasePower ι η hf,
    Complex.ofReal_pow, Complex.conj_eq_iff_re.mp (mellinSignedSum_real_of_quad hf η),
    show twistedMellin ι η = mellinSignedSum (L n) hf η from
      (mellinSignedSum_eq_traceFunction ι hf η).symm]
  simp

private def momentTest (m : ℕ) : Test := fun x _ ↦ x ^ m

private lemma square_at_one (hq : q % 4 = 1) {n : ℕ} (hn : n ≠ 0) :
    squareValues (K := K) ι n 1 = (tower hq n (momentTest 2) : ℂ) := by
  classical
  let := Fintype.ofFinite (MulChar (L n) ℂ)
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr
    (Fintype.card_pos (α := MulChar (L n) ℂ)).ne' : (Fintype.card (MulChar (L n) ℂ) : ℂ) ≠ 0)
  rw [← sum_mellinTransform, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
    tower, dite_eq_right hn, card_chars, total_test, Complex.ofReal_sum]
  exact sum_congr rfl fun η _ ↦ square_transform ι hq hn η

private lemma square_energy (hq : q % 4 = 1) {n : ℕ} (hn : n ≠ 0) :
    ∑ x, ‖squareValues (K := K) ι n x‖ ^ 2 = tower hq n (momentTest 4) := by
  classical
  let := Fintype.ofFinite (MulChar (L n) ℂ)
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr
    (Fintype.card_pos (α := MulChar (L n) ℂ)).ne' : (Fintype.card (MulChar (L n) ℂ) : ℝ) ≠ 0)
  rw [← parseval, tower, dite_eq_right hn, card_chars, total_test]
  refine sum_congr rfl fun η _ ↦ ?_
  rw [square_transform ι hq hn, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← pow_mul]
  rfl

include ι in
private lemma second_limit (hq : q % 4 = 1) :
    Tendsto (fun n ↦ tower hq n (momentTest 2)) atTop (𝓝 1) := by
  have he : momentTest 2 = leftU 2 + 1 := by
    ext x y
    simp only [momentTest, leftU, Pi.add_apply, Pi.one_apply, (u_values x).2.1, sub_add_cancel]
  have ht := axis_tendsto ι hq 1 le_rfl
  rw [(axisInt_low ι hq).2, Int.cast_zero] at ht
  simp only [he, map_add, tower_one]
  simpa using ht.add_const 1

private lemma fourth_limit (hq : q % 4 = 1) :
    Tendsto (fun n ↦ tower hq n (momentTest 4)) atTop
      (𝓝 (2 - (marginalSpectrum K ι 4 0 0 1 : ℝ))) := by
  have he : momentTest 4 = leftU 4 + (3 : ℝ) • momentTest 2 - 1 := by
    ext x y
    simp only [momentTest, leftU, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.one_apply, (u_values x).2.2.2]
    ring
  simp only [he, map_sub, map_add, map_smul, tower_one, smul_eq_mul]
  have ht := ((axis_tendsto ι hq 2 (by decide)).add
    ((second_limit ι hq).const_mul 3)).sub_const 1
  convert ht using 2
  simp only [axisInt, Int.cast_neg, show 2 * 2 = (4 : ℕ) by rfl]
  ring

/-- The geometric energy off the identity converges without averaging extension degrees. -/
private theorem tendsto_rawProduct_square_off_one (hq : q % 4 = 1) :
    Tendsto (fun n ↦ ∑ x ∈ univ.erase (1 : (L n)ˣ),
      ‖ι ((SqRaw).traceFunction n (gmPoint K n x))‖ ^ 2) atTop
        (𝓝 (1 - (marginalSpectrum K ι 4 0 0 1 : ℝ))) := by
  have ht := (fourth_limit ι hq).sub ((second_limit ι hq).pow 2)
  rw [show 2 - (marginalSpectrum K ι 4 0 0 1 : ℝ) - 1 ^ 2 =
    1 - (marginalSpectrum K ι 4 0 0 1 : ℝ) by ring] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [← square_energy ι hq hn.ne', ← sum_erase_add _ _ (mem_univ (1 : (L n)ˣ)),
    square_at_one ι hq hn.ne', Complex.norm_real, Real.norm_eq_abs, sq_abs, add_sub_cancel_right]
  rfl

private lemma square_weight : (H 1).HasWeightsAtMost ι (-1) := by
  have h := (mixed_rawProduct (K := K) ι 2 0 0 1).hasWeightsAtMost
  norm_num at h
  exact h

omit [Fintype K] in
private lemma point_ne_one [Finite K] {n : ℕ} (hn : n ≠ 0) (x : (L n)ˣ) (hx : x ≠ 1) :
    finitePointOfFieldPoint (gmPoint K n x) ≠ one₀ := by
  let := Fintype.ofFinite K
  intro he
  have ht : (unitComplex K 2).traceFunction n (gmPoint K n x) =
      (unitComplex K 2).traceFunction n (gmPoint K n 1) := by
    rw [WeilComplex.traceFunction, WeilComplex.traceFunction]
    apply finsum_congr
    intro i
    rw [WeilSheaf.traceFunction_eq_trace, WeilSheaf.traceFunction_eq_trace, he,
      finitePoint_one]
  rw [traceFunction_unitComplex K hn, traceFunction_unitComplex K hn, ite_eq_right hx,
    ite_eq_left rfl] at ht
  exact zero_ne_one ht

private lemma square_off_one (hq : q % 4 = 1) {n : ℕ} (hn : n ≠ 0) (x : (L n)ˣ)
    (hx : x ≠ 1) :
    (SqRaw).traceFunction n (gmPoint K n x) = -(H 1).traceFunction n (gmPoint K n x) := by
  have hy := point_ne_one hn x hx
  have := (convSquare_stalk_off_one ι hq _ hy).2 2 (by decide)
  rw [square_trace ι hq, WeilSheaf.traceFunction_eq_trace, LinearMap.trace_eq_zero_of_subsingleton,
    zero_sub]

private lemma middle_at_one_limit (hq : q % 4 = 1) :
    Tendsto (fun n ↦ ‖ι ((H 1).traceFunction n (gmPoint K n 1))‖) atTop (𝓝 0) := by
  have hq' : 1 < (Nat.card K : ℝ) := by exact_mod_cast Finite.one_lt_card
  have hw : (Nat.card K : ℝ) ^ ((-1 : ℝ) / 2) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hq' (by norm_num)
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hw).const_mul 8
  rw [mul_zero] at hl
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hl
  refine (norm_map_traceFunction_le (square_weight ι) n _).trans ?_
  have hr := rawProduct_square_rank_le ι hq (finitePointOfFieldPoint (gmPoint K n 1))
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (by positivity)

/-- The punctual degree contributes the entire limiting energy at the identity. -/
private theorem tendsto_traceEnergy_rawProduct_square_middle (hq : q % 4 = 1) :
    Tendsto ((H 1).traceEnergy ι) atTop (𝓝 (1 - (marginalSpectrum K ι 4 0 0 1 : ℝ))) := by
  have ht := middle_at_one_limit ι hq
  have he := (tendsto_rawProduct_square_off_one ι hq).add (ht.pow 2)
  rw [zero_pow two_ne_zero, add_zero] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [energy_eq, ← sum_erase_add _ _ (mem_univ (1 : (L n)ˣ))]
  congr 1
  refine sum_congr rfl fun x hx ↦ ?_
  rw [square_off_one ι hq hn.ne' x (mem_erase.mp hx).1, map_neg, norm_neg]

section Weights

omit [Fintype K]
variable [Finite K]

local notation "V₀" => Values K (gmScheme K)

private def squaredMass (f : V₀) (n : ℕ) : ℝ := ∑ᶠ y, ‖f n y‖ ^ 2

omit [Fact (ringChar K ≠ 2)] in
private lemma energy_perturb (f g : V₀) (n : ℕ) :
    |squaredMass (f + g) n - squaredMass f n| ≤
      2 * (Real.sqrt (squaredMass f n) * Real.sqrt (squaredMass g n)) + squaredMass g n := by
  classical
  have : Finite (L n) := Module.finite_of_finite K
  have := (π₀).finite_fieldPoints (L n)
  let := Fintype.ofFinite ((π₀).fieldPoints (L n))
  simp only [squaredMass, finsum_eq_sum_of_fintype, Pi.add_apply]
  rw [← sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (add_le_add_left
    (mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt univ
      (fun y ↦ ‖f n y‖) (fun y ↦ ‖g n y‖)) (by norm_num : (0 : ℝ) ≤ 2)) _)
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun y _ ↦ ?_
  rw [sq_sub_sq, mul_comm, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖f n y + g n y‖ + ‖f n y‖)]
  have h := abs_norm_sub_norm_le (f n y + g n y) (f n y)
  rw [add_sub_cancel_left] at h
  refine (mul_le_mul h (add_le_add_left (norm_add_le _ _) _) (by positivity)
    (by positivity)).trans_eq ?_
  ring

omit [Fact (ringChar K ≠ 2)] in
private lemma energy_transfer {f g : V₀} {a : ℝ} (hf : Tendsto (squaredMass f) atTop (𝓝 a))
    (he : smallEnergy (f - g)) : Tendsto (squaredMass g) atTop (𝓝 a) := by
  have h : Tendsto (squaredMass (-(f - g))) atTop (𝓝 0) := small_limit (small_neg he)
  have hl := ((hf.sqrt.mul h.sqrt).const_mul 2).add h
  simp only [Real.sqrt_zero, mul_zero, add_zero] at hl
  have hd : Tendsto (fun n ↦ squaredMass g n - squaredMass f n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hl
    simpa only [Real.norm_eq_abs, neg_sub, add_sub_cancel] using energy_perturb f (-(f - g)) n
  simpa using hd.add hf

end Weights

section CurveCalculation

omit [Fintype K]
variable [Finite K]
local notation "Q" => Nat.card K

omit [Fact (ringChar K ≠ 2)] in
private lemma constant_of_pure_limit (M : FrobeniusModule.{1} E) (b : ℂ)
    (hw : ∀ a, M.frobeniusEnd.HasEigenvalue a → ‖ι a / b‖ = 1)
    (d : ℤ) (ht : Tendsto (fun n : ℕ ↦
      ι (LinearMap.trace E _ (M.frobeniusEnd ^ n)) / b ^ n) atTop (𝓝 (d : ℂ))) :
    ∀ n : ℕ, ι (LinearMap.trace E _ (M.frobeniusEnd ^ n)) / b ^ n = d := by
  classical
  obtain ⟨c, hc, hs⟩ := trace_freq ι M b
  let t := Finsupp.single (1 : ℂ) d
  have he (n : ℕ) : powerEval n t = (d : ℂ) := by
    change (Finsupp.single (1 : ℂ) d).sum (fun z a ↦ (a : ℂ) * z ^ n) = _
    simp
  have hz : c - t = 0 := by
    apply vanish_freq
    · intro z h
      rcases Finset.mem_union.mp (Finsupp.support_sub h) with h | h
      · obtain ⟨a, ha, rfl⟩ := hs z h
        exact (hw a ha).ge
      rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h), norm_one]
    simpa only [map_sub, hc, he, sub_self, norm_zero] using (ht.sub_const (d : ℂ)).norm
  intro n
  rw [← hc, sub_eq_zero.mp hz, he]

omit [Fact (ringChar K ≠ 2)] in
private lemma pure_limit_rank (M : FrobeniusModule.{1} E) (hw : M.IsPureOfWeight ι Q 2)
    (d : ℤ) (ht : Tendsto (fun n : ℕ ↦
      ι (LinearMap.trace E _ (M.frobeniusEnd ^ n)) / (Q : ℂ) ^ n) atTop (𝓝 (d : ℂ))) :
    (Module.finrank E M.carrier : ℤ) = d := by
  have h := constant_of_pure_limit ι M Q (fun a ha ↦ by
    rw [norm_div, hw a ha, Complex.norm_natCast]
    norm_num [Nat.card_pos.ne']) d ht 0
  rw [pow_zero, LinearMap.trace_one, map_natCast, pow_zero, div_one] at h
  exact_mod_cast h

variable {X : Scheme.{0}} [X.Over (pt K)] [IsAffine X]
  [LocallyOfFiniteType (X ↘ pt K)] [SmoothOfRelativeDimension 1 (X ↘ pt K)]
  [GeometricallyConnected (X ↘ pt K)]

private lemma pure_curve_rank (F : WeilSheaf K 2 X) (hl : F.IsLisse)
    (hw : F.IsPunctuallyPureOfWeight ι 0) (d : ℤ)
    (ht : Tendsto (fun n ↦ ι (∑ᶠ y, F.traceFunction n y) / (Q : ℂ) ^ n)
      atTop (𝓝 (d : ℂ))) :
    (Module.finrank E (F.compactlySupportedCohomology 2).carrier : ℤ) = d := by
  have h₂ := isPureOfWeightOver_compactlySupportedCohomology_two ι F hl hw
  rw [zero_add] at h₂
  refine pure_limit_rank ι _ h₂ d ?_
  let M := F.compactlySupportedCohomology 1
  have h₁ : M.HasWeightsAtMost ι Q 1 := by
    have h := ((WeilComplex.isMixedOfWeightsAtMost_toComplex_iff _).mpr
      hw.isMixedOfWeightsAtMost).hasWeightsAtMostOver_compactlySupportedCohomology 1
    norm_num at h
    exact h
  have hq : 1 < (Q : ℝ) := by exact_mod_cast Finite.one_lt_card
  have hv : (Q : ℝ) ^ ((1 : ℝ) / 2) / Q < 1 := by
    rw [div_lt_one (by linarith)]
    exact Real.rpow_lt_self_of_one_lt hq (by norm_num)
  have hp : 0 < Q := Nat.card_pos
  have hv' : Tendsto (fun n : ℕ ↦
      ι (LinearMap.trace E _ (M.frobeniusEnd ^ n)) / (Q : ℂ) ^ n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hv).const_mul
      (Module.finrank E M.carrier : ℝ)
    rw [mul_zero] at h
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) h
    rw [norm_div, norm_pow, Complex.norm_natCast, div_pow, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (h₁.norm_map_trace_frobeniusEnd_pow_le n) (by positivity)
  have h := ht.add hv'
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [curve_trace F hl hn.ne', map_sub, sub_div, sub_add_cancel]

/-- For a pure lisse sheaf an ordinary limit of normalized trace energies computes
the full geometric endomorphism dimension, including all Frobenius eigenspaces. -/
private theorem geometric_end_rank_of_traceEnergy_limit (A : WeilSheaf K 2 X) (ha : A.IsLisse)
    (hw : A.IsPunctuallyPureOfWeight ι 0) (d : ℤ)
    (ht : Tendsto (fun n ↦ A.traceEnergy ι n / (Q : ℝ) ^ n) atTop (𝓝 (d : ℝ))) :
    (Module.finrank E ((A.dual ha).tensorObj A ha.dual).globalSections.carrier : ℤ) = d := by
  let T := (A.dual ha).tensorObj A ha.dual
  have hl : T.IsLisse := ha.dual.tensorObj ha
  have hp : T.IsPunctuallyPureOfWeight ι 0 := by
    simpa only [neg_zero, zero_add] using IsPunctuallyPureOfWeight.tensorObj
      ha.dual (hw.dual ha) hw
  have hd : (T.dual hl).IsPunctuallyPureOfWeight ι 0 := by simpa using hp.dual hl
  obtain ⟨p, h, -⟩ := exists_isPerfPair_compactlySupportedCohomology_dual_mul
    1 _ hl.dual 2 0 (by decide)
  obtain ⟨e⟩ := nonempty_iso_dual_dual T hl
  have he := (cohomologyEquivOfIso e.symm 0).trans (cohomologyZeroEquiv T)
  have hr := (Module.finrank_of_isPerfPair p).trans he.toLinearEquiv.finrank_eq
  change (Module.finrank E T.globalSections.carrier : ℤ) = _
  rw [← hr]
  refine pure_curve_rank ι _ hl.dual hd d ?_
  have hc := (Complex.continuous_ofReal.tendsto _).comp ht
  rw [Complex.ofReal_intCast] at hc
  refine hc.congr fun n ↦ ?_
  have : Finite (L n) := Module.finite_of_finite K
  have := (X ↘ pt K).finite_fieldPoints (L n)
  let := Fintype.ofFinite ((X ↘ pt K).fieldPoints (L n))
  simp only [Function.comp_apply, WeilSheaf.traceEnergy, finsum_eq_sum_of_fintype,
    Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_sum, map_sum]
  congr 1
  refine sum_congr rfl fun y _ ↦ ?_
  rw [map_traceFunction_dual hl hp]
  simp only [T, traceFunction_tensorObj, map_mul, map_traceFunction_dual ha hw,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.conj_ofReal, map_pow,
    Complex.ofReal_pow]

end CurveCalculation

/-- On any dense open with a pure leading trace, the fourth coefficient computes
the dimension of global sections of the endomorphism sheaf over the algebraic closure. -/
private theorem rawProduct_square_geometric_end_rank (hq : q % 4 = 1)
    (U : (G).Opens) [QuasiCompact U.ι] (hd : Dense (U : Set G))
    (A : WeilSheaf K 2 U) (ha : A.IsLisse) (hw : A.IsPunctuallyPureOfWeight ι 0)
    (he : ∃ C : ℝ, ∀ n : ℕ, n ≠ 0 → (Nat.card K : ℝ) ^ n *
      (∑ᶠ y, ‖ι ((H 1).traceFunction n y) - (Real.sqrt (Nat.card K) : ℂ)⁻¹ ^ n *
        ι (((WeilSheaf.extensionByZero U.ι).obj A).traceFunction n y)‖ ^ 2) ≤ C) :
    (Module.finrank E ((A.dual ha).tensorObj A ha.dual).globalSections.carrier : ℤ) =
      1 - marginalSpectrum K ι 4 0 0 1 := by
  have : IsDominant U.ι := ⟨by rwa [DenseRange, Scheme.Opens.range_ι]⟩
  let D : LisseOnDenseOpen K 2 := ⟨U, U.ι ≫ (gmOpen K).ι, A, ha⟩
  have : IsAffine U.toScheme := D.isAffine
  have : SmoothOfRelativeDimension 1 (U.toScheme ↘ pt K) := D.smoothOfRelativeDimension
  have : GeometricallyConnected (U.toScheme ↘ pt K) := D.geometricallyConnected
  refine geometric_end_rank_of_traceEnergy_limit ι A ha hw _ ?_
  let B := (WeilSheaf.extensionByZero U.ι).obj A
  have h := energy_transfer (f := values ι (H 1)) (g := scaleValues (values ι B))
    (tendsto_traceEnergy_rawProduct_square_middle ι hq) he
  rw [Int.cast_sub, Int.cast_one]
  refine h.congr fun n ↦ ?_
  have hp : 0 < Nat.card K := Nat.card_pos
  rw [eq_div_iff (by positivity), mul_comm, ← traceEnergy_extensionByZero U.ι ι A]
  exact energy_scale (values ι B) n

section Schur

open ProEtale Scheme.FiniteEtale
omit [Fintype K]
variable [Finite K] {X : Scheme.{0}} [X.Over (pt K)]
  [LocallyOfFiniteType (X ↘ pt K)] [QuasiCompact (X ↘ pt K)]

local notation "Y" => Scheme.Hom.geometricFiber (X ↘ pt K)

private lemma geom_schur_at (A : WeilSheaf K 2 X) (ha : A.IsLisse)
    (hi : A.IsGeometricallyIrreducible) [IsLocallyNoetherian Y]
    (t : Spec (.of (AlgebraicClosure K)) ⟶ Y) (M : LisseMonodromy 2 Y K)
    (hM : M.IsEquivalenceAt t) :
    Module.finrank E ((A.dual ha).tensorObj A ha.dual).globalSections.carrier ≤ 1 := by
  let F := A.toLisse ha
  have hh := F.property.ihom F.property
  let T : WeilSheaf K 2 X :=
    ⟨ProEtaleWeilSheaf.ihom K 2 X A.obj A.obj, hh.isAdicConstructibleSheaf⟩
  let B := T.toLisse hh
  obtain ⟨e⟩ := nonempty_iso_dual_dual A ha
  let u : (A.dual ha).tensorObj A ha.dual ≅ T :=
    ObjectProperty.isoMk _ (ProEtaleWeilSheaf.ihomMapIsoLeft ((ObjectProperty.ι _).mapIso e) _)
  rw [(globalSectionsEquivOfIso u).toLinearEquiv.finrank_eq]
  let V := LisseMonodromy.StalkSpace t F
  let ρ := M.rep t F
  have : FiniteDimensional E V := A.finiteDimensional_stalkObj t
  have : ρ.IsIrreducible := (hM.isIrreducibleAdicLocalSystem_iff F).mp hi
  let r : T.globalSections.carrier →ₗ[E] LisseMonodromy.StalkSpace t B :=
    LisseMonodromy.sectionsRes t B
  let p : LisseMonodromy.StalkSpace t B →ₗ[E] Module.End E V :=
    WeilCoefficients.homLinearMap (Mod.evaluationPairing (stalkFunctor 2 t) F.obj F.obj)
  have hp : Function.Bijective p := WeilCoefficients.bijective_homLinearMap
    (F.property.bijective_evaluationPairing_of_lisse F.obj t)
  have hm (g : Aut (fiber t)) (d v) :
      p (M.rep t B g d) (ρ g v) = ρ g (p d v) :=
    M.mono_evaluationPairing g.asIso F F hh d v
  have h (x : T.globalSections.carrier) (g : Aut (fiber t)) (v : V) :
      p (r x) (ρ g v) = ρ g (p (r x) v) := by
    have hr : M.rep t B g (r x) = r x := LisseMonodromy.rep_sectionsRes M t B g x
    exact (congrArg (fun a ↦ p a (ρ g v)) hr.symm).trans (hm g _ v)
  let j : T.globalSections.carrier →ₗ[E] Representation.IntertwiningMap ρ ρ :=
    { toFun := fun x ↦ ⟨p (r x), fun g ↦ LinearMap.ext (h x g)⟩
      map_add' := fun x y ↦ Representation.IntertwiningMap.ext (by
        change p (r (x + y)) = p (r x) + p (r y)
        rw [map_add, map_add])
      map_smul' := fun c x ↦ Representation.IntertwiningMap.ext (by
        change p (r (c • x)) = c • p (r x)
        rw [map_smul, map_smul]) }
  rw [← Representation.IsIrreducible.finrank_intertwiningMap_self ρ]
  refine LinearMap.finrank_le_finrank_of_injective (f := j) ?_
  intro a b hab
  exact LisseMonodromy.sectionsRes_injective hM B
    (hp.1 (congrArg Representation.IntertwiningMap.toLinearMap hab))

end Schur

/-- Geometric irreducibility on any such open excludes fourth moment three. -/
private theorem marginalSpectrum_fourth_one_of_geometricallyIrreducible (hq : q % 4 = 1)
    (U : (G).Opens) [QuasiCompact U.ι] (hd : Dense (U : Set G))
    (A : WeilSheaf K 2 U) (ha : A.IsLisse) (hw : A.IsPunctuallyPureOfWeight ι 0)
    (he : ∃ C : ℝ, ∀ n : ℕ, n ≠ 0 → (Nat.card K : ℝ) ^ n *
      (∑ᶠ y, ‖ι ((H 1).traceFunction n y) - (Real.sqrt (Nat.card K) : ℂ)⁻¹ ^ n *
        ι (((WeilSheaf.extensionByZero U.ι).obj A).traceFunction n y)‖ ^ 2) ≤ C)
    (hi : A.IsGeometricallyIrreducible) : marginalSpectrum K ι 4 0 0 1 = 0 := by
  have h := rawProduct_square_geometric_end_rank ι hq U hd A ha hw he
  have : IsDominant U.ι := ⟨by rwa [DenseRange, Scheme.Opens.range_ι]⟩
  let D : LisseOnDenseOpen K 2 := ⟨U, U.ι ≫ (gmOpen K).ι, A, ha⟩
  have : IsAffine U.toScheme := D.isAffine
  let p := U.toScheme ↘ pt K
  have : SmoothOfRelativeDimension 1 p := D.smoothOfRelativeDimension
  have : IrreducibleSpace p.geometricFiber := D.irreducibleSpace_geometricFiber
  have : Smooth p.geometricFiberToAlgebraicClosure :=
    MorphismProperty.of_isPullback (P := @Smooth) (IsPullback.of_hasPullback _ _)
      (SmoothOfRelativeDimension.smooth 1 p)
  have := IsRegular.of_smooth p.geometricFiberToAlgebraicClosure
  obtain ⟨a, -⟩ := away U hd ∅ Set.finite_empty
  have hs := geom_schur_at A ha hi (p.geometricFiberPointOfFinitePoint a) _
    (ProEtale.universalLisseMonodromy_isEquivalenceAt 2 _ K _)
  have hc := marginalSpectrum_fourth_one_cases ι hq
  omega

/-! ## The integrand of the convolution square -/

section Integrand

open LegendreSheaf TameCurveBound

local notation "N₀" => legendreKernel K 2 ι

private lemma signed_rank_two (x : (N₀).X.finitePoints) :
    (N₀).sheaf.finrankStalk x = 2 := by
  let F := KatzMC.kummerTwist (complementMap K) (legendreSheaf K 2)
  obtain ⟨e⟩ := F.nonempty_equiv_stalk_constantTwist (-(halfTwist K 2 ι ^ 2)) x
  refine e.toLinearEquiv.finrank_eq.trans ?_
  exact (KatzMC.finrank_stalk_kummerTwist (complementMap K) (legendreSheaf K 2) x).trans
    (finrank_stalk_legendreSheaf K 2 x)

variable {X : Scheme.{0}} [X.Over (pt K)]
  (f g : X ⟶ (legendreKernel K 2 ι).X) [f.IsOver (pt K)] [g.IsOver (pt K)]

/-- On the common open of the two parameter maps, take the tensor product of
the two signed kernels. For the convolution at $t$ the maps are $x$ and $t/x$. -/
def convSquareIntegrand : WeilSheaf K 2 X :=
  ((WeilSheaf.upperStar (k₀ := K) (l := 2) f).obj (N₀).sheaf).tensorObj
    ((WeilSheaf.upperStar (k₀ := K) (l := 2) g).obj (N₀).sheaf) ((N₀).lisse.upperStar f)

/-- Before compactification the tensor is lisse, pure of weight minus two
and of rank four at every closed point. -/
theorem convSquare_integrand_pure_rank_four :
    (convSquareIntegrand (K := K) ι f g).IsLisse ∧
      (convSquareIntegrand (K := K) ι f g).IsPunctuallyPureOfWeight ι (-2) ∧
        ∀ x : X.finitePoints, (convSquareIntegrand (K := K) ι f g).finrankStalk x = 4 := by
  have h := isPure_legendreKernel (K := K) ι
  refine ⟨((N₀).lisse.upperStar f).tensorObj ((N₀).lisse.upperStar g), ?_, fun x ↦ ?_⟩
  · rw [show (-2 : ℝ) = -1 + -1 by norm_num]
    exact (h.upperStar f).tensorObj ((N₀).lisse.upperStar f) (h.upperStar g)
  unfold convSquareIntegrand finrankStalk
  rw [KatzMC.finrank_stalk_tensorObj, finrank_stalk_upperStar, finrank_stalk_upperStar]
  change _ = 2 * 2
  exact congrArg₂ Nat.mul
    (signed_rank_two (K := K) ι ⟨f.base x.val, f.map_mem_finitePoints x.property⟩)
    (signed_rank_two (K := K) ι ⟨g.base x.val, g.map_mem_finitePoints x.property⟩)

end Integrand

/-! ## The weight counts are constant off the identity -/

local notation "Res" V:max => Functor.obj (WeilSheaf.upperStar (Scheme.Opens.ι V)) (H 1)

private lemma filtered_open (S : Set (G).finitePoints) (hs : S.Finite) :
    ∃ V : (G).Opens, Dense (V : Set G) ∧ (∀ x ∈ S, x.val ∉ V) ∧
      (isLissePunctuallyPure ι).filtrationClosure (Res V) := by
  have : IsNoetherian G := isNoetherian_of_locallyOfFiniteType π₀
  let D : LisseOnDenseOpen K 2 := ⟨G, (gmOpen K).ι, _, isLisse_adicConstant K 2 _⟩
  have : GeometricallyConnected π₀ := D.geometricallyConnected
  have : ConnectedSpace G := GeometricallyConnected.connectedSpace_of_subsingleton π₀
  have : Smooth π₀ := SmoothOfRelativeDimension.smooth 1 _
  have := IsRegular.of_smooth π₀
  have : AlgebraicGeometry.IsIntegral G := IsRegular.isIntegral G
  have hm := (rawProduct_integral_weights_unconditional (K := K) ι 2 0 0 1).isMixed
  obtain ⟨U, hu, hf⟩ := hm.exists_opens_filtrationClosure_isLissePunctuallyPure
  have hc : IsClosed (⋃ x ∈ S, ({x.val} : Set G)) :=
    hs.isClosed_biUnion fun x _ ↦ (G).isClosed_singleton_of_mem_finitePoints x.property
  let V : (G).Opens := U ⊓ ⟨_, hc.isOpen_compl⟩
  refine ⟨V, V.isOpen.dense ?_, ?_, hf V inf_le_left⟩
  · obtain ⟨u, hu'⟩ := away U (U.isOpen.dense hu) S hs
    refine ⟨(U.ι.mapFinitePoints u).val, u.val.property, ?_⟩
    intro h
    obtain ⟨x, hx, he⟩ := Set.mem_iUnion₂.mp h
    exact hu' ((show U.ι.mapFinitePoints u = x from Subtype.ext he).symm ▸ hx)
  intro x hx h
  exact h.2 (Set.mem_iUnion₂.mpr ⟨x, hx, rfl⟩)

private lemma square_specialization (hq : q % 4 = 1)
    (V : (G).Opens) [QuasiCompact V.ι] (hd : Dense (V : Set G))
    (h₁ : (one₀).val ∉ V) (hf : (isLissePunctuallyPure ι).filtrationClosure (Res V))
    (u : V.toScheme.finitePoints) (x : (G).finitePoints) (hx : x ≠ one₀) (hx' : x.val ∉ V)
    (w : ℝ) :
    stalkWeightMultiplicity ι (H 1) x w = stalkWeightMultiplicity ι (Res V) u w := by
  have hu : V.ι.mapFinitePoints u ≠ one₀ := fun he ↦
    h₁ (he ▸ (show (V.ι.mapFinitePoints u).val ∈ V from u.val.property))
  have hr : (Res V).finrankStalk u = 8 := (finrank_stalk_upperStar V.ι (H 1) u).trans
    (convSquare_stalk_off_one ι hq _ hu).1
  have hr' := (convSquare_stalk_off_one ι hq _ hx).1
  obtain ⟨i, hi⟩ := square_mono ι hq hd
  obtain ⟨hb, hw⟩ := full_specialization ι hd x hx' u hf
  have he := Multiset.eq_of_le_of_card_le (roots_mono x i) (by
    rw [LinearMap.card_roots_charpoly, LinearMap.card_roots_charpoly]
    exact (hb.trans_eq hr).trans_eq hr'.symm)
  have he' := congrArg Multiset.card he
  rw [LinearMap.card_roots_charpoly, LinearMap.card_roots_charpoly] at he'
  rw [← hw (he'.symm.trans (hr'.trans hr.symm)) w]
  unfold stalkWeightMultiplicity
  rw [he]

/-- All closed points away from one have the same weight multiplicities.
In particular a single stalk, of any residue degree, determines the generic table. -/
theorem convSquare_generic_weights (hq : q % 4 = 1) (x y : (G).finitePoints)
    (hx : x ≠ one₀) (hy : y ≠ one₀) (w : ℝ) :
    stalkWeightMultiplicity ι (H 1) x w = stalkWeightMultiplicity ι (H 1) y w := by
  have : IsNoetherian G := isNoetherian_of_locallyOfFiniteType π₀
  obtain ⟨V, hd, he, hf⟩ := filtered_open ι {one₀, x, y} (by simp)
  obtain ⟨u, -⟩ := away V hd ∅ Set.finite_empty
  have h := square_specialization ι hq V hd (he one₀ (by simp)) hf u
  exact (h x hx (he x (by simp)) w).trans (h y hy (he y (by simp)) w).symm

/-! ## From the weight counts to the fourth moment -/

local notation "Ext" V:max A:max =>
  Functor.obj (WeilSheaf.extensionByZero (k₀ := K) (l := 2) (Scheme.Opens.ι V)) A

private lemma finite_error (hq : q % 4 = 1) (V : (G).Opens) (hd : Dense (V : Set G))
    [QuasiCompact V.ι] :
    smallEnergy (values ι (H 1) - values ι (Ext V (Res V))) := by
  classical
  let B := Ext V (Res V)
  let t : ℂ := Real.sqrt (Nat.card K)
  let f : Values K G := fun n y ↦ t ^ n * (values ι (H 1) - values ι B) n y
  have : IsNoetherian G := isNoetherian_of_locallyOfFiniteType π₀
  have hp : 0 < (Nat.card K : ℝ) := by exact_mod_cast Nat.card_pos
  have he (n : ℕ) (y : (π₀).fieldPoints (L n))
      (hy : (finitePointOfFieldPoint y).val ∈ V) : f n y = 0 := by
    have h : y ∈ Set.range (V.ι.mapFieldPoints (L n)) := by
      rw [Scheme.Hom.mem_range_mapFieldPoints_iff_of_isOpenImmersion, Scheme.Opens.range_ι]
      exact hy
    obtain ⟨x, rfl⟩ := h
    simp only [f, Pi.sub_apply, values, B, traceFunction_extensionByZero_mapFieldPoints,
      WeilSheaf.traceFunction_upperStar, sub_self, mul_zero]
  have hl (n : ℕ) (y : (π₀).fieldPoints (L n)) : ‖f n y‖ ≤ 8 := by
    by_cases h : (finitePointOfFieldPoint y).val ∈ V
    · rw [he n y h, norm_zero]
      norm_num
    change (finitePointOfFieldPoint y).val ∉ (V : Set G) at h
    rw [← Scheme.Opens.range_ι] at h
    simp only [f, t, Pi.sub_apply, B, values, traceFunction_extensionByZero_of_notMem _ _ _ _ h,
      map_zero, sub_zero, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    refine (mul_le_mul_of_nonneg_left (norm_map_traceFunction_le (square_weight ι) n y)
      (by positivity)).trans ?_
    rw [neg_div, Real.rpow_neg hp.le, ← Real.sqrt_eq_rpow, mul_left_comm, ← mul_pow,
      mul_inv_cancel₀ (by positivity), one_pow, mul_one]
    exact_mod_cast rawProduct_square_rank_le ι hq (finitePointOfFieldPoint y)
  obtain ⟨C, hc⟩ := energy_finite f
    (finite_setOf_notMem_of_dense (k₀ := K) V.isOpen hd).toFinset
    (fun n y hy ↦ he n y (not_not.mp fun hn ↦ hy (Set.Finite.mem_toFinset _ |>.mpr hn))) 8 hl
  have hs : values ι (H 1) - values ι B = scaleValues f := by
    funext n y
    dsimp only [scaleValues, f, t]
    rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ (by positivity), one_pow, one_mul]
  refine ⟨C, fun n _ ↦ ?_⟩
  rw [hs, energy_scale]
  exact hc n

omit [Fintype K] in
private lemma rescale_open [Finite K] (V : (G).Opens) [QuasiCompact V.ι]
    (A : WeilSheaf K 2 V) (ha : A.IsPunctuallyPureOfWeight ι (-1))
    (hg : A.IsGeometricallyIrreducible) :
    ∃ B : WeilSheaf K 2 V, B.IsGeometricallyIrreducible ∧ B.IsPunctuallyPureOfWeight ι 0 ∧
      values ι (Ext V A) = scaleValues (values ι (Ext V B)) := by
  let := Fintype.ofFinite K
  let b := (halfTwist K 2 ι)⁻¹
  have hb : ι (b : E) = Real.sqrt q := by
    unfold b
    rw [Units.val_inv_eq_inv_val, map_inv₀, map_halfTwist, inv_inv]
  have hp := ha.constantTwist_zero (b := b) (by
    rw [hb, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      Nat.card_eq_fintype_card, Real.sqrt_eq_rpow, neg_neg])
  refine ⟨A.constantTwist b, hg, hp, ?_⟩
  funext n y
  by_cases h : y ∈ Set.range (V.ι.mapFieldPoints (L n))
  · obtain ⟨x, rfl⟩ := h
    rw [scaleValues, values, values, traceFunction_extensionByZero_mapFieldPoints,
      traceFunction_extensionByZero_mapFieldPoints, traceFunction_constantTwist,
      map_mul, map_pow, hb, Nat.card_eq_fintype_card, ← mul_assoc, ← mul_pow,
      inv_mul_cancel₀ (by positivity), one_pow, one_mul]
  rw [Scheme.Hom.mem_range_mapFieldPoints_iff_of_isOpenImmersion] at h
  simp only [values, scaleValues, traceFunction_extensionByZero_of_notMem _ _ _ _ h,
    map_zero, mul_zero]

/-- A single stalk satisfying the three weight bounds forces a geometrically simple
rank-four leading part. Its extension by zero accounts for the degree-one trace
up to squared error bounded by a constant times $q^{-n}$. -/
theorem convSquare_leading_of_weights (hq : q % 4 = 1) (x : (G).finitePoints)
    (hx : x ≠ one₀) (hb : ∀ w, stalkWeightMultiplicity ι (H 1) x w ≤ convSquareWeightRank w) :
    ∃ (V : (G).Opens) (_ : QuasiCompact V.ι), Dense (V : Set G) ∧ (one₀).val ∉ V ∧
      ∃ (A : WeilSheaf K 2 V) (u : V.toScheme.finitePoints), A.IsGeometricallyIrreducible ∧
        A.IsPunctuallyPureOfWeight ι (-1) ∧ A.finrankStalk u = 4 ∧
        ∃ C : ℝ, ∀ n : ℕ, n ≠ 0 → (Nat.card K : ℝ) ^ n *
          (∑ᶠ y, ‖ι ((H 1).traceFunction n y) -
            ι ((Ext V A).traceFunction n y)‖ ^ 2) ≤ C := by
  have : IsNoetherian G := isNoetherian_of_locallyOfFiniteType π₀
  obtain ⟨V, hd, he, hf⟩ := filtered_open ι {one₀, x} (by simp)
  obtain ⟨u, -⟩ := away V hd ∅ Set.finite_empty
  have h₁ := he one₀ (by simp)
  have ht (w) := (square_specialization ι hq V hd h₁ hf u x hx (he x (by simp)) w).ge.trans
    (hb w)
  have h₄ := ht (-4)
  norm_num [convSquareWeightRank] at h₄
  obtain ⟨-, A, hg, hp, hr, hs⟩ := extract_leading ι hd h₁ u hf ht
    (Nat.lt_of_succ_le (Nat.succ_le_succ h₄ |>.trans
      (convSquare_boundary_weight_negFour_ge_three ι hq hd)))
  have h := small_add (finite_error ι hq V hd) hs
  rw [sub_add_sub_cancel] at h
  exact ⟨V, inferInstance, hd, h₁, A, u, hg, hp, hr, h⟩

/-- The sole local input here is a bound on each weight multiplicity at one point. -/
theorem marginalSpectrum_fourth_one_of_convSquare_weights (hq : q % 4 = 1)
    (x : (G).finitePoints) (hx : x ≠ one₀)
    (hb : ∀ w, stalkWeightMultiplicity ι (H 1) x w ≤ convSquareWeightRank w) :
    marginalSpectrum K ι 4 0 0 1 = 0 := by
  obtain ⟨V, _, hd, -, A, -, hg, hp, -, hs⟩ := convSquare_leading_of_weights ι hq x hx hb
  obtain ⟨B, hi, hw, he⟩ := rescale_open ι V A hp hg
  change smallEnergy (values ι (H 1) - values ι (Ext V A)) at hs
  rw [he] at hs
  exact marginalSpectrum_fourth_one_of_geometricallyIrreducible ι hq V hd B hi.1 hw hs hi

/-- Multiplicative Plancherel then gives the fourth moment limit two. -/
theorem convSquare_fourth_moment_limit (hq : q % 4 = 1)
    (x : (G).finitePoints) (hx : x ≠ one₀)
    (hb : ∀ w, stalkWeightMultiplicity ι (H 1) x w ≤ convSquareWeightRank w) :
    Tendsto (fun n ↦ ∑ y : (L n)ˣ,
      ‖ι ((SqRaw).traceFunction n (gmPoint K n y))‖ ^ 2) atTop (𝓝 2) := by
  have h := fourth_limit ι hq
  rw [marginalSpectrum_fourth_one_of_convSquare_weights ι hq x hx hb, Int.cast_zero,
    sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (square_energy ι hq hn.ne').symm

/-- The unfiltered fourth moment over multiplicative characters tends to two. -/
theorem convSquare_mellin_fourth_limit (hq : q % 4 = 1)
    (x : (G).finitePoints) (hx : x ≠ one₀)
    (hb : ∀ w, stalkWeightMultiplicity ι (H 1) x w ≤ convSquareWeightRank w) :
    Tendsto (fun n : ℕ ↦
      if hn : n ≠ 0 then
        letI := Fintype.ofFinite (MulChar (L n) ℂ)
        (∑ η : MulChar (L n) ℂ, ‖mellinSignedSum (L n) (normLift_card hq hn) η‖ ^ 4) /
          ((Fintype.card (L n) : ℝ) - 1)
      else 0) atTop (𝓝 2) := by
  have h := fourth_limit ι hq
  rw [marginalSpectrum_fourth_one_of_convSquare_weights ι hq x hx hb, Int.cast_zero,
    sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  let := Fintype.ofFinite (MulChar (L n) ℂ)
  have hQ : (Fintype.card (L n) : ℝ) - 1 ≠ 0 := by
    rw [← card_chars]
    positivity
  rw [dite_eq_left hn.ne', tower, dite_eq_right hn.ne', eq_div_iff hQ, mul_comm, total_test]
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  have he := Complex.conj_eq_iff_re.mp (mellinSignedSum_real_of_quad (normLift_card hq hn.ne') η)
  rw [← he, Complex.norm_real, Real.norm_eq_abs, Even.pow_abs (by decide : Even 4)]
  rfl

/-- The joint law follows from the table at one point per odd prime. -/
theorem pure_mellin_law_of_convSquare_weights
    (h : ∀ p : ℕ, p.Prime → p ≠ 2 →
      ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : Fact (ringChar F ≠ 2)) (τ : E →+* ℂ),
        Fintype.card F = (if p % 4 = 1 then p else p ^ 2) ∧
        ∃ x : (gmScheme F).finitePoints, x ≠ finitePointOfFieldPoint (gmBasePoint F 1) ∧
          ∀ w, stalkWeightMultiplicity τ ((homologySheaf 1).obj (rawProduct F τ 2 0 0)) x w ≤
            convSquareWeightRank w) :
    ∀ (f : MvPolynomial (Fin 3) ℂ), ∃ C : ℝ, 0 < C ∧
      ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K]
        (hq : Fintype.card K % 4 = 1),
        letI : Fintype (MulChar K ℂ) := Fintype.ofFinite _
        letI : DecidableEq (MulChar K ℂ) := Classical.decEq _
        let adm : Finset (MulChar K ℂ) := Finset.univ.filter (fun η => η ^ 4 ≠ 1)
        adm.Nonempty →
        let χℂ : MulChar K ℂ := (quadraticChar K).ringHomComp (Int.castRingHom ℂ)
        ‖(adm.card : ℂ)⁻¹ *
          (∑ η ∈ adm,
            MvPolynomial.eval
              ![mellinAdjEig K hq η, mellinSignedSum K hq η,
                mellinSignedSum K hq (η * χℂ)] f) -
          ∫ x in (-1 : ℝ)..1,
            ((1 / (Real.pi * Real.sqrt (1 - x ^ 2)) : ℝ) : ℂ) *
              ∫ y in (-2 : ℝ)..2,
                ((Real.sqrt (4 - y ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
                  ∫ z in (-2 : ℝ)..2,
                    ((Real.sqrt (4 - z ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
                      MvPolynomial.eval ![(x : ℂ), (y : ℂ), (z : ℂ)] f‖ ≤
          C / Real.sqrt (Fintype.card K : ℝ) := by
  apply pure_mellin_law_of_minimal_axis_parity
  intro p hp hn
  obtain ⟨F, _, _, _, τ, hb, x, hx, hw⟩ := h p hp hn
  have hf : Fintype.card F % 4 = 1 := by
    have ho := Nat.odd_iff.mp (hp.odd_of_ne_two hn)
    split_ifs at hb with h₁
    · rw [hb, h₁]
    rw [hb, Nat.pow_mod, show p % 4 = 3 by omega]
  have hz := marginalSpectrum_fourth_one_of_convSquare_weights τ hf x hx hw
  exact ⟨F, _, _, _, τ, hb, (marginalSpectrum_lt_one_iff_axis_parity τ hf).mp
    ((marginalSpectrum_lt_one_iff_fourth_one τ hf).mpr hz)⟩

/-! ## Recovering a stalk from eight integer sums -/

section Newton

private lemma newton_identity (s : Multiset ℂ) (k : ℕ) :
    (k : ℂ) * s.esymm k = (-1) ^ (k + 1) *
      ∑ a ∈ Finset.HasAntidiagonal.antidiagonal k with a.1 < k,
        (-1) ^ a.1 * s.esymm a.1 * (s.map fun z ↦ z ^ a.2).sum := by
  classical
  let f : ↥s → ℂ := fun z ↦ z.1
  have hp (n : ℕ) : MvPolynomial.aeval f (MvPolynomial.psum (↥s) ℂ n) =
      (s.map fun z ↦ z ^ n).sum := by
    simp only [MvPolynomial.psum, map_sum, map_pow, MvPolynomial.aeval_X]
    rw [Finset.sum_eq_multiset_sum]
    exact congrArg Multiset.sum (s.map_univ (fun z ↦ z ^ n))
  have h := congrArg (MvPolynomial.aeval f) (MvPolynomial.mul_esymm_eq_sum (↥s) ℂ k)
  simp only [map_mul, map_natCast, MvPolynomial.aeval_esymm_eq_multiset_esymm, map_pow,
    map_neg, map_one, map_sum, hp, show univ.val.map f = s from s.map_univ_coe] at h
  exact h

private lemma eq_of_initial_sums (s t : Multiset ℂ) (hc : s.card = t.card)
    (h : ∀ n : ℕ, 0 < n → n ≤ s.card →
      (s.map fun z ↦ z ^ n).sum = (t.map fun z ↦ z ^ n).sum) : s = t := by
  have he (k : ℕ) (hk : k ≤ s.card) : s.esymm k = t.esymm k := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases hz : k = 0
      · simp [hz]
      apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hz : (k : ℂ) ≠ 0)
      rw [newton_identity, newton_identity]
      congr 1
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      obtain ⟨ha, hl⟩ := Finset.mem_filter.mp ha
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at ha
      rw [ih a.1 hl (hl.le.trans hk), h a.2 (by omega) (by omega)]
  suffices (s.map fun z ↦ Polynomial.X - Polynomial.C z).prod =
      (t.map fun z ↦ Polynomial.X - Polynomial.C z).prod by
    simpa only [Polynomial.roots_multiset_prod_X_sub_C] using congrArg Polynomial.roots this
  rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm, ← hc]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [he a (Nat.le_of_lt_succ (Finset.mem_range.mp ha))]

end Newton

/-- Unnormalized integer convolution of the signed Legendre sums on a finite field. -/
def convSquareInteger {F : Type} [Field F] [Fintype F] [DecidableEq F] (y : Fˣ) : ℤ :=
  let f (t : F) := quadraticChar F (1 - t) * ∑ z : F, quadraticChar F (z * (z - 1) * (z - t))
  ∑ x : Fˣ, f x * f (y * x⁻¹ : Fˣ)

/-- The trace is obtained from the integer convolution by dividing by the field size squared. -/
private theorem square_integer_trace (hq : q % 4 = 1) {n : ℕ} (hn : n ≠ 0) (y : (L n)ˣ) :
    ι ((SqRaw).traceFunction n (gmPoint K n y)) =
      (((convSquareInteger y : ℝ) / (Fintype.card (L n) : ℝ) ^ 2 : ℝ) : ℂ) := by
  have : Fact (ringChar (L n) ≠ 2) :=
    ⟨Basic.ringChar_ne_two_of_card_mod_four (normLift_card hq hn)⟩
  let A := legendreKernel (L n) 2 ι
  have h : squareValues (K := K) ι n =
      trace ι (multConv A (multConv A (unitComplex (L n) 2))) :=
    funext (square_extension ι hn _ _ (ext_legendre ι hn))
  change squareValues (K := K) ι n y = _
  rw [h, trace_multConv, trace_multConv, trace_unitComplex, conv_delta, conv,
    Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_pow, Complex.ofReal_natCast,
    convSquareInteger, Int.cast_sum, Finset.sum_div]
  refine sum_congr rfl fun x _ ↦ ?_
  simp only [A, trace_legendreKernel, cubic, MulChar.ringHomComp_apply, eq_intCast,
    Int.cast_mul, Int.cast_sum]
  ring

/-- A test involving only complex numbers and eight finite field sums. The minus
sign comes from degree one. Repeated values in the multiset count separately. -/
def ConvSquareEightTraces (y : Kˣ) : Prop :=
  ∃ s : Multiset ℂ, s.card = 8 ∧
    (∀ w : ℝ, (s.filter fun z ↦ ‖z‖ = (q : ℝ) ^ (w / 2)).card ≤ convSquareWeightRank w) ∧
      ∀ n : ℕ, 0 < n → n ≤ 8 →
        (s.map fun z ↦ z ^ n).sum =
          -(convSquareInteger (Units.map (algebraMap K (L n) : K →* L n) y) : ℂ) /
            (Fintype.card (L n) : ℂ) ^ 2

omit [Fact (ringChar K ≠ 2)] [Fintype K] in
private lemma lift_ne [Finite K] (y : Kˣ) (hy : y ≠ 1) (n : ℕ) : liftUnit n y ≠ 1 := by
  intro h
  apply hy
  apply Units.ext
  apply (algebraMap K (L n)).injective
  rw [Units.val_one, map_one]
  exact congrArg Units.val h

private lemma power_sum_integer (hq : q % 4 = 1) (y : Kˣ) (hy : y ≠ 1)
    (n : ℕ) (hn : 0 < n) :
    ((roots (H 1) (finitePointOfFieldPoint (gmBasePoint K y))).map
      (fun a ↦ ι a ^ n)).sum =
        -(convSquareInteger (liftUnit n y) : ℂ) / (Fintype.card (L n) : ℂ) ^ 2 := by
  have h := square_integer_trace ι hq hn.ne' (liftUnit n y)
  have hd : (π₀).degreeOver (finitePointOfFieldPoint (gmBasePoint K y)).val = 1 :=
    Nat.eq_one_of_dvd_one (WeilSheaf.degreeOver_finitePointOfFieldPoint_dvd (gmBasePoint K y))
  rw [square_off_one ι hq hn.ne' _ (lift_ne y hy n), map_neg, WeilSheaf.traceFunction_eq_trace,
    finitePoint_lift, hd, Nat.div_one, LinearMap.trace_pow_eq_sum_pow_roots_charpoly,
    Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_pow, Complex.ofReal_natCast] at h
  simp only [map_multiset_sum, Multiset.map_map, Function.comp_def, map_pow] at h
  rw [neg_div, ← h, neg_neg]

/-- The missing weight bounds at a rational point are equivalent to a finite
power-sum calculation. Newton's identities suffice because the rank is eight. -/
theorem convSquare_weights_iff_eight_traces (hq : q % 4 = 1) (y : Kˣ) (hy : y ≠ 1) :
    (∀ w, stalkWeightMultiplicity ι (H 1) (finitePointOfFieldPoint (gmBasePoint K y)) w ≤
      convSquareWeightRank w) ↔ ConvSquareEightTraces y := by
  let x := finitePointOfFieldPoint (gmBasePoint K y)
  let s := (roots (H 1) x).map ι
  have hx : x ≠ one₀ := point_ne_one (K := K) one_ne_zero _ (lift_ne y hy 1)
  have hc : s.card = 8 := by
    unfold s
    rw [Multiset.card_map, LinearMap.card_roots_charpoly]
    exact (convSquare_stalk_off_one ι hq x hx).1
  have hw (w : ℝ) : (s.filter fun z ↦ ‖z‖ = (q : ℝ) ^ (w / 2)).card =
      stalkWeightMultiplicity ι (H 1) x w := by
    have hd : (π₀).degreeOver x.val = 1 :=
      Nat.eq_one_of_dvd_one (WeilSheaf.degreeOver_finitePointOfFieldPoint_dvd (gmBasePoint K y))
    simp only [s, Multiset.filter_map, Multiset.card_map, Function.comp_def,
      stalkWeightMultiplicity, Scheme.Hom.residueCard, hd, pow_one, Nat.card_eq_fintype_card]
  have hs (n : ℕ) (hn : 0 < n) : (s.map fun z ↦ z ^ n).sum =
      -(convSquareInteger (liftUnit n y) : ℂ) / (Fintype.card (L n) : ℂ) ^ 2 := by
    unfold s
    rw [Multiset.map_map]
    exact power_sum_integer ι hq y hy n hn
  constructor
  · intro h
    exact ⟨s, hc, fun w ↦ (hw w).le.trans (h w), fun n hn _ ↦ hs n hn⟩
  rintro ⟨t, ht, hb, he⟩ w
  have hst := eq_of_initial_sums s t (hc.trans ht.symm)
    (fun n hn hle ↦ (hs n hn).trans (he n hn (hle.trans_eq hc)).symm)
  exact (hw w).ge.trans (hst.symm ▸ hb w)

/-- Eight finite field sums at one unit suffice for the fourth coefficient. -/
theorem marginalSpectrum_fourth_one_of_eight_traces (hq : q % 4 = 1)
    (y : Kˣ) (hy : y ≠ 1) (ht : ConvSquareEightTraces y) :
    marginalSpectrum K ι 4 0 0 1 = 0 :=
  marginalSpectrum_fourth_one_of_convSquare_weights ι hq _
    (point_ne_one (K := K) one_ne_zero _ (lift_ne y hy 1))
    ((convSquare_weights_iff_eight_traces ι hq y hy).mpr ht)

/-- A formulation of the remaining input using only finite fields and complex numbers.
For each odd prime the point can be chosen independently. -/
theorem pure_mellin_law_of_eight_traces
    (h : ∀ p : ℕ, p.Prime → p ≠ 2 →
      ∃ (F : Type) (_ : Field F) (_ : Fintype F),
        Fintype.card F = (if p % 4 = 1 then p else p ^ 2) ∧
          ∃ y : Fˣ, y ≠ 1 ∧ ConvSquareEightTraces y) :
    ∀ (f : MvPolynomial (Fin 3) ℂ), ∃ C : ℝ, 0 < C ∧
      ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K]
        (hq : Fintype.card K % 4 = 1),
        letI : Fintype (MulChar K ℂ) := Fintype.ofFinite _
        letI : DecidableEq (MulChar K ℂ) := Classical.decEq _
        let adm : Finset (MulChar K ℂ) := Finset.univ.filter (fun η => η ^ 4 ≠ 1)
        adm.Nonempty →
        let χℂ : MulChar K ℂ := (quadraticChar K).ringHomComp (Int.castRingHom ℂ)
        ‖(adm.card : ℂ)⁻¹ *
          (∑ η ∈ adm,
            MvPolynomial.eval
              ![mellinAdjEig K hq η, mellinSignedSum K hq η,
                mellinSignedSum K hq (η * χℂ)] f) -
          ∫ x in (-1 : ℝ)..1,
            ((1 / (Real.pi * Real.sqrt (1 - x ^ 2)) : ℝ) : ℂ) *
              ∫ y in (-2 : ℝ)..2,
                ((Real.sqrt (4 - y ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
                  ∫ z in (-2 : ℝ)..2,
                    ((Real.sqrt (4 - z ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
                      MvPolynomial.eval ![(x : ℂ), (y : ℂ), (z : ℂ)] f‖ ≤
          C / Real.sqrt (Fintype.card K : ℝ) := by
  apply pure_mellin_law_of_convSquare_weights
  intro p hp hn
  obtain ⟨F, _, _, hb, y, hy, ht⟩ := h p hp hn
  have hf : Fintype.card F % 4 = 1 := by
    have ho := Nat.odd_iff.mp (hp.odd_of_ne_two hn)
    split_ifs at hb with h₁
    · rw [hb, h₁]
    rw [hb, Nat.pow_mod, show p % 4 = 3 by omega]
  have : Fact (ringChar F ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hf⟩
  obtain ⟨τ⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  exact ⟨F, _, _, inferInstance, τ, hb, finitePointOfFieldPoint (gmBasePoint F y),
    point_ne_one (K := F) one_ne_zero _ (lift_ne y hy 1),
    (convSquare_weights_iff_eight_traces τ hf y hy).mpr ht⟩

end Paley.Arithmetic.MellinMultConv
