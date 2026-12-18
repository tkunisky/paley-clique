/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinCubicCharThreeAndIntegralWeights
public import Paley.Arithmetic.MellinCubicGoodTwistExclusion
public import Paley.Arithmetic.MellinDegreeFourAndOpen
public import WeilConjectures.DeligneLaumon.Reduction.MixedWeightsIn
public import WeilConjectures.DeligneLaumon.Reduction.MixedDual
public import WeilConjectures.WeilSheaf.RealPurity
public import WeilConjectures.WeilSheaf.StalkTensor
import WeilConjectures.EtaleCohomology.Purity.RealSheaves.BoundaryStalkInvariantsUnconditional
import WeilConjectures.EtaleCohomology.Purity.RealSheaves.BoundaryPurity
import WeilConjectures.FieldTheory.TameLaurentSeries
import WeilConjectures.RingTheory.ProEtale.WeaklyEtaleFiber
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Boundary weights and cubic marginal spectra

We prove the boundary-stalk consequence of Deligne, Weil II, 1.8.4 for lisse
2-adic Weil sheaves on smooth geometrically connected curves in odd characteristic.
If the sheaf has real weight `w`, each eigenvalue on the ordinary direct image at
a missing point has weight `w - i` for some natural number `i`.
This does not assert purity of all the graded pieces of the monodromy filtration.

We work directly over the original residue field of size `Q`. On the strictly
henselian trait, the subgroup fixing all 2-power roots of a uniformizer acts through
a finite group. On its invariants a single tame generator `T` suffices. We use
`A = T - 1` and `B = T⁻¹ - 1` in place of a logarithm. For an inertia-fixed
Frobenius eigenvector of eigenvalue `a`, choose a lift under the highest possible
power `A ^ i`. A telescoping tensor sum and its dual give the eigenvalue
`a ^ 2 * Q ^ i` for Frobenius on one tensor square and inverse Frobenius on the
other. We detect these eigenvalues by matrix coefficients on the orbits, so the
chosen lifts need not be eigenvectors. Boundary semicontinuity gives both norm bounds.

Consequently the raw products and marginal spectra have integral weights in all
degrees and phases. For every finite field of cardinality one modulo four the cubic
index vanishes and all four cubic bidegrees have strict decay in every phase.
The last reduction still assumes the even-axis, sign and two multiplicity estimates.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

open AlgebraicGeometry
namespace Paley.Arithmetic.MellinMultConv
open TensorProduct Module
open scoped TensorProduct
local notation "E" => PadicAlgCl 2

/-! ## The two tensor squares -/

section Linear

variable {V : Type} [AddCommGroup V] [Module E V] {G : Type} [Group G]
  (ρ : Representation E G V)

-- A nonzero geometric matrix coefficient detects an eigenvalue on the orbit span.
private lemma orbit_root [FiniteDimensional E V] (F : End E V) (S : Submodule E V)
    (x : V) (hS : ∀ n : ℕ, (F ^ n) x ∈ S) (f : Dual E V)
    (a b : E) (hb : b ≠ 0) (h : ∀ n : ℕ, f ((F ^ n) x) = a ^ n * b) :
    ∃ y ∈ S, y ≠ (0 : V) ∧ F y = a • y := by
  let U := Submodule.span E (Set.range fun n : ℕ ↦ (F ^ n) x)
  have hu : U ≤ S := Submodule.span_le.mpr (Set.range_subset_iff.mpr hS)
  have hh (y : V) (hy : y ∈ U) : F y ∈ U ∧ f (F y) = a * f y := by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨n, rfl⟩ := hy
      rw [← mul_apply_eq_comp, ← pow_succ', h, h, pow_succ' a, mul_assoc]
      exact ⟨Submodule.subset_span ⟨n + 1, rfl⟩, rfl⟩
    | zero => simp
    | add y z _ _ iy iz => simp [U.add_mem iy.1 iz.1, iy.2, iz.2, mul_add]
    | smul c y _ iy => simp [U.smul_mem c iy.1, iy.2, mul_left_comm]
  by_contra! hc
  let L := F - a • (1 : End E V)
  have hl (y : V) (hy : y ∈ U) : L y ∈ U := U.sub_mem (hh y hy).1 (U.smul_mem a hy)
  have hi : Function.Injective (L.restrict hl) := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    by_contra hn
    exact hc y (hu y.property) (by simpa using hn) (sub_eq_zero.mp (congrArg Subtype.val hy))
  have hx : x ∈ U := Submodule.subset_span ⟨0, by simp⟩
  obtain ⟨y, hy⟩ := LinearMap.surjective_of_injective hi ⟨x, hx⟩
  have h0 : f x = 0 := by
    rw [← show L y = x from congrArg Subtype.val hy]
    simp [L, (hh y y.property).2]
  exact hb (by simpa [h0] using (h 0).symm)

private lemma maximal_lift [FiniteDimensional E V] (A : End E V) (S : Submodule E V)
    {v : V} (hv : v ∈ S) (hv' : v ≠ 0) (ha : A v = 0) :
    ∃ (j : ℕ) (w : V) (f : Dual E V), w ∈ S ∧ (A ^ j) w = v ∧
      f v ≠ 0 ∧ ∀ u ∈ S, f ((A ^ (j + 1)) u) = 0 := by
  classical
  let P (i : ℕ) := v ∈ S.map (A ^ i)
  let d := finrank E V
  have h0 : P 0 := ⟨v, hv, by simp⟩
  let j := Nat.findGreatest P d
  obtain ⟨w, hw, hw'⟩ := show P j from Nat.findGreatest_spec (Nat.zero_le d) h0
  have hj : j < d := by
    by_contra! hn
    have hd : j = d := le_antisymm (Nat.findGreatest_le _) hn
    have hz : w ∈ LinearMap.ker (A ^ (j + 1)) := by
      rw [LinearMap.mem_ker, pow_succ', mul_apply_eq_comp, hw', ha]
    have he := End.ker_pow_le_ker_pow_finrank A _ hz
    rw [LinearMap.mem_ker, ← show j = finrank E V from hd, hw'] at he
    contradiction
  have hn : ¬P (j + 1) := Nat.findGreatest_is_greatest (Nat.lt_succ_self _) hj
  unfold P at hn
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := S.map (A ^ (j + 1))),
    Submodule.mem_dualCoannihilator] at hn
  push Not at hn
  obtain ⟨f, hf, hfv⟩ := hn
  exact ⟨j, w, f, hw, hw', hfv, fun u hu ↦ (Submodule.mem_dualAnnihilator _).mp hf _ ⟨u, hu, rfl⟩⟩

private lemma rep_mul (g h : G) (x : V) : ρ (g * h) x = ρ g (ρ h x) := by
  rw [map_mul, mul_apply_eq_comp]

private lemma fixed_pow (T : End E V) {x : V} (hx : T x = x) (n : ℕ) :
    (T ^ n) x = x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, hx]

private lemma delta_inv (t : G) (x : V) (n : ℕ) :
    ((ρ t⁻¹ - 1) ^ n) x = (-1 : E) ^ n • ρ (t⁻¹ ^ n) (((ρ t - 1) ^ n) x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, LinearMap.sub_apply, one_apply_eq_self,
      ← rep_mul, ← pow_succ', pow_succ (-1 : E), mul_smul, pow_succ' (ρ t - 1),
      mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self, map_sub, ← rep_mul,
      pow_succ t⁻¹, mul_assoc, inv_mul_cancel, mul_one, neg_one_smul, neg_sub]

private def chain (t : G) (w : V) (j : ℕ) : V ⊗[E] V :=
  ∑ r ∈ Finset.range (j + 1),
    ((ρ t⁻¹ - 1) ^ r) w ⊗ₜ[E] ((ρ t - 1) ^ (j - r)) w

-- Moving T to the second factor as an inverse makes the differences telescope.
private lemma chain_fixed (t : G) (w : V) (j : ℕ) (hw : ((ρ t - 1) ^ (j + 1)) w = 0) :
    (ρ.tprod ρ) t (chain ρ t w j) = chain ρ t w j := by
  let A := ρ t - 1
  let B := ρ t⁻¹ - 1
  let f (i : ℕ) := (B ^ i) w ⊗ₜ[E] (A ^ (j + 1 - i)) w
  have hB : (B ^ (j + 1)) w = 0 := by rw [delta_inv ρ, hw, map_zero, smul_zero]
  have he : TensorProduct.map (1 : End E V) (ρ t) (chain ρ t w j) =
      TensorProduct.map (ρ t⁻¹) (1 : End E V) (chain ρ t w j) := by
    rw [← sub_eq_zero, chain, map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine Eq.trans (b := ∑ i ∈ Finset.range (j + 1), (f i - f (i + 1))) ?_ ?_
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have := Finset.mem_range.mp hi
      dsimp only [f]
      rw [show j + 1 - i = j - i + 1 by omega, Nat.add_sub_add_right, pow_succ' A,
        pow_succ' B, mul_apply_eq_comp, mul_apply_eq_comp, map_tmul, map_tmul, one_apply_eq_self,
        one_apply_eq_self]
      simp only [A, B, LinearMap.sub_apply, one_apply_eq_self, tmul_sub, sub_tmul]
      abel
    rw [Finset.sum_range_sub', show f 0 = 0 by simp [f, A, hw],
      show f (j + 1) = 0 by simp [f, hB], sub_zero]
  have hh := congrArg (TensorProduct.map (ρ t) (1 : End E V)) he
  simp only [chain, map_sum, map_tmul, one_apply_eq_self, ← rep_mul, mul_inv_cancel,
    map_one, Representation.tprod_apply] at hh ⊢
  exact hh

private lemma delta_mem (T : End E V) {S : Submodule E V} (hT : ∀ x ∈ S, T x ∈ S)
    {w : V} (hw : w ∈ S) (i : ℕ) : ((T - 1) ^ i) w ∈ S := by
  induction i with
  | zero => simpa using hw
  | succ i ih => rw [pow_succ', mul_apply_eq_comp]; exact S.sub_mem (hT _ ih) ih

private lemma delta_pow (T F : End E V) (Q : ℕ) {S : Submodule E V}
    (hT : ∀ x ∈ S, T x ∈ S) (hF : ∀ x ∈ S, F x ∈ S)
    (ht : ∀ x ∈ S, T (F x) = F ((T ^ Q) x)) (j : ℕ) (x : V) (hx : x ∈ S)
    (hx' : T (((T - 1) ^ j) x) = ((T - 1) ^ j) x) (n : ℕ) :
    ((T - 1) ^ j) ((F ^ n) x) = ((Q : E) ^ j) ^ n • (F ^ n) (((T - 1) ^ j) x) := by
  let A := T - 1
  have hm (k : ℕ) (y : V) (hy : y ∈ S) : (T ^ k) y ∈ S := by
    induction k with
    | zero => simpa using hy
    | succ k ih => rw [pow_succ', mul_apply_eq_comp]; exact hT _ ih
  have step (i : ℕ) (y : V) (hy : y ∈ S) (he : T ((A ^ i) y) = (A ^ i) y) :
      (A ^ i) (F y) = (Q : E) ^ i • F ((A ^ i) y) := by
    induction i generalizing y with
    | zero => simp
    | succ i ih =>
      have hc (k : ℕ) : (A ^ i) ((T ^ k) y - y) = (k : E) • (A ^ (i + 1)) y := by
        induction k with
        | zero => simp
        | succ k hk =>
          rw [show (T ^ (k + 1)) y - y = (T ^ k) (A y) + ((T ^ k) y - y) by
            simp [pow_succ, A, mul_apply_eq_comp], map_add, hk, ← mul_apply_eq_comp,
            (((Commute.refl T).sub_left (Commute.one_left T)).pow_pow i k).eq,
            mul_apply_eq_comp, ← mul_apply_eq_comp (A ^ i) A, ← pow_succ,
            fixed_pow T he, Nat.cast_succ, add_smul, one_smul, add_comm]
      rw [pow_succ, mul_apply_eq_comp, show A (F y) = F ((T ^ Q) y - y) by
          simp [A, ht y hy], ih _ (S.sub_mem (hm Q y hy) hy) (by rw [hc, map_smul, he]),
        hc, map_smul, smul_smul, ← pow_succ, ← pow_succ A]
  have aux (m : ℕ) : (F ^ m) x ∈ S ∧
      (A ^ j) ((F ^ m) x) = ((Q : E) ^ j) ^ m • (F ^ m) ((A ^ j) x) ∧
      T ((A ^ j) ((F ^ m) x)) = (A ^ j) ((F ^ m) x) := by
    induction m with
    | zero => simpa using And.intro hx hx'
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
      refine ⟨hF _ ih.1, ?_, ?_⟩
      · rw [step j _ ih.1 ih.2.2, ih.2.1, map_smul, smul_smul, pow_succ' ((Q : E) ^ j)]
      rw [step j _ ih.1 ih.2.2, map_smul, ht _ (delta_mem T hT ih.1 j), fixed_pow T ih.2.2]
  exact (aux n).2.1

private lemma coeff_chain (t g : G) (j : ℕ) (x : V) (f l : Dual E V)
    (h : ∀ r : ℕ, r ≠ 0 → f (ρ g (((ρ t⁻¹ - 1) ^ r) x)) = 0) :
    dualDistrib E V V (f ⊗ₜ[E] l) ((ρ.tprod ρ) g (chain ρ t x j)) =
      f (ρ g x) * l (ρ g (((ρ t - 1) ^ j) x)) := by
  simp only [chain, map_sum, Representation.tprod_apply, map_tmul, dualDistrib_apply]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos _))]
  · simp
  intro r _ hr
  rw [h r hr, zero_mul]

private lemma chain_orbit (t F : G) (H I : Subgroup G)
    (hI : ∀ g ∈ I, F⁻¹ * g * F ∈ I)
    (ht : ∀ g ∈ H, t⁻¹ * g * t ∈ H) (ht' : ∀ g ∈ H, t * g * t⁻¹ ∈ H)
    (hgen : ∀ y, (ρ.tprod ρ) t y = y → (∀ g ∈ H, (ρ.tprod ρ) g y = y) →
      ∀ g ∈ I, (ρ.tprod ρ) g y = y)
    (w : V) (hw : ∀ g ∈ H, ρ g w = w)
    (j : ℕ) (hz : ((ρ t - 1) ^ (j + 1)) w = 0) (n : ℕ) :
    ((ρ.tprod ρ) F ^ n) (chain ρ t w j) ∈
      Representation.invariants ((ρ.tprod ρ).comp I.subtype) := by
  let S := Representation.invariants (ρ.comp H.subtype)
  have hs : w ∈ S := fun g ↦ hw _ g.property
  have hmem (u : G) (hu : ∀ g ∈ H, u⁻¹ * g * u ∈ H) (x : V) (hx : x ∈ S) :
      ρ u x ∈ S := by
    intro g
    change ρ g.val (ρ u x) = _
    have ha : ρ (u⁻¹ * g.val * u) x = x := hx ⟨_, hu _ g.property⟩
    rw [← rep_mul, show g.val * u = u * (u⁻¹ * g.val * u) by group, rep_mul, ha]
  induction n with
  | zero =>
    rw [pow_zero, one_apply_eq_self]
    intro g
    refine hgen _ (chain_fixed ρ t w j hz) ?_ _ g.property
    intro a ha
    rw [chain, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h₁ := delta_mem _ (hmem t⁻¹ (by simpa using ht')) hs i
    have h₂ := delta_mem _ (hmem t ht) hs (j - i)
    rw [Representation.tprod_apply, map_tmul]
    exact congrArg₂ (TensorProduct.tmul E) (h₁ ⟨a, ha⟩) (h₂ ⟨a, ha⟩)
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    intro g
    let y := ((ρ.tprod ρ) F ^ n) (chain ρ t w j)
    change (ρ.tprod ρ) g.val ((ρ.tprod ρ) F y) = _
    have ha : (ρ.tprod ρ) (F⁻¹ * g.val * F) y = y := ih ⟨_, hI _ g.property⟩
    rw [← rep_mul, show g.val * F = F * (F⁻¹ * g.val * F) by group, rep_mul, ha]

private lemma dual_diff (t : G) (f : Dual E V) (v : V) (i : ℕ) :
    (((ρ.dual t - 1) ^ i) f) v = f (((ρ t⁻¹ - 1) ^ i) v) := by
  induction i generalizing v with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', mul_apply_eq_comp, pow_succ (ρ t⁻¹ - 1), mul_apply_eq_comp]
    change (((ρ.dual t - 1) ^ i) f) (ρ t⁻¹ v) - (((ρ.dual t - 1) ^ i) f) v = _
    rw [ih, ih]
    simp

private lemma fixed_eigen_pow (F : End E V) {x : V} {a : E} (ha : F x = a • x) (n : ℕ) :
    (F ^ n) x = a ^ n • x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_apply_eq_comp, ha, map_smul, ih, smul_smul, pow_succ']

-- Separate the bottom vector from the next image. The separating functional,
-- extended by averaging, supplies a chain for the contragredient action.
private lemma pair_roots [FiniteDimensional E V] (t F : G) (Q : ℕ) (H I : Subgroup G)
    (hI : ∀ g ∈ I, F⁻¹ * g * F ∈ I)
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
    ∃ j : ℕ, let b := a ^ 2 * (Q : E) ^ j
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
  refine ⟨j, ?_, ?_⟩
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

/-! ## The 2-primary quotient of inertia on a strictly henselian trait -/

section Tame

open Polynomial IntermediateField IsLocalRing
open scoped Topology

variable {R L Ω : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [HenselianLocalRing R] [IsSepClosed (ResidueField R)]
  [Field L] [Algebra R L] [IsFractionRing R L]
  [Field Ω] [Algebra L Ω] [Algebra R Ω] [IsScalarTower R L Ω]

omit [HenselianLocalRing R] [IsSepClosed (ResidueField R)] in
private lemma root_degree {π : R} (hp : Irreducible π) {n : ℕ} (hn : n ≠ 0)
    {x : Ω} (hx : x ^ n = algebraMap R Ω π) : finrank L L⟮x⟯ = n := by
  have hm : (X ^ n - C π).Monic := monic_X_pow_sub_C _ hn
  have hd : (X ^ n - C π).natDegree = n := natDegree_X_pow_sub_C _
  have hi : Ideal.span {π} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    exact hp.not_isUnit
  have he := hm.isEisensteinAt_of_mem_of_notMem hi (fun {i} h ↦ by
      rw [hd] at h
      rw [coeff_sub, coeff_X_pow, coeff_C, ite_eq_right h.ne]
      split_ifs <;> simp)
    (by
      rw [coeff_sub, coeff_X_pow, coeff_C, ite_eq_right hn.symm, ite_eq_left rfl,
        zero_sub, Ideal.span_singleton_pow, Ideal.mem_span_singleton, dvd_neg]
      intro h
      have := (pow_dvd_pow_iff hp.ne_zero hp.not_isUnit (n := 2) (m := 1)).mp (by rwa [pow_one])
      omega)
  have hir := he.irreducible ((Ideal.span_singleton_prime hp.ne_zero).mpr hp.prime)
    hm.isPrimitive (by rwa [hd, Nat.pos_iff_ne_zero])
  have h : Irreducible (X ^ n - C (algebraMap R L π)) := by
    simpa using (hm.irreducible_iff_irreducible_map_fraction_map (K := L)).mp hir
  have hr : aeval x (X ^ n - C (algebraMap R L π)) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, ← IsScalarTower.algebraMap_apply, hx, sub_self]
  rw [adjoin.finrank ⟨_, monic_X_pow_sub_C _ hn, hr⟩,
    ← minpoly.eq_of_irreducible_of_monic h hr (monic_X_pow_sub_C _ hn), natDegree_X_pow_sub_C]

-- Each finite Galois extension contains the radical accounting for the entire
-- 2-part of its degree. The stabilizer of that radical therefore has odd order.
variable (L Ω) in
private lemma odd_powers [IsGalois L Ω] {π : R} (hp : Irreducible π)
    (h2 : (2 : ResidueField R) ≠ 0) (g : Gal(Ω/L))
    (hg : ∀ (n : ℕ) (x : Ω), x ^ (2 ^ n) = algebraMap R Ω π → g x = x)
    (U : Set Gal(Ω/L)) (hu : U ∈ 𝓝 1) : ∃ m : ℕ, Odd m ∧ g ^ m ∈ U := by
  obtain ⟨M, _, _, hM⟩ := (krullTopology_mem_nhds_one_iff_of_normal L Ω U).mp hu
  have : IsGalois L M := .mk
  let d := finrank L M
  let n := d.factorization 2
  have hd : 2 ^ n * (d / 2 ^ n) = d := Nat.ordProj_mul_ordCompl_eq_self d 2
  obtain ⟨x, hx⟩ := IsDiscreteValuationRing.exists_pow_eq_algebraMap_of_dvd_finrank
    R L M (N := 2 ^ n) (by push_cast; exact pow_ne_zero n h2) ⟨_, hd.symm⟩ hp
  have hf : AlgEquiv.restrictNormalHom M g ∈ L⟮x⟯.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    rw [← mem_toSubalgebra, adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic x)] at hy
    refine Algebra.adjoin_le (S := AlgHom.equalizer
      ((AlgEquiv.restrictNormalHom M g).toAlgHom) (AlgHom.id L M))
      (Set.singleton_subset_iff.mpr ?_) hy
    exact Subtype.ext ((AlgEquiv.restrictNormalHom_apply M g x).trans
      (hg n x (by rw [← IntermediateField.coe_pow, hx]; rfl)))
  have hcard : Nat.card L⟮x⟯.fixingSubgroup = d / 2 ^ n := by
    rw [IsGalois.card_fixingSubgroup_eq_finrank]
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ n)
    rw [hd, ← root_degree (L := L) hp (by positivity : 2 ^ n ≠ 0) hx, finrank_mul_finrank]
  have h := congrArg Subtype.val (pow_card_eq_one'
    (x := (⟨_, hf⟩ : L⟮x⟯.fixingSubgroup)))
  rw [hcard, Subgroup.coe_pow, Subgroup.coe_one, ← map_pow] at h
  refine ⟨_, Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two
    (show d ≠ 0 from finrank_pos.ne')), hM ?_⟩
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  intro y hy
  have hh := AlgEquiv.restrictNormalHom_apply M (g ^ (d / 2 ^ n)) ⟨y, hy⟩
  rw [h, AlgEquiv.one_apply] at hh
  exact hh.symm

variable (L Ω) in
private lemma tame_generator [IsGalois L Ω] [IsSepClosed Ω] {π : R} (hp : Irreducible π)
    (h2 : (2 : ResidueField R) ≠ 0) (h2' : (2 : Ω) ≠ 0) :
    ∃ t : Gal(Ω/L), ∀ g : Gal(Ω/L), ∃ u ∈ closure (Set.range fun i : ℕ ↦ t ^ i),
      ∀ (n : ℕ) (x : Ω), x ^ (2 ^ n) = algebraMap R Ω π → u x = g x := by
  have hi := (IsFractionRing.injective R L)
  have hi' : Function.Injective (algebraMap R Ω) := by
    rw [IsScalarTower.algebraMap_eq R L Ω]
    exact (algebraMap L Ω).injective.comp hi
  let p := algebraMap R Ω π
  have hp' : p ≠ 0 := (map_ne_zero_iff _ hi').mpr hp.ne_zero
  have : NeZero ((2 : ℕ) : Ω) := ⟨by simpa using h2'⟩
  obtain ⟨y, hy⟩ := IsSepClosed.exists_pow_nat_eq p 2
  obtain ⟨t, ht⟩ : ∃ t : Gal(Ω/L), t y ≠ y := by
    by_contra! hh
    have h := (InfiniteGalois.mem_bot_iff_fixed (k := L) y).mpr hh
    have hd := root_degree (L := L) hp (by decide) hy
    rw [adjoin_simple_eq_bot_iff.mpr h, IntermediateField.finrank_bot] at hd
    contradiction
  have ht' (x : Ω) (hx : x ^ 2 = p) : t x ≠ x := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hx.trans hy.symm) with h | h <;> simp [h, ht]
  have hζ (n : ℕ) : ∃ ζ : Ω, IsPrimitiveRoot ζ (2 ^ n) ∧ ∀ g : Gal(Ω/L), g ζ = ζ := by
    obtain ⟨z, hz⟩ := HenselianLocalRing.exists_isPrimitiveRoot (A := R) (N := 2 ^ n)
      (by push_cast; exact pow_ne_zero _ h2)
    exact ⟨_, hz.map_of_injective hi', fun g ↦ by
      rw [IsScalarTower.algebraMap_apply R L Ω, AlgEquiv.commutes]⟩
  have ratio (n : ℕ) {x y : Ω} (hx : x ^ (2 ^ n) = p) (hy : y ^ (2 ^ n) = p)
      (g : Gal(Ω/L)) : g (x / y) = x / y := by
    obtain ⟨z, hz, hgz⟩ := hζ n
    obtain ⟨i, -, he⟩ := hz.eq_pow_of_pow_eq_one (ξ := x / y) (by
      rw [div_pow, hx, hy, div_self hp'])
    rw [← he, map_pow, hgz]
  refine ⟨t, fun g ↦ ?_⟩
  let B (n : ℕ) := {u : Gal(Ω/L) | ∀ x : Ω, x ^ (2 ^ n) = p → u x = g x}
  let S := closure (Set.range fun i : ℕ ↦ t ^ i)
  have hc (n : ℕ) : IsClosed (S ∩ B n) := by
    refine isClosed_closure.inter ?_
    simp only [B, Set.ofPred_forall]
    exact isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦
      WeilGroup.isClosed_setOf_algEquiv_apply_eq _ _
  have hm : Antitone fun n ↦ S ∩ B n := by
    refine antitone_nat_of_succ_le fun n u hu ↦ ⟨hu.1, fun x hx ↦ ?_⟩
    obtain ⟨w, hw⟩ := IsSepClosed.exists_pow_nat_eq x 2
    rw [← hw, map_pow, map_pow, hu.2 w (by rw [pow_succ', pow_mul, hw, hx])]
  have hn (n : ℕ) : (S ∩ B n).Nonempty := by
    have : NeZero ((↑(2 ^ n : ℕ)) : Ω) := ⟨by push_cast; exact pow_ne_zero _ h2'⟩
    obtain ⟨w, hw⟩ := IsSepClosed.exists_pow_nat_eq p (2 ^ n)
    have hw0 : w ≠ 0 := fun e ↦ hp' (by rw [← hw, e, zero_pow (by positivity)])
    have hg (u : Gal(Ω/L)) : u w ^ (2 ^ n) = p := by
      rw [← map_pow, hw, show p = _ from IsScalarTower.algebraMap_apply R L Ω π,
        AlgEquiv.commutes]
    obtain ⟨z, hz, -⟩ := hζ n
    obtain ⟨i, -, hi⟩ := hz.eq_pow_of_pow_eq_one (ξ := t w / w)
      (by rw [div_pow, hg, hw, div_self hp'])
    have hz' : IsPrimitiveRoot (t w / w) (2 ^ n) := by
      rw [← hi]
      apply hz.pow_of_coprime
      cases n with
      | zero => simp
      | succ n =>
        apply Nat.Coprime.pow_right
        rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
        rintro ⟨k, hk⟩
        apply ht' (w ^ (2 ^ n)) (by rw [← pow_mul, ← pow_succ, hw])
        rw [map_pow, ← div_eq_one_iff_eq (pow_ne_zero _ hw0), ← div_pow, ← hi, ← pow_mul,
          hz.pow_eq_one_iff_dvd]
        exact ⟨k, by rw [hk, pow_succ]; ring⟩
    obtain ⟨m, -, he⟩ := hz'.eq_pow_of_pow_eq_one (ξ := g w / w)
      (by rw [div_pow, hg, hw, div_self hp'])
    have hpow (k : ℕ) : (t ^ k) w = (t w / w) ^ k * w := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, ratio n (hg t) hw,
          pow_succ, mul_assoc, div_mul_cancel₀ _ hw0]
    refine ⟨_, subset_closure ⟨m, rfl⟩, fun x hx ↦ ?_⟩
    rw [← div_mul_cancel₀ x hw0, map_mul, ratio n hx hw, map_mul, ratio n hx hw,
      hpow, he, div_mul_cancel₀ _ hw0]
  obtain ⟨u, hu⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _
    hm.directed_ge hn (fun i ↦ (hc i).isCompact) hc
  exact ⟨u, (Set.mem_iInter.mp hu 0).1, fun n ↦ (Set.mem_iInter.mp hu n).2⟩

end Tame

/-! ## Finite image on the kernel and averaging -/

section FiniteImage

open scoped Topology
open IsUltrametricDist

private lemma odd_power_bound {d : ℕ} (M : Matrix (Fin d) (Fin d) E) (r : ℝ)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hM : ∀ i j, ‖(M - 1) i j‖ ≤ r)
    (m : ℕ) (hm : Odd m) (i j : Fin d) (h : ‖(M ^ m - 1) i j‖ ≤ r * r) :
    ‖(M - 1) i j‖ ≤ r * r := by
  let D := M - 1
  have hD (n : ℕ) (a b : Fin d) : ‖(M ^ n - 1) a b‖ ≤ r ∧
      ‖(M ^ n - 1 - (n : E) • D) a b‖ ≤ r * r := by
    induction n generalizing a b with
    | zero => simp [hr, mul_nonneg hr hr]
    | succ n ih =>
      have hp : ‖((M ^ n - 1) * D) a b‖ ≤ r * r := by
        rw [Matrix.mul_apply]
        exact norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hr hr) fun k _ ↦ by
          rw [norm_mul]
          exact mul_le_mul (ih a k).1 (hM k b) (norm_nonneg _) hr
      have he : M ^ (n + 1) - 1 = M ^ n - 1 + D + (M ^ n - 1) * D := by
        simp only [D, pow_succ, mul_sub, sub_mul, one_mul, mul_one]
        abel
      rw [he, Matrix.add_apply, Matrix.add_apply]
      refine ⟨(norm_add_le_max _ _).trans (max_le ((norm_add_le_max _ _).trans
        (max_le (ih a b).1 (hM a b))) (hp.trans (mul_le_of_le_one_right hr hr'))), ?_⟩
      rw [Nat.cast_succ, add_smul, one_smul, show M ^ n - 1 + D + (M ^ n - 1) * D -
        ((n : E) • D + D) = (M ^ n - 1 - (n : E) • D) + (M ^ n - 1) * D by abel,
        Matrix.add_apply]
      exact (norm_add_le_max _ _).trans (max_le (ih a b).2 hp)
  have hu : ‖(m : E)‖ = 1 := by
    rw [← map_natCast (algebraMap (Padic 2) E), norm_algebraMap',
      Padic.norm_natCast_eq_one_iff, Nat.coprime_two_left]
    exact hm
  have h' := (norm_add_le_max ((M ^ m - 1) i j) (-((M ^ m - 1 - (m : E) • D) i j))).trans
    (max_le h (by rw [norm_neg]; exact (hD m i j).2))
  rwa [← sub_eq_add_neg, Matrix.sub_apply (M ^ m - 1), sub_sub_cancel, Matrix.smul_apply,
    smul_eq_mul, norm_mul, hu, one_mul] at h'

variable {V : Type} [AddCommGroup V] [Module E V] {G : Type} [Group G]

private lemma finite_odd_image [FiniteDimensional E V] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (ρ : Representation E G V)
    (hρ : ∀ (f : Dual E V) (x : V), Continuous fun g ↦ f (ρ g x))
    (ho : ∀ g : G, ∀ U : Set G, U ∈ 𝓝 1 → ∃ m : ℕ, Odd m ∧ g ^ m ∈ U) :
    (Set.range ρ).Finite := by
  let b := finBasis E V
  let e := LinearMap.toMatrixAlgEquiv b
  let M (g : G) := e (ρ g)
  have h (r : ℝ) (hr : 0 < r) :
      ∀ᶠ g in 𝓝 (1 : G), ∀ i j, ‖(M g - 1) i j‖ < r := by
    refine Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦ ?_
    have hc : Continuous fun g ↦ M g i j := by
      simpa only [M, e, LinearMap.toMatrixAlgEquiv_apply, Basis.coord_apply] using
        hρ (b.coord i) (b j)
    simp only [Matrix.sub_apply]
    exact ((hc.sub continuous_const).norm.continuousAt).eventually_lt continuousAt_const
      (by simp [M, hr])
  have hk : ∀ᶠ g in 𝓝 (1 : G), ρ g = 1 := by
    refine (h (1 / 2) (by norm_num)).mono fun g hg ↦ ?_
    have hh (n : ℕ) (i j) : ‖(M g - 1) i j‖ ≤ (1 / 2 : ℝ) ^ (n + 1) := by
      induction n generalizing i j with
      | zero => simpa using (hg i j).le
      | succ n ih =>
        let r := (1 / 2 : ℝ) ^ (n + 1)
        have hr : r ≤ 1 / 2 := by
          rw [show r = (1 / 2 : ℝ) ^ n * (1 / 2) from pow_succ _ _]
          exact mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
        obtain ⟨m, hm, he⟩ := ho g _ (h (r * r) (by unfold r; positivity))
        rw [pow_succ _ (n + 1)]
        refine (odd_power_bound (M g) r (by positivity) (by linarith) ih m hm i j ?_).trans
          (mul_le_mul_of_nonneg_left hr (by positivity))
        have he' : ‖(M (g ^ m) - 1) i j‖ < r * r := he i j
        simpa only [M, map_pow] using he'.le
    apply e.injective
    rw [map_one, ← sub_eq_zero]
    ext i j
    by_contra hn
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr hn)
      (show (1 / 2 : ℝ) < 1 by norm_num)
    exact (not_lt_of_ge ((hh n i j).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ _)))) hn
  apply IsLocallyConstant.range_finite
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have ht : Filter.Tendsto (fun y ↦ g⁻¹ * y) (𝓝 g) (𝓝 1) := by
    have he : Continuous (fun y : G ↦ g⁻¹ * y) := continuous_const.mul continuous_id
    simpa only [inv_mul_cancel] using he.tendsto g
  exact (ht.eventually hk).mono fun y hy ↦ by
    rw [← mul_inv_cancel_left g y, map_mul, show ρ (g⁻¹ * y) = 1 from hy, mul_one]

private lemma averaging (ρ : Representation E G V) (H : Subgroup G)
    (hf : (ρ '' (H : Set G)).Finite) (t : G) (ht : ∀ g ∈ H, t⁻¹ * g * t ∈ H) :
    ∃ (P : End E V) (c : E), c ≠ 0 ∧ (∀ x, ∀ g ∈ H, ρ g (P x) = P x) ∧
      (∀ x, ∀ g ∈ H, P (ρ g x) = P x) ∧
      (∀ x, (∀ g ∈ H, ρ g x = x) → P x = c • x) ∧
      ∀ x, P (ρ t x) = ρ t (P x) := by
  classical
  let B := ρ '' (H : Set G)
  let _ : Fintype B := hf.fintype
  have : Nonempty B := ⟨⟨_, 1, H.one_mem, rfl⟩⟩
  let P : End E V := ∑ b : B, b.val
  have inv (a b : G) (h : ∀ g ∈ H, a * g * b ∈ H) :
      ρ a * P * ρ b = P := by
    let f (y : B) : B := ⟨ρ a * y.val * ρ b, by
      obtain ⟨g, hg, he⟩ := y.property
      exact ⟨_, h g hg, by rw [map_mul, map_mul, he]⟩⟩
    have hi : Function.Injective f := by
      intro y z he
      have hh := congrArg (fun d : B ↦ ρ a⁻¹ * d.val * ρ b⁻¹) he
      simp only [f, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul] at hh
      simp only [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one] at hh
      exact Subtype.ext hh
    unfold P
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Fintype.sum_bijective f ⟨hi, Finite.surjective_of_injective hi⟩ _ _ (fun _ ↦ rfl)
  refine ⟨P, Fintype.card B, by positivity, ?_, ?_, ?_, ?_⟩
  · intro x g hg
    have hh := inv g 1 (fun u hu ↦ by simpa using H.mul_mem hg hu)
    rw [map_one, mul_one] at hh
    rw [← mul_apply_eq_comp, hh]
  · intro x g hg
    have hh := inv 1 g (fun u hu ↦ by simpa using H.mul_mem hu hg)
    rw [map_one, one_mul] at hh
    rw [← mul_apply_eq_comp, hh]
  · intro x hx
    have hh (y : B) : y.val x = x := by
      obtain ⟨g, hg, he⟩ := y.property
      exact he ▸ hx g hg
    simp [P, LinearMap.sum_apply, hh, Nat.cast_smul_eq_nsmul]
  intro x
  have hh := congrArg (ρ t * ·) (inv t⁻¹ t ht)
  simp only [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul] at hh
  rw [← mul_apply_eq_comp, hh, mul_apply_eq_comp]

end FiniteImage

/-! ## A uniformizer in the inertia invariants -/

section LocalRing

open IsLocalRing

private lemma maximal_weakly_etale {A B : Type} [CommRing A] [CommRing B] [IsLocalRing B]
    [Algebra A B] [Algebra.WeaklyEtale A B] (m : Ideal A) [m.IsMaximal] :
    maximalIdeal B ≤ m.map (algebraMap A B) := by
  let _ : Field (A ⧸ m) := Ideal.Quotient.field m
  have : Ring.AbsolutelyFlat ((A ⧸ m) ⊗[A] B) :=
    Ring.AbsolutelyFlat.of_flat_lmul' (A ⧸ m) _ (Algebra.WeaklyEtale.flat_lmul' _ _)
  let J := m.map (algebraMap A B)
  let φ : (A ⧸ m) ⊗[A] B →ₐ[A] B ⧸ J :=
    Algebra.TensorProduct.lift (Ideal.Quotient.liftₐ m (Algebra.ofId A (B ⧸ J))
      fun _ h ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ h))
      (Ideal.Quotient.mkₐ A J) fun _ _ ↦ mul_comm _ _
  intro x hx
  obtain ⟨y, hy⟩ := Ring.AbsolutelyFlat.exists_eq_mul_self_mul ((1 : A ⧸ m) ⊗ₜ[A] x)
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (φ y)
  have he : x * (1 - x * b) ∈ J := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have h := congrArg φ hy
    have hφ : φ ((1 : A ⧸ m) ⊗ₜ[A] x) = Ideal.Quotient.mk J x := by
      unfold φ
      erw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
      rfl
    rw [map_mul, map_mul, hφ] at h
    rw [mul_sub, mul_one, ← mul_assoc, map_sub, map_mul, map_mul, hb]
    exact sub_eq_zero.mpr h
  have hu : IsUnit (1 - x * b) := by
    rw [← notMem_maximalIdeal]
    intro h
    exact (maximalIdeal.isMaximal B).ne_top ((Ideal.eq_top_iff_one _).mpr
      (by simpa using Ideal.add_mem _ h (Ideal.mul_mem_right b _ hx)))
  exact (Ideal.mul_unit_mem_iff_mem _ hu).mp he

variable {A : Type} [CommRing A] [IsDedekindDomain A] (k : Type) [Field k]
  {Ω : Type} [Field Ω] [Algebra A k] [IsFractionRing A k] [Algebra k Ω]
  [Algebra A Ω] [IsScalarTower A k Ω] [IsGalois k Ω]
  (m : Ideal A) [m.IsMaximal] [PerfectField m.ResidueField]
  (Q : Ideal (integralClosure A Ω)) [Q.IsMaximal] [Q.LiesOver m]

local notation "R" => Ideal.inertiaInvariants k Q

private lemma uniformizer [IsLocalRing R] (hm : m ≠ ⊥) :
    ∃ r ∈ m, r ≠ (0 : A) ∧ Prime (algebraMap A R r) := by
  obtain ⟨r, hr, hr'⟩ := m.exists_mem_pow_notMem_pow_succ hm
    (inferInstance : m.IsMaximal).ne_top 1
  rw [pow_one] at hr
  have hr0 : r ≠ 0 := fun he ↦ hr' (he.symm ▸ Ideal.zero_mem _)
  have hi : Function.Injective (algebraMap A Ω) := by
    rw [IsScalarTower.algebraMap_eq A k Ω]
    exact (algebraMap k Ω).injective.comp (IsFractionRing.injective _ _)
  have hz : algebraMap A R r ≠ 0 := by
    intro h
    apply hr0
    apply hi
    rw [← (Ideal.inertiaInvariantsToField k Q).commutes, h, map_zero, map_zero]
  have hne : ¬IsUnit (algebraMap A R r) := by
    intro hu
    have h : IsUnit (algebraMap A (Localization.AtPrime Q) r) :=
      hu.map (Ideal.inertiaInvariants k Q).val
    rw [IsScalarTower.algebraMap_apply A (integralClosure A Ω) (Localization.AtPrime Q),
      ← notMem_maximalIdeal, IsLocalization.AtPrime.to_map_mem_maximal_iff _ Q] at h
    rw [Ideal.over_def Q m] at hr
    exact h hr
  refine ⟨r, hr, hr0, (Ideal.span_singleton_prime hz).mp ?_⟩
  suffices Ideal.span {algebraMap A R r} = maximalIdeal R by rw [this]; infer_instance
  have := Ideal.indEtale_inertiaInvariants k m Q
  have : Algebra.WeaklyEtale A R := Algebra.IndEtale.weaklyEtale
  refine le_antisymm ((Ideal.span_singleton_le_iff_mem _).mpr hne)
    ((maximal_weakly_etale (B := R) m).trans (Ideal.map_le_iff_le_comap.mpr ?_))
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hr)
  have hj : ¬J ≤ m := by
    intro h
    apply hr'
    rw [pow_succ, pow_one]
    exact (show Ideal.span {r} ≤ m * m by rw [hJ]; gcongr) (Ideal.mem_span_singleton_self _)
  obtain ⟨u, hu, hu'⟩ := Set.not_subset.mp hj
  have hu0 := Ideal.isUnit_algebraMap_inertiaInvariants k m Q hu'
  intro x hx
  rw [Ideal.mem_comap, ← Ideal.mul_unit_mem_iff_mem _ hu0, ← map_mul]
  have he : x * u ∈ Ideal.span {r} := hJ.symm ▸ Ideal.mul_mem_mul hx hu
  exact Ideal.mem_span_singleton.mpr (map_dvd _ (Ideal.mem_span_singleton.mp he))

include m in
omit [PerfectField m.ResidueField] in
private lemma local_dvr {r : A} (hr : r ∈ m) (hp : Prime (algebraMap A R r)) :
    IsDiscreteValuationRing R := by
  refine .ofHasUnitMulPowIrreducibleFactorization ⟨_, hp.irreducible, fun {x} hx ↦ ?_⟩
  obtain ⟨n, hn⟩ := Ideal.exists_dvd_pow_inertiaInvariants k m Q hr hx
  obtain ⟨i, -, hi⟩ := (dvd_prime_pow hp n).mp hn
  exact ⟨i, hi.symm⟩

end LocalRing

/-! ## Continuity of the map to the fundamental group -/

section Continuity

open CategoryTheory PreGaloisCategory Scheme Scheme.FiniteEtale

variable {k L Ω : Type} [Field k] [Field L] [Field Ω] [Algebra k L] [Algebra k Ω]
  [Algebra L Ω] [IsScalarTower k L Ω] [Algebra.IsAlgebraic L Ω]

private lemma spec_closed {X : Scheme} (x y : Spec (.of Ω) ⟶ X) :
    IsClosed {g : Gal(Ω/L) | Spec.map (CommRingCat.ofHom (g : Ω →+* Ω)) ≫ x = y} := by
  by_cases h : ∃ g : Gal(Ω/L), Spec.map (CommRingCat.ofHom (g : Ω →+* Ω)) ≫ x = y
  · obtain ⟨g, rfl⟩ := h
    obtain ⟨⟨z, a⟩, rfl⟩ := (Scheme.SpecToEquivOfField Ω X).symm.surjective x
    simp only [Scheme.SpecToEquivOfField, Equiv.coe_fn_symm_mk, ← Category.assoc,
      cancel_mono, ← Spec.map_comp, Spec.map_inj]
    have he (f : Gal(Ω/L)) :
        a ≫ CommRingCat.ofHom (f : Ω →+* Ω) = a ≫ CommRingCat.ofHom (g : Ω →+* Ω) ↔
          ∀ r, f (a r) = g (a r) :=
      ⟨fun e r ↦ ConcreteCategory.congr_hom e r, fun e ↦ CommRingCat.hom_ext (RingHom.ext e)⟩
    simp only [he, Set.ofPred_forall]
    exact isClosed_iInter fun _ ↦ WeilGroup.isClosed_setOf_algEquiv_apply_eq _ _
  push Not at h
  simp [h]

private lemma continuous_by_fibers {X G : Type*} [TopologicalSpace X] [Group X]
    [IsTopologicalGroup X] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] {C : Type*} [Category C] [GaloisCategory C]
    (B : C ⥤ FintypeCat) [FiberFunctor B] [∀ P, MulAction G (B.obj P)]
    [IsFundamentalGroup B G] (f : X →* G)
    (h : ∀ P (x y : B.obj P), IsClosed {g : X | f g • x = y}) : Continuous f := by
  let φ := (toAut B G).comp f
  have hc : Continuous φ := by
    apply continuous_of_continuousAt_one
    rw [continuousAt_def, map_one]
    intro A hA
    obtain ⟨P, _, hP⟩ := ((nhds_one_has_basis_stabilizers B).mem_iff' A).mp hA
    let s := {g : X | f g • P.pt = P.pt}
    have hs : IsOpen s := by
      apply isClosed_compl_iff.mp
      have he : sᶜ = ⋃ y : {y // y ≠ P.pt}, {g : X | f g • P.pt = y.val} := by
        ext g
        simp [s]
      rw [he]
      exact isClosed_iUnion_of_finite fun y ↦ h _ P.pt y.val
    rw [mem_nhds_iff]
    exact ⟨s, fun g hg ↦ hP (show φ g ∈ MulAction.stabilizer (Aut B) P.pt from hg),
      hs, by simp [s]⟩
  have he : (fun x ↦ (toAutHomeo B G).symm (φ x)) = f := by
    funext x
    exact (toAutHomeo B G).symm_apply_apply (f x)
  rw [← he]
  exact (toAutHomeo B G).symm.continuous.comp hc

private lemma continuous_path [IsSepClosed Ω] {Y : Scheme} [ConnectedSpace Y]
    (u : Spec (.of k) ⟶ Y) {Ω' : Type} [Field Ω'] [IsSepClosed Ω']
    {s : Spec (.of Ω') ⟶ Y} (τ : fiber (pointOfAlgebra Ω u) ≅ fiber s)
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [∀ P, MulAction G ((fiber s).obj P)] [IsFundamentalGroup (fiber s) G] :
    Continuous ((galoisToFundamentalGroup u τ G).comp
      (AlgEquiv.restrictScalarsHom k : Gal(Ω/L) →* Gal(Ω/k))) := by
  apply continuous_by_fibers (fiber s)
  intro P x y
  obtain ⟨a, rfl⟩ : ∃ a, τ.hom.app P a = x :=
    ⟨τ.inv.app P x, ConcreteCategory.congr_hom (τ.inv_hom_id_app _) x⟩
  obtain ⟨b, rfl⟩ : ∃ b, τ.hom.app P b = y :=
    ⟨τ.inv.app P y, ConcreteCategory.congr_hom (τ.inv_hom_id_app _) y⟩
  have hi : Function.Injective (τ.hom.app P) :=
    (ConcreteCategory.bijective_of_isIso _).injective
  have he (c : (fiber (pointOfAlgebra Ω u)).obj P) : c = b ↔ c.left = b.left :=
    ⟨fun h ↦ by rw [h], fiber_ext _⟩
  simp only [MonoidHom.comp_apply, galoisToFundamentalGroup_smul, hi.eq_iff, he,
    galoisToAut_hom_app_left]
  exact spec_closed a.left b.left

end Continuity

/-! ## From tame generators to Frobenius eigenvalues -/

section TameAction

open IsLocalRing
open scoped Topology

variable {G V : Type} [Group G] [AddCommGroup V] [Module E V] [FiniteDimensional E V]
  {R L Ω : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [HenselianLocalRing R] [IsSepClosed (ResidueField R)]
  [Field L] [Algebra R L] [IsFractionRing R L] [Field Ω] [Algebra L Ω]
  [Algebra R Ω] [IsScalarTower R L Ω] [IsGalois L Ω] [IsSepClosed Ω]

private lemma tame_roots {π : R} (hp : Irreducible π)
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
    ∃ j : ℕ, let b := a ^ 2 * (Q : E) ^ j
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
  refine pair_roots ρ (f t) F Q H I ?_ hI h' (hnorm t) ?_ ?_ P c hc' hp₁ hp₂ hp₃ hp₄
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

local notation "pt" k:max => Spec (CommRingCat.of k)

section Geometry

variable {K : Type} [Field K] [Finite K] [Fact (ringChar K ≠ 2)]

omit [Finite K] in
private lemma odd_field {D : Type} [Field D] (f : K →+* D) : (2 : D) ≠ 0 := by
  have ht : (2 : K) ≠ 0 := fun h ↦ (Fact.out : ringChar K ≠ 2)
    (CharP.ringChar_of_prime_eq_zero Nat.prime_two (by simpa using h))
  simpa only [map_ofNat] using (map_ne_zero f).mpr ht

private lemma roots_frob {Ω : Type} [Field Ω] (e : AlgebraicClosure K →+* Ω)
    (σ : Ω ≃+* Ω) (d : ℕ)
    (hf : ∀ y, σ (e y) = e (letI := Fintype.ofFinite K
      (FiniteField.geometricFrobeniusAlgEquivOfAlgebraic K (AlgebraicClosure K) ^ d) y))
    (n : ℕ) (x : Ω) (hx : x ^ (2 ^ n) = 1) : σ (x ^ (Nat.card K ^ d)) = x := by
  let := Fintype.ofFinite K
  have : NeZero (↑(2 ^ n : ℕ) : AlgebraicClosure K) :=
    ⟨by simp only [Nat.cast_pow, Nat.cast_ofNat]
        exact pow_ne_zero n (odd_field (algebraMap K _))⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure K) (2 ^ n)
  obtain ⟨i, -, rfl⟩ := (hζ.map_of_injective e.injective).eq_pow_of_pow_eq_one hx
  rw [← map_pow, ← map_pow, hf]
  apply congrArg e
  rw [FiniteField.geometricFrobeniusAlgEquivOfAlgebraic_eq_inv, inv_pow,
    AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq, AlgEquiv.coe_pow,
    FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, Nat.card_eq_fintype_card]

section Inertia

variable {A k Ω G V : Type} [CommRing A] [IsDedekindDomain A] [Field k] [Field Ω]
  [Algebra A k] [IsFractionRing A k] [Algebra k Ω] [Algebra A Ω] [IsScalarTower A k Ω]
  [_root_.IsGalois k Ω] [IsSepClosed Ω] [Group G] [AddCommGroup V] [Module E V]
  [FiniteDimensional E V] (m : Ideal A) [m.IsMaximal] [PerfectField m.ResidueField]
  (P : Ideal (integralClosure A Ω)) [P.IsMaximal] [P.LiesOver m]

local notation "L" => IntermediateField.fixedField (P.inertia Gal(Ω/k))

set_option Elab.async false in
omit [Finite K] in
private lemma inertia_roots [hh : IsStrictlyHenselianLocalRing (Ideal.inertiaInvariants k P)]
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
    ∃ j : ℕ, let b := a ^ 2 * (Q : E) ^ j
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
  have hres := tame_roots (R := R) (G := G) (V := V) (Ω := Ω) («L» := L)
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
private lemma local_roots (z : ↥((Set.range j.base)ᶜ))
    {V : Type} [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    (ρ : Representation E (WU).carrier V) (hl : (WU).IsLisse 2 ρ) (v : V)
    (hv : ∀ g ∈ (BD).inertia z, ρ g v = v) (hne : v ≠ 0) (a : E)
    (ha : ρ ((BD).residueFrobenius z) v = a • v) :
    ∃ i : ℕ, let b := a ^ 2 * ((C ↘ pt K).residueCard z.val : E) ^ i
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
  have hres := inertia_roots (A := Γ(C, c.W)) (k := C.functionField) («Ω» := Ω)
    (G := (WU).carrier) (V := V) (hh := hh) c.ideal c.point hm
    (sectionsStructHom (k₀ := K) hW) h2' ((C ↘ pt K).residueCard z.val)
    σ hζ ((BD).residueFrobenius z) ((BD).inertia z) f hf hI hc ρ h0 h1 h2b v hv hne a ha
  exact hres

end Geometry

/-! ## Weights on the open curve and at the boundary -/

private lemma norm_eq_shift (ι : E →+* ℂ) (Q : ℕ) (hq : 0 < Q) (w : ℝ) (i : ℕ) (a : E)
    (ha : a ≠ 0) (hu : ‖ι (a ^ 2 * (Q : E) ^ i)‖ ≤ (Q : ℝ) ^ w)
    (hl : ‖ι (a ^ 2 * (Q : E) ^ i)⁻¹‖ ≤ (Q : ℝ) ^ (-w)) :
    ‖ι a‖ ^ 2 = (Q : ℝ) ^ (w - i) := by
  have hq' : (0 : ℝ) < Q := by exact_mod_cast hq
  have hb : 0 < ‖ι (a ^ 2 * (Q : E) ^ i)‖ := by
    rw [norm_pos_iff, map_ne_zero]
    exact mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ (Nat.cast_ne_zero.mpr hq.ne'))
  rw [map_inv₀, norm_inv, Real.rpow_neg hq'.le, inv_le_inv₀ hb (by positivity)] at hl
  have he := le_antisymm hu hl
  rw [map_mul, map_pow, map_pow, map_natCast, norm_mul, norm_pow, norm_pow, Complex.norm_natCast]
    at he
  rw [Real.rpow_sub hq', Real.rpow_natCast, eq_div_iff (by positivity)]
  exact he

private lemma reverse_eigen {G V : Type} [Group G] [AddCommGroup V] [Module E V]
    (ρ : Representation E G V) (g : G) (b : E) (v : V) (hne : v ≠ 0)
    (h : ρ g⁻¹ v = b • v) : ρ g v = b⁻¹ • v := by
  have he : v = b • ρ g v := by
    rw [← map_smul, ← h, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]
    rfl
  have hb : b ≠ 0 := fun h0 ↦ hne (by simpa [h0] using he)
  exact (inv_smul_eq_iff₀ hb).2 he |>.symm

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

omit [Nonempty U] in
include hst in
private lemma pure_rep (A : Sh) {w : ℝ} (hw : A.obj.IsPunctuallyPureOfWeight ι w) :
    let _ := (e.functor.obj A).property.1
    W.IsPunctuallyPure 2 (e.functor.obj A).obj.ρ ι w := by
  let B := e.functor.obj A
  have := B.property.1
  intro _ x a ha
  obtain ⟨f, hf⟩ := hst A x
  have : FiniteDimensional E (A.obj.stalk x).carrier := Module.Finite.equiv f.symm
  rw [WeilGroup.localEigenvalues, Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero,
    ← FrobeniusModule.charpoly_frobeniusEnd_eq_of_linearEquiv _ f hf,
    ← Module.End.hasEigenvalue_iff_isRoot_charpoly] at ha
  have : Finite (U.residueField x.val) := U.mem_finitePoints.mp x.property
  have hq : 1 < U.pointNorm x.val := Finite.one_lt_card
  apply (WeilGroup.isOfWeight_iff_frobeniusWeight_eq hq
    (FrobeniusModule.ne_zero_of_hasEigenvalue ha)).mp
  rw [Scheme.Hom.pointNorm_eq_pow_degreeOver (U ↘ pt K) x.property]
  exact hw x a ha

include hst hbd in
-- Realize the tensor square by the inverse equivalence and transport the
-- ordinary direct-image bound through its Frobenius-equivariant stalk maps.
private lemma tensor_bound (hj : Dense (Set.range j.base))
    (x : C.finitePoints) (hx : x.val ∉ Set.range j.base)
    {V : Type} [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    (ρ : Representation E W.carrier V) (hl : W.IsLisse 2 ρ)
    {w : ℝ} (hw : W.IsPunctuallyPure 2 ρ ι w) (b : E)
    (y : V ⊗[E] V) (hy : ∀ g ∈ D.inertia ⟨x.val, hx⟩, (ρ.tprod ρ) g y = y)
    (hne : y ≠ 0) (hb : (ρ.tprod ρ) (D.residueFrobenius ⟨x.val, hx⟩) y = b • y) :
    ‖ι b‖ ≤ ((C ↘ pt K).residueCard x.val : ℝ) ^ w := by
  let z : ↥((Set.range j.base)ᶜ) := ⟨x.val, hx⟩
  let X : Reps := ⟨Rep.of (ρ.tprod ρ), inferInstanceAs (FiniteDimensional E (V ⊗[E] V)),
    hl.tprod hl⟩
  let A := e.inverse.obj X
  let J := (ObjectProperty.ι _).mapIso (e.counitIso.app X)
  let ψ : (e.functor.obj A).obj.V ≃ₗ[E] (V ⊗[E] V) :=
    (Representation.equivOfIso J).toLinearEquiv
  have hψ (g : W.carrier) (v) :
      ψ ((e.functor.obj A).obj.ρ g v) = (ρ.tprod ρ) g (ψ v) :=
    Rep.hom_comm_apply J.hom g v
  have hA : A.obj.IsPunctuallyPureOfWeight ι (2 * w) := by
    intro u γ hγ
    obtain ⟨f, hf⟩ := hst A u
    have : FiniteDimensional E (A.obj.stalk u).carrier :=
      Module.Finite.equiv (f.trans ψ).symm
    have he (v) : (f.trans ψ) ((A.obj.stalk u).frobenius v) =
        (ρ.tprod ρ) (W.frobenius u) ((f.trans ψ) v) := by
      rw [LinearEquiv.trans_apply, hf, hψ]; rfl
    have hm : γ ∈ W.localEigenvalues 2 (ρ.tprod ρ) u := by
      rw [WeilGroup.localEigenvalues, Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero,
        ← FrobeniusModule.charpoly_frobeniusEnd_eq_of_linearEquiv _ (f.trans ψ) he,
        ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
      exact hγ
    have : Finite (U.residueField u.val) := U.mem_finitePoints.mp u.property
    have hq : 1 < U.pointNorm u.val := Finite.one_lt_card
    rw [show (U ↘ pt K).residueCard u.val = U.pointNorm u.val from
      (Scheme.Hom.pointNorm_eq_pow_degreeOver _ u.property).symm]
    apply (WeilGroup.isOfWeight_iff_frobeniusWeight_eq hq
      (FrobeniusModule.ne_zero_of_hasEigenvalue hγ)).mpr
    rw [localEigenvalues_tprod] at hm
    obtain ⟨⟨a, c⟩, hac, rfl⟩ := Multiset.mem_map.1 hm
    rw [Multiset.mem_product] at hac
    rw [frobeniusWeight_mul ι _ (fun h ↦ zero_notMem_localEigenvalues u (h ▸ hac.1))
      (fun h ↦ zero_notMem_localEigenvalues u (h ▸ hac.2)), hw u a hac.1, hw u c hac.2, two_mul]
  obtain ⟨f, hf⟩ := hbd A z x rfl
  have hm : ψ.symm y ∈ D.boundaryStalk 2 (e.functor.obj A).obj.ρ z := by
    rw [BoundaryDatum.boundaryStalk, Representation.mem_invariants]
    rintro ⟨g, hg⟩
    apply ψ.injective
    change ψ ((e.functor.obj A).obj.ρ g (ψ.symm y)) = _
    rw [hψ, ψ.apply_symm_apply, hy g hg]
  obtain ⟨v, hv⟩ := f.surjective ⟨_, hm⟩
  have he : (((directImage j).obj A.obj).stalk x).frobeniusEnd.HasEigenvalue b := by
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := v) ⟨?_, ?_⟩
    · rw [Module.End.mem_eigenspace_iff]
      apply f.injective
      apply Subtype.ext
      apply ψ.injective
      change ψ (f ((((directImage j).obj A.obj).stalk x).frobenius v)) = _
      rw [hf, hψ, map_smul, hv]
      change (ρ.tprod ρ) _ (ψ (ψ.symm y)) = ψ (b • ψ.symm y)
      rw [map_smul, ψ.apply_symm_apply]
      exact hb
    · intro h
      rw [h, map_zero] at hv
      exact hne (ψ.symm.map_eq_zero_iff.mp (congrArg Subtype.val hv.symm))
  have h := WeilSheaf.IsLisse.hasWeightsAtMost_directImage j hj A.property
    hA.hasWeightsAtMost x b he
  rwa [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at h

set_option Elab.async false in
include hst hbd in
private lemma shift_rep (hj : Dense (Set.range j.base))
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
        ∃ i : ℕ, let b := a ^ 2 * ((C ↘ pt K).residueCard x.val : E) ^ i
          (∃ y, (∀ g ∈ D.inertia z, (ρ.tprod ρ) g y = y) ∧ y ≠ 0 ∧
            (ρ.tprod ρ) (D.residueFrobenius z) y = b • y) ∧
          (∃ y, (∀ g ∈ D.inertia z, (ρ.dual.tprod ρ.dual) g y = y) ∧ y ≠ 0 ∧
            (ρ.dual.tprod ρ.dual) (D.residueFrobenius z)⁻¹ y = b • y)) :
    ∃ i : ℕ, ‖ι a‖ ^ 2 = ((C ↘ pt K).residueCard x.val : ℝ) ^ (w - i) := by
  let z : ↥((Set.range j.base)ᶜ) := ⟨x.val, hx⟩
  obtain ⟨i, ⟨y, hy, hy', hby⟩, ⟨t, ht, ht', hbt⟩⟩ := hr ρ hl v hv hn he
  have hq : 0 < (C ↘ pt K).residueCard x.val := by
    have : Finite (C.residueField x.val) := C.mem_finitePoints.mp x.property
    rw [show (C ↘ pt K).residueCard x.val = C.pointNorm x.val from
      (Scheme.Hom.pointNorm_eq_pow_degreeOver _ x.property).symm]
    exact Nat.card_pos
  refine ⟨i, norm_eq_shift ι _ hq w i a ha ?_ ?_⟩
  · exact tensor_bound j D ι e hst hbd hj x hx ρ hl hp _ y hy hy' hby
  · exact tensor_bound j D ι e hst hbd hj x hx (V := Dual E V) ρ.dual hl.dual
      (hp.dual ι) _ t ht ht'
      (reverse_eigen (V := Dual E V ⊗[E] Dual E V) (ρ.dual.tprod ρ.dual) (D.residueFrobenius z)
        (a ^ 2 * ((C ↘ pt K).residueCard x.val : E) ^ i) t ht' hbt)

omit [Fact (ringChar K ≠ 2)] [GeometricallyConnected (C ↘ pt K)]
  [SmoothOfRelativeDimension 1 (C ↘ pt K)] [QuasiCompact j] [j.IsOver (pt K)] in
private lemma transfer (z : ↥((Set.range j.base)ᶜ)) {V : Type} [AddCommGroup V]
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
private lemma weight_of_roots (hj : Dense (Set.range j.base))
    (x : C.finitePoints) (hx : x.val ∉ Set.range j.base)
    (G : WeilSheaf K 2 U) (hl : G.IsLisse) (w : ℝ) (hw : G.IsPunctuallyPureOfWeight ι w)
    (a : E) (ha : (((directImage j).obj G).stalk x).frobeniusEnd.HasEigenvalue a)
    (hr : let z : ↥((Set.range j.base)ᶜ) := ⟨x.val, hx⟩
      ∀ {V : Type} [AddCommGroup V] [Module E V] [FiniteDimensional E V]
        (ρ : Representation E W.carrier V), W.IsLisse 2 ρ → ∀ v,
        (∀ g ∈ D.inertia z, ρ g v = v) → v ≠ 0 → ρ (D.residueFrobenius z) v = a • v →
        ∃ i : ℕ, let b := a ^ 2 * ((C ↘ pt K).residueCard x.val : E) ^ i
          (∃ y, (∀ g ∈ D.inertia z, (ρ.tprod ρ) g y = y) ∧ y ≠ 0 ∧
            (ρ.tprod ρ) (D.residueFrobenius z) y = b • y) ∧
          (∃ y, (∀ g ∈ D.inertia z, (ρ.dual.tprod ρ.dual) g y = y) ∧ y ≠ 0 ∧
            (ρ.dual.tprod ρ.dual) (D.residueFrobenius z)⁻¹ y = b • y)) :
    ∃ i : ℕ, ‖ι a‖ ^ 2 = ((C ↘ pt K).residueCard x.val : ℝ) ^ (w - i) := by
  let z : ↥((Set.range j.base)ᶜ) := ⟨x.val, hx⟩
  let A : Sh := ⟨G, hl⟩
  let B := e.functor.obj A
  have := B.property.1
  obtain ⟨f, hf⟩ := hbd A z x rfl
  obtain ⟨v, hv', hn, he⟩ := transfer j D z B.obj.ρ f hf a ha
  have hρ := B.property.2
  have hp := pure_rep ι e hst A hw
  have h0 := FrobeniusModule.ne_zero_of_hasEigenvalue ha
  exact shift_rep j D ι e hst hbd hj x hx B.obj.ρ hρ w hp a h0 v hv' hn he hr

end Bounds

section Curves

variable {K : Type} [Field K] [Finite K] [Fact (ringChar K ≠ 2)] (ι : E →+* ℂ)

set_option Elab.async false in
set_option maxHeartbeats 220000 in
-- Instantiate the curve and its two fundamental groups.
/-- Boundary-stalk consequence of Weil II, 1.8.4, for 2-adic sheaves in odd characteristic.
For each eigenvalue the drop from the weight on the open curve is a natural number. -/
theorem boundary_stalk_weight_drop {U C : Scheme.{0}} [U.Over (pt K)] [C.Over (pt K)]
    [SmoothOfRelativeDimension 1 (C ↘ pt K)] [GeometricallyConnected (C ↘ pt K)]
    [LocallyOfFiniteType (C ↘ pt K)] [IsSeparated (C ↘ pt K)] [QuasiCompact (C ↘ pt K)]
    (j : U ⟶ C) [IsOpenImmersion j] [QuasiCompact j] [j.IsOver (pt K)]
    (hj : Dense (Set.range j.base)) {G : WeilSheaf K 2 U} (hl : G.IsLisse)
    {w : ℝ} (hw : G.IsPunctuallyPureOfWeight ι w)
    (x : C.finitePoints) (hx : x.val ∉ Set.range j.base)
    (a : E) (ha : (((directImage j).obj G).stalk x).frobeniusEnd.HasEigenvalue a) :
    ∃ i : ℕ, ‖ι a‖ ^ 2 = ((C ↘ pt K).residueCard x.val : ℝ) ^ (w - i) := by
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
  refine weight_of_roots j (boundaryDatum j sU GU hjp τ GC) ι e hst hbd hj x hx G hl w hw a ha ?_
  intro _ V _ _ _ ρ hρ v hv hn he
  exact local_roots j sU GU τ GC ⟨x.val, hx⟩ ρ hρ v hv hn a he

open NecklaceTwistedOrigin

attribute [local instance 1100] CategoryTheory.instOverClass

/-- The weight-zero boundary theorem on the projective line, including the point at infinity. -/
theorem boundary_stalk_integral_weights (D : LisseOnDenseOpen K 2)
    (hw : D.sheaf.IsPunctuallyPureOfWeight ι 0) (x : (ProjectiveLine (pt K)).finitePoints)
    (hx : x.val ∉ Set.range (D.j ≫ chart K).base) (a : E)
    (ha : ((completion D).stalk x).frobeniusEnd.HasEigenvalue a) :
    ∃ w : ℤ, ‖ι a‖ = ((ProjectiveLine (pt K) ↘ pt K).residueCard x.val : ℝ) ^
      ((w : ℝ) / 2) := by
  have : GeometricallyConnected (ProjectiveLine (pt K) ↘ pt K) :=
    GeometricallyConnected.of_geometricallyIrreducible _
  have : IrreducibleSpace (ProjectiveLine (pt K)) :=
    GeometricallyIrreducible.irreducibleSpace_of_subsingleton
      (f := ProjectiveLine (pt K) ↘ pt K)
  have : IsDominant (chart K) :=
    ⟨(ProjectiveLine.affineChart (pt K)).isOpenEmbedding.isOpen_range.dense
      (Set.range_nonempty _)⟩
  obtain ⟨i, hi⟩ := boundary_stalk_weight_drop ι (D.j ≫ chart K) (D.j ≫ chart K).denseRange
    D.lisse hw x hx a ha
  refine ⟨-(i : ℤ), (pow_left_inj₀ (norm_nonneg _) (by positivity) (by decide : 2 ≠ 0)).mp ?_⟩
  rw [hi, ← Real.rpow_mul_natCast (by positivity), Nat.cast_ofNat,
    div_mul_cancel₀ _ (by norm_num), Int.cast_neg, Int.cast_natCast, zero_sub]

end Curves

/-! ## Consequences for the Mellin spectra -/

section Products

open MellinSheaf MellinModTwoEuler NecklaceSealing QuadraticKummer WeilComplex

variable {K : Type} [Field K] [Fintype K] [Fact (ringChar K ≠ 2)] (ι : E →+* ℂ)

local notation "q" => Fintype.card K

/-- Every cohomology sheaf of a raw product is mixed with integral weights. -/
theorem rawProduct_integral_weights_unconditional (m n : ℕ) (j i : ℤ) :
    ((homologySheaf i).obj (rawProduct K ι m n j)).IsMixedOfWeightsIn ι
      (Set.range ((↑) : ℤ → ℝ)) :=
  rawProduct_integral_weights_of_boundary ι (boundary_stalk_integral_weights ι) m n j i

/-- The raw eigenvalues at one have integral weights in every degree. -/
theorem raw_integral_weights_unconditional (m n : ℕ) (j i : ℤ) {x : E}
    (hx : (stalkOne (rawProduct K ι m n j) i).frobeniusEnd.HasEigenvalue x) :
    ∃ w : ℤ, ‖ι x‖ ^ 2 = (q : ℝ) ^ w :=
  raw_integral_weights_of_boundary ι (boundary_stalk_integral_weights ι) m n j i hx

/-- Every root in the support of the marginal spectrum has integral weight. -/
theorem marginal_integral_weights_unconditional (m n : ℕ) (j : ℤ) {z : ℂ}
    (hz : z ∈ (marginalSpectrum K ι m n j).support) :
    ∃ w : ℤ, ‖z‖ ^ 2 = (q : ℝ) ^ w :=
  marginal_integral_weights_of_boundary ι (boundary_stalk_integral_weights ι) m n j hz

/-- Vanishing of the cubic index, including square cardinalities by prime-field descent. -/
theorem cubicIndex_eq_zero_unconditional (hq : q % 4 = 1) : cubicIndex K ι = 0 := by
  by_contra hi
  obtain ⟨p, hp, h₂, -, -, D, x, a, hw, hx, -, ha, -, hn⟩ :=
    ramified_boundary_of_cubicIndex_ne_zero ι hq hi
  exact hn (boundary_stalk_integral_weights ι D hw x hx a ha)

/-- Strict decay for all four cubic bidegrees and every integer phase. -/
theorem marginalSpectrum_lt_one_of_cubic_unconditional (hq : q % 4 = 1)
    (m n : ℕ) (hd : m + n = 3) (j : ℤ) :
    ∀ z ∈ (marginalSpectrum K ι m n j).support, ‖z‖ < 1 :=
  marginalSpectrum_lt_one_of_cubic ι hq (cubicIndex_eq_zero_unconditional ι hq) m n hd j

/-- The even-axis, sign and two multiplicity estimates suffice for the remaining bound. -/
theorem remainingMixedHigh_of_even_sign_and_negRank {C : ℝ} (hq : q % 4 = 1) (hC : 0 ≤ C)
    (ha : ∀ m n : ℕ, n ≤ m → 4 ≤ m + n →
      24 * (1 + (3 + C)) * marginalCost m n 0 < Real.sqrt q →
      ∀ r : ℕ, 2 ≤ r → r ≤ max 8 (m + n + 1) →
        ∀ z ∈ (marginalSpectrum K ι (2 * r) 0 0).support, ‖z‖ < 1)
    (hs : 24 * (1 + (3 + C)) * 12 < Real.sqrt q → 0 ≤ marginalSpectrum K ι 2 2 0 1)
    (hc : ∀ m n : ℕ, ∀ j : ℤ, n ≤ m → 0 ≤ j → m + n = 3 → (n ≠ 0 ∨ j ≠ 0) →
      24 * (1 + (3 + C)) * marginalCost m n j < Real.sqrt q →
      2 * (rawNegativeRank K ι m n j : ℝ) ≤
        C * marginalCost m n j * ((m + 1 : ℝ) * (n + 1 : ℝ)))
    (he : ∀ m n : ℕ, ∀ j : ℤ, n ≤ m → 0 ≤ j → 4 ≤ m + n →
      24 * (1 + (3 + C)) * marginalCost m n j < Real.sqrt q →
      let c := marginalSpectrum K ι m n j
      2 * (∑ z ∈ c.support with ‖z‖ < 1, max 0 (-(c z : ℝ))) ≤
        (2 + C) * marginalCost m n j * ((m + 1 : ℝ) * (n + 1 : ℝ))) :
    RemainingMixedHigh K ι (3 + C) :=
  remainingMixedHigh_of_boundary_and_counts ι (boundary_stalk_integral_weights ι)
    hq hC ha hs hc he

end Products

end Paley.Arithmetic.MellinMultConv
