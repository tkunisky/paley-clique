/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConvSquareWeightDropSeal
import all Paley.Arithmetic.MellinConvSquareWeightDropSeal
import all Paley.Arithmetic.MellinCubicUnconditional
import all Paley.Arithmetic.NecklaceKatzInertia
import all Paley.Arithmetic.NecklaceTwistedOrigin
import all Paley.Arithmetic.NecklaceKatzSealing
import all Paley.Arithmetic.MellinSealing
import all Paley.Arithmetic.MellinMixedMiddle
import all Paley.Arithmetic.MellinPhaseAndMixed
import all Paley.Arithmetic.MellinMultConv
import all Paley.Arithmetic.LegendreIrreducibility
import all Paley.Arithmetic.Toolkit.DilatedLegendreChains
import WeilConjectures.EtaleCohomology.Purity.RealSheaves.BoundaryStalkInvariantsUnconditional
import WeilConjectures.EtaleCohomology.Purity.RealSheaves.WeilFundamentalRepresentationTensor
import WeilConjectures.EtaleCohomology.Purity.RealSheaves.WeilFundamentalRepresentationSections
import WeilConjectures.FieldTheory.TameLaurentSeries
import WeilConjectures.RingTheory.ProEtale.WeaklyEtaleFiber
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Local monodromy of the signed Legendre convolution square

We use the inversion symmetry of the trace to study the two arguments $u$ and $-u$.
We normalize each factor to weight zero. The signed sum detects a weight $-1$
invariant at each end of the torus. A common tame generator gives two invariants
in the tensor product, of weights $-2$ and $0$. The middle cohomology has weight $1$.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

open AlgebraicGeometry
namespace Paley.Arithmetic.MellinMultConv
open TensorProduct Module NecklaceKatzInertia
open scoped TensorProduct
local notation "E" => PadicAlgCl 2
local notation "pt" k:max => Spec (CommRingCat.of k)

/-! ## One generator for both factors and their tensor product -/

private def Generates {G V : Type} [Group G] [AddCommGroup V] [Module E V]
    (I H : Subgroup G) (t : G) (ρ : Representation E G V) : Prop :=
  ∀ x, ρ t x = x → (∀ g ∈ H, ρ g x = x) → ∀ g ∈ I, ρ g x = x

private def TamePair {G : Type} [Group G] (Q : ℕ) (F : G) (I : Subgroup G)
    (P : ∀ {V : Type} [AddCommGroup V] [Module E V], Representation E G V → Prop) : Prop :=
  ∃ (H : Subgroup G) (t : G), H ≤ I ∧ t ∈ I ∧
    (∀ g ∈ H, t⁻¹ * g * t ∈ H) ∧ (∀ g ∈ H, F⁻¹ * g * F ∈ H) ∧
    (F * t ^ Q)⁻¹ * (t * F) ∈ H ∧
    ∀ {V : Type} [AddCommGroup V] [Module E V] [FiniteDimensional E V]
      (ρ : Representation E G V), P ρ → (ρ '' (H : Set G)).Finite ∧ Generates I H t ρ

section TameAction

open IsLocalRing
open scoped Topology

variable {G : Type} [Group G]
  {R L Ω : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [HenselianLocalRing R] [IsSepClosed (ResidueField R)]
  [Field L] [Algebra R L] [IsFractionRing R L] [Field Ω] [Algebra L Ω]
  [Algebra R Ω] [IsScalarTower R L Ω] [IsGalois L Ω] [IsSepClosed Ω]

private lemma tame_pair {π : R} (hp : Irreducible π)
    (h2 : (2 : ResidueField R) ≠ 0) (h2' : (2 : Ω) ≠ 0)
    (Q : ℕ) (σ : Ω ≃+* Ω) (hσ : σ (algebraMap R Ω π) = algebraMap R Ω π)
    (hζ : ∀ (n : ℕ) (z : Ω), z ^ (2 ^ n) = 1 → σ (z ^ Q) = z)
    (F : G) (I : Subgroup G) (f : Gal(Ω/L) →* G) (hf : f.range = I)
    (hc : ∀ g : Gal(Ω/L), ∃ u : Gal(Ω/L), f u = F⁻¹ * f g * F ∧
      ∀ x, σ (u x) = g (σ x)) :
    TamePair Q F I (fun ρ ↦ ∀ l : Dual E _, ∀ x, Continuous fun g ↦ l (ρ (f g) x)) := by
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
  let H := D.map f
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
  refine ⟨H, f t, hsub, hf ▸ ⟨t, rfl⟩, h', ?_, ?_, ?_⟩
  · rintro _ ⟨g, hg, rfl⟩
    obtain ⟨u, hu, he⟩ := hc g
    refine ⟨u, ?_, hu⟩
    intro n x hx
    exact σ.injective ((he x).trans (hg n _ (by rw [← map_pow, hx]; exact hσ)))
  swap
  · intro V _ _ _ ρ hl
    have hfin := finite_odd_image ((ρ.comp f).comp D.subtype)
      (fun l x ↦ (hl l x).comp continuous_subtypeVal) (by
        intro g U hu
        rw [nhds_subtype] at hu
        obtain ⟨W, hw, hw'⟩ := Filter.mem_comap.mp hu
        obtain ⟨m, hm, he⟩ := odd_powers L Ω hp h2 g.val g.property W hw
        exact ⟨m, hm, hw' (show g ^ m ∈ Subtype.val ⁻¹' W from he)⟩)
    have hfi : (ρ '' (H : Set G)).Finite := hfin.subset (by
      rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      exact ⟨⟨g, hg⟩, rfl⟩)
    exact ⟨hfi, gen _ hl⟩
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

variable {A k Ω G : Type} [CommRing A] [IsDedekindDomain A] [Field k] [Field Ω]
  [Algebra A k] [IsFractionRing A k] [Algebra k Ω] [Algebra A Ω] [IsScalarTower A k Ω]
  [_root_.IsGalois k Ω] [IsSepClosed Ω] [Group G]
  (m : Ideal A) [m.IsMaximal] [PerfectField m.ResidueField]
  (P : Ideal (integralClosure A Ω)) [P.IsMaximal] [P.LiesOver m]

local notation "L" => IntermediateField.fixedField (P.inertia Gal(Ω/k))

set_option Elab.async false in
omit [Finite K] in
private lemma inertia_tame_pair [hh : IsStrictlyHenselianLocalRing (Ideal.inertiaInvariants k P)]
    (hm : m ≠ ⊥) (ε : K →+* A) (h2' : (2 : Ω) ≠ 0) (Q : ℕ) (σ : Gal(Ω/k))
    (hζ : ∀ (n : ℕ) (z : Ω), z ^ (2 ^ n) = 1 → σ (z ^ Q) = z)
    (F : G) (I : Subgroup G) (f : Gal(Ω/L) →* G) (hf : f.range = I)
    (hc : ∀ g : Gal(Ω/L), ∃ u : Gal(Ω/L), f u = F⁻¹ * f g * F ∧
      ∀ x, σ (u x) = g (σ x)) :
    TamePair Q F I (fun ρ ↦ ∀ l : Dual E _, ∀ x, Continuous fun g ↦ l (ρ (f g) x)) := by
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
  exact tame_pair (R := R) (G := G) (Ω := Ω) («L» := L)
    (π := algebraMap A R r) hp.irreducible h2 h2' Q σ.toRingEquiv hσ hζ F I f hf hc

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
private lemma local_tame_pair (z : ↥((Set.range j.base)ᶜ)) :
    TamePair ((C ↘ pt K).residueCard z.val) ((BD).residueFrobenius z)
      ((BD).inertia z) (fun ρ ↦ (WU).IsLisse 2 ρ) := by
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
  have hres := inertia_tame_pair (A := Γ(C, c.W)) (k := C.functionField) («Ω» := Ω)
    (G := (WU).carrier) (hh := hh) c.ideal c.point hm
    (sectionsStructHom (k₀ := K) hW) h2' ((C ↘ pt K).residueCard z.val)
    σ hζ ((BD).residueFrobenius z) ((BD).inertia z) f hf hc
  obtain ⟨H, t, h₁, h₂, h₃, h₄, h₅, gen⟩ := hres
  refine ⟨H, t, h₁, h₂, h₃, h₄, h₅, ?_⟩
  intro V _ _ _ ρ hl
  exact gen ρ (fun l x ↦ (hl.continuous_apply l x).comp hcont)

end Geometry

section LocalLinear

variable {G V W : Type} [Group G] [AddCommGroup V] [Module E V]
  [AddCommGroup W] [Module E W] {I H : Subgroup G} {F t : G}
  {ρ : Representation E G V} {σ : Representation E G W}
  {M D : FrobeniusModule.{1} E} {Q : ℕ} {ι : E →+* ℂ} {a : E}

private lemma inv_eigen (h : Realizes ρ I F M) (v : V) (hv : ∀ g ∈ I, ρ g v = v)
    (hn : v ≠ 0) (he : ρ F v = a • v) : M.frobeniusEnd.HasEigenvalue a := by
  obtain ⟨e, hf⟩ := h
  obtain ⟨x, hx⟩ := e.surjective ⟨v, fun g ↦ hv g g.property⟩
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := x) ⟨?_, ?_⟩
  · rw [Module.End.mem_eigenspace_iff]
    apply e.injective
    apply Subtype.ext
    change (e (M.frobenius x)).val = (e (a • x)).val
    rw [hf, map_smul, hx]
    exact he
  rintro rfl
  rw [map_zero] at hx
  exact hn (congrArg Subtype.val hx.symm)

-- A functional separating v from the image of t - 1 would detect the entire
-- fixed line. Averaging over H makes the functional inertia-invariant.
private lemma in_delta [FiniteDimensional E V]
    (sub : H ≤ I) (ht : ∀ g ∈ H, t⁻¹ * g * t ∈ H) (hf : (ρ '' (H : Set G)).Finite)
    (gen : Generates I H t ρ.dual)
    (hm : Realizes ρ I F M) (hd : Realizes ρ.dual I F D)
    (hu : M.HasWeightsAtMost ι Q 0) (hu' : D.HasWeightsAtMost ι Q 0)
    (hp : ¬ M.IsPureOfWeight ι Q 0) (hr : finrank E (fixed ρ I) = 1)
    (v : fixed ρ I) (hv : v ≠ 0) :
    v.val ∈ (fixed ρ H).map (ρ t - 1) := by
  by_contra h
  obtain ⟨l, hl, hz⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
  obtain ⟨P, c, hc, hP, hP', hPc, hPt⟩ := averaging ρ H hf t ht
  let f := l.comp P
  have hfv : f v.val ≠ 0 := by
    rw [LinearMap.comp_apply, hPc _ (fun g hg ↦ v.property ⟨g, sub hg⟩), map_smul,
      smul_eq_mul]
    exact mul_ne_zero hc hl
  have hft : ρ.dual t f = f := by
    ext x
    change l (P (ρ t⁻¹ x)) = l (P x)
    have hy : l ((ρ t - 1) (P (ρ t⁻¹ x))) = 0 :=
      (Submodule.mem_bot E).mp (hz ▸
        (show _ ∈ ((fixed ρ H).map (ρ t - 1)).map l from
          ⟨_, ⟨_, fun g ↦ hP _ _ g.property, rfl⟩, rfl⟩))
    rw [LinearMap.sub_apply, one_apply_eq_self, ← hPt, ← rep_mul, mul_inv_cancel,
      map_one, one_apply_eq_self, map_sub, sub_eq_zero] at hy
    exact hy.symm
  have hI := gen f hft (by
    intro g hg
    ext x
    exact congrArg l (hP' x _ (H.inv_mem hg)))
  refine hp (hm.pure hd hu hu' fun y hy ↦ ⟨⟨f, fun g ↦ hI g g.property⟩, ?_⟩)
  obtain ⟨b, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' v hv).mp hr y
  change f (b • v.val) ≠ 0
  rw [map_smul, smul_eq_mul]
  exact mul_ne_zero (fun h ↦ hy (by rw [h, zero_smul])) hfv

private lemma jordan_lift [FiniteDimensional E V] (hq : 1 < Q)
    (sub : H ≤ I) (hti : t ∈ I) (ht : ∀ g ∈ H, t⁻¹ * g * t ∈ H)
    (hF : ∀ g ∈ H, F⁻¹ * g * F ∈ H) (hQ : (F * t ^ Q)⁻¹ * (t * F) ∈ H)
    (hf : (ρ '' (H : Set G)).Finite) (gen : Generates I H t ρ)
    (gen' : Generates I H t ρ.dual)
    (hm : Realizes ρ I F M) (hd : Realizes ρ.dual I F D)
    (hu : M.HasWeightsAtMost ι Q 0) (hu' : D.HasWeightsAtMost ι Q 0)
    (ha : M.frobeniusEnd.HasEigenvalue a) (hs : ‖ι a‖ < 1)
    (hr : finrank E M.carrier = 1) :
    ∃ v w : V, (∀ g ∈ I, ρ g v = v) ∧ v ≠ 0 ∧ ρ F v = a • v ∧
      (∀ g ∈ H, ρ g w = w) ∧ (ρ t - 1) w = v ∧ ρ F w = ((Q : E) * a) • w := by
  have hi := hm.choose.finrank_eq.symm.trans hr
  obtain ⟨x, hx⟩ := ha.exists_hasEigenvector
  let v := hm.choose x
  have hv : v ≠ 0 := hm.choose.map_ne_zero_iff.mpr hx.2
  have hv' : v.val ≠ 0 := fun h ↦ hv (Subtype.ext h)
  have he : ρ F v.val = a • v.val := by
    rw [← hm.choose_spec]
    change (hm.choose (M.frobeniusEnd x)).val = _
    rw [hx.apply_eq_smul, map_smul]
    rfl
  have ht' : ρ t v.val = v.val := v.property ⟨t, hti⟩
  have hp : ¬ M.IsPureOfWeight ι Q 0 := fun h ↦ hs.ne (by simpa using h a ha)
  obtain ⟨w, hw, hw'⟩ := in_delta sub ht hf gen' hm hd hu hu' hp hi v hv
  have hm' (u : G) (hu : ∀ g ∈ H, u⁻¹ * g * u ∈ H) (y : V) (hy : y ∈ fixed ρ H) :
      ρ u y ∈ fixed ρ H := by
    intro g
    change ρ g.val (ρ u y) = _
    have h : ρ (u⁻¹ * g.val * u) y = y := hy ⟨_, hu _ g.property⟩
    rw [← rep_mul, show g.val * u = u * (u⁻¹ * g.val * u) by group, rep_mul, h]
  have hrel (y : V) (hy : y ∈ fixed ρ H) : ρ t (ρ F y) = ρ F ((ρ t ^ Q) y) := by
    have h : ρ ((F * t ^ Q)⁻¹ * (t * F)) y = y := hy ⟨_, hQ⟩
    rw [← map_pow, ← rep_mul, ← rep_mul, ← mul_inv_cancel_left (F * t ^ Q) (t * F),
      rep_mul, h]
  have hδ := delta_pow _ _ Q (hm' t ht) (hm' F hF) hrel 1 w hw
    (by rw [pow_one, hw', ht']) 1
  simp only [pow_one, hw', he, smul_smul] at hδ
  let b := (Q : E) * a
  have hy : ρ F w - b • w ∈ fixed ρ I := by
    have ht0 : (ρ t - 1) (ρ F w - b • w) = 0 := by rw [map_sub, map_smul, hw', hδ, sub_self]
    have hH := (fixed ρ H).sub_mem (hm' F hF w hw) ((fixed ρ H).smul_mem b hw)
    exact fun g ↦ gen _ (sub_eq_zero.mp ht0) (fun u h ↦ hH ⟨u, h⟩) g g.property
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' v hv).mp hi ⟨_, hy⟩
  have hc' : c • v.val = ρ F w - b • w := congrArg Subtype.val hc
  have hba : b - a ≠ 0 := by
    rw [show b - a = ((Q : E) - 1) * a by unfold b; ring]
    exact mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hq.ne'))
      (FrobeniusModule.ne_zero_of_hasEigenvalue ha)
  let d := c / (b - a)
  refine ⟨v, w + d • v.val, fun g h ↦ v.property ⟨g, h⟩, hv', he, ?_, ?_, ?_⟩
  · intro g hg
    rw [map_add, map_smul, show ρ g w = w from hw ⟨g, hg⟩,
      show ρ g v.val = v.val from v.property ⟨g, sub hg⟩]
  · rw [map_add, map_smul, hw', LinearMap.sub_apply, one_apply_eq_self, ht', sub_self,
      smul_zero, add_zero]
  change ρ F _ = b • _
  rw [map_add, map_smul, he, ← sub_add_cancel (ρ F w) (b • w), ← hc', smul_add,
    smul_smul, smul_smul, add_comm (c • v.val), add_assoc, ← add_smul,
    show c + d * a = b * d by linear_combination -(div_mul_cancel₀ c hba)]

end LocalLinear

section Tensor

variable {G V W : Type} [Group G] [AddCommGroup V] [Module E V]
  [AddCommGroup W] [Module E W] {I H : Subgroup G} {F t : G}
  {ρ : Representation E G V} {σ : Representation E G W}
  {M : FrobeniusModule.{1} E} {Q : ℕ} {a : E}

private lemma tensor_two (hti : t ∈ I)
    (gen : Generates I H t (ρ.tprod σ)) (h : Realizes (ρ.tprod σ) I F M)
    {v w : V} (hv : ∀ g ∈ I, ρ g v = v) (hn : v ≠ 0) (he : ρ F v = a • v)
    (hw : ∀ g ∈ H, ρ g w = w) (hw' : (ρ t - 1) w = v)
    (hwF : ρ F w = ((Q : E) * a) • w)
    {x y : W} (hx : ∀ g ∈ I, σ g x = x) (hn' : x ≠ 0) (he' : σ F x = a • x)
    (hy : ∀ g ∈ H, σ g y = y) (hy' : (σ t - 1) y = x)
    (hyF : σ F y = ((Q : E) * a) • y) (sub : H ≤ I) :
    M.frobeniusEnd.HasEigenvalue (a ^ 2) ∧ M.frobeniusEnd.HasEigenvalue (Q * a ^ 2) := by
  have hn₀ : v ⊗ₜ[E] x ≠ 0 := by
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one E hn
    obtain ⟨g, hg⟩ := Module.Projective.exists_dual_eq_one E hn'
    intro hz
    have hh := congrArg (dualDistrib E V W (f ⊗ₜ[E] g)) hz
    simp [dualDistrib_apply, hf, hg] at hh
  constructor
  · refine inv_eigen h _ (fun g hg ↦ ?_) hn₀ ?_
    · rw [Representation.tprod_apply, map_tmul, hv g hg, hx g hg]
    rw [Representation.tprod_apply, map_tmul, he, he', ← smul_tmul', tmul_smul,
      smul_smul, sq]
  refine inv_eigen h (w ⊗ₜ[E] x - v ⊗ₜ[E] y) (gen _ ?_ ?_) ?_ ?_
  · rw [LinearMap.sub_apply, one_apply_eq_self, sub_eq_iff_eq_add] at hw' hy'
    rw [map_sub, Representation.tprod_apply, map_tmul, map_tmul, hv _ hti, hx _ hti,
      hw', hy', add_tmul, tmul_add, add_sub_add_left_eq_sub]
  · intro g hg
    rw [map_sub, Representation.tprod_apply, map_tmul, map_tmul, hw g hg, hy g hg,
      hv _ (sub hg), hx _ (sub hg)]
  · intro hz
    have hδ := congrArg (TensorProduct.map (ρ t - 1) (1 : End E W)) hz
    rw [map_sub, map_tmul, map_tmul, hw', LinearMap.sub_apply, one_apply_eq_self,
      hv _ hti, one_apply_eq_self, sub_self, zero_tmul, sub_zero, map_zero] at hδ
    exact hn₀ hδ
  rw [map_sub, Representation.tprod_apply, map_tmul, map_tmul, hwF, he', he, hyF,
    ← smul_tmul', ← smul_tmul', tmul_smul, tmul_smul, smul_smul, smul_smul,
    mul_comm a ((Q : E) * a), mul_assoc, ← sq, smul_sub]

private lemma tensor_zero [FiniteDimensional E V] [FiniteDimensional E W]
    {A B : FrobeniusModule.{1} E} (ha : Realizes ρ I F A) (hb : Realizes σ I F B)
    (h : Realizes (ρ.tprod σ) I F M) (hr : finrank E A.carrier = finrank E V)
    (hz : finrank E B.carrier = 0) : finrank E M.carrier = 0 := by
  have ht := Submodule.eq_top_of_finrank_eq (ha.choose.finrank_eq.symm.trans hr)
  have h0 := finrank_zero_iff.mp (hb.choose.finrank_eq.symm.trans hz)
  have he := h.transport (Representation.Equiv.tprodEquivLinHomOfDual
    (Representation.Equiv.refl ρ.dual))
  rw [he.choose.finrank_eq, finrank_zero_iff]
  refine subsingleton_of_forall_eq 0 fun f ↦ Subtype.ext (LinearMap.ext fun u ↦ ?_)
  have hi : f.val u ∈ fixed σ I := by
    intro g
    have hh : ρ.dual g u = u := by
      ext x
      exact congrArg u (show ρ (g.val)⁻¹ x = x from
        (show x ∈ fixed ρ I by rw [ht]; exact Submodule.mem_top) g⁻¹)
    exact (NecklaceKatzInertia.fixed_hom σ ρ.dual I f g u).trans (congrArg f.val hh)
  exact congrArg Subtype.val (h0.elim ⟨_, hi⟩ 0)

end Tensor

section Boundary

open Scheme Scheme.FiniteEtale ProEtale WeilGroup

variable {K : Type} [Field K] [Finite K] [Fact (ringChar K ≠ 2)]
  {U C : Scheme.{0}} [U.Over (Spec (.of K))] [C.Over (Spec (.of K))]
  [IsCurve (C ↘ Spec (.of K))] [GeometricallyConnected (C ↘ Spec (.of K))]
  [ConnectedSpace C] [IsIntegral C] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of K))]
  [Smooth (C ↘ Spec (.of K))]
  [IsCurve (U ↘ Spec (.of K))] [GeometricallyConnected (U ↘ Spec (.of K))]
  [ConnectedSpace U] [Nonempty U] (j : U ⟶ C) [IsOpenImmersion j] [QuasiCompact j]
  [j.IsOver (Spec (.of K))]

local notation "M" =>
  universalLisseMonodromy 2 (Scheme.Hom.geometricFiber (U ↘ Spec (CommRingCat.of K))) K

variable (s : Spec (.of (AlgebraicClosure K)) ⟶ U)
  (GU : Type) [Group GU] [TopologicalSpace GU] [IsTopologicalGroup GU] [CompactSpace GU]
  [∀ P, MulAction GU ((fiber s).obj P)] [PreGaloisCategory.IsFundamentalGroup (fiber s) GU]
  {sC : Spec (.of (AlgebraicClosure K)) ⟶ C} (τ : fiber (s ≫ j) ≅ fiber sC)
  (GC : Type) [Group GC] [TopologicalSpace GC] [IsTopologicalGroup GC] [CompactSpace GC]
  [∀ P, MulAction GC ((fiber sC).obj P)] [PreGaloisCategory.IsFundamentalGroup (fiber sC) GC]

local notation "Inert" z:max =>
  boundaryInertia (p := C ↘ pt K) (pU := U ↘ pt K) j s GU z
local notation "Fr" z:max => boundaryResidueFrobenius j s GU (comp_over j _) τ GC z

set_option Elab.async false in
include τ GC in
-- Use a single path for the tensor, dual and specialization isomorphisms.
private lemma realize_at [IsRegular (U ↘ Spec (.of K)).geometricFiber]
    [ConnectedSpace (U ↘ Spec (.of K)).geometricFiber]
    (x : C.finitePoints) (hx : x.val ∉ Set.range j.base) (a : U.finitePoints) :
    let W := ofFundamentalGroup (U ↘ Spec (.of K)) s GU
    let A := ObjectProperty.FullSubcategory (fun F : WeilSheaf K 2 U ↦ F.IsLisse)
    let z : ↥((Set.range j.base)ᶜ) := ⟨x.val, hx⟩
    ∃ e : A ≌ ObjectProperty.FullSubcategory (W.isLisseRep 2),
      (∀ F : A, Module.finrank E (e.functor.obj F).obj.V =
        Module.finrank E (F.obj.stalk a).carrier) ∧
      (∀ F : A, Nonempty ((e.functor.obj ⟨F.obj.dual F.property, F.property.dual⟩).obj.ρ.Equiv
        (e.functor.obj F).obj.ρ.dual)) ∧
      (∀ F H : A, Nonempty ((e.functor.obj ⟨F.obj.tensorObj H.obj F.property,
        F.property.tensorObj H.property⟩).obj.ρ.Equiv
          ((e.functor.obj F).obj.ρ.tprod (e.functor.obj H).obj.ρ))) ∧
      (∀ F : A, finrank E F.obj.globalSections.carrier ≤
        finrank E (((lowerStar j).obj F.obj).stalk x).carrier) ∧
      ∀ F : A, Realizes (e.functor.obj F).obj.ρ (Inert z)
        (Fr z) (((lowerStar j).obj F.obj).stalk x) := by
  have hjU : j ≫ C ↘ Spec (.of K) = U ↘ Spec (.of K) := comp_over j _
  have : SmoothOfRelativeDimension 1 (U ↘ Spec (.of K)) :=
    hjU ▸ (zero_add 1) ▸ (inferInstance : SmoothOfRelativeDimension (0 + 1) (j ≫ C ↘ Spec (.of K)))
  have : Smooth (U ↘ Spec (.of K)) := SmoothOfRelativeDimension.smooth 1 _
  intro W A z
  obtain ⟨B₀⟩ := nonempty_basePointData W
  obtain ⟨ξ, hξ⟩ := exists_comp_eq_of_weaklyEtale_of_surjective (UniversalCover.proj B₀.t)
    (UniversalCover.surjective_proj B₀.t) (genericGeomPoint (U ↘ Spec (.of K)) j)
  let B := BasePointData.ofLift j s GU B₀ ξ hξ
  obtain ⟨e, ho, hd, hg, ht, hf⟩ := exists_equivalence_isLisse_of_lisseMonodromy W 2 M B
    (universalLisseMonodromy_isEquivalenceAt 2 _ K B.t)
  have hr (F : A) : Realizes (e.functor.obj F).obj.ρ (Inert z)
      (Fr z) (((lowerStar j).obj F.obj).stalk x) := by
    obtain ⟨f, hf⟩ := hf F
    obtain ⟨γ, n, hγ, ⟨N⟩⟩ := exists_boundaryNeighbourhood_conj j s GU τ GC z x rfl
    obtain ⟨T, hT, hr, he⟩ := exists_linearMap_stalk_directImage_fundamentalRep_conj j s GU τ GC
      B₀ ξ hξ F.obj F.property z x rfl hγ N
    exact Representation.exists_linearEquiv_invariants_of_conj (e.functor.obj F).obj.ρ _ f hf
      (boundaryInertia (p := C ↘ Spec (.of K)) (pU := U ↘ Spec (.of K)) j s GU z)
      (⟨_, hγ⟩ : weilGroup (U ↘ Spec (.of K)) s GU)
      (boundaryResidueFrobenius j s GU hjU τ GC z) T hT hr _ he
  refine ⟨e, fun T ↦ (ho T a).choose.finrank_eq.symm, hd, ht, fun T ↦ ?_, hr⟩
  rw [(hg T).choose.finrank_eq, (hr T).choose.finrank_eq]
  have := (e.functor.obj T).property.1
  apply Submodule.finrank_mono
  intro v hv g
  exact hv ⟨g, g.property.2⟩

end Boundary

section LocalBounds

variable {K : Type} [Field K] [Finite K] [Fact (ringChar K ≠ 2)]
  {U C : Scheme.{0}} [U.Over (pt K)] [C.Over (pt K)]
  [SmoothOfRelativeDimension 1 (C ↘ pt K)] [GeometricallyConnected (C ↘ pt K)]
  [LocallyOfFiniteType (C ↘ pt K)] [IsSeparated (C ↘ pt K)] [QuasiCompact (C ↘ pt K)]
  (j : U ⟶ C) [IsOpenImmersion j] [QuasiCompact j] [j.IsOver (pt K)] [IsDominant j]
  (x : C.finitePoints) (hx : x.val ∉ Set.range j.base) (u : U.finitePoints)
  {A B : WeilSheaf K 2 U} {ι : E →+* ℂ}

local notation "bdy" T:max => WeilSheaf.stalk (Functor.obj (directImage j) T) x
local notation "Q" => Scheme.Hom.residueCard (C ↘ pt K) (Subtype.val x)

private lemma drop_limit (hl : A.IsLisse) (hp : A.IsPunctuallyPureOfWeight ι 0)
    {a : E} (ha : (bdy A).frobeniusEnd.HasEigenvalue a) (k : ℕ)
    (hq : 1 < Q) (he : ‖ι a‖ ^ 2 = (Q : ℝ) ^ (-(k : ℝ)))
    (h : x.val ∉ Set.range j.base) (y : U.finitePoints) :
    k + finrank E (bdy A).carrier ≤ finrank E (A.stalk y).carrier := by
  obtain ⟨i, -, hi, hw⟩ := boundary_stalk_weight_drop_lt_rank ι j j.denseRange hl hp x h a ha y
  rw [he, zero_sub] at hw
  have h' := (Real.strictMono_rpow_of_base_gt_one (by exact_mod_cast hq : 1 < (Q : ℝ))).injective hw
  have : k = i := by exact_mod_cast neg_injective h'
  exact this.symm ▸ hi

set_option Elab.async false in
set_option maxHeartbeats 600000 in
-- Keep the tensor and the two duals in one representation equivalence.
include hx u in
private lemma boundary_product [QuasiCompact (U ↘ pt K)] [LocallyOfFiniteType (U ↘ pt K)]
    (hl : A.IsLisse) (hl' : B.IsLisse) :
    let T := A.tensorObj B hl
    (finrank E (bdy A).carrier = 0 → finrank E (bdy B).carrier = finrank E (B.stalk u).carrier →
      finrank E (bdy T).carrier = 0 ∧ Subsingleton T.globalSections.carrier) ∧
    (finrank E (bdy B).carrier = 0 → finrank E (bdy A).carrier = finrank E (A.stalk u).carrier →
      finrank E (bdy T).carrier = 0) ∧
    (∀ (ι : E →+* ℂ) (a : E), 1 < Q → ‖ι a‖ < 1 →
      A.IsPunctuallyPureOfWeight ι 0 → B.IsPunctuallyPureOfWeight ι 0 →
      finrank E (bdy A).carrier = 1 → finrank E (bdy B).carrier = 1 →
      (bdy A).frobeniusEnd.HasEigenvalue a → (bdy B).frobeniusEnd.HasEigenvalue a →
      (bdy T).frobeniusEnd.HasEigenvalue (a ^ 2) ∧
        (bdy T).frobeniusEnd.HasEigenvalue (Q * a ^ 2)) := by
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
  have : SmoothOfRelativeDimension 1 (U ↘ Spec (.of K)) :=
    hjp ▸ (zero_add 1) ▸ (inferInstance : SmoothOfRelativeDimension (0 + 1) (j ≫ C ↘ Spec (.of K)))
  have : Smooth (U ↘ Spec (.of K)) := SmoothOfRelativeDimension.smooth 1 _
  have : Smooth (U ↘ Spec (.of K)).geometricFiberToAlgebraicClosure :=
    MorphismProperty.of_isPullback (P := @Smooth) (IsPullback.of_hasPullback _ _)
      (SmoothOfRelativeDimension.smooth 1 (U ↘ Spec (.of K)))
  have := IsRegular.of_smooth (U ↘ Spec (.of K)).geometricFiberToAlgebraicClosure
  have : ConnectedSpace (U ↘ Spec (.of K)).geometricFiber :=
    GeometricallyConnected.geometrically_connectedSpace (f := U ↘ Spec (.of K))
      (Scheme.specAlgebraicClosure K).hom (U ↘ Spec (.of K)).geometricFiberProj
      (U ↘ Spec (.of K)).geometricFiberToAlgebraicClosure (IsPullback.of_hasPullback _ _)
  obtain ⟨e, dim, dual, tensor, sec, real⟩ := realize_at j sU GU τ GC x hx u
  let Sh := ObjectProperty.FullSubcategory (fun T : WeilSheaf K 2 U ↦ T.IsLisse)
  let L : Sh := ⟨A, hl⟩
  let R : Sh := ⟨B, hl'⟩
  let P : Sh := ⟨A.tensorObj B hl, hl.tensorObj hl'⟩
  let ρ := (e.functor.obj L).obj.ρ
  let σ := (e.functor.obj R).obj.ρ
  have := (e.functor.obj L).property.1
  have := (e.functor.obj R).property.1
  have hm := (real P).transport (tensor L R).some
  refine ⟨fun h₀ h₁ ↦ ?_, fun h₀ h₁ ↦ ?_, ?_⟩
  · have hz := tensor_zero (real R) (real L)
      (hm.transport (Representation.TensorProduct.comm ρ σ)) (h₁.trans (dim R).symm) h₀
    exact ⟨hz, finrank_zero_iff.mp (Nat.eq_zero_of_le_zero ((sec P).trans_eq hz))⟩
  · exact tensor_zero (real L) (real R) hm (h₁.trans (dim L).symm) h₀
  intro ι a hq ha hp hp' hr hr' hv hv'
  obtain ⟨H, t, sub, hti, ht, hF, hQ, gen⟩ := local_tame_pair j sU GU τ GC ⟨x.val, hx⟩
  have hρ := (e.functor.obj L).property.2
  have hσ := (e.functor.obj R).property.2
  have bd {T : WeilSheaf K 2 U} (hl : T.IsLisse) (hp : T.IsPunctuallyPureOfWeight ι 0) :=
    IsLisse.hasWeightsAtMost_directImage j j.denseRange hl hp.hasWeightsAtMost x
  have db {T : WeilSheaf K 2 U} (hl : T.IsLisse) (hp : T.IsPunctuallyPureOfWeight ι 0) :=
    bd hl.dual (by simpa only [neg_zero] using hp.dual hl)
  obtain ⟨v, w, h₁, h₂, h₃, h₄, h₅, h₆⟩ := jordan_lift hq sub hti ht hF hQ
    (gen ρ hρ).1 (gen ρ hρ).2 (gen ρ.dual hρ.dual).2 (real L)
    ((real _).transport (dual L).some) (bd hl hp) (db hl hp) hv ha hr
  obtain ⟨v', w', g₁, g₂, g₃, g₄, g₅, g₆⟩ := jordan_lift hq sub hti ht hF hQ
    (gen σ hσ).1 (gen σ hσ).2 (gen σ.dual hσ.dual).2 (real R)
    ((real _).transport (dual R).some) (bd hl' hp') (db hl' hp') hv' ha hr'
  exact tensor_two hti (gen _ (hρ.tprod hσ)).2 hm
    h₁ h₂ h₃ h₄ h₅ h₆ g₁ g₂ g₃ g₄ g₅ g₆ sub

end LocalBounds

open QuadraticKummer LegendreSymPower MellinSheaf LegendreSheaf TameCurveBound
open FiniteField QuadraticGauss NecklaceMC FourierGeom MellinModTwoEuler
open NecklaceSealing NecklaceTwistedOrigin AppendixAColumnL2

attribute [local instance] extensionFintype extensionDecidableEq

variable {K : Type} [Field K] [Fintype K] [Fact (ringChar K ≠ 2)] (ι : E →+* ℂ)

local notation "q" => Fintype.card K
local notation "L" n:max => galoisExtension K n
local notation "c₀" => (halfTwist K 2 ι : E)
local notation "π₀" => (affineLine K ↘ pt K)
local notation "π₁" => (ProjectiveLine (pt K) ↘ pt K)
local notation "J" S:max => puncturedAffineLineIncl K S
local notation "U" S:max => puncturedAffineLine K S
local notation "ext" S:max F:max => Functor.obj (WeilSheaf.directImage (J S)) F
local notation "at₀" S:max F:max => WeilSheaf.stalk (ext S F) (linePoint 0)
local notation "at∞" S:max F:max =>
  WeilSheaf.stalk (Functor.obj (WeilSheaf.directImage (J S ≫ chart K)) F) (infinity K)
local notation "rs" T:max =>
  Polynomial.roots (LinearMap.charpoly (FrobeniusModule.frobeniusEnd T))

/-! ## A single signed factor -/

section Single

local notation "N₁" => KatzMC.kummerTwist (complementMap K) (legendreSheaf K 2)
local notation "j₁" => puncturedAffineLineIncl K (punctures K)

-- Remove the parameter twist from the known formula for the doubly twisted
-- middle extension. This also computes its trace at the singular parameter one.
include ι in
private lemma clean_signed (hq : q % 4 = 1) {n : ℕ} (hn : n ≠ 0) (x : (L n)ˣ) :
    ((directImage j₁).obj N₁).affineLineTraceFunction n x.val = signed x.val := by
  obtain ⟨ψ, hψ⟩ := AddChar.exists_ne_one_of_isAlgClosed K E (by
    rw [ringChar.eq_zero]
    exact (CharP.char_is_prime K (ringChar K)).ne_zero.symm)
  have : IsOpenImmersion (parameterMap K) := parameter_open K
  have : QuasiCompact (parameterMap K) := parameter_qc K
  have : LocallyOfFiniteType (gmScheme K ↘ pt K) := (gmOpen K).locallyOfFiniteType
  have e : parameterMap K ≫ (gmOpen K).ι = j₁ := by
    rw [parameterMap, gmOfUnit_ι]
    refine AffineSpace.hom_ext ?_ fun _ ↦ ?_
    · rw [affineLine.homOfSection, AffineSpace.homOfVector_over, comp_over]
    rw [affineLine.homOfSection, AffineSpace.homOfVector_appTop_coord]
    rfl
  let y := gmPoint K n x
  have hy : (AffineSpace.fieldPointsEquiv K (L n)).symm x.val =
      (gmOpen K).ι.mapFieldPoints _ y := by
    apply (Equiv.symm_apply_eq _).mpr
    exact (congrArg Units.val ((gmPointsEquiv K (L n)).apply_symm_apply x)).symm
  obtain ⟨s⟩ := KatzMC.nonempty_iso_tensorSquare_quadraticKummerSheaf K 2
  have h := clean_double ι hq hψ hn x
  change ((directImage j₁).obj (KatzMC.kummerTwist (parameterMap K) N₁)).traceFunction n
    ((AffineSpace.fieldPointsEquiv K (L n)).symm x.val) = _ at h
  rw [hy, restrict_composite e] at h
  have ht := twist_on_open (parameterMap K) _ (isLisse_quadraticKummerSheaf K 2) s N₁ n y
  change ((directImage (parameterMap K)).obj (KatzMC.kummerTwist (parameterMap K) N₁)
    ).traceFunction n y = _ at ht
  rw [ht, traceFunction_quadraticKummerSheaf K 2 hn x] at h
  rw [affineLineTraceFunction, hy, restrict_composite e]
  exact mul_left_cancel₀ (by exact_mod_cast mt quadraticChar_eq_zero_iff.mp x.ne_zero :
    (quadraticChar (L n) x.val : E) ≠ 0) h

private lemma seed_data (hq : q % 4 = 1) :
    ∃ (A : WeilSheaf K 2 (legendreBase K)) (_ : A.IsGeometricallyIrreducible),
      A.IsPunctuallyPureOfWeight ι 0 ∧ (∀ u, finrank E (A.stalk u).carrier = 2) ∧
      ∀ (n : ℕ), n ≠ 0 → ∀ x : (L n)ˣ,
        ((directImage j₁).obj A).affineLineTraceFunction n x.val = c₀ ^ n * signed x.val := by
  let h := halfTwist K 2 ι
  have hg := isGeometricallyIrreducible_kummerTwist (complementMap K)
    (LegendreIrred.isGeometricallyIrreducible_legendreSheaf K 2)
  have ht {T : WeilSheaf K 2 (legendreBase K)} (hg : T.IsGeometricallyIrreducible) :
      (T.constantTwist h).IsGeometricallyIrreducible := hg
  refine ⟨(N₁).constantTwist h, ht hg, ?_, fun u ↦ ?_, ?_⟩
  · refine (KatzMC.isPunctuallyPureOfWeight_kummerTwist (complementMap K)
      (isPunctuallyPureOfWeight_legendreSheaf K 2 ι)).constantTwist_zero (b := h) ?_
    unfold h
    rw [map_halfTwist, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), Nat.card_eq_fintype_card, neg_div,
      Real.rpow_neg (by positivity), Real.sqrt_eq_rpow]
  · obtain ⟨e⟩ := (N₁).nonempty_equiv_stalk_constantTwist h u
    exact e.toLinearEquiv.finrank_eq.trans
      ((KatzMC.finrank_stalk_kummerTwist (complementMap K) (legendreSheaf K 2) u).trans
        (finrank_stalk_legendreSheaf K 2 u))
  intro n hn x
  rw [affineLineTraceFunction, traceFunction_eq_of_iso (directImageConstantTwistIso j₁ N₁ h),
    traceFunction_constantTwist, ← clean_signed ι hq hn x]
  rfl

end Single

section Spectra

private lemma power_unique {s t : Multiset E} (hs : 0 ∉ s) (ht : 0 ∉ t)
    (h : ∀ n : ℕ, n ≠ 0 → LegendreIrred.powers s n = LegendreIrred.powers t n) :
    s = t := by
  classical
  apply Multiset.ext.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    rw [Multiset.count_eq_zero.mpr hs, Multiset.count_eq_zero.mpr ht]
  exact LegendreIrred.count_eq_of_powers (fun m hm ↦ h m hm.ne') hx

private lemma roots_nz (M : FrobeniusModule.{1} E) : 0 ∉ rs M :=
  fun h ↦ FrobeniusModule.ne_zero_of_hasEigenvalue (NecklaceTwistedOrigin.eigen h) rfl

private lemma powers_tr (M : FrobeniusModule.{1} E) (n : ℕ) :
    LegendreIrred.powers (rs M) n = tr M n :=
  (LinearMap.trace_pow_eq_sum_pow_roots_charpoly _ _).symm

private lemma roots_of_pair (M : FrobeniusModule.{1} E) {a b : E}
    (ha : M.frobeniusEnd.HasEigenvalue a) (hb : M.frobeniusEnd.HasEigenvalue b)
    (hne : a ≠ b) (hr : finrank E M.carrier ≤ 2) : rs M = (a ::ₘ {b}) := by
  refine (Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset
    (by simp [hne] : ((a ::ₘ {b}) : Multiset E).Nodup)).mpr ?_) ?_).symm
  · intro x hx
    rw [Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero,
      ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ha
    exact hb
  simpa [LinearMap.card_roots_charpoly] using hr

omit [Fact (ringChar K ≠ 2)] in
private lemma half_sq : c₀ ^ 2 = (q : E)⁻¹ := by
  apply ι.injective
  rw [map_pow, map_halfTwist, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity),
    Complex.ofReal_natCast, map_inv₀, map_natCast]

omit [Fact (ringChar K ≠ 2)] in
private lemma half_lt : ‖ι c₀‖ < 1 := by
  have hq : 1 < (q : ℝ) := by exact_mod_cast Fintype.one_lt_card
  rw [map_halfTwist, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), inv_lt_one₀ (by positivity), Real.lt_sqrt zero_le_one,
    one_pow]
  exact hq

omit [Fact (ringChar K ≠ 2)] in
private lemma single_roots {A B H : FrobeniusModule.{1} E}
    (hH : H.IsPureOfWeight ι (Nat.card K) 1)
    (he : ∀ n : ℕ, n ≠ 0 → tr A n + tr B n + tr H n = 2 * c₀ ^ n) :
    rs A + rs B = (c₀ ::ₘ {c₀}) := by
  have hh : rs A + rs B + rs H = (c₀ ::ₘ {c₀}) := by
    apply power_unique
    · simp only [Multiset.mem_add, roots_nz, or_self, not_false_eq_true]
    · simp [Ne.symm (halfTwist K 2 ι).ne_zero]
    intro n hn
    simpa only [LegendreIrred.powers, tr, Multiset.map_add, Multiset.sum_add, Multiset.map_cons,
      Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton, two_mul,
      LinearMap.trace_pow_eq_sum_pow_roots_charpoly] using he n hn
  have hz : rs H = 0 := by
    by_contra h
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero h
    have hmem := Multiset.mem_of_le (Multiset.le_add_left (rs H) (rs A + rs B)) ha
    rw [hh] at hmem
    have heq : a = c₀ := by simpa using hmem
    apply Multiset.notMem_zero a
    rw [← high Finite.one_lt_card hH]
    exact Multiset.mem_filter.mpr ⟨ha, heq.symm ▸ (half_lt (K := K) ι).le⟩
  rwa [hz, add_zero] at hh

end Spectra

section Dilation

private lemma tr_point (F : WeilSheaf K 2 (affineLine K)) (a : K) (n : ℕ) :
    F.affineLineTraceFunction n (algebraMap K (L n) a) = tr (F.stalk (linePoint a)) n := by
  let x := (AffineSpace.fieldPointsEquiv K (L 1)).symm (algebraMap K (L 1) a)
  have hd := Nat.eq_one_of_dvd_one (degreeOver_finitePointOfFieldPoint_dvd x)
  rw [affineLineTraceFunction, traceFunction_eq_trace, NecklaceSealing.point_eq, hd, Nat.div_one]
  rfl

private def FactorTrace {S : Finset K} (F : WeilSheaf K 2 (U S)) (y : Kˣ) : Prop :=
  ∀ n : ℕ, n ≠ 0 → ∀ x : (L n)ˣ,
    (ext S F).affineLineTraceFunction n x.val = c₀ ^ n * signed (x / liftUnit n y).val

end Dilation

attribute [local instance] chart_dom

omit [Fact (ringChar K ≠ 2)] in
private lemma zero_card : (π₀).residueCard (linePoint (0 : K)).val = q := by
  rw [Scheme.Hom.residueCard, linePoint,
    Nat.eq_one_of_dvd_one (degreeOver_finitePointOfFieldPoint_dvd _), pow_one,
    Nat.card_eq_fintype_card]

omit [Fact (ringChar K ≠ 2)] in
private lemma infinity_card : (π₁).residueCard (infinity K).val = q := by
  rw [Scheme.Hom.residueCard, degree_infinity, pow_one, Nat.card_eq_fintype_card]

omit [Fact (ringChar K ≠ 2)] [Fintype K] in
private lemma infinity_missing [Finite K] (S : Finset K) :
    (infinity K).val ∉ Set.range (J S ≫ chart K).base := by
  have h : (infinity K).val ∈ Set.range (ProjectiveLine.infinity (pt K)).base := ⟨_, rfl⟩
  rw [ProjectiveLine.range_infinity] at h
  rintro ⟨x, hx⟩
  exact h ⟨(J S).base x, hx⟩

private def EndData (a : E) (M : FrobeniusModule.{1} E) : Prop :=
  finrank E M.carrier = 1 ∧ M.frobeniusEnd.HasEigenvalue a

private lemma split_ends {a : E} {A B : FrobeniusModule.{1} E}
    (he : rs A + rs B = (a ::ₘ {a}))
    (hA : A.frobeniusEnd.HasEigenvalue a → 1 + finrank E A.carrier ≤ 2)
    (hB : B.frobeniusEnd.HasEigenvalue a → 1 + finrank E B.carrier ≤ 2) :
    EndData a A ∧ EndData a B := by
  have aux {M N : FrobeniusModule.{1} E} (h : rs M + rs N = (a ::ₘ {a}))
      (hr : finrank E M.carrier ≠ 0) : M.frobeniusEnd.HasEigenvalue a := by
    obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero
      (show rs M ≠ 0 by simpa [← Multiset.card_eq_zero, LinearMap.card_roots_charpoly] using hr)
    have hm : b ∈ rs M + rs N := Multiset.mem_add.mpr (.inl hb)
    rw [h] at hm
    have heq : b = a := by simpa using hm
    exact heq ▸ NecklaceTwistedOrigin.eigen hb
  have ha := aux he
  rw [add_comm] at he
  have hb := aux he
  have hc := congrArg Multiset.card he
  simp [LinearMap.card_roots_charpoly] at hc
  have ra : finrank E A.carrier ≤ 1 := by
    by_cases h : finrank E A.carrier = 0
    · omega
    have := hA (ha h)
    omega
  have rb : finrank E B.carrier ≤ 1 := by
    by_cases h : finrank E B.carrier = 0
    · omega
    have := hB (hb h)
    omega
  exact ⟨⟨by omega, ha (by omega)⟩, by omega, hb (by omega)⟩

private lemma factor_ends {S : Finset K} (hS : (0 : K) ∈ S) (hq : q % 4 = 1)
    {F : WeilSheaf K 2 (U S)} (hg : F.IsGeometricallyIrreducible)
    (hp : F.IsPunctuallyPureOfWeight ι 0) (hr : ∀ u, finrank E (F.stalk u).carrier = 2)
    {y : Kˣ} (ht : FactorTrace ι F y) : EndData c₀ (at₀ S F) ∧ EndData c₀ (at∞ S F) := by
  let D := puncturedDatum S F hg.1
  have : IrreducibleSpace (U S ↘ pt K).geometricFiber := D.irreducibleSpace_geometricFiber
  obtain ⟨u, hu⟩ := (U S ↘ pt K).exists_mem_finitePoints
  let a : (U S).finitePoints := ⟨u, hu⟩
  obtain ⟨H, hH, he⟩ := complete_sum (D := D) hg hp
    (subsingleton_geometricCoinvariants_of_geometricallyIrreducible_of_two_le_finrank hg (hr a).ge)
  have hw : ‖ι c₀‖ ^ 2 = (q : ℝ) ^ (-(↑(1 : ℕ) : ℝ)) := by
    rw [← norm_pow, ← map_pow, half_sq, map_inv₀, map_natCast, norm_inv, Complex.norm_natCast,
      Nat.cast_one, Real.rpow_neg (by positivity), Real.rpow_one]
  refine split_ends (single_roots ι hH ?_) ?_ ?_
  · intro n hn
    have hf : (∑ x : (L n)ˣ, D.directImage.affineLineTraceFunction n x.val) = c₀ ^ n * -2 := by
      rw [← signed_total (normLift_card hq hn), Finset.mul_sum]
      exact Fintype.sum_equiv (Equiv.divRight (liftUnit n y)) _ _ (ht n hn)
    have h := he n hn
    rw [sum_split, hf, ← map_zero (algebraMap K (L n)), tr_point] at h
    change tr (at₀ S F) n + c₀ ^ n * -2 + tr (at∞ S F) n = -tr H n at h
    linear_combination h
  · intro hv
    have h := drop_limit (J S) (linePoint 0) hg.1 hp hv 1
      (by rw [zero_card]; exact Fintype.one_lt_card) (by rwa [zero_card]) (missing hS) a
    rwa [hr] at h
  · intro hv
    have : GeometricallyConnected π₁ := GeometricallyConnected.of_geometricallyIrreducible _
    have h := drop_limit (J S ≫ chart K) (infinity K) hg.1 hp hv 1
      (by rw [infinity_card]; exact Fintype.one_lt_card) (by rwa [infinity_card])
      (infinity_missing S) a
    rwa [hr] at h

section Product

variable {X C : Scheme.{0}} [X.Over (pt K)] [C.Over (pt K)]
  [SmoothOfRelativeDimension 1 (C ↘ pt K)] [GeometricallyConnected (C ↘ pt K)]
  [LocallyOfFiniteType (C ↘ pt K)] [IsSeparated (C ↘ pt K)] [QuasiCompact (C ↘ pt K)]
  [QuasiCompact (X ↘ pt K)] [LocallyOfFiniteType (X ↘ pt K)]
  (j : X ⟶ C) [IsOpenImmersion j] [QuasiCompact j] [j.IsOver (pt K)] [IsDominant j]
  (x : C.finitePoints) {A B : WeilSheaf K 2 X}

local notation "bdy" T:max => WeilSheaf.stalk (Functor.obj (directImage j) T) x

private lemma product_end (hx : x.val ∉ Set.range j.base)
    (hc : (C ↘ pt K).residueCard x.val = q) (u : X.finitePoints)
    (hl : A.IsLisse) (hl' : B.IsLisse) (hp : A.IsPunctuallyPureOfWeight ι 0)
    (hp' : B.IsPunctuallyPureOfWeight ι 0) (hr : finrank E (A.stalk u).carrier = 2)
    (hr' : finrank E (B.stalk u).carrier = 2)
    (ha : EndData c₀ (bdy A)) (hb : EndData c₀ (bdy B)) :
    rs (bdy (A.tensorObj B hl)) = ((q : E)⁻¹ ::ₘ {(1 : E)}) := by
  have hq : 1 < (C ↘ pt K).residueCard x.val := hc.symm ▸ Fintype.one_lt_card
  obtain ⟨h₁, h₂⟩ := (boundary_product j x hx u hl hl').2.2 ι c₀ hq (half_lt ι)
    hp hp' ha.1 hb.1 ha.2 hb.2
  rw [half_sq] at h₁ h₂
  rw [hc, mul_inv_cancel₀ (by positivity)] at h₂
  apply roots_of_pair _ h₁ h₂
  · exact inv_ne_one.mpr (by exact_mod_cast Fintype.one_lt_card.ne')
  have hT : (A.tensorObj B hl).IsPunctuallyPureOfWeight ι 0 := by
    simpa only [zero_add] using hp.tensorObj hl hp'
  have h := drop_limit j x (hl.tensorObj hl') hT h₁ 2 hq (by
    rw [hc, map_inv₀, map_natCast, norm_inv, Complex.norm_natCast, Real.rpow_neg (by positivity)]
    norm_num [inv_pow]) hx u
  rw [KatzMC.finrank_stalk_tensorObj, hr, hr'] at h
  omega

end Product

private lemma recover_column (D : LisseOnDenseOpen K 2) (S : Finset K)
    (h : Set.range (J S) ⊆ Set.range D.j) (n : ℕ) (x : L n) :
    (ext S (columnSheaf D S h)).affineLineTraceFunction n x =
      D.directImage.affineLineTraceFunction n x := by
  let i := columnInclusion D S h
  have hi := i.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)
  have : QuasiCompact i := by
    have : QuasiCompact (i ≫ D.j) := by
      rw [show i ≫ D.j = J S from columnInclusion_comp D S h]
      infer_instance
    exact QuasiCompact.of_comp i D.j
  exact trace_recover (J S) D.j i hi (columnInclusion_comp D S h) D.lisse (Iso.refl _) n x

private lemma regular_column (D : LisseOnDenseOpen K 2) (S : Finset K)
    (h : Set.range (J S) ⊆ Set.range D.j) (z : K) (hz : (linePoint z).val ∈ Set.range D.j)
    (hr : ∀ u, finrank E (D.sheaf.stalk u).carrier = 2) :
    finrank E ((ext S (columnSheaf D S h)).stalk (linePoint z)).carrier = 2 := by
  have he := recover_column D S h 0 (algebraMap K _ z)
  rw [rational_zero, rational_zero, point_rank, point_rank] at he
  obtain ⟨b, hb⟩ := hz
  let u : D.U.finitePoints :=
    ⟨b, (Scheme.Hom.mem_finitePoints_iff_of_isIso D.j b).mp (hb ▸ (linePoint z).property)⟩
  obtain ⟨e⟩ := nonempty_equiv_stalk_directImage D.j D.sheaf u (linePoint z) hb
  exact (Nat.cast_injective he).trans (e.toLinearEquiv.finrank_eq.trans (hr u))

private lemma dilated [DecidableEq K] (hq : q % 4 = 1) (S : Finset K) (y z : Kˣ)
    (hy : y ≠ z) (hs : ({0, y.val} : Finset K) ⊆ S) :
    ∃ F : WeilSheaf K 2 (U S), F.IsGeometricallyIrreducible ∧
      F.IsPunctuallyPureOfWeight ι 0 ∧ (∀ u, finrank E (F.stalk u).carrier = 2) ∧
      FactorTrace ι F y ∧ finrank E ((ext S F).stalk (linePoint y.val)).carrier = 0 ∧
      finrank E ((ext S F).stalk (linePoint z.val)).carrier = 2 := by
  obtain ⟨A, ha, hp, hr, ht⟩ := seed_data ι hq
  let B := puncturedDatum (punctures K) A ha.1
  let D := dilateDatum y B
  have hd : Set.range D.j = (puncturedAffineLineOpen K {0, y.val} : Set (affineLine K)) :=
    range_dilateDatum_legendre y A ha.1
  have h : Set.range (J S) ⊆ Set.range D.j := by
    rw [range_puncturedAffineLineIncl, hd]
    exact puncturedAffineLineOpen_antitone K S _ hs
  let F := columnSheaf D S h
  obtain ⟨hg, hw, hF⟩ := columnSheaf_properties D S h (ι := ι) (r := 2) ha hp hr
  have eq := recover_column D S h
  have hx : FactorTrace ι F y := by
    intro n hn x
    have he := dilateDatum_trace y B n (x.val / algebraMap K _ y.val)
    rw [mul_div_cancel₀ _ (map_ne_zero _ |>.mpr y.ne_zero)] at he
    have hv := ht n hn (x / liftUnit n y)
    rw [Units.val_div_eq_div_val] at hv ⊢
    exact (eq n _).trans (he.trans hv)
  refine ⟨F, hg, hw, hF, hx, ?_, ?_⟩
  · have hz := (rational_series (ext S F) y.val).eq_zero Series.zero (by
      intro n hn
      change (ext S F).affineLineTraceFunction n (liftUnit n y).val = 0
      rw [hx n hn, div_self']
      simp [signed])
    rw [rational_zero, point_rank] at hz
    exact_mod_cast hz
  refine regular_column D S h z.val ?_ hr
  rw [hd, linePoint_open]
  simp [show z.val ≠ y.val from fun e ↦ hy (Units.ext e.symm)]

omit [Fintype K] in
private lemma neg_unit_ne : (-1 : Kˣ) ≠ 1 :=
  fun h ↦ minus_ne (F := K) (congrArg Units.val h)

private def productValue (n : ℕ) (x : (L n)ˣ) : E :=
  c₀ ^ n * signed x.val * (c₀ ^ n * signed (-x.val))

section CommonOpen

variable [DecidableEq K]
local notation "P" => ({0, 1, -1} : Finset K)

private lemma tensor_trace {A B : WeilSheaf K 2 (U P)} (hl : A.IsLisse) (hl' : B.IsLisse)
    (ha : FactorTrace ι A 1) (hb : FactorTrace ι B (-1))
    (h₁ : finrank E ((ext P(A.tensorObj B hl)).stalk (linePoint 1)).carrier = 0)
    (h₂ : finrank E ((ext P(A.tensorObj B hl)).stalk (linePoint (-1))).carrier = 0)
    (n : ℕ) (hn : n ≠ 0) (x : (L n)ˣ) :
    (ext P(A.tensorObj B hl)).affineLineTraceFunction n x.val = productValue ι n x := by
  let T := A.tensorObj B hl
  have hv (a : K) (hr : finrank E ((ext P T).stalk (linePoint a)).carrier = 0) :
      (ext P T).affineLineTraceFunction n (algebraMap K _ a) = 0 := by
    have := finrank_zero_iff.mp hr
    rw [tr_point, tr, LinearMap.trace_eq_zero_of_subsingleton]
  change (ext P T).affineLineTraceFunction n x.val = _
  by_cases h : x.val = 1
  · have he := hv 1 h₁
    rw [map_one] at he
    rw [productValue, h, he]
    simp [signed]
  by_cases h' : x.val = -1
  · have he := hv (-1) h₂
    rw [map_neg, map_one] at he
    rw [productValue, h', he]
    simp [signed]
  let e := puncturedAffineLinePointsEquiv K P (L n)
  let y := e.symm ⟨x.val, by simp [x.ne_zero, h, h']⟩
  have ev (G : WeilSheaf K 2 (U P)) (hG : G.IsLisse) :
      (ext P G).affineLineTraceFunction n x.val = G.traceFunction n y := by
    have he := direct_trace hG n y
    change (ext P G).affineLineTraceFunction n (e y).val = _ at he
    unfold y at he
    rw [Equiv.apply_symm_apply] at he
    exact he
  rw [ev _ (hl.tensorObj hl'), traceFunction_tensorObj, ← ev B hl', ← ev A hl,
    ha n hn, hb n hn, mul_comm]
  simp [productValue, liftUnit, div_neg]

omit [DecidableEq K] in
private lemma signed_pair (hq : q % 4 = 1) :
    ∃ D : LisseOnDenseOpen K 2, D.sheaf.IsPunctuallyPureOfWeight ι 0 ∧
      Subsingleton D.sheaf.globalSections.carrier ∧
      rs(D.directImage.stalk (linePoint 0)) = ((q : E)⁻¹ ::ₘ {(1 : E)}) ∧
      rs(atInfinity D) = ((q : E)⁻¹ ::ₘ {(1 : E)}) ∧
      ∀ n : ℕ, n ≠ 0 → ∀ x : (L n)ˣ,
        D.directImage.affineLineTraceFunction n x.val = productValue ι n x := by
  classical
  obtain ⟨A, ga, pa, ra, ta, a₁, a₂⟩ :=
    dilated ι hq P 1 (-1) (Ne.symm neg_unit_ne) (by simp)
  obtain ⟨B, gb, pb, rb, tb, b₂, b₁⟩ :=
    dilated ι hq P (-1) 1 neg_unit_ne (by simp)
  simp only [Units.val_neg, Units.val_one] at a₁ a₂ b₁ b₂
  have h₀ : (0 : K) ∈ P := by simp
  obtain ⟨x, y⟩ := (U P ↘ pt K).exists_mem_finitePoints
  let u : (U P).finitePoints := ⟨x, y⟩
  obtain ⟨h₁, hs⟩ := (boundary_product (A := A) (B := B) (J P) (linePoint 1)
    (missing (by simp)) u ga.1 gb.1).1
    a₁ (b₁.trans (rb u).symm)
  have h₂ := (boundary_product (A := A) (B := B) (J P) (linePoint (-1))
    (missing (by simp)) u ga.1 gb.1).2.1
    b₂ (a₂.trans (ra u).symm)
  obtain ⟨a, a'⟩ := factor_ends ι h₀ hq ga pa ra ta
  obtain ⟨b, b'⟩ := factor_ends ι h₀ hq gb pb rb tb
  have : GeometricallyConnected π₁ := GeometricallyConnected.of_geometricallyIrreducible _
  have ha := product_end ι (A := A) (B := B) (J P) (linePoint 0) (missing h₀) zero_card u
    ga.1 gb.1 pa pb (ra u) (rb u) a b
  have hb := product_end ι (A := A) (B := B) (J P ≫ chart K) (infinity K)
    (infinity_missing P) infinity_card u ga.1 gb.1 pa pb (ra u) (rb u) a' b'
  have ht := tensor_trace ι (A := A) (B := B) ga.1 gb.1 ta tb h₁ h₂
  have hp : (A.tensorObj B ga.1).IsPunctuallyPureOfWeight ι 0 := by
    simpa only [zero_add] using pa.tensorObj ga.1 pb
  have hl : A.IsLisse := ga.1
  exact ⟨puncturedDatum P (A.tensorObj B hl) (hl.tensorObj gb.1), hp, hs, ha, hb, ht⟩

end CommonOpen

/-! ## Middle cohomology and the trace formula -/

section Cohomology

open Pretriangulated

section Curve

variable {k : Type} [Field k] [Finite k] [Fact (ringChar k ≠ 2)]
  {X C : Scheme.{0}} [X.Over (pt k)] [C.Over (pt k)]
  [IsSeparated (X ↘ pt k)] [QuasiCompact (X ↘ pt k)] [LocallyOfFiniteType (X ↘ pt k)]
  [IsProper (C ↘ pt k)] [SmoothOfRelativeDimension 1 (X ↘ pt k)]
  [SmoothOfRelativeDimension 1 (C ↘ pt k)] (j : X ⟶ C) [IsOpenImmersion j]
  [j.IsOver (pt k)] [QuasiCompact j] [IsDominant j] {F : WeilSheaf k 2 X}

local notation "cD" => Functor.obj (directImage j) F
local notation "Hc" n:max => WeilSheaf.compactlySupportedCohomology cD n

private lemma only_one_two (hl : F.IsLisse)
    (h₀ : Subsingleton F.globalSections.carrier) (r : ℤ) (hr : r ∉ ({1, 2} : Finset ℤ)) :
    Subsingleton (Hc r).carrier := by
  by_cases h : r = 0
  · subst r
    obtain ⟨e⟩ := nonempty_equiv_compactlySupportedCohomology_cohomology k 2 C cD 0
    let t : (cD).globalSections.Equiv F.globalSections :=
      globalSectionsLowerStarEquiv j F
    exact ((e.trans (cohomologyZeroEquiv cD)).trans t).toLinearEquiv.injective.subsingleton
  rcases lt_or_ge r 0 with hn | hn
  · exact (cD).subsingleton_compactlySupportedCohomology_of_neg hn
  apply NecklaceTwistedOrigin.open_closed j cD r h
  rw [Finset.mem_insert, Finset.mem_singleton] at hr
  have hu := subsingleton_compactlySupportedCohomology_of_isLisse hl
    (r := r) (by omega)
  rw [show cD = (lowerStar j).obj F from rfl]
  obtain ⟨e⟩ := nonempty_equiv_compactlySupportedCohomology_of_iso
    (upperStarDirectImageIso j F) r
  exact ⟨fun x y ↦ e.toLinearEquiv.injective (hu.elim _ _)⟩

end Curve

variable (D : LisseOnDenseOpen K 2)

local notation "cD" => completion D
local notation "Hc" n:max => WeilSheaf.compactlySupportedCohomology cD n

-- The closed complement is finite. The open-closed triangle gives a
-- surjection in degree two, which suffices for purity.
private lemma pure_top
    (hw : D.sheaf.IsPunctuallyPureOfWeight ι 0) :
    (Hc 2).IsPureOfWeight ι q 2 := by
  rw [← Nat.card_eq_fintype_card]
  let j := D.j ≫ chart K
  obtain ⟨Z, _, i, _, _, _, _, hi⟩ :=
    exists_isReduced_isClosedImmersion_range_eq_compl_of_curve (k₀ := K) j
  obtain ⟨a, b, c, ht⟩ := WeilComplex.exists_distTriang_derivedLowerShriek_structure_openClosed
    j i hi (toComplex.obj cD)
  let T := Triangle.mk a b c
  have hc : cD = (lowerStar j).obj D.sheaf := rfl
  let eu := WeilComplex.cohomologyEquivOfIso
    ((WeilComplex.derivedLowerShriek K 2 (D.U ↘ pt K)).mapIso
      ((toComplexCompUpperStarIso j).app cD ≪≫ toComplex.mapIso
        (hc ▸ upperStarDirectImageIso j D.sheaf))) 2
  let ez := WeilComplex.cohomologyEquivOfIso
    ((WeilComplex.derivedLowerShriek K 2 (Z ↘ pt K)).mapIso
      ((toComplexCompUpperStarIso i).app cD)) 2
  have hz := subsingleton_compactlySupportedCohomology_of_isFinite ((upperStar i).obj cD)
    (show (2 : ℤ) ≠ 0 by decide)
  have hs : Function.Surjective (WeilComplex.cohomologyMap T.mor₁ 2) := by
    intro z
    exact (WeilComplex.exact_cohomologyMap T 2 ht z).mp
      (ez.toLinearEquiv.injective (hz.elim _ _))
  have h := isPureOfWeightOver_compactlySupportedCohomology_two ι D.sheaf D.lisse hw
  rw [zero_add] at h
  exact FrobeniusModule.IsPureOfWeight.of_surjective _
    (WeilComplex.cohomologyMap_frobenius T.mor₁ 2) hs
    (FrobeniusModule.IsPureOfWeight.of_equiv eu h)

private lemma completion_trace (hw : D.sheaf.IsPunctuallyPureOfWeight ι 0)
    (h₀ : Subsingleton D.sheaf.globalSections.carrier) :
    ∃ H G : FrobeniusModule.{1} E, H.IsPureOfWeight ι q 1 ∧
      G.IsPureOfWeight ι q 2 ∧
      ∀ n : ℕ, n ≠ 0 → (∑ x, D.directImage.affineLineTraceFunction n x) +
        tr (atInfinity D) n = tr G n - tr H n := by
  rw [← Nat.card_eq_fintype_card]
  have := D.irreducibleSpace_geometricFiber
  refine ⟨Hc 1, Hc 2, pure_middle_h1 (D.j ≫ chart K) D.lisse hw,
    by simpa [Nat.card_eq_fintype_card] using pure_top ι D hw, ?_⟩
  intro n hn
  rw [← sum_line D hn, altTrace, finsum_eq_sum_of_support_subset _ (s := {1, 2})]
  · simp [tr, sub_eq_neg_add]
  intro r hr
  by_contra h
  have := only_one_two (D.j ≫ chart K) D.lisse h₀ r h
  exact hr (by simp only [LinearMap.trace_eq_zero_of_subsingleton, smul_zero])

end Cohomology

/-! ## Comparison with the original convolution -/

open WeilComplex (homologySheaf)

local notation "x₋" => finitePointOfFieldPoint (gmBasePoint K (-1))
local notation "M₋" => WeilSheaf.stalk
  (Functor.obj (homologySheaf 1) (rawProduct K ι 2 0 0)) x₋

include ι in
private lemma signed_inv [DecidableEq K] (hq : q % 4 = 1) (x : Kˣ) :
    signed (x⁻¹).val = signed x.val := by
  apply ι.injective
  have h := trace_legendreKernel_inv ι hq x
  rw [trace_legendreKernel, trace_legendreKernel,
    div_left_inj₀ (by positivity : (q : ℂ) ≠ 0)] at h
  simpa only [signed, LegendreIrred.cubic, map_mul, map_neg, map_intCast, Int.cast_sum,
    map_sum, Int.cast_mul, cubic, MulChar.ringHomComp_apply, eq_intCast, mul_neg, neg_inj] using h

include ι in
private lemma signed_convolution [DecidableEq K] (hq : q % 4 = 1) :
    (convSquareInteger (-1 : Kˣ) : E) = ∑ x : Kˣ, signed x.val * signed (-x.val) := by
  rw [convSquareInteger, Int.cast_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Units.val_neg, ← signed_inv ι hq (-x), inv_neg, neg_one_mul]
  simp only [signed, LegendreIrred.cubic, Int.cast_mul, mul_neg, neg_mul, neg_neg]

private lemma product_sum (hq : q % 4 = 1) (n : ℕ) (hn : n ≠ 0) :
    (q : E) ^ n * tr M₋ n = -(∑ x : (L n)ˣ, productValue ι n x) := by
  have hf := normLift_card hq hn
  have : Fact (ringChar (L n) ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hf⟩
  have he : tr M₋ n = -(convSquareInteger (-1 : (L n)ˣ) : E) / (Fintype.card (L n) : E) ^ 2 := by
    apply ι.injective
    have h := power_sum_integer ι hq (-1) neg_unit_ne n (Nat.pos_of_ne_zero hn)
    have hu : liftUnit n (-1 : Kˣ) = -1 := by
      apply Units.ext
      change algebraMap K (L n) (-1) = -1
      simp
    rw [hu] at h
    rw [tr, LinearMap.trace_pow_eq_sum_pow_roots_charpoly, map_multiset_sum,
      Multiset.map_map, map_div₀, map_neg, map_intCast, map_pow, map_natCast]
    simpa only [Function.comp_def, map_pow] using h
  rw [he, signed_convolution ι hf, q_card hn]
  simp only [productValue, mul_mul_mul_comm (c₀ ^ n) _ (c₀ ^ n), ← sq, pow_right_comm c₀ n 2,
    half_sq, inv_pow, ← Finset.mul_sum]
  field_simp

local notation "edge" => (((q : E)⁻¹ ::ₘ {(1 : E)}) : Multiset E)

omit [Fact (ringChar K ≠ 2)] in
private lemma compare_powers {M A B H G : FrobeniusModule.{1} E}
    (he : ∀ n : ℕ, n ≠ 0 → tr A n + tr B n + tr H n = (q : E) ^ n * tr M n + tr G n) :
    (rs M).map (fun a ↦ (q : E) * a) + rs G = rs A + rs B + rs H := by
  apply power_unique
  · simp only [Multiset.mem_add, roots_nz, or_false, Multiset.mem_map]
    rintro ⟨a, ha, h⟩
    exact roots_nz M ((mul_eq_zero.mp h).resolve_left (by positivity) ▸ ha)
  · simp only [Multiset.mem_add, roots_nz, or_self, not_false_eq_true]
  intro n hn
  simpa only [LegendreIrred.powers, tr, Multiset.map_add, Multiset.sum_add, Multiset.map_map,
    Function.comp_def, mul_pow, Multiset.sum_map_mul_left,
    LinearMap.trace_pow_eq_sum_pow_roots_charpoly] using (he n hn).symm

omit [Fact (ringChar K ≠ 2)] in
private lemma no_top {M G H : FrobeniusModule.{1} E}
    (hg : G.IsPureOfWeight ι (Nat.card K) 2) (hh : H.IsPureOfWeight ι (Nat.card K) 1)
    (he : (rs M).map (fun a ↦ (q : E) * a) + rs G = edge + edge + rs H) :
    (rs M).map (fun a ↦ (q : E) * a) = edge + edge + rs H := by
  have hq : 1 < (q : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hf := (Real.strictMono_rpow_of_base_gt_one hq).injective
  suffices rs G = 0 by rwa [this, add_zero] at he
  by_contra h
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero h
  have hm := Multiset.mem_of_le
    (Multiset.le_add_left (rs G) ((rs M).map (fun a ↦ (q : E) * a))) ha
  rw [he] at hm
  have hn := hg a (NecklaceTwistedOrigin.eigen ha)
  rw [Nat.card_eq_fintype_card] at hn
  simp only [Multiset.mem_add, or_self, Multiset.mem_cons, Multiset.mem_singleton] at hm
  rcases hm with (rfl | rfl) | hm
  · norm_num [norm_inv] at hn
    exact ((inv_lt_one_of_one_lt₀ hq).trans hq).ne hn
  · norm_num at hn
    exact hq.ne hn
  have h' := hh a (NecklaceTwistedOrigin.eigen hm)
  rw [Nat.card_eq_fintype_card] at h'
  have := hf (hn.symm.trans h')
  norm_num at this

omit [Fact (ringChar K ≠ 2)] in
private lemma count_weights {M H : FrobeniusModule.{1} E} (hr : finrank E M.carrier = 8)
    (hh : H.IsPureOfWeight ι (Nat.card K) 1)
    (he : (rs M).map (fun a ↦ (q : E) * a) = edge + edge + rs H) (w : ℝ) :
    ((rs M).filter fun a ↦ ‖ι a‖ = (q : ℝ) ^ (w / 2)).card = convSquareWeightRank w := by
  have hc := congrArg Multiset.card he
  simp only [Multiset.card_map, LinearMap.card_roots_charpoly, hr, Multiset.card_add,
    Multiset.card_cons, Multiset.card_singleton] at hc
  have h4 : (rs H).card = 4 := by rw [LinearMap.card_roots_charpoly]; omega
  let p (a : E) := ‖ι a‖ = (q : ℝ) ^ (w / 2 + 1)
  have hq : 1 < (q : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hi := (Real.strictMono_rpow_of_base_gt_one hq).injective
  have hs : (((rs M).map (fun a ↦ (q : E) * a)).filter p).card =
      ((rs M).filter fun a ↦ ‖ι a‖ = (q : ℝ) ^ (w / 2)).card := by
    rw [Multiset.filter_map, Multiset.card_map]
    congr 1
    apply Multiset.filter_congr
    intro a _
    simp only [Function.comp_def, p, map_mul, map_natCast, norm_mul, Complex.norm_natCast,
      Real.rpow_add (by positivity : (0 : ℝ) < q), Real.rpow_one]
    rw [mul_comm ((q : ℝ) ^ (w / 2))]
    exact ⟨mul_left_cancel₀ (by positivity), fun e ↦ by rw [e]⟩
  have hi₁ : p 1 ↔ w = -2 := by
    unfold p
    rw [map_one, norm_one]
    nth_rw 1 [← Real.rpow_zero (q : ℝ)]
    rw [hi.eq_iff]
    constructor <;> intro <;> linarith
  have hi₂ : p (q : E)⁻¹ ↔ w = -4 := by
    unfold p
    rw [map_inv₀, map_natCast, norm_inv, Complex.norm_natCast, ← Real.rpow_neg_one, hi.eq_iff]
    constructor <;> intro <;> linarith
  have hp (a : E) (ha : a ∈ rs H) : p a ↔ w = -1 := by
    unfold p
    rw [hh a (NecklaceTwistedOrigin.eigen ha), Nat.card_eq_fintype_card, hi.eq_iff]
    constructor <;> intro <;> linarith
  have hm : ((rs H).filter p).card = if w = -1 then 4 else 0 := by
    split_ifs with hw
    · rw [Multiset.filter_eq_self.mpr fun a ha ↦ (hp a ha).mpr hw, h4]
    rw [Multiset.filter_eq_nil.mpr fun a ha ↦ mt (hp a ha).mp hw, Multiset.card_zero]
  rw [← hs, he, Multiset.filter_add, Multiset.filter_add, Multiset.card_add,
    Multiset.card_add, hm]
  by_cases hw : w = -1
  · subst w
    norm_num [Multiset.filter_singleton, hi₁, hi₂, convSquareWeightRank]
  by_cases hu : w = -2
  · subst w
    norm_num [Multiset.filter_singleton, hi₁, hi₂, convSquareWeightRank]
  by_cases hv : w = -4
  · subst w
    norm_num [Multiset.filter_singleton, hi₁, hi₂, convSquareWeightRank]
  simp [Multiset.filter_singleton, hi₁, hi₂, hw, hu, hv, convSquareWeightRank]

private lemma normalized_roots (hq : q % 4 = 1) :
    ∃ H : FrobeniusModule.{1} E, H.IsPureOfWeight ι (Nat.card K) 1 ∧
      (rs M₋).map (fun a ↦ (q : E) * a) = edge + edge + rs H := by
  obtain ⟨D, hp, h₀, hz, hi, ht⟩ := signed_pair ι hq
  obtain ⟨H, G, hh, hg, he⟩ := completion_trace ι D hp h₀
  rw [← Nat.card_eq_fintype_card] at hh hg
  refine ⟨H, hh, no_top ι hg hh ?_⟩
  suffices (rs M₋).map (fun a ↦ (q : E) * a) + rs G =
      rs(D.directImage.stalk (linePoint 0)) + rs(atInfinity D) + rs H by rwa [hz, hi] at this
  apply compare_powers
  intro n hn
  have ha := he n hn
  rw [sum_split, ← map_zero (algebraMap K (L n)), tr_point] at ha
  have hu : (∑ x : (L n)ˣ, D.directImage.affineLineTraceFunction n x.val) =
      ∑ x : (L n)ˣ, productValue ι n x := Finset.sum_congr rfl fun x _ ↦ ht n hn x
  rw [hu] at ha
  rw [product_sum ι hq n hn]
  linear_combination ha

/-- The signed convolution square has the predicted weight bounds at minus one. -/
theorem convSquare_stalk_weight_le (hq : Fintype.card K % 4 = 1) (w : ℝ) :
    stalkWeightMultiplicity ι ((homologySheaf 1).obj (rawProduct K ι 2 0 0))
      (finitePointOfFieldPoint (gmBasePoint K (-1))) w ≤ convSquareWeightRank w := by
  have hd : (gmScheme K ↘ pt K).degreeOver (x₋).val = 1 :=
    Nat.eq_one_of_dvd_one (degreeOver_finitePointOfFieldPoint_dvd (gmBasePoint K (-1)))
  have hr := (convSquare_stalk_off_one ι hq x₋
    (point_ne_one (K := K) one_ne_zero _ (lift_ne (-1) neg_unit_ne 1))).1
  obtain ⟨H, hh, he⟩ := normalized_roots ι hq
  rw [stalkWeightMultiplicity, Scheme.Hom.residueCard, hd, pow_one, Nat.card_eq_fintype_card]
  exact (count_weights ι hr hh he w).le

/-- The fourth marginal spectrum has zero coefficient at one. -/
theorem marginalSpectrum_fourth_one_unconditional (hq : Fintype.card K % 4 = 1) :
    marginalSpectrum K ι 4 0 0 1 = 0 :=
  marginalSpectrum_fourth_one_of_convSquare_weights ι hq x₋
    (point_ne_one (K := K) one_ne_zero _ (lift_ne (-1) neg_unit_ne 1))
    (convSquare_stalk_weight_le ι hq)

/-- Every marginal of total degree at least three has spectrum in the open unit disk. -/
theorem marginalSpectrum_lt_one_unconditional (hq : Fintype.card K % 4 = 1) :
    ∀ (m n : ℕ) (j : ℤ), 3 ≤ m + n →
      ∀ z ∈ (marginalSpectrum K ι m n j).support, ‖z‖ < 1 :=
  fun m n j h ↦ (marginalSpectrum_lt_one_iff_fourth_one ι hq).mpr
    (marginalSpectrum_fourth_one_unconditional ι hq) m n h j

/-- The pure Mellin law, uniformly over finite fields of order one modulo four. -/
theorem pure_mellin_law_unconditional :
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
  have : Fact p.Prime := ⟨hp⟩
  let d : ℕ := if p % 4 = 1 then 1 else 2
  let F := GaloisField p d
  let : Fintype F := Fintype.ofFinite _
  have hd : d ≠ 0 := by unfold d; split <;> decide
  have hb : Fintype.card F = (if p % 4 = 1 then p else p ^ 2) := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p d hd]
    unfold d
    split <;> simp
  have hf : Fintype.card F % 4 = 1 := by
    have ho := Nat.odd_iff.mp (hp.odd_of_ne_two hn)
    split_ifs at hb with h₁
    · rw [hb, h₁]
    rw [hb, Nat.pow_mod, show p % 4 = 3 by omega]
  have : Fact (ringChar F ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hf⟩
  obtain ⟨τ⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  exact ⟨F, _, _, inferInstance, τ, hb, finitePointOfFieldPoint (gmBasePoint F (-1)),
    point_ne_one (K := F) one_ne_zero _ (lift_ne (-1) neg_unit_ne 1),
    convSquare_stalk_weight_le τ hf⟩

end Paley.Arithmetic.MellinMultConv
