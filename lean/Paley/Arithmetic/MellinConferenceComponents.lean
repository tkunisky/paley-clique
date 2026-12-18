/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceAdditive
import all Paley.Arithmetic.MellinPhaseAndMixed
import all Paley.Arithmetic.NecklaceLocalFourier
import all Paley.Arithmetic.NecklaceTwistedOrigin
import all Paley.Arithmetic.NecklaceKatzSealing
import all Paley.Arithmetic.MellinModTwoEuler
import all Paley.Arithmetic.FourierGeometricIrred
import WeilConjectures.WeilSheaf.ExtensionByZeroAdjunction
import WeilConjectures.WeilSheaf.StalkExtensionByZero
import all Paley.Arithmetic.MellinConferenceFourier
import all Paley.Arithmetic.MellinParityAndKatzMonodromy
import WeilConjectures.EtaleCohomology.Purity.RealSheaves.BoundaryStalkInvariantsUnconditional
import WeilConjectures.RepresentationTheory.WeilGroupBoundedExtension
import WeilConjectures.WeilSheaf.RealPurity
import WeilConjectures.WeilSheaf.BaseChangeField.Stalk
import WeilConjectures.WeilSheaf.BaseChangeField.Comparison
import WeilConjectures.WeilSheaf.FrobeniusTwistSubobject
import WeilConjectures.WeilSheaf.GeometricConstituentMono
import WeilConjectures.WeilSheaf.LisseFiltration
import Mathlib.Tactic

/-!
Split canonical traces after extension and retain each rational rank drop.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinByConference.Curve.Splitting

open AlgebraicGeometry CategoryTheory WeilSheaf FiniteField
open QuadraticKummer NecklaceMC NecklaceSealing FourierGeom MellinMultConv
open NecklaceTwistedOrigin MellinModTwoEuler
open Scheme.Hom

noncomputable section

local notation "E" => PadicAlgCl 2
local notation:max "pt" k:max => Spec (CommRingCat.of k)
local notation:max "pr" k:max L:max => Spec.map (CommRingCat.ofHom (algebraMap k L))

variable {k L : Type} [Field k] [Field L] [Algebra k L] [Fintype k] [Fintype L]
  [Fact (ringChar k ≠ 2)] [Fact (ringChar L ≠ 2)]

attribute [local instance] extensionFintype extensionDecidableEq

open Limits
local notation:max "proj" k:max L:max => AffineSpace.map PUnit (pr k L)
local notation:max "Y" k:max => affineLine k
local notation:max "W" k:max => LisseOnDenseOpen k 2
local notation:max "A" k:max n:max => galoisExtension k n

variable {D : LisseOnDenseOpen k 2} {ι : E →+* ℂ}

open Extension TameCurveBound

variable (c : Chart L D) (o : Orbit D.sheaf)
local notation "S" => Subtype (Member c.square o)
local notation "T" => WeilSheaf L 2 c.U

/-- A summand on the transported chart. -/
def component (G : S) : W L where
  U := c.U
  j := c.j
  sheaf := G.val
  lisse := G.property.lisse

theorem component_simple (hs : Ready c.square o) (hd : SimplePure ι D) (G : S) :
    SimplePure ι (component c o G) := by
  have : LocallyOfFiniteType (c.U ↘ pt L) := by rw [← comp_over c.j (pt L)]; infer_instance
  obtain ⟨f, hf⟩ := G.property.mono
  refine ⟨hs _ G.property, ?_⟩
  change G.val.IsPunctuallyPureOfWeight ι 0
  exact (Extension.pure c.square hd.pure).of_mono f

theorem component_rank (G H : S) : rk (component c o G) = rk (component c o H) := by
  have := D.irreducibleSpace_geometricFiber
  let x := basePoint c.datum
  rw [rk_eq (component c o G) x, rk_eq (component c o H) x]
  exact Member.generic c.square G.property H.property x

theorem component_stalk (G H : S) (x : k) :
    lineRank (component c o G) (algebraMap k L x) =
      lineRank (component c o H) (algebraMap k L x) := by
  have hd : (Y k ↘ pt k).degreeOver (linePoint x).val = 1 :=
    Nat.eq_one_of_dvd_one (degreeOver_finitePointOfFieldPoint_dvd
      ((AffineSpace.fieldPointsEquiv k (A k 1)).symm (algebraMap k (A k 1) x)))
  exact Member.equal c.square (line_square k L) D.j c.j G.property H.property c.comp hd
    (linePoint (algebraMap k L x)) (project_rational k L x)

theorem members (hs : Ready c.square o) (hd : D.sheaf.IsIrreducibleLisse)
    (ho : o.period ∣ Module.finrank k L) :
    ∃ l : List S, (∀ n x, values c.datum n x =
      (l.map fun G ↦ values (component c o G) n x).sum) ∧
      rk D = (l.map fun G ↦ rk (component c o G)).sum ∧
      ∀ x : k, lineRank D x =
        (l.map fun G ↦ lineRank (component c o G) (algebraMap k L x)).sum := by
  have : LocallyOfFiniteType (c.U ↘ pt L) := by rw [← comp_over c.j (pt L)]; infer_instance
  obtain ⟨l, hl⟩ := (split_orbit c.square o hd ho hs).list
  refine ⟨l, fun n x ↦ ?_, ?_, fun x ↦ ?_⟩
  · exact hl E _ (via_open c.j (measure_trace n ((AffineSpace.fieldPointsEquiv L _).symm x)))
  · let z := basePoint c.datum
    have he (G : S) : rk (component c o G) = Module.finrank E (G.val.stalk z).carrier :=
      rk_eq (component c o G) z
    simp_rw [he]
    rw [← c.rank_eq, rk_eq c.datum z]
    exact hl ℕ _ (measure_rank z)
  rw [← c.mark x]
  exact hl ℕ _ (via_open c.j (measure_rank (linePoint (algebraMap k L x))))

theorem component_drop (hs : Ready c.square o) (hd : D.sheaf.IsIrreducibleLisse)
    (ho : o.period ∣ Module.finrank k L) (G : S) {x : k} (hx : Drop D x) :
    Drop (component c o G) (algebraMap k L x) := by
  obtain ⟨l, _, hr, he⟩ := members c o hs hd ho
  by_contra hn
  have hle : lineRank (component c o G) (algebraMap k L x) ≤ rk (component c o G) :=
    rk_le _ (linePoint _)
  have ht (H : S) : lineRank (component c o H) (algebraMap k L x) = rk (component c o H) :=
    (component_stalk c o H G x).trans ((le_antisymm hle (le_of_not_gt hn)).trans
      (component_rank c o G H))
  apply hx.ne
  rw [hr, he]
  simp_rw [ht]

/-- A decomposition over L including the canonical traces at the punctures. -/
structure Expansion (ι : E →+* ℂ) (L : Type) [Field L] [Fintype L] [Algebra k L]
    [Fact (ringChar L ≠ 2)] (D : W k) where
  terms : List (W L)
  simple : ∀ G ∈ terms, SimplePure ι G
  drop : ∀ G ∈ terms, ∀ x : k, Drop D x → Drop G (algebraMap k L x)
  rank : rk D = (terms.map rk).sum
  trace : ∀ {m n : ℕ} (w : Levels k L m n) (x : A k m),
    values D m x = (terms.map fun G ↦ values G n (w.e x)).sum

theorem expand_with (hd : SimplePure ι D) (ho : o.period ∣ Module.finrank k L)
    (hs : Ready c.square o) :
    ∃ e : Expansion ι L D, o.Geometric → ∀ G ∈ e.terms, G.sheaf.IsGeometricallyIrreducible := by
  obtain ⟨l, hl, hr, _⟩ := members c o hs hd.simple ho
  refine ⟨⟨l.map (component c o), ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro G hG
    obtain ⟨V, _, rfl⟩ := List.mem_map.mp hG
    exact component_simple c o hs hd V
  · intro G hG
    obtain ⟨V, _, rfl⟩ := List.mem_map.mp hG
    exact fun _ hx ↦ component_drop c o hs hd.simple ho V hx
  · rw [List.map_map]
    exact hr
  · intro m n w x
    rw [← c.values_eq w x, hl n (w.e x), List.map_map]
    rfl
  intro hg G hG
  obtain ⟨V, _, rfl⟩ := List.mem_map.mp hG
  exact V.property.geo c.square hg

theorem expand (hd : SimplePure ι D) (ho : o.period ∣ Module.finrank k L)
    (hg : o.Geometric) :
    ∃ e : Expansion ι L D, ∀ G ∈ e.terms, G.sheaf.IsGeometricallyIrreducible := by
  obtain ⟨c⟩ := exists_chart L D
  have : LocallyOfFiniteType (c.U ↘ pt L) := by rw [← comp_over c.j (pt L)]; infer_instance
  obtain ⟨e, he⟩ := expand_with c o hd ho (ready_of_geometric c.square hg)
  exact ⟨e, he hg⟩

end

end Paley.Arithmetic.MellinByConference.Curve.Splitting
