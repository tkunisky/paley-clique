/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceDefect
public import Paley.Arithmetic.MellinConstituentSteps
public import Paley.Arithmetic.MellinConstituentTower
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
import WeilConjectures.WeilSheaf.CondensedModelWeil
import all Paley.Arithmetic.MellinConferenceGerms
import all Paley.Arithmetic.MellinConferenceSplitting
import all Paley.Arithmetic.MellinMixedMiddle
import all Paley.Arithmetic.MellinUniformRankBounds
import all Paley.Arithmetic.MellinRawCurvePerversity
import all Paley.Arithmetic.MellinMultConv
import all Paley.Arithmetic.LegendreIrreducibility
import WeilConjectures.DeligneLaumon.Reduction.QuasiFiniteMixed
import WeilConjectures.DeligneLaumon.AffineLine.CurvePunctualPart
import WeilConjectures.DeligneLaumon.Reduction.MixedLisseOpen
import Mathlib.Tactic

/-!
The signed and quadratically twisted actions on canonical trace functions.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinByConference.Curve.Convolution

open AlgebraicGeometry CategoryTheory WeilSheaf FiniteField
open QuadraticKummer NecklaceMC NecklaceSealing FourierGeom MellinMultConv
open NecklaceTwistedOrigin MellinModTwoEuler

noncomputable section

variable {K : Type} [Field K] [Fintype K] [Fact (ringChar K ≠ 2)]
attribute [local instance] extensionFintype extensionDecidableEq

local notation "E" => PadicAlgCl 2
local notation "L" n:max => galoisExtension K n
local notation "W" => LisseOnDenseOpen K 2
local notation "pt" => Spec (CommRingCat.of K)
local notation "Y" => affineLine K
local notation "i∞" => ProjectiveLine.infinityChart pt

open Limits LegendreSymPower MellinSheaf
local notation "T" => gmScheme K
local notation "π₀" => T ↘ pt
attribute [local instance 1100] CategoryTheory.instOverClass

variable {ι : E →+* ℂ}

open Splitting

local notation "q" => Fintype.card K
variable {D : LisseOnDenseOpen K 2}

open Recurrence Filter Topology Scheme.Hom Extension TameCurveBound

variable {u : Eˣ}

local notation "Q" => (Nat.card K : ℝ)
local notation "ρ" => (Q ^ ((1 : ℝ) / 2))
open scoped ComplexConjugate

variable {G : LisseOnDenseOpen K 2}

open MellinConstituents

/-- Vertices identify simple marked inputs by all their middle-extension traces. -/
def Vertex (K : Type) [Field K] [Fintype K] [Fact (ringChar K ≠ 2)] (ι : E →+* ℂ) :=
  {v : ∀ n, galoisExtension K n → E //
    ∃ H : LisseOnDenseOpen K 2, SimplePure ι H ∧ Marked H ∧ values H = v}

namespace Vertex

local notation "V" => Vertex K ι

def rep (x : V) : W := x.property.choose

theorem pure (x : V) : SimplePure ι x.rep := x.property.choose_spec.1

theorem marked (x : V) : Marked x.rep := x.property.choose_spec.2.1

theorem value (x : V) : values x.rep = x.val := x.property.choose_spec.2.2

def make (hd : SimplePure ι D) (hm : Marked D) : V := ⟨values D, D, hd, hm, rfl⟩

theorem rep_make (hd : SimplePure ι D) (hm : Marked D) :
    values (make hd hm).rep = values D := (make hd hm).value

theorem rep_iso (hd : SimplePure ι D) (hm : Marked D) :
    Nonempty ((make hd hm).rep.directImage ≅ D.directImage) :=
  values_iso (make hd hm).pure hd (rep_make hd hm)

theorem ext {x y : V} (h : values x.rep = values y.rep) : x = y :=
  Subtype.ext (x.value.symm.trans (h.trans y.value))

theorem ext_torus {x y : V} (h : ∀ n, n ≠ 0 → ∀ t, t ≠ 0 → values x.rep n t = values y.rep n t) :
    x = y := by
  apply ext
  suffices Sparse (K := K) (fun n t ↦ values x.rep n t - values y.rep n t) from
    (x.pure.same y.pure this).1
  refine ⟨1, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  refine ⟨{0}, by simp, fun t ht ↦ sub_eq_zero.mpr (h n hn.ne' t ?_)⟩
  simpa using ht

def twist (x : V) : V := make x.pure.twist x.marked.twist

theorem twist_value (x : V) : values x.twist.rep = values x.rep.kummerTwist :=
  rep_make _ _

theorem twist_twist (x : V) : x.twist.twist = x := by
  refine ext_torus fun n hn t ht ↦ ?_
  rw [twist_value, values_twist _ hn ht, twist_value, values_twist _ hn ht,
    ← mul_assoc, ← sq, chi_sq ht, one_mul]

def dim (x : V) := dimension x.rep

theorem dim_make (hd : SimplePure ι D) (hm : Marked D) :
    (make hd hm).dim = dimension D := dimension_iso (rep_iso hd hm).some

theorem dim_twist (x : V) : x.twist.dim = x.dim :=
  (dim_make _ _).trans (dimension_twist x.rep)

def out (hq : q % 4 = 1) (x : V) : Output ι x.rep :=
  Classical.choice (Convolution.output hq x.pure x.marked)

variable (hq : Fintype.card K % 4 = 1)

def asVertex (x : V) (H : {G // G ∈ (out hq x).terms}) : V :=
  make ((out hq x).simple H.val H.property) ((out hq x).marked x.pure hq x.marked H.property)

def step (x : V) := (out hq x).terms.attach.map (asVertex hq x)

theorem mem_step {x y : V} :
    y ∈ step hq x ↔ ∃ G ∈ (out hq x).terms, values y.rep = values G := by
  rw [step, List.mem_map]
  constructor
  · rintro ⟨⟨G, hG⟩, -, rfl⟩
    exact ⟨G, hG, rep_make _ _⟩
  rintro ⟨G, hG, he⟩
  exact ⟨⟨G, hG⟩, List.mem_attach _ _, ext ((rep_make _ _).trans he.symm)⟩

theorem step_map {A : Type*} (x : V) (f : V → A) (g : W → A)
    (h : ∀ (G : W) (hG : G ∈ (out hq x).terms), f (asVertex hq x ⟨G, hG⟩) = g G) :
    (step hq x).map f = (out hq x).terms.map g := by
  rw [step, List.map_map]
  rw [show f ∘ asVertex hq x = fun z ↦ g z.val from funext fun z ↦ h _ _]
  simp

theorem step_twice (x : V) : ((step hq x).map dim).sum = 2 * x.dim := by
  rw [step_map hq x dim dimension (fun _ _ ↦ dim_make _ _)]
  exact (out hq x).twice hq x.pure x.marked

theorem step_trace (x : V) {n : ℕ} (hn : n ≠ 0) {t : L n} (ht : t ≠ 0) :
    ((step hq x).map fun y ↦ values y.rep n t).sum = signed ι x.rep n t := by
  rw [step_map hq x _ (fun G ↦ values G n t) (fun _ _ ↦ by
    simp only [asVertex, rep_make])]
  exact ((out hq x).everywhere hq x.pure x.marked hn t ht).symm

theorem step_back {x y : V} (h : y ∈ step hq x) : x ∈ step hq y := by
  obtain ⟨G, hG, he⟩ := (mem_step hq).mp h
  apply (mem_step hq).mpr
  by_contra! hn
  apply (out hq x).swap_nonzero x.pure hq x.marked hG
  have ht := (out hq y).mean y.pure hq y.marked x.pure
    (total_zero _ _ _ fun A ha ↦
      dot_distinct ((out hq y).simple A ha) x.pure (Ne.symm (hn A ha)))
  have he' : act ι y.rep = act ι G := by unfold act; rw [he]
  rw [he'] at ht
  exact ht

def left : Action V where
  dim := dim
  step := step hq
  pos x := dimension_pos x.marked
  back := step_back hq
  twice := step_twice hq

def rstep (x : V) : List V := (step hq x.twist).map twist

theorem mem_rstep {x y : V} : y ∈ rstep hq x ↔ y.twist ∈ step hq x.twist := by
  rw [rstep, List.mem_map]
  constructor
  · rintro ⟨u, h, rfl⟩
    rwa [twist_twist]
  exact fun h ↦ ⟨y.twist, h, twist_twist y⟩

def right : Action V where
  dim := dim
  step := rstep hq
  pos x := dimension_pos x.marked
  back h := (mem_rstep hq).mpr (step_back hq ((mem_rstep hq).mp h))
  twice x := by
    simp only [rstep, List.map_map, show dim ∘ twist (K := K) (ι := ι) = dim from funext dim_twist,
      step_twice, dim_twist]

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
