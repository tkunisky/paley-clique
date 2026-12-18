/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.OrdinaryLocalSequence
public import Paley.Arithmetic.NecklaceTwistedOrigin
import Mathlib.Tactic

/-!
The tensor formula where the first factor has full stalk rank
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.Ordinary

noncomputable section
local notation "E" => PadicAlgCl 2

variable {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module E V]
  {ρ : Representation E G V}

variable {L : Type*} [AddCommGroup L] [Module E L] {χ : Representation E G L}
open Module

open MellinByConference.Curve
variable {ι : E →+* ℂ} {A T D : FrobeniusModule.{1} E} {a b : E}
variable {I : Subgroup G} {Φ : G}
local notation "R" => (ρ.comp I.subtype : Representation E I V)
local notation "C" => (χ.comp I.subtype : Representation E I L)

open NecklaceTwistedOrigin
open scoped TensorProduct

def fixedEquiv (χ : Representation E G L) (ρ : Representation E G V)
    (h : χ.invariants = ⊤) :
    (L →ₗ[E] ρ.invariants) ≃ₗ[E] (χ.linHom ρ).invariants where
  toFun f := ⟨ρ.invariants.subtype.comp f, by
    apply (fixed_hom_iff _).mpr
    intro g z
    have hz : χ g z = z := (Representation.mem_invariants χ z).mp (by rw [h]; trivial) g
    rw [hz]
    exact (f z).property g⟩
  invFun f := f.val.codRestrict ρ.invariants fun z ↦ by
    apply (Representation.mem_invariants _ _).mpr
    intro g
    rw [(fixed_hom_iff _).mp f.property g,
      (Representation.mem_invariants χ z).mp (by rw [h]; trivial) g]
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl
  left_inv _ := by rfl
  right_inv _ := by rfl

theorem At.full [FiniteDimensional E L] {U W : FrobeniusModule.{1} E}
    (hχ : At χ I Φ U) (hχ' : At χ.dual I Φ W)
    (hu : finrank E U.carrier = finrank E L) (hw : finrank E W.carrier = finrank E L)
    (hA : At ρ I Φ A) (hT : At (χ.linHom ρ) I Φ T) (n : ℕ) :
    tr T n = tr W n * tr A n := by
  obtain ⟨u, -⟩ := hχ
  obtain ⟨d, hd⟩ := hχ'
  obtain ⟨e, he⟩ := hA
  change ∃ k : T.carrier ≃ₗ[E] (Representation.linHom C R).invariants, ∀ v,
    (k (T.frobenius v)).val = χ.linHom ρ Φ (k v).val at hT
  obtain ⟨k, hk⟩ := hT
  have hf := Submodule.eq_top_of_finrank_eq (u.finrank_eq.symm.trans hu)
  let g := d.trans (LinearEquiv.ofTop _
    (Submodule.eq_top_of_finrank_eq (d.finrank_eq.symm.trans
      (hw.trans Subspace.dual_finrank_eq.symm))))
  let b := ((TensorProduct.congr g e).trans
    (dualTensorHomEquiv E L (Representation.invariants R))).trans
    (fixedEquiv C R hf)
  let i := b.trans k.symm
  have hi (w : W.carrier) (a : A.carrier) (z : L) :
      (k (i (w ⊗ₜ[E] a))).val z = (d w).val z • (e a).val := by
    change (k (k.symm _)).val z = _
    rw [k.apply_symm_apply]
    rfl
  let t := TensorProduct.map W.frobeniusEnd A.frobeniusEnd
  have ht (x) : T.frobeniusEnd (i x) = i (t x) := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
    | tmul w a =>
      apply k.injective
      apply Subtype.ext
      ext z
      change (k (T.frobenius (i _))).val z = _
      rw [hk, Representation.linHom_apply, LinearMap.comp_apply, LinearMap.comp_apply, hi,
        map_smul, show t _ = W.frobenius w ⊗ₜ[E] A.frobenius a from rfl, hi, hd, he]
      rfl
  have hc : T.frobeniusEnd = i.conjAlgEquiv E t := by
    ext x
    obtain ⟨x, rfl⟩ := i.surjective x
    change _ = i (t (i.symm _))
    rw [i.symm_apply_apply, ht]
  unfold tr
  rw [hc, ← map_pow]
  change LinearMap.trace E _ (i.conj (t ^ n)) = _
  unfold t
  rw [LinearMap.trace_conj', TensorProduct.map_pow, LinearMap.trace_tensorProduct']

end

end Paley.Arithmetic.Ordinary
