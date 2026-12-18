/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row13ExteriorBound
import all Paley.Higher.BernsteinMatrixCert
import Mathlib.Tactic

/-!
Limits of the remaining scalar moments in the cubic certificate.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.SignedLines

open Paley.FreeProb Paley.Quartet Paley.Spectral Paley.Tree
open CliqueFrameArithmeticBridge Row12TwoCopyOperatorBridge Row12FromOpenWordBridge
open Row12AndRows911BulkMomentsPush FiveFaceCliqueBridge
open Paley.Arithmetic Row5SineDiagonalization ChartToOpenPathComparison
open Filter Topology Matrix Finset
open scoped BigOperators

noncomputable section

open FinalBoxBoundsAndExteriorReduction (ultrafilter_exists_limit)

variable {ι : Type*} {l : Filter ι} {K : ι → Type} [∀ i, Field (K i)]
  [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)] {S : ∀ i, Finset (Option (K i))}

local notation "c" => row13C

theorem surplus_nonpos {d j q w : ℝ} (hd : 0 ≤ d) (hq : c ^ 2 ≤ q)
    (hw : -3 / 4 * c * (1 - c) * d - Real.sqrt (c * d * (q - c ^ 2)) / 4 ≤ w) :
    surplus c c d j w d j q ≤ 0 := by
  obtain ⟨hl, _, _, hb, hp, hdisc⟩ := row13_params_valid
  have hz := mul_nonneg (show 0 ≤ c by linarith only [hl]) (sub_nonneg.mpr hq)
  have hw' : -3 / 4 * c * (1 - c) * d -
      1 / 4 * Real.sqrt (d * (c * (q - c ^ 2))) ≤ w := by
    rw [← mul_assoc d, mul_comm d c]
    linarith only [hw]
  have h := pay_exterior hp hb hd hz hdisc hw'
  unfold surplus outerFloor innerPay
  linarith only [h]

theorem tendsto_via_gap {f g x : ι → ℝ} {d : ℝ} (hg : Tendsto g l (𝓝 d))
    (hx : Tendsto x l (𝓝 0)) (he : ∀ᶠ i in l, |f i - g i| ≤ x i) :
    Tendsto f l (𝓝 d) := by
  have h := hg.sub hx
  have h' := hg.add hx
  rw [sub_zero] at h
  rw [add_zero] at h'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h h' ?_ ?_
  · filter_upwards [he] with i hi
    linarith only [(abs_le.mp hi).1]
  · filter_upwards [he] with i hi
    linarith only [(abs_le.mp hi).2]

theorem limit_cost {x r y : ι → ℝ} (hx : Tendsto x l (𝓝 0))
    (hr : Tendsto r l (𝓝 c)) (hy : Tendsto y l (𝓝 0)) :
    Tendsto (fun i => repairCost (x i) (r i) (y i)) l (𝓝 0) := by
  have ha := (((hx.pow 2).const_mul 9).add (hx.const_mul 3)).const_mul 18
  have hb := (((hr.sub (hy.const_mul 4)).const_sub c).pow 2).const_mul 2
  have hgap := (ha.add hb).sqrt.const_mul 24
  have hrest := ((hx.const_mul 3).mul_const 42).sqrt.const_mul 2
  have h := (hgap.add ((hx.const_mul 3).mul_const (12 + 12))).add hrest
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, zero_add, Real.sqrt_zero,
    sub_zero, sub_self] at h
  exact h

theorem limit_center {d : ℝ} (hr : Tendsto (fun i => TwoCopies.scale (S i)) l (𝓝 c))
    (hx : Tendsto (fun i => ((S i).card : ℝ)⁻¹) l (𝓝 0))
    (hy : Tendsto (fun i => 1 / Real.sqrt (Fintype.card (K i) : ℝ)) l (𝓝 0))
    (hd : Tendsto (fun i => shiftUnique (S i)) l (𝓝 d))
    (hreg : ∀ᶠ i in l, Regular (S i)) :
    Tendsto (fun i => dUnique (S i)) l (𝓝 d) := by
  have h := ((hx.const_mul 3).const_sub 1).mul
    ((hd.add_const c).sub (hr.sub (hy.const_mul 4)))
  have h' := h.sub ((hx.const_mul 3).mul (hr.sub (hy.const_mul 2)))
  simp only [mul_zero, sub_zero, one_mul, zero_mul, add_sub_cancel_right] at h'
  refine h'.congr' ?_
  filter_upwards [hreg] with i hi
  exact (d_unique_eq hi.modfour hi.clique hi.three).symm

theorem limit_surplus {b r d j w s t q : ι → ℝ} {d₀ j₀ w₀ q₀ : ℝ}
    (hb : Tendsto b l (𝓝 c)) (hr : Tendsto r l (𝓝 c))
    (hd : Tendsto d l (𝓝 d₀)) (hj : Tendsto j l (𝓝 j₀)) (hw : Tendsto w l (𝓝 w₀))
    (hs : Tendsto s l (𝓝 d₀)) (ht : Tendsto t l (𝓝 j₀)) (hq : Tendsto q l (𝓝 q₀)) :
    Tendsto (fun i => surplus (b i) (r i) (d i) (j i) (w i) (s i) (t i) (q i))
      l (𝓝 (surplus c c d₀ j₀ w₀ d₀ j₀ q₀)) := by
  have h := hb.prodMk_nhds (hr.prodMk_nhds (hd.prodMk_nhds (hj.prodMk_nhds
    (hw.prodMk_nhds (hs.prodMk_nhds (ht.prodMk_nhds hq))))))
  let f := fun z : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ =>
    surplus z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1
      z.2.2.2.2.2.2.1 z.2.2.2.2.2.2.2
  have hf : Continuous f := by
    unfold f surplus innerPay outerFloor
    fun_prop
  have hv := hf.continuousAt (x := (c,c,d₀,j₀,w₀,d₀,j₀,q₀))
  have hu := hv.tendsto.comp h
  exact hu

theorem limit_first {d : ℝ}
    (hx : Tendsto (fun i => ((S i).card : ℝ)⁻¹) l (𝓝 0))
    (hd : Tendsto (fun i => dUnique (S i)) l (𝓝 d))
    (hreg : ∀ᶠ i in l, Regular (S i)) :
    Tendsto (fun i => TwoCopies.first (S i)) l (𝓝 d) := by
  have ht := (hx.const_mul 3).mul_const (7+7)
  rw [mul_zero, zero_mul] at ht
  refine tendsto_via_gap hd ht ?_
  filter_upwards [hreg] with i hi
  simpa only [div_eq_mul_inv] using hi.d_gap

theorem limit_second {j : ℝ}
    (hx : Tendsto (fun i => ((S i).card : ℝ)⁻¹) l (𝓝 0))
    (hj : Tendsto (fun i => jUnique (S i)) l (𝓝 j))
    (hreg : ∀ᶠ i in l, Regular (S i)) :
    Tendsto (fun i => TwoCopies.second (S i)) l (𝓝 j) := by
  have ht := (hx.const_mul 3).mul_const (49+49)
  rw [mul_zero, zero_mul] at ht
  refine tendsto_via_gap hj ht ?_
  filter_upwards [hreg] with i hi
  simpa only [div_eq_mul_inv] using hi.j_gap

end

end Paley.Higher.SignedLines
