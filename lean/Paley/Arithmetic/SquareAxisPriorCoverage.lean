/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.SquareAxisPrior0
public import Paley.Arithmetic.SquareAxisPrior4
public import Paley.Arithmetic.SquareAxisPrior8
public import Paley.Arithmetic.SquareAxisPrior12
public import Paley.Arithmetic.SquareAxisPrior16
public import Paley.Arithmetic.SquareAxisPrior20
import all Paley.Arithmetic.LocalMonodromyCones
import all Paley.Arithmetic.MonodromyDescent
import Mathlib.Tactic

/-!
The tables cover exactly the preceding insertions that survive the descent.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinBlocks.SquareAxis

open MonodromyRecord Finset
open Radial (allPrior)

noncomputable section

def tables :=
  table0 ++ table1 ++ table2 ++ table3 ++ table4 ++ table5 ++ table6 ++ table7 ++
  table8 ++ table9 ++ table10 ++ table11 ++ table12 ++ table13 ++ table14 ++ table15 ++
  table16 ++ table17 ++ table18 ++ table19 ++ table20 ++ table21 ++ table22 ++ table23

set_option maxHeartbeats 6000000 in
-- Check the ordered list of 192 prior insertions against the independent enumeration.
theorem tables_eq : tables.map Prod.fst = allPrior := by decide +kernel

theorem tables_ok : tables.all checkRow = true := by
  simp only [tables, List.all_append, table0_ok, table1_ok, table2_ok, table3_ok,
    table4_ok, table5_ok, table6_ok, table7_ok, table8_ok, table9_ok,
    table10_ok, table11_ok, table12_ok, table13_ok, table14_ok, table15_ok,
    table16_ok, table17_ok, table18_ok, table19_ok, table20_ok, table21_ok,
    table22_ok, table23_ok]
  rfl

theorem covered_prior {v c f : Bool} {w : List (Fin 4)} {i : Fin 3} {d : ℕ}
    (hw : w ∈ alive v) (hf : ∀ a, w.getLast? = some a → oddSign a i ≠ sector c)
    (hd : 2 ≤ d) (h' : d ≤ 3) : covered ⟨v,w,d,i,c,f⟩ := by
  apply checked tables_ok
  rw [tables_eq]
  have he : w.getLast?.any (fun a ↦ oddSign a i == sector c) = false := by
    cases e : w.getLast? with
    | none => rfl
    | some a => simp [hf a e]
  refine List.mem_flatMap.mpr ⟨v, by cases v <;> decide, List.mem_flatMap.mpr ⟨w, hw, ?_⟩⟩
  refine List.mem_flatMap.mpr ⟨i, by fin_cases i <;> decide,
    List.mem_flatMap.mpr ⟨c, by cases c <;> decide, ?_⟩⟩
  simp only [he, Bool.false_eq_true, ite_false]
  exact List.mem_flatMap.mpr ⟨d, by simp; omega, List.mem_map.mpr ⟨f, by cases f <;> decide, rfl⟩⟩

end

end Paley.Arithmetic.MellinBlocks.SquareAxis
