/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row17PairData
public import Paley.Higher.BernsteinMatrixCert

/-!
# Positive Gram multipliers at 0.5989

Run `python -B scripts/pairs/exchange_gram.py` in the Lean directory.
Each matrix is tested by an integer congruence. The last five
multipliers apply to scalar inequalities.
-/

@[expose] public section

set_option linter.mathlibStandardSet true
set_option autoImplicit false

namespace Paley.Higher.ExchangeDual

open Matrix Paley.Tree Paley.Tree.Cholesky PairCert.Row17
noncomputable section

private def massWitness : Table := Degree8.readTable [
  [22692107, 0, 0, 0, 0, 0, 0, 0],
  [3170261, 13283599, 0, 0, 0, 0, 0, 0],
  [-6471826, -1134112, 12181858, 0, 0, 0, 0, 0],
  [953735, 564195, 2530712, 10771179, 0, 0, 0, 0],
  [19378381, 33582482, -4943287, 2454343, 35993308, 0, 0, 0],
  [8741166, -535018378, -8816572, 9823700, -535091311, 697128775, 0, 0],
  [520908418, -2572684437, -1908619, 4092036, -2572604260, 2391524973, 2331499436, 0],
  [241180617, -1204327451, -1104602, 2142449, -1204389578, 1124701484, -2099651592, 3178434411]]

def mass := scaled 8 MNum den

theorem mass_posDef : mass.PosDef :=
  checkCongruencePD_sound (W := massWitness) (by decide +kernel) (by decide +kernel)

def meanNum : Table := Degree8.readTable [
  [132193350400000, -9992322516160000, 1860576758160000, 3014148587680000],
  [-9992322516160000, 882733849840907394, -426326705770060117, -203915621615131295],
  [1860576758160000, -426326705770060117, 1279779268076080000, -157122188254280000],
  [3014148587680000, -203915621615131295, -157122188254280000, 107958167890820000]]

private def meanWitness : Table := Degree8.readTable [
  [2460028784, 0, 0, 0],
  [5989225456, 79234410, 0, 0],
  [5613257127, 80986662, 36122984, 0],
  [-46273079, 2685357775, 1847805454, 7763749328]]

def mean := scaled 4 meanNum 8000000000000000000

theorem mean_posDef : mean.PosDef :=
  checkCongruencePD_sound (W := meanWitness) (by decide +kernel) (by decide +kernel)

def variationNum : Table := Degree8.readTable [
  [9889622301, 7736689242, 84637118040],
  [7736689242, 6278923360, 67154309873],
  [84637118040, 67154309873, 735116631540]]

private def variationWitness : Table := Degree8.readTable [
  [1005564996, 0, 0],
  [-5198268828, 6644821024, 0],
  [-6404495228, -5025096194, 1207692900]]

def variation := scaled 3 variationNum 100000000000000

theorem variation_posDef : variation.PosDef :=
  checkCongruencePD_sound (W := variationWitness) (by decide +kernel) (by decide +kernel)

def plusNum : Table := Degree8.readTable [
  [2302711250, 112191223372, 79063688048],
  [112191223372, 7432349650686, 4319471397971],
  [79063688048, 4319471397971, 3080942311152]]

private def plusWitness : Table := Degree8.readTable [
  [2947102606, 0, 0],
  [-4913783972, 100854820, 0],
  [-6369983005, -66545397, 279952043]]

def plus := scaled 3 plusNum 200000000000000

theorem plus_posDef : plus.PosDef :=
  checkCongruencePD_sound (W := plusWitness) (by decide +kernel) (by decide +kernel)

def minusNum : Table := Degree8.readTable [
  [4085329127, 43940667527],
  [43940667527, 480897456259]]

private def minusWitness : Table := Degree8.readTable [
  [1106296343, 0],
  [-8356209718, 776908246]]

def minus := scaled 2 minusNum 50000000000000

theorem minus_posDef : minus.PosDef :=
  checkCongruencePD_sound (W := minusWitness) (by decide +kernel) (by decide +kernel)

def oddNum : Table := Degree8.readTable [
  [357884820565, 594521070205, 789662924498],
  [594521070205, 994157945099, 1267354099408],
  [789662924498, 1267354099408, 2079058448457]]

private def oddWitness : Table := Degree8.readTable [
  [167158460, 0, 0],
  [-2054968246, 1237032595, 0],
  [-7272524993, 3662508909, 538568512]]

def odd := scaled 3 oddNum 100000000000000

theorem odd_posDef : odd.PosDef :=
  checkCongruencePD_sound (W := oddWitness) (by decide +kernel) (by decide +kernel)

def twistNum : Table := Degree8.readTable [
  [437930130856, 921986367500, -373581105144],
  [921986367500, 1944132286443, -787514937770],
  [-373581105144, -787514937770, 319658256213]]

private def twistWitness : Table := Degree8.readTable [
  [302223049, 0, 0],
  [-7625558246, 3622029390, 0],
  [1261470836, 2604242976, 7905947515]]

def twist := scaled 3 twistNum 400000000000000

theorem twist_posDef : twist.PosDef :=
  checkCongruencePD_sound (W := twistWitness) (by decide +kernel) (by decide +kernel)

def remainderNum : Table := Degree8.readTable [
  [458950811, 1208323034, 13234266313],
  [1208323034, 4666468889, 49539729454],
  [13234266313, 49539729454, 542728682720]]

private def remainderWitness : Table := Degree8.readTable [
  [4667850403, 0, 0],
  [-6831624734, 2594819120, 0],
  [-2222994377, -7902913195, 798647758]]

def remainder := scaled 3 remainderNum 100000000000000

theorem remainder_posDef : remainder.PosDef :=
  checkCongruencePD_sound (W := remainderWitness) (by decide +kernel) (by decide +kernel)

def extendedNum : Table := Degree8.readTable [
  [272367722, -420906, -211606, 415664, 7030],
  [-420906, 299542164, 15128738, -10319888, -5635622],
  [-211606, 15128738, 304675450, -8998900, -11334175],
  [415664, -10319888, -8998900, 288728624, -1694421],
  [7030, -5635622, -11334175, -1694421, 296994622]]

private def extendedWitness : Table := Degree8.readTable [
  [8569138822, 0, 0, 0, 0],
  [12627459, 8171212180, 0, 0, 0],
  [5669365, -409711283, 8112255668, 0, 0],
  [-12108650, 275279383, 232397914, 8331366166, 0],
  [144492, 141515571, 300368948, 62620610, 8213429671]]

def extended := scaled 5 extendedNum 200000000000000

theorem extended_posDef : extended.PosDef :=
  checkCongruencePD_sound (W := extendedWitness) (by decide +kernel) (by decide +kernel)

def momentNum : Table := Degree8.readTable [
  [27228439800000000, -15424200000000],
  [-15424200000000, 30343510361034149]]

private def momentWitness : Table := Degree8.readTable [
  [8570449878, 0],
  [4598986, 8118618788]]

def moment := scaled 2 momentNum 20000000000000000000000

theorem moment_posDef : moment.PosDef :=
  checkCongruencePD_sound (W := momentWitness) (by decide +kernel) (by decide +kernel)

def prizes : Fin 5 → ℚ :=
  ![56113627220952420301 / 1600000000000000000000,
    21452533 / 10000000000000,
    57755103 / 25000000000000,
    5654811 / 4000000000000,
    886065480621 / 25000000000000]

theorem prizes_pos : ∀ i, 0 < prizes i := by decide +kernel

end

end Paley.Higher.ExchangeDual
