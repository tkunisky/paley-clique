/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.BlendPairData
public import Paley.Higher.BernsteinMatrixCert

/-!
# Positive Gram multipliers at 0.583

Run `python -B scripts/pairs/product_emit.py --blend` in the Lean directory.
Each matrix is tested by an integer congruence. The last five
multipliers apply to scalar inequalities.
-/

@[expose] public section

set_option linter.mathlibStandardSet true
set_option autoImplicit false

namespace Paley.Higher.BlendDual

open Matrix Paley.Tree Paley.Tree.Cholesky PairCert.Blend
noncomputable section

private def massWitness : Table := Degree8.readTable [
  [47410229, 0, 0, 0, 0, 0, 0, 0],
  [-2898022, 8181451, 0, 0, 0, 0, 0, 0],
  [-5166709, -145256, 10386100, 0, 0, 0, 0, 0],
  [-2177198, 101034, 124266, 6926869, 0, 0, 0, 0],
  [-11740926, 15974032, -757857, 354042, 17948270, 0, 0, 0],
  [-27590553, -106553124, -2214847, 5916312, -106553119, 311824781, 0, 0],
  [510711070, -198421282, 190420, -288609, -198421285, 269653530, 593203076, 0],
  [218843437, -95832105, -116500, 400855, -95832108, 144754687, -183630797, 442335422]]

def mass := scaled 8 MNum den

theorem mass_posDef : mass.PosDef :=
  checkCongruencePD_sound (W := massWitness) (by decide +kernel) (by decide +kernel)

def meanNum : Table := Degree8.readTable [
  [3351271592000, -230695649912000, 317997646012000, 36185267616000],
  [-230695649912000, 17706404601313960, -24411728526395448, -2772440073628559],
  [317997646012000, -24411728526395448, 33667688712232000, 3820388718509000],
  [36185267616000, -2772440073628559, 3820388718509000, 435981524818000]]

private def meanWitness : Table := Degree8.readTable [
  [3454818075, 0, 0, 0],
  [10189257495, 148017395, 0, 0],
  [332721939, 2592106730, 1876972087, 0],
  [-781007825, 1999618616, 877292347, 5111024361]]

def mean := scaled 4 meanNum 400000000000000000

theorem mean_posDef : mean.PosDef :=
  checkCongruencePD_sound (W := meanWitness) (by decide +kernel) (by decide +kernel)

def variationNum : Table := Degree8.readTable [
  [77033844980, 141011381172, 215395279163],
  [141011381172, 261128571697, 400254166777],
  [215395279163, 400254166777, 618248941691]]

private def variationWitness : Table := Degree8.readTable [
  [360295811, 0, 0],
  [-3338960988, 1824058463, 0],
  [1309131771, -3095189133, 1558109547]]

def variation := scaled 3 variationNum 100000000000000

theorem variation_posDef : variation.PosDef :=
  checkCongruencePD_sound (W := variationWitness) (by decide +kernel) (by decide +kernel)

def plusNum : Table := Degree8.readTable [
  [13879370632, 111837893732, 292345302852],
  [111837893732, 4587215179448, 2272303205099],
  [292345302852, 2272303205099, 6318697428816]]

private def plusWitness : Table := Degree8.readTable [
  [1697638083, 0, 0],
  [-839400171, 104171723, 0],
  [-10654257284, 11342603, 501481814]]

def plus := scaled 3 plusNum 400000000000000

theorem plus_posDef : plus.PosDef :=
  checkCongruencePD_sound (W := plusWitness) (by decide +kernel) (by decide +kernel)

def minusNum : Table := Degree8.readTable [
  [269919769143, 275430536666],
  [275430536666, 388323423979]]

private def minusWitness : Table := Degree8.readTable [
  [192478690, 0],
  [-311558098, 305324496]]

def minus := scaled 2 minusNum 100000000000000

theorem minus_posDef : minus.PosDef :=
  checkCongruencePD_sound (W := minusWitness) (by decide +kernel) (by decide +kernel)

def oddNum : Table := Degree8.readTable [
  [199130332784, 367852071893, 565255114897],
  [367852071893, 682332071911, 1051081325276],
  [565255114897, 1051081325276, 1625274618394]]

private def oddWitness : Table := Degree8.readTable [
  [224094548, 0, 0],
  [-3490114268, 1889312767, 0],
  [2769029895, -3995644195, 1624767520]]

def odd := scaled 3 oddNum 100000000000000

theorem odd_posDef : odd.PosDef :=
  checkCongruencePD_sound (W := oddWitness) (by decide +kernel) (by decide +kernel)

def twistNum : Table := Degree8.readTable [
  [1918441108, 201223552, -728688928],
  [201223552, 2090356132, -170085497],
  [-728688928, -170085497, 1724618522]]

private def twistWitness : Table := Degree8.readTable [
  [4566208727, 0, 0],
  [-461162362, 4396666418, 0],
  [1974414226, 238242897, 5263888814]]

def twist := scaled 3 twistNum 400000000000000

theorem twist_posDef : twist.PosDef :=
  checkCongruencePD_sound (W := twistWitness) (by decide +kernel) (by decide +kernel)

def remainderNum : Table := Degree8.readTable [
  [1404648514, 19503592587, 28145089872],
  [19503592587, 418528416397, 411125513778],
  [28145089872, 411125513778, 600885237497]]

private def remainderWitness : Table := Degree8.readTable [
  [2668186411, 0, 0],
  [-3612657275, 260183535, 0],
  [-9809951846, -74482996, 541203470]]

def remainder := scaled 3 remainderNum 100000000000000

theorem remainder_posDef : remainder.PosDef :=
  checkCongruencePD_sound (W := remainderWitness) (by decide +kernel) (by decide +kernel)

def extendedNum : Table := Degree8.readTable [
  [87652360, -15592343, 561446, 19389203, -6086996],
  [-15592343, 688611901, -82040101, -270709143, 6481890],
  [561446, -82040101, 787715914, -37009053, -54639260],
  [19389203, -270709143, -37009053, 508415782, -145875692],
  [-6086996, 6481890, -54639260, -145875692, 759224728]]

private def extendedWitness : Table := Degree8.readTable [
  [10681154403, 0, 0, 0, 0],
  [679261390, 3818468071, 0, 0, 0],
  [53234502, 428358419, 3585352176, 0, 0],
  [-758693011, 2017023815, 447353671, 5038896914, 0],
  [48357410, 567093570, 387578595, 1412792343, 3779671560]]

def extended := scaled 5 extendedNum 100000000000000

theorem extended_posDef : extended.PosDef :=
  checkCongruencePD_sound (W := extendedWitness) (by decide +kernel) (by decide +kernel)

def momentNum : Table := Degree8.readTable [
  [85384528000000, -1323146000000],
  [-1323146000000, 424833598842269]]

private def momentWitness : Table := Degree8.readTable [
  [10822071751, 0],
  [75184729, 4851779468]]

def moment := scaled 2 momentNum 100000000000000000000

theorem moment_posDef : moment.PosDef :=
  checkCongruencePD_sound (W := momentWitness) (by decide +kernel) (by decide +kernel)

def prizes : Fin 5 → ℚ :=
  ![15987444432972940313 / 100000000000000000000,
    14458572699551 / 100000000000000,
    1567386311 / 100000000000000,
    685912767 / 100000000000000,
    3783911936097 / 100000000000000]

theorem prizes_pos : ∀ i, 0 < prizes i := by decide +kernel

end

end Paley.Higher.BlendDual
