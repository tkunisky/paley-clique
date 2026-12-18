/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row23PairData
public import Paley.Higher.BernsteinMatrixCert

/-!
# Positive Gram multipliers at 0.59395

Run `python -B scripts/pairs/radial_emit.py` in the Lean directory.
Each matrix is tested by an integer congruence. The last five
multipliers apply to scalar inequalities.
-/

@[expose] public section

set_option linter.mathlibStandardSet true
set_option autoImplicit false

namespace Paley.Higher.RadialDual

open Matrix Paley.Tree Paley.Tree.Cholesky PairCert.Row23
noncomputable section

private def massWitness : Table := Degree8.readTable [
  [24147889, 0, 0, 0, 0, 0, 0, 0],
  [3365961, 13746479, 0, 0, 0, 0, 0, 0],
  [-6329702, -1076094, 12078707, 0, 0, 0, 0, 0],
  [-2926331, 214138, 2437801, 12038207, 0, 0, 0, 0],
  [19038718, 33133858, -4528149, 935639, 35889024, 0, 0, 0],
  [57723918, -96221219, -9930969, 5945925, -96221219, 214805375, 0, 0],
  [91872575, -368814124, 5708729, -2471191, -368814124, 335870074, 407885290, 0],
  [45167262, -180486308, 2521790, -1015663, -180486308, 167536198, -252908130, 448895937]]

def mass := scaled 8 MNum den

theorem mass_posDef : mass.PosDef :=
  checkCongruencePD_sound (W := massWitness) (by decide +kernel) (by decide +kernel)

def meanNum : Table := Degree8.readTable [
  [629629284800000, -23853567327680000, 304751514560000, 7158953275200000],
  [-23853567327680000, 1730344970906044102, -668783331575635729, -404196975993958773],
  [304751514560000, -668783331575635729, 2710019912455200000, -279308744896440000],
  [7158953275200000, -404196975993958773, -279308744896440000, 172144336298600000]]

private def meanWitness : Table := Degree8.readTable [
  [1594107230, 0, 0, 0],
  [1666738680, 43994572, 0, 0],
  [801561396, 21503234, 27046000, 0],
  [-25107561, 644695512, 379062741, 2134191371]]

def mean := scaled 4 meanNum 16000000000000000000

theorem mean_posDef : mean.PosDef :=
  checkCongruencePD_sound (W := meanWitness) (by decide +kernel) (by decide +kernel)

def variationNum : Table := Degree8.readTable [
  [24830936906, 8308516360, 130194240955],
  [8308516360, 5088917636, 45930117999],
  [130194240955, 45930117999, 749573707775]]

private def variationWitness : Table := Degree8.readTable [
  [634604938, 0, 0],
  [-696356453, 2081139689, 0],
  [-1929322897, -403579585, 393719740]]

def variation := scaled 3 variationNum 100000000000000

theorem variation_posDef : variation.PosDef :=
  checkCongruencePD_sound (W := variationWitness) (by decide +kernel) (by decide +kernel)

def plusNum : Table := Degree8.readTable [
  [15999969356, 291138170296, 251911873368],
  [291138170296, 11592292954884, 7848393035461],
  [251911873368, 7848393035461, 6833786725348]]

private def plusWitness : Table := Degree8.readTable [
  [1581140344, 0, 0],
  [-1450516623, 79715489, 0],
  [-1164047681, -95709892, 184546800]]

def plus := scaled 3 plusNum 400000000000000

theorem plus_posDef : plus.PosDef :=
  checkCongruencePD_sound (W := plusWitness) (by decide +kernel) (by decide +kernel)

def minusNum : Table := Degree8.readTable [
  [5274425963, 53738808873],
  [53738808873, 883682252231]]

private def minusWitness : Table := Degree8.readTable [
  [1376931704, 0],
  [-1757272379, 172475037]]

def minus := scaled 2 minusNum 100000000000000

theorem minus_posDef : minus.PosDef :=
  checkCongruencePD_sound (W := minusWitness) (by decide +kernel) (by decide +kernel)

def oddNum : Table := Degree8.readTable [
  [489706388904, 629645636955, 950692664127],
  [629645636955, 832080734177, 1155151639479],
  [950692664127, 1155151639479, 2145218362643]]

private def oddWitness : Table := Degree8.readTable [
  [142899963, 0, 0],
  [-857048755, 666568981, 0],
  [-1838558749, 949748091, 318030459]]

def odd := scaled 3 oddNum 100000000000000

theorem odd_posDef : odd.PosDef :=
  checkCongruencePD_sound (W := oddWitness) (by decide +kernel) (by decide +kernel)

def twistNum : Table := Degree8.readTable [
  [441421027800, 857014079888, -286427380140],
  [857014079888, 1700899235585, -565856598485],
  [-286427380140, -565856598485, 196869336737]]

private def twistWitness : Table := Degree8.readTable [
  [301025639, 0, 0],
  [-2018233094, 1039528460, 0],
  [298058861, 574083341, 2177050793]]

def twist := scaled 3 twistNum 400000000000000

theorem twist_posDef : twist.PosDef :=
  checkCongruencePD_sound (W := twistWitness) (by decide +kernel) (by decide +kernel)

def remainderNum : Table := Degree8.readTable [
  [2458458252, 1314189942, 21564403497],
  [1314189942, 4476424862, 36252385208],
  [21564403497, 36252385208, 596432302705]]

private def remainderWitness : Table := Degree8.readTable [
  [2016826695, 0, 0],
  [-870160447, 1627811219, 0],
  [-1063929294, -1322819617, 201909688]]

def remainder := scaled 3 remainderNum 100000000000000

theorem remainder_posDef : remainder.PosDef :=
  checkCongruencePD_sound (W := remainderWitness) (by decide +kernel) (by decide +kernel)

def extendedNum : Table := Degree8.readTable [
  [3356881964, -28339166, -16267808, 29421728, -1767184],
  [-28339166, 5052064654, 1018038856, -501631404, -368954316],
  [-16267808, 1018038856, 5421903340, -446458258, -684444011],
  [29421728, -501631404, -446458258, 4147515526, -145757603],
  [-1767184, -368954316, -684444011, -145757603, 4883427432]]

private def extendedWitness : Table := Degree8.readTable [
  [2440882999, 0, 0, 0, 0],
  [16797391, 1989714804, 0, 0, 0],
  [6158134, -394524001, 1958014927, 0, 0],
  [-17100428, 190335840, 146641757, 2215492452, 0],
  [2229006, 110883471, 246810261, 111902162, 2047017917]]

def extended := scaled 5 extendedNum 200000000000000

theorem extended_posDef : extended.PosDef :=
  checkCongruencePD_sound (W := extendedWitness) (by decide +kernel) (by decide +kernel)

def momentNum : Table := Degree8.readTable [
  [1340933768800000000, -6272784800000000],
  [-6272784800000000, 2630260021796406721]]

private def momentWitness : Table := Degree8.readTable [
  [2442538003, 0],
  [8158327, 1744006399]]

def moment := scaled 2 momentNum 80000000000000000000000

theorem moment_posDef : moment.PosDef :=
  checkCongruencePD_sound (W := momentWitness) (by decide +kernel) (by decide +kernel)

def prizes : Fin 5 → ℚ :=
  ![6342458109548098985379 / 160000000000000000000000,
    11475012473 / 100000000000000,
    5211351793 / 50000000000000,
    1999610233 / 100000000000000,
    998183294663 / 25000000000000]

theorem prizes_pos : ∀ i, 0 < prizes i := by decide +kernel

end

end Paley.Higher.RadialDual
