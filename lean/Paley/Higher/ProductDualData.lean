/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ProductPairData
public import Paley.Higher.BernsteinMatrixCert

/-!
# Positive Gram multipliers at 0.58485

Run `python -B scripts/pairs/product_emit.py` in the Lean directory.
Each matrix is tested by an integer congruence. The last five
multipliers apply to scalar inequalities.
-/

@[expose] public section

set_option linter.mathlibStandardSet true
set_option autoImplicit false

namespace Paley.Higher.ProductDual

open Matrix Paley.Tree Paley.Tree.Cholesky PairCert.Product
noncomputable section

private def massWitness : Table := Degree8.readTable [
  [31477746, 0, 0, 0, 0, 0, 0, 0],
  [271107, 10267485, 0, 0, 0, 0, 0, 0],
  [-3014247, -370894, 12006971, 0, 0, 0, 0, 0],
  [-1501218, 167431, 270613, 8966468, 0, 0, 0, 0],
  [1168310, 15360671, -1412628, 483886, 18479152, 0, 0, 0],
  [-7552104, -215821261, -5822353, 14974283, -215821295, 563508062, 0, 0],
  [679253608, -251835030, 578397, -1334478, -251835020, 416222015, 1140006771, 0],
  [385615924, -163226613, -214377, 614814, -163226618, 288525428, -166793337, 815789624]]

def mass := scaled 8 MNum den

theorem mass_posDef : mass.PosDef :=
  checkCongruencePD_sound (W := massWitness) (by decide +kernel) (by decide +kernel)

def meanNum : Table := Degree8.readTable [
  [132593119520000, -8903205899200000, 12234038097760000, 1069559571840000],
  [-8903205899200000, 726672074788824128, -998622256715639909, -87215791685727106],
  [12234038097760000, -998622256715639909, 1372581142463040000, 119819143823100000],
  [1069559571840000, -87215791685727106, 119819143823100000, 10513912669040000]]

private def meanWitness : Table := Degree8.readTable [
  [3473757498, 0, 0, 0],
  [7482435350, 111433955, 0, 0],
  [123356844, 3596090254, 2615683836, 0],
  [-218417498, 2091399116, 975046868, 6283293839]]

def mean := scaled 4 meanNum 16000000000000000000

theorem mean_posDef : mean.PosDef :=
  checkCongruencePD_sound (W := meanWitness) (by decide +kernel) (by decide +kernel)

def variationNum : Table := Degree8.readTable [
  [44884284928, 104200830141, 167058607299],
  [104200830141, 243952027675, 391146562501],
  [167058607299, 391146562501, 628504662752]]

private def variationWitness : Table := Degree8.readTable [
  [472011788, 0, 0],
  [-5133390457, 2211196970, 0],
  [104098054, -4409066340, 2722134546]]

def variation := scaled 3 variationNum 100000000000000

theorem variation_posDef : variation.PosDef :=
  checkCongruencePD_sound (W := variationWitness) (by decide +kernel) (by decide +kernel)

def plusNum : Table := Degree8.readTable [
  [33602644680, 285348057880, 653236956464],
  [285348057880, 10621426041016, 5402285877855],
  [653236956464, 5402285877855, 13173717900336]]

private def plusWitness : Table := Degree8.readTable [
  [1542972777, 0, 0],
  [-838850577, 98783213, 0],
  [-8063413921, 7274562, 411606000]]

def plus := scaled 3 plusNum 800000000000000

theorem plus_posDef : plus.PosDef :=
  checkCongruencePD_sound (W := plusWitness) (by decide +kernel) (by decide +kernel)

def minusNum : Table := Degree8.readTable [
  [219432929362, 240503565522],
  [240503565522, 387953709069]]

private def minusWitness : Table := Degree8.readTable [
  [213476021, 0],
  [-310803520, 283573870]]

def minus := scaled 2 minusNum 100000000000000

theorem minus_posDef : minus.PosDef :=
  checkCongruencePD_sound (W := minusWitness) (by decide +kernel) (by decide +kernel)

def oddNum : Table := Degree8.readTable [
  [118631606178, 277151729874, 445046477151],
  [277151729874, 649160036009, 1042509269120],
  [445046477151, 1042509269120, 1675394388175]]

private def oddWitness : Table := Degree8.readTable [
  [290335268, 0, 0],
  [-5721188784, 2448888971, 0],
  [394291865, -4831696273, 2903825936]]

def odd := scaled 3 oddNum 100000000000000

theorem odd_posDef : odd.PosDef :=
  checkCongruencePD_sound (W := oddWitness) (by decide +kernel) (by decide +kernel)

def twistNum : Table := Degree8.readTable [
  [2185925624, 70935128, -436389664],
  [70935128, 2253084174, -71270239],
  [-436389664, -71270239, 1951874388]]

private def twistWitness : Table := Degree8.readTable [
  [6049608956, 0, 0],
  [-193465810, 5961811643, 0],
  [1302707917, 166254783, 6552437320]]

def twist := scaled 3 twistNum 800000000000000

theorem twist_posDef : twist.PosDef :=
  checkCongruencePD_sound (W := twistWitness) (by decide +kernel) (by decide +kernel)

def remainderNum : Table := Degree8.readTable [
  [1697863457, 19107602544, 31012575924],
  [19107602544, 359890347565, 376715073603],
  [31012575924, 376715073603, 620395994135]]

private def remainderWitness : Table := Degree8.readTable [
  [2426881770, 0, 0],
  [-2956899273, 262744173, 0],
  [-7306693202, -86719230, 453453592]]

def remainder := scaled 3 remainderNum 100000000000000

theorem remainder_posDef : remainder.PosDef :=
  checkCongruencePD_sound (W := remainderWitness) (by decide +kernel) (by decide +kernel)

def extendedNum : Table := Degree8.readTable [
  [294675880, -11265830, 190500, 12607868, -4350048],
  [-11265830, 713215908, -52213652, -182075090, 3906706],
  [190500, -52213652, 749919320, -27729368, -42838619],
  [12607868, -182075090, -27729368, 549278630, -96749772],
  [-4350048, 3906706, -42838619, -96749772, 740107648]]

private def extendedWitness : Table := Degree8.readTable [
  [8238396752, 0, 0, 0, 0],
  [202513633, 5297069373, 0, 0, 0],
  [11150674, 379212473, 5177472490, 0, 0],
  [-208203678, 1636400447, 347797085, 6323175025, 0],
  [43458901, 261741120, 357820003, 1033189597, 5276273210]]

def extended := scaled 5 extendedNum 200000000000000

theorem extended_posDef : extended.PosDef :=
  checkCongruencePD_sound (W := extendedWitness) (by decide +kernel) (by decide +kernel)

def momentNum : Table := Degree8.readTable [
  [46894341120000000, -161635200000000],
  [-161635200000000, 85599652955944143]]

private def momentWitness : Table := Degree8.readTable [
  [8260660430, 0],
  [21074433, 6114210697]]

def moment := scaled 2 momentNum 32000000000000000000000

theorem moment_posDef : moment.PosDef :=
  checkCongruencePD_sound (W := momentWitness) (by decide +kernel) (by decide +kernel)

def prizes : Fin 5 → ℚ :=
  ![8833978698807553312131 / 80000000000000000000000,
    9476729560779 / 100000000000000,
    133840969 / 20000000000000,
    162789751 / 50000000000000,
    392197907631 / 10000000000000]

theorem prizes_pos : ∀ i, 0 < prizes i := by decide +kernel

end

end Paley.Higher.ProductDual
