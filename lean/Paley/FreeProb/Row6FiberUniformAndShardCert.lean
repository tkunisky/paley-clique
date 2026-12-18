/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.Row6BranchAndScalarCert
import all Paley.FreeProb.Row6BranchAndScalarCert
import all Paley.FreeProb.Row6FiberSymmetryAndEngine
import all Paley.FreeProb.Row6ModelEdgeBranchAndFiberBridge
import Mathlib.Tactic

/-!
# Uniform certificate for the Row 6 fiber

Use the original 234 cell coordinates. One weighted row comparison works on the unit
circle and hence on both symmetry sectors. The color symmetry leaves 119 distinct
row tests. Replace the last column of the diagonal change of basis by a single
vector of Laurent polynomials. Normalize its first two entries to minus one and
minus the phase, in units of ten billion.

The eight cell coefficients per row were obtained by fixing the two spine values,
solving the remaining cell equations on the 64th roots of unity and rounding Fourier
coefficients. The source polynomial cancels the first spine equation to high accuracy.
Only the stored integers enter the proof. Convolution bounds the residual in every
cell row uniformly. The only tests left at each node are two scalar comparisons.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true
set_option maxRecDepth 4096

noncomputable section

namespace Paley.FreeProb.Row6FiberUniformAndShardCertPush

open Paley.Tree
open Cholesky hiding margin
open Matrix Row6FromOpenWordOnly Row6FromOpenWordOnly.Cert68030
open Row6ModelEdgeBranchAndFiberBridge Row6BranchAndScalarCertPush Row5FromMellinOnlyOpenWord
open Row6FiberSymmetryAndEnginePush
open Row6AmalgArithmeticBridge
open scoped ComplexConjugate

local notation "Ix" => Fin 235
local notation "Cell" => Fin 234
local notation "Mat" => Matrix Ix Ix ℂ

private def guardD : ℤ := 1927097344219
private def center : ℤ := 170000000000000000

private def coeffAt (k : ℤ) (i j : ℕ) : ℤ :=
  if k < 0 then entry 1 k.natAbs j i else entry 1 k.natAbs i j

private def sumBand (n : ℕ) (f : ℤ → ℤ) : ℤ :=
  total (2 * n + 1) (fun k => f (k - (n : ℤ)))

-- Enclose the cell matrix around a scalar diagonal using absolute row sums.
private def cost (i j : ℕ) : ℤ :=
  |entry 1 0 i j - (if i = j then guardD + center else 0)| +
    if i < 2 ∧ j < 2 then
      total 22 fun k => |entry 1 (k + 1) i j| + |entry 1 (k + 1) j i|
    else |entry 1 2 i j| + |entry 1 2 j i|

private def rowCheck (i : ℕ) : Bool :=
  decide (0 < weights i ∧ weights i ≤ 300000000000 ∧
    total 234 (fun j => cost i j * weights j) + 10 * den < center * weights i)

-- Eight 34-bit limbs per cell, ordered from exponent −3 to exponent 4.
-- The limbs are the negatives of the coefficients. The split keeps the lists short.
private def left : List ℕ :=
    [0x9502f90000000000000000000000000000, 0x2540be4000000000000000000000000000000000000,
     0x34000016fd000a0487c539788d90686c5934539788d9000a0487c000016fd,
     0x80000045a00021b11c0465e71c189e0b1e805425eeb000be0be0000017d3,
     0x38000017d3000be0be005425eeb189e0b1e80465e71c00021b11c0000045a,
     0x80000046400021f8d80485293118a2123a80485293100021f8d800000464,
     0x8000003f80001bd6a40dd30795028e62ecc0f219ea5000510d5400000b32,
     0x1800000b32000510d540f219ea5028e62ecc0dd307950001bd6a4000003f8,
     0x8000004050001c34dc0e0211ba0292996a00e0211ba0001c34dc00000405,
     0x4000000f2000072578018c655b0474c362802115aac0004e52a4000009e9,
     0x18000009e90004e52a402115aac0474c3628018c655b000072578000000f2,
     0x4000000f8000074ee8019f32600476f4240019f3260000074ee8000000f8,
     0xbf00005449c0280d3b900c4ab154030ad844000202cc00000045a,
     0x80000045a000202cc0030ad84400c4ab1540280d3b900005449c000000bf,
     0xc5000056be002943dd500c6750d802943dd5000056be0000000c5,
     0x38000019e300073059600e4d5b9400aa18960001a7b1400000361,
     0x8000003610001a7b1400aa189600e4d5b9400730596000019e3000000038,
     0x3a00001aefc007accae00e5b1cb4007accae00001aefc0000003a,
     0x2800001192800807e6c00389a26c00af302f0000bc73800000193,
     0x4000001930000bc73800af302f00389a26c00807e6c00001192800000028,
     0x2a000012690008710cb003939424008710cb0000126900000002a,
     0xe0000065280020820e00333d3e00034fe3e00008b0700000011e,
     0x40000011e00008b0700034fe3e00333d3e00020820e0000065280000000e,
     0xf000006b540023661f00338c9440023661f000006b540000000f,
     0x90000040ec001cbc7600109a280002c10e90000438bc0000008f,
     0x8f0000438bc002c10e900109a280001cbc760000040ec00000009,
     0xa00000455c001ee50b0010cf9cc001ee50b00000455c0000000a,
     0x4000001ac400096d4b000ccf0700010d2aa00002e79800000060,
     0x6000002e7980010d2aa000ccf07000096d4b000001ac400000004,
     0x4000001cf8000a7862000ceb284000a7862000001cf800000004,
     0x200000109800072b69000513ac8000c4bd800001855400000033,
     0x33000018554000c4bd8000513ac800072b6900000109800000002,
     0x30000012180007e448000525e440007e44800000121800000003,
     0x10000007a80002dc2700038c890000588c30000100ac00000021,
     0x210000100ac000588c300038c8900002dc270000007a800000001,
     0x100000087400033cb400039699c00033cb400000087400000001,
     0x10000004ac0001fb590001a12200003c087000008dc800000013,
     0x13000008dc80003c0870001a12200001fb590000004ac00000001,
     0x100000053000023b340001a782800023b3400000053000000001,
     0x2580000e9a80001134d80001e373000005bc00000000c,
     0xc000005bc00001e3730001134d80000e9a800000025800000000,
     0x2a400010ce1000116f6000010ce10000002a400000000,
     0x16c0000995b00008c02400013b6600000351000000007,
     0x700000351000013b6600008c0240000995b00000016c00000000,
     0x19c0000b03100008e5100000b03100000019c00000000,
     0xc400004e14000059cd80000abb10000021c000000004,
     0x40000021c00000abb1000059cd800004e140000000c400000000,
     0xe000005b4700005b2b000005b470000000e000000000,
     0x78000031e800003121c00006d8800000141000000003,
     0x300000141000006d8800003121c000031e800000007800000000,
     0x8800003a50000031fcc00003a5000000008800000000,
     0x4400001b5000001f00400003eb1000000f0400000002,
     0x2000000f0400003eb100001f00400001b5000000004400000000,
     0x500000204f00001f8a40000204f00000005000000000,
     0x280000111d000011c7400002bbd0000004c000000001,
     0x10000004c000002bbd000011c740000111d00000002800000000,
     0x30000014db0000121e0000014db00000003000000000,
     0x18000009f600000c48c0000125500000032800000000,
     0x3280000125500000c48c000009f600000001800000000,
     0x1c00000b2500000c68400000b2500000001c00000000,
     0x34000016fd000a0487c539788d90686c5934539788d9000a0487c000016fd,
     0x80000045a00021b11c0465e71c189e0b1e805425eeb000be0be0000017d3,
     0x80000046400021f8d80485293118a2123a80485293100021f8d800000464,
     0x38000017d3000be0be005425eeb189e0b1e80465e71c00021b11c0000045a,
     0x8000003f80001bd6a40dd30795028e62ecc0f219ea5000510d5400000b32,
     0x8000004050001c34dc0e0211ba0292996a00e0211ba0001c34dc00000405,
     0x1800000b32000510d540f219ea5028e62ecc0dd307950001bd6a4000003f8,
     0x4000000f2000072578018c655b0474c362802115aac0004e52a4000009e9,
     0x4000000f8000074ee8019f32600476f4240019f3260000074ee8000000f8,
     0x18000009e90004e52a402115aac0474c3628018c655b000072578000000f2,
     0xbf00005449c0280d3b900c4ab154030ad844000202cc00000045a,
     0xc5000056be002943dd500c6750d802943dd5000056be0000000c5,
     0x80000045a000202cc0030ad84400c4ab1540280d3b900005449c000000bf,
     0x38000019e300073059600e4d5b9400aa18960001a7b1400000361,
     0x3a00001aefc007accae00e5b1cb4007accae00001aefc0000003a,
     0x8000003610001a7b1400aa189600e4d5b9400730596000019e3000000038,
     0x2800001192800807e6c00389a26c00af302f0000bc73800000193,
     0x2a000012690008710cb003939424008710cb0000126900000002a,
     0x4000001930000bc73800af302f00389a26c00807e6c00001192800000028,
     0xe0000065280020820e00333d3e00034fe3e00008b0700000011e,
     0xf000006b540023661f00338c9440023661f000006b540000000f,
     0x40000011e00008b0700034fe3e00333d3e00020820e0000065280000000e,
     0x90000040ec001cbc7600109a280002c10e90000438bc0000008f,
     0xa00000455c001ee50b0010cf9cc001ee50b00000455c0000000a,
     0x8f0000438bc002c10e900109a280001cbc760000040ec00000009,
     0x4000001ac400096d4b000ccf0700010d2aa00002e79800000060,
     0x4000001cf8000a7862000ceb284000a7862000001cf800000004,
     0x6000002e7980010d2aa000ccf07000096d4b000001ac400000004,
     0x200000109800072b69000513ac8000c4bd800001855400000033,
     0x30000012180007e448000525e440007e44800000121800000003,
     0x33000018554000c4bd8000513ac800072b6900000109800000002,
     0x10000007a80002dc2700038c890000588c30000100ac00000021,
     0x100000087400033cb400039699c00033cb400000087400000001,
     0x210000100ac000588c300038c8900002dc270000007a800000001,
     0x10000004ac0001fb590001a12200003c087000008dc800000013,
     0x100000053000023b340001a782800023b3400000053000000001,
     0x13000008dc80003c0870001a12200001fb590000004ac00000001,
     0x2580000e9a80001134d80001e373000005bc00000000c,
     0x2a400010ce1000116f6000010ce10000002a400000000,
     0xc000005bc00001e3730001134d80000e9a800000025800000000,
     0x16c0000995b00008c02400013b6600000351000000007,
     0x19c0000b03100008e5100000b03100000019c00000000,
     0x700000351000013b6600008c0240000995b00000016c00000000,
     0xc400004e14000059cd80000abb10000021c000000004,
     0xe000005b4700005b2b000005b470000000e000000000,
     0x40000021c00000abb1000059cd800004e140000000c400000000,
     0x78000031e800003121c00006d8800000141000000003,
     0x8800003a50000031fcc00003a5000000008800000000,
     0x300000141000006d8800003121c000031e800000007800000000,
     0x4400001b5000001f00400003eb1000000f0400000002,
     0x500000204f00001f8a40000204f00000005000000000,
     0x2000000f0400003eb100001f00400001b5000000004400000000,
     0x280000111d000011c7400002bbd0000004c000000001,
     0x30000014db0000121e0000014db00000003000000000,
     0x10000004c000002bbd000011c740000111d00000002800000000,
     0x18000009f600000c48c0000125500000032800000000,
     0x1c00000b2500000c68400000b2500000001c00000000,
     0x3280000125500000c48c000009f600000001800000000,
     0x5bf40028121f14e5e23641a1b164d14e5e23640028121f000005bf40000000d]

private def right : List ℕ :=
    [0x5f4c002f82f8015097bac62782c7a011979c7000086c4700000116800000002,
     0x116800086c47011979c7062782c7a015097bac002f82f8000005f4c0000000e,
     0x119000087e3601214a4c4628848ea01214a4c400087e3600000119000000002,
     0x2cc80014435503c867a940a398bb30374c1e540006f5a9000000fe000000002,
     0xfe00006f5a90374c1e540a398bb303c867a9400144355000002cc800000006,
     0x101400070d370380846e80a4a65a80380846e800070d3700000101400000002,
     0x27a4001394a9008456ab011d30d8a00631956c0001c95e0000003c800000001,
     0x3c80001c95e00631956c11d30d8a008456ab0001394a90000027a400000006,
     0x3e00001d3ba0067cc98011dbd0900067cc9800001d3ba0000003e000000001,
     0x116800080b3000c2b61100312ac5500a034ee4000151270000002fc00000000,
     0x2fc0001512700a034ee40312ac5500c2b611000080b3000000116800000002,
     0x31400015af800a50f7540319d43600a50f75400015af800000031400000000,
     0xd8400069ec5002a86258039356e5001cc16580000678c0000000e000000000,
     0xe00000678c001cc1658039356e5002a8625800069ec5000000d8400000002,
     0xe800006bbf001eb32b80396c72d001eb32b800006bbf0000000e800000000,
     0x64c0002f1ce002bcc0bc00e2689b00201f9b00000464a0000000a000000000,
     0xa00000464a00201f9b000e2689b002bcc0bc0002f1ce00000064c00000001,
     0xa8000049a40021c432c00e4e5090021c432c000049a40000000a800000000,
     0x47800022c1c000d3f8f800ccf4f80008208380000194a00000003800000000,
     0x380000194a00082083800ccf4f8000d3f8f800022c1c00000047800000001,
     0x3c00001ad50008d987c00ce32510008d987c00001ad500000003c00000000,
     0x23c00010e2f000b043a4004268a000072f1d80000103b00000002400000000,
     0x240000103b00072f1d8004268a0000b043a400010e2f00000023c00000000,
     0x28000011570007b942c00433e730007b942c0000115700000002800000000,
     0x1800000b9e6000434aa800333c1c00025b52c000006b100000001000000000,
     0x10000006b100025b52c00333c1c000434aa80000b9e600000018000000000,
     0x100000073e00029e1880033aca100029e1880000073e00000001000000000,
     0xcc00006155000312f6000144eb20001cada40000042600000000800000000,
     0x8000004260001cada400144eb2000312f60000061550000000cc00000000,
     0xc000004860001f9120001497910001f91200000048600000000c00000000,
     0x840000402b00016230c000e32240000b709c000001ea00000000400000000,
     0x4000001ea0000b709c000e322400016230c0000402b00000008400000000,
     0x40000021d0000cf2d0000e5a670000cf2d00000021d00000000400000000,
     0x4c000023720000f021c0006848800007ed640000012b00000000400000000,
     0x40000012b00007ed64000684880000f021c0000237200000004c00000000,
     0x40000014c00008ecd000069e0a00008ecd00000014c00000000400000000,
     0x30000016f0000078dcc00044d3600003a6a00000009600000000000000000,
     0x9600003a6a000044d36000078dcc000016f000000003000000000,
     0xa900004338400045bd8000043384000000a900000000000000000,
     0x1c00000d4400004ed980002300900002656c0000005b00000000000000000,
     0x5b00002656c0002300900004ed9800000d4400000001c00000000,
     0x6700002c0c40002394400002c0c40000006700000000000000000,
     0x100000087000002aec4000167360000138500000003100000000000000000,
     0x310000138500001673600002aec40000087000000001000000000,
     0x38000016d1c00016cac000016d1c0000003800000000000000000,
     0xc0000050400001b6200000c48700000c7a00000001e00000000000000000,
     0x1e00000c7a00000c48700001b6200000050400000000c00000000,
     0x2200000e9400000c7f300000e9400000002200000000000000000,
     0x8000003c100000fac400007c01000006d400000001100000000000000000,
     0x11000006d4000007c0100000fac4000003c100000000800000000,
     0x1400000813c00007e2900000813c0000001400000000000000000,
     0x40000013000000aef40000471d0000044740000000a00000000000000000,
     0xa0000044740000471d00000aef40000013000000000400000000,
     0xc00000536c0000487800000536c0000000c00000000000000000,
     0xca000004954000031230000027d80000000600000000000000000,
     0x60000027d800003123000004954000000ca00000000000000000,
     0x7000002c94000031a1000002c940000000700000000000000000,
     0x5bf40028121f14e5e23641a1b164d14e5e23640028121f000005bf40000000d,
     0x5f4c002f82f8015097bac62782c7a011979c7000086c4700000116800000002,
     0x119000087e3601214a4c4628848ea01214a4c400087e3600000119000000002,
     0x116800086c47011979c7062782c7a015097bac002f82f8000005f4c0000000e,
     0x2cc80014435503c867a940a398bb30374c1e540006f5a9000000fe000000002,
     0x101400070d370380846e80a4a65a80380846e800070d3700000101400000002,
     0xfe00006f5a90374c1e540a398bb303c867a9400144355000002cc800000006,
     0x27a4001394a9008456ab011d30d8a00631956c0001c95e0000003c800000001,
     0x3e00001d3ba0067cc98011dbd0900067cc9800001d3ba0000003e000000001,
     0x3c80001c95e00631956c11d30d8a008456ab0001394a90000027a400000006,
     0x116800080b3000c2b61100312ac5500a034ee4000151270000002fc00000000,
     0x31400015af800a50f7540319d43600a50f75400015af800000031400000000,
     0x2fc0001512700a034ee40312ac5500c2b611000080b3000000116800000002,
     0xd8400069ec5002a86258039356e5001cc16580000678c0000000e000000000,
     0xe800006bbf001eb32b80396c72d001eb32b800006bbf0000000e800000000,
     0xe00000678c001cc1658039356e5002a8625800069ec5000000d8400000002,
     0x64c0002f1ce002bcc0bc00e2689b00201f9b00000464a0000000a000000000,
     0xa8000049a40021c432c00e4e5090021c432c000049a40000000a800000000,
     0xa00000464a00201f9b000e2689b002bcc0bc0002f1ce00000064c00000001,
     0x47800022c1c000d3f8f800ccf4f80008208380000194a00000003800000000,
     0x3c00001ad50008d987c00ce32510008d987c00001ad500000003c00000000,
     0x380000194a00082083800ccf4f8000d3f8f800022c1c00000047800000001,
     0x23c00010e2f000b043a4004268a000072f1d80000103b00000002400000000,
     0x28000011570007b942c00433e730007b942c0000115700000002800000000,
     0x240000103b00072f1d8004268a0000b043a400010e2f00000023c00000000,
     0x1800000b9e6000434aa800333c1c00025b52c000006b100000001000000000,
     0x100000073e00029e1880033aca100029e1880000073e00000001000000000,
     0x10000006b100025b52c00333c1c000434aa80000b9e600000018000000000,
     0xcc00006155000312f6000144eb20001cada40000042600000000800000000,
     0xc000004860001f9120001497910001f91200000048600000000c00000000,
     0x8000004260001cada400144eb2000312f60000061550000000cc00000000,
     0x840000402b00016230c000e32240000b709c000001ea00000000400000000,
     0x40000021d0000cf2d0000e5a670000cf2d00000021d00000000400000000,
     0x4000001ea0000b709c000e322400016230c0000402b00000008400000000,
     0x4c000023720000f021c0006848800007ed640000012b00000000400000000,
     0x40000014c00008ecd000069e0a00008ecd00000014c00000000400000000,
     0x40000012b00007ed64000684880000f021c0000237200000004c00000000,
     0x30000016f0000078dcc00044d3600003a6a00000009600000000000000000,
     0xa900004338400045bd8000043384000000a900000000000000000,
     0x9600003a6a000044d36000078dcc000016f000000003000000000,
     0x1c00000d4400004ed980002300900002656c0000005b00000000000000000,
     0x6700002c0c40002394400002c0c40000006700000000000000000,
     0x5b00002656c0002300900004ed9800000d4400000001c00000000,
     0x100000087000002aec4000167360000138500000003100000000000000000,
     0x38000016d1c00016cac000016d1c0000003800000000000000000,
     0x310000138500001673600002aec40000087000000001000000000,
     0xc0000050400001b6200000c48700000c7a00000001e00000000000000000,
     0x2200000e9400000c7f300000e9400000002200000000000000000,
     0x1e00000c7a00000c48700001b6200000050400000000c00000000,
     0x8000003c100000fac400007c01000006d400000001100000000000000000,
     0x1400000813c00007e2900000813c0000001400000000000000000,
     0x11000006d4000007c0100000fac4000003c100000000800000000,
     0x40000013000000aef40000471d0000044740000000a00000000000000000,
     0xc00000536c0000487800000536c0000000c00000000000000000,
     0xa0000044740000471d00000aef40000013000000000400000000,
     0xca000004954000031230000027d80000000600000000000000000,
     0x7000002c94000031a1000002c940000000700000000000000000,
     0x60000027d800003123000004954000000ca00000000000000000]

-- Equal coefficients for positive and negative powers give a real source value.
private def spine : List ℤ :=
    [15637193499, -641762226, -2466129534, -21089124, -29074234, -6480183, -6741515, -2086443,
     -1770035, -691408, -516970, -237974, -165236, -85127, -56389, -30771, -20340, -11824,
     -6951, -4962, -5096]

private def wave (i : ℕ) (l : ℤ) : ℤ :=
  if -3 ≤ l ∧ l ≤ 4 then
    -Int.ofNat ((((left ++ right)[i]?.getD 0) >>> (34 * (l + 3).toNat)) % 17179869184)
  else 0

private def amp (l : ℤ) : ℤ := spine[l.natAbs]?.getD 0

-- Drop zero entries before multiplying the same row by several coefficient vectors.
private def collectRow (f : ℕ → ℤ) (n : ℕ) : List (ℕ × ℤ) :=
  Nat.rec [] (fun j xs => if f j = 0 then xs else (j, f j) :: xs) n

private def applyRow (l : ℤ) : List (ℕ × ℤ) → ℤ
  | [] => 0
  | (j, a) :: t => a * wave j l + applyRow l t

private def act (i : ℕ) (k l : ℤ) : ℤ :=
  (if -3 ≤ l ∧ l ≤ 4 then
    applyRow l (collectRow (coeffAt k i) (if k.natAbs = 0 ∨ k.natAbs = 2 then 234 else 2))
   else 0) + coeffAt k i 234 * amp l

-- Remove the known source coupling. Its diagonal term is handled at the nodes.
private def residue (i : ℕ) (m : ℤ) : ℤ :=
  sumBand (if i < 2 then 22 else 2) (fun k => act i k (m - k)) -
    if i = 234 then (if m = 0 then -3000000000 * den else 0) else guardD * wave i m

private def colCheck (i : ℕ) : Bool :=
  decide (sumBand (if i < 2 then 42 else 6) (fun m => |residue i m|) ≤ 10 * den ∧
    sumBand 20 (fun k => |wave i k|) ≤ 10000000000)

private def pass (i : ℕ) : Bool :=
  (if i < 234 then rowCheck i else true) && colCheck i

private def batch (a : ℕ) : Bool :=
  every 17 fun i => pass (rep (17 * a + i))

/-! ## Laurent polynomial arithmetic -/

private lemma sum_band (n : ℕ) (f : ℤ → ℤ) :
    sumBand n f = ∑ k ∈ band n, f k := by
  have ht (m : ℕ) (g : ℕ → ℤ) : total m g = ∑ i ∈ Finset.range m, g i := by
    induction m with
    | zero => simp [total]
    | succ m ih =>
      change total m g + g m = _
      rw [ih, Finset.sum_range_succ]
  rw [sumBand, ht]
  refine Finset.sum_bij' (fun i _ => (i : ℤ) - n) (fun k _ => (k + n).toNat)
    ?_ ?_ ?_ ?_ (fun i _ => rfl)
  all_goals simp only [band, Finset.mem_Icc, Finset.mem_range]; intros; omega

private def evalBand (z : ℂ) (n : ℕ) (f : ℤ → ℤ) : ℂ :=
  ∑ k ∈ band n, z ^ k * (f k : ℂ)

private lemma eval_bound {z : ℂ} (hz : ‖z‖ = 1) (n : ℕ) (f : ℤ → ℤ) :
    ‖evalBand z n f‖ ≤ (sumBand n (fun k => |f k|) : ℝ) := by
  rw [sum_band, Int.cast_sum]
  refine (norm_sum_le _ _).trans ?_
  simp [hz, Complex.norm_intCast]

private lemma band_mul {z : ℂ} (hz : ‖z‖ = 1) (k : ℤ) (hk : k ∈ band 22)
    (f : ℤ → ℤ) (hf : ∀ l, l ∉ band 20 → f l = 0) :
    z ^ k * evalBand z 20 f = evalBand z 42 (fun m => f (m - k)) := by
  have hn : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  rw [evalBand, evalBand, Finset.mul_sum]
  let t := (band 42).filter fun m => m - k ∈ band 20
  trans ∑ m ∈ t, z ^ m * (f (m - k) : ℂ)
  · refine Finset.sum_bij' (fun l _ => k + l) (fun m _ => m - k) ?_ ?_ ?_ ?_ ?_
    · simp only [t, Finset.mem_filter, band, Finset.mem_Icc] at *
      intros
      omega
    · exact fun m hm => (Finset.mem_filter.mp hm).2
    · intros; omega
    · intros; omega
    · intro l _
      rw [zpow_add₀ hn, add_sub_cancel_left, mul_assoc]
  refine Finset.sum_subset (Finset.filter_subset ..) fun m hm h => ?_
  rw [hf _ (fun h' => h (Finset.mem_filter.mpr ⟨hm, h'⟩)), Int.cast_zero, mul_zero]

private lemma far (i j : Ix) (k : ℤ) (hk : 2 < k.natAbs)
    (h : ¬ (i.val < 2 ∧ j.val < 2)) : coeffAt k i j = 0 := by
  unfold coeffAt
  rw [show k.natAbs = k.natAbs - 3 + 3 by omega]
  split
  · exact entry_far 1 j i (fun e => h e.symm) _
  exact entry_far 1 i j h _

private lemma lag_one (i j : Cell) : entry 1 1 i j = 0 := by
  simp [entry, show i.val ≠ 234 by omega, show j.val ≠ 234 by omega]

private lemma small_support (i : Ix) (j : Cell) (hj : 2 ≤ j.val) (k : ℤ)
    (hk : ¬ (k.natAbs = 0 ∨ k.natAbs = 2)) : coeffAt k i j = 0 := by
  by_cases h : 2 < k.natAbs
  · exact far i j.castSucc k h (by simp; omega)
  have he : k.natAbs = 1 := by omega
  by_cases hi : i.val = 234 <;>
    simp [hi, coeffAt, he, entry, show j.val ≠ 234 by omega, show j.val ≠ 0 by omega,
    show j.val ≠ 1 by omega]

private lemma row_eval (l : ℤ) (f : ℕ → ℤ) (n : ℕ) :
    applyRow l (collectRow f n) = ∑ j ∈ Finset.range n, f j * wave j l := by
  induction n with
  | zero => simp [collectRow, applyRow]
  | succ n ih =>
    rw [Finset.sum_range_succ, add_comm _ (f n * _)]
    change applyRow l (if f n = 0 then collectRow f n else (n, f n) :: collectRow f n) = _
    split
    · rename_i h
      rw [ih, h, zero_mul, zero_add]
    rw [applyRow, ih]

private def col (j : ℕ) (l : ℤ) : ℤ := if j = 234 then amp l else wave j l

private lemma act_eq (i : Ix) (k l : ℤ) :
    act i k l = ∑ j : Ix, coeffAt k i j * col j l := by
  rw [Fin.sum_univ_castSucc, act]
  congr 1
  · have he (j : Cell) : col j.val l = wave j l := by
      simp [col, show j.val ≠ 234 by omega]
    simp only [he, Fin.val_castSucc]
    rw [Fin.sum_univ_eq_sum_range (fun j => coeffAt k i j * wave j l)]
    split
    · rw [row_eval]
      split
      · rfl
      next hk =>
        apply Finset.sum_subset (Finset.range_mono (by decide))
        intro j hj hj'
        simp only [Finset.mem_range] at hj hj'
        rw [small_support i ⟨j, hj⟩ (by change 2 ≤ j; omega) k hk, zero_mul]
    next h =>
      exact (Finset.sum_eq_zero fun j _ => by rw [wave, ite_eq_right h, mul_zero]).symm

private lemma wave_out (j : ℕ) (l : ℤ) (h : ¬ (-3 ≤ l ∧ l ≤ 4)) : wave j l = 0 :=
  ite_eq_right h

private lemma col_out (j : ℕ) (l : ℤ) (hl : l ∉ band 20) : col j l = 0 := by
  simp only [band, Finset.mem_Icc] at hl
  rw [col, wave_out _ _ (by omega), amp, List.getElem?_eq_none (by
    change 21 ≤ l.natAbs
    omega)]
  simp

private lemma act_out (i : Ix) (k l : ℤ) (hl : l ∉ band 20) : act i k l = 0 := by
  simp [act_eq, col_out _ _ hl]

private def result (i : ℕ) (m : ℤ) := ∑ k ∈ band 22, act i k (m - k)

private lemma result_eq (i : Ix) (m : ℤ) :
    sumBand (if i.val < 2 then 22 else 2) (fun k => act i k (m - k)) = result i m := by
  rw [sum_band, result]
  split
  · rfl
  next h =>
    refine Finset.sum_subset (by decide +kernel) fun k _ hk => ?_
    simp only [band, Finset.mem_Icc] at hk
    rw [act_eq]
    exact Finset.sum_eq_zero fun j _ => by rw [far i j k (by omega) (by tauto), zero_mul]

private lemma residue_out (i : Ix) (hi : ¬ i.val < 2) (m : ℤ) (hm : m ∉ band 6) :
    residue i m = 0 := by
  simp only [band, Finset.mem_Icc] at hm
  rw [residue, ite_eq_right hi, sum_band, Finset.sum_eq_zero]
  · rw [wave_out _ _ (by omega)]
    simp [show m ≠ 0 by omega]
  intro k hk
  simp only [band, Finset.mem_Icc] at hk
  rw [act, ite_eq_right (by omega)]
  have h : coeffAt k i 234 = 0 := by
    unfold coeffAt
    split
    · simp [entry, show k ≠ 0 by omega]
    · simp [entry, show i.val ≠ 0 by omega, show i.val ≠ 1 by omega]
  rw [h, zero_mul, zero_add]

private lemma scale_band (k : ℤ) (hk : k ∈ band 22) (i j : Ix) :
    (den : ℂ) * fiberBand k i j = coeffAt k i j := by
  have e (a b : Ix) : (entry 1 k.natAbs a b : ℂ) = den * fiberCoeff k.natAbs a b := by
    simpa using entry_cast 1 (.inl rfl) k.natAbs a b
  simp only [band, Finset.mem_Icc] at hk
  rw [fiberBand, ite_eq_right (by omega), coeffAt]
  split
  · rw [conjTranspose_apply]
    simpa using (congrArg star (e j i)).symm
  exact (e i j).symm

private lemma scale_symbol (z : ℂ) (i j : Ix) :
    (den : ℂ) * nodeSymbol z i j = evalBand z 22 (fun k => coeffAt k i j) := by
  simp only [nodeSymbol, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
    evalBand]
  exact Finset.sum_congr rfl fun k hk => by rw [mul_left_comm, scale_band k hk]

private def column (z : ℂ) (i : Ix) := evalBand z 20 (col i)

private lemma image_eq {z : ℂ} (hz : ‖z‖ = 1) (i : Ix) :
    (den : ℂ) * (nodeSymbol z *ᵥ column z) i = evalBand z 42 (result i) := by
  simp only [mulVec, dotProduct, column, Finset.mul_sum, ← mul_assoc, scale_symbol]
  have aux (j : Ix) : evalBand z 22 (fun k => coeffAt k i j) * evalBand z 20 (col j) =
      ∑ k ∈ band 22, (coeffAt k i j : ℂ) * evalBand z 42 (fun m => col j (m - k)) := by
    rw [evalBand, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [mul_comm (z ^ k), mul_assoc, band_mul hz k hk (col j) (col_out j)]
  simp only [aux]
  simp only [evalBand, result, act_eq, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

/-! ## Source and residual bounds -/

private def ampNum (s : ℤ) (i : ℕ) : ℤ :=
  total 21 fun k => (if k = 0 then 1 else 2) * amp k *
    (phasePow (s * (448 ^ 2 - (i : ℤ) ^ 2)) (896 * i) k).1 * phaseDen i ^ (20 - k)

private def src (g : ℤ) : ℤ := 1625702400 * g - guardD

private def gridCheck (s : ℤ) (i : ℕ) : Bool :=
  decide (9000000000 * phaseDen i ^ 20 ≤ ampNum s i ∧
    3000600000 * den * phaseDen i ^ 20 ≤ src (sample s i) * ampNum s i)

private def form (z : ℂ) (g : ℤ) : Mat :=
  (den : ℂ) • fiberForm z ((g : ℝ) / 100000000) margin

private lemma form_image (z : ℂ) (g : ℤ) (i : Ix) :
    (form z g *ᵥ column z) i =
      den * (nodeSymbol z *ᵥ column z) i +
        (if i.val = 234 then (src g : ℂ) else -(guardD : ℂ)) * column z i := by
  simp only [form, fiberForm, smul_mulVec, Pi.smul_apply, smul_eq_mul, sub_mulVec,
    add_mulVec, Pi.add_apply, Pi.sub_apply, mulVec_diagonal]
  split <;> norm_num [margin, src, den, guardD, sourceWeight, scaleSource] <;> ring

private lemma subtract_eq (z : ℂ) (i : Ix) :
    evalBand z 42 (residue i) = evalBand z 42 (result i) -
      if i.val = 234 then -3000000000 * (den : ℂ) else guardD * column z i := by
  unfold evalBand
  simp only [residue, result_eq, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]
  congr 1
  split
  next hi =>
    simp [Finset.sum_ite_eq', show (0 : ℤ) ∈ band 42 by decide +kernel]
  next hi =>
    simp only [hi, ↓reduceIte, column, evalBand, col, Int.cast_mul, Finset.mul_sum]
    symm
    rw [Finset.sum_subset (show band 20 ⊆ band 42 by decide +kernel)
      (f := fun m => (guardD : ℂ) * (z ^ m * wave i m)) (by
        intro m _ hm
        simp only [band, Finset.mem_Icc] at hm
        rw [wave_out _ _ (by omega), Int.cast_zero, mul_zero, mul_zero])]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

private lemma residual_bound {z : ℂ} (hz : ‖z‖ = 1) (i : Ix) (h : colCheck i = true) :
    ‖evalBand z 42 (residue i)‖ ≤ 10 * (den : ℝ) := by
  have he : evalBand z 42 (residue i) =
      evalBand z (if i.val < 2 then 42 else 6) (residue i) := by
    split
    · rfl
    next hi =>
      symm
      exact Finset.sum_subset (by decide +kernel) fun m _ hm => by
        rw [residue_out i hi m hm, Int.cast_zero, mul_zero]
  rw [he]
  refine (eval_bound hz _ _).trans ?_
  exact_mod_cast (of_decide_eq_true h).1

private lemma column_bound {z : ℂ} (hz : ‖z‖ = 1) (g : ℤ) (i : Cell)
    (h : colCheck i = true) :
    ‖column z i.castSucc‖ ≤ 10000000000 ∧
      ‖(form z g *ᵥ column z) i.castSucc‖ ≤ 10 * (den : ℝ) := by
  have hi : i.castSucc.val ≠ 234 := by simp; omega
  constructor
  · rw [column, show col i.castSucc = wave i by funext k; exact ite_eq_right hi]
    exact (eval_bound hz _ _).trans (by exact_mod_cast (of_decide_eq_true h).2)
  have hb := residual_bound hz i.castSucc h
  rw [subtract_eq, ite_eq_right hi, ← image_eq hz] at hb
  rw [form_image, ite_eq_right hi, neg_mul, ← sub_eq_add_neg]
  exact hb

private def height (z : ℂ) : ℝ :=
  ∑ k ∈ Finset.range 21, (if k = 0 then 1 else 2) * (amp k : ℝ) * (z ^ k).re

private lemma src_eq {z : ℂ} (hz : ‖z‖ = 1) :
    column z 234 = ↑(height z) := by
  change evalBand z 20 amp = _
  rw [evalBand, band_sum, add_assoc, ← Finset.sum_add_distrib, height]
  conv_rhs => rw [Finset.sum_range_succ', add_comm, Complex.ofReal_add, Complex.ofReal_sum]
  congr 1
  · simp
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : amp (-(k + 1 : ℤ)) = amp (k + 1 : ℤ) := by simp only [amp, Int.natAbs_neg]
  rw [e, ← add_mul, _root_.zpow_neg]
  simp only [show (k : ℤ) + 1 = ↑(k + 1 : ℕ) by omega, zpow_natCast,
    Nat.succ_ne_zero, ↓reduceIte]
  rw [← inv_pow, Complex.inv_eq_conj hz, ← map_pow, Complex.add_conj]
  push_cast
  ring

private lemma height_eq (s : ℤ) (i : ℕ) :
    height (nodePhase s (i / (448 : ℝ))) =
      (ampNum s i : ℝ) / (phaseDen i : ℝ) ^ 20 := by
  have he : nodePhase s (i / (448 : ℝ)) =
      ⟨((s * (448 ^ 2 - (i : ℤ) ^ 2) : ℤ) : ℝ) / (phaseDen i : ℝ),
       ((896 * i : ℤ) : ℝ) / (phaseDen i : ℝ)⟩ := by
    apply Complex.ext <;> simp only [nodePhase, phaseDen] <;> push_cast <;> field_simp <;> ring
  rw [he, height, ampNum, total_real, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hp := phaseDen_pos i
  rw [pow_eq]
  simp only [Int.cast_mul, Int.cast_pow, apply_ite (Int.cast (R := ℝ)), Int.cast_one,
    Int.cast_ofNat, pow_sub₀ _ hp.ne' (show k ≤ 20 from Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
  field_simp

private lemma node_norm {s : ℤ} (hs : s = 1 ∨ s = -1) (t : ℝ) : ‖nodePhase s t‖ = 1 := by
  simpa [phase] using congrArg norm (phase_node hs t 1)

private lemma source_bound (s : ℤ) (hs : s = 1 ∨ s = -1) (i : ℕ) (h : gridCheck s i = true)
    (hc : colCheck 234 = true) :
    let z := nodePhase s (i / (448 : ℝ))
    let g := sample s i
    5000000000000000 * (den : ℝ) ≤
      (star (column z 234) * (form z g *ᵥ column z) 234).re := by
  intro z g
  have hd : 0 < (den : ℝ) := by norm_num [den]
  have hp := pow_pos (phaseDen_pos i) 20
  have hz : ‖z‖ = 1 := node_norm hs _
  have ha : 9000000000 ≤ height z := by
    rw [height_eq, le_div_iff₀ hp]
    exact_mod_cast (of_decide_eq_true h).1
  have hb : 3000600000 * (den : ℝ) ≤ (src g : ℝ) * height z := by
    rw [height_eq, ← mul_div_assoc, le_div_iff₀ hp]
    exact_mod_cast (of_decide_eq_true h).2
  have hr := (Complex.abs_re_le_norm _).trans (residual_bound hz 234 hc)
  rw [subtract_eq, ite_eq_left (by rfl), ← image_eq hz, neg_mul, sub_neg_eq_add,
    Complex.add_re, Complex.mul_re (3000000000 : ℂ), Complex.intCast_re, Complex.intCast_im] at hr
  have hl : 599990 * (den : ℝ) ≤ ((form z g *ᵥ column z) 234).re := by
    rw [form_image, ite_eq_left (by rfl), src_eq hz, Complex.add_re, Complex.mul_re
      (src g : ℂ), Complex.intCast_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    norm_num at hr ⊢
    linarith only [hb, (abs_le.mp hr).1]
  rw [src_eq hz, Complex.star_def, Complex.conj_ofReal, Complex.mul_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.ofReal_re]
  exact le_trans (by linarith only [hd])
    (mul_le_mul ha hl (by positivity) (by linarith only [ha]))

/-! ## One comparison matrix for the whole circle -/

private lemma tail_eq (i j : Cell) :
    (cost i j : ℝ) =
      |(entry 1 0 i j : ℝ) - (if i = j then (guardD : ℝ) + center else 0)| +
      ∑ k ∈ Finset.range 22,
        (|(entry 1 (k + 1) i j : ℝ)| + |(entry 1 (k + 1) j i : ℝ)|) := by
  simp only [cost, Int.cast_add, Int.cast_abs, Int.cast_sub, Fin.val_inj, apply_ite
    (Int.cast (R := ℝ)), Int.cast_zero]
  congr 1
  split
  · simp only [total_real, Int.cast_add, Int.cast_abs]
  next h =>
    rw [Finset.sum_eq_single 1]
    · intro k _ hk
      rcases k with _ | _ | k
      · simp [lag_one]
      · contradiction
      change |(entry 1 (k + 3) i.castSucc j.castSucc : ℝ)| +
        |(entry 1 (k + 3) j.castSucc i.castSucc : ℝ)| = 0
      rw [entry_far 1 i.castSucc j.castSucc h k,
        entry_far 1 j.castSucc i.castSucc (fun e => h e.symm) k]
      simp
    · simp

private lemma cell_entry (z : ℂ) (g : ℤ) (i j : Cell) :
    form z g i.castSucc j.castSucc - (if i = j then (center : ℂ) else 0) =
      ((entry 1 0 i j : ℂ) - if i = j then (guardD : ℂ) + center else 0) +
      ∑ k ∈ Finset.range 22,
        (z ^ (k + 1 : ℤ) * (entry 1 (k + 1) i j : ℂ) +
          z ^ (-(k + 1 : ℤ)) * (entry 1 (k + 1) j i : ℂ)) := by
  simp only [form, fiberForm, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.add_apply, diagonal_apply, Fin.castSucc_inj, Fin.val_castSucc,
    show i.val ≠ 234 by omega, ↓reduceIte, ite_self, add_zero, mul_sub, scale_symbol,
    evalBand, band_sum]
  have e (k : ℕ) (a b : Cell) :
      coeffAt (k + 1 : ℤ) a b = entry 1 (k + 1) a b ∧
      coeffAt (-(k + 1 : ℤ)) a b = entry 1 (k + 1) b a := by
    rw [show (k : ℤ) + 1 = ↑(k + 1 : ℕ) by omega]
    simp only [coeffAt, Int.natAbs_neg, Int.natAbs_natCast, ite_eq_left (show
      -(↑(k + 1 : ℕ) : ℤ) < 0 by omega), ite_eq_right (show ¬(↑(k + 1 : ℕ) : ℤ) < 0 by omega),
      and_self]
  simp only [(e _ _ _).1, (e _ _ _).2, Finset.sum_add_distrib, zpow_zero, one_mul,
    show coeffAt 0 i j = entry 1 0 i j from rfl]
  split <;> norm_num [margin, guardD, den] <;> ring

private lemma cell_norm {z : ℂ} (hz : ‖z‖ = 1) (g : ℤ) (i j : Cell) :
    ‖form z g i.castSucc j.castSucc - (if i = j then (center : ℂ) else 0)‖ ≤
      (cost i j : ℝ) := by
  rw [cell_entry, tail_eq]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans ?_))
  · have he : ((entry 1 0 i j : ℂ) - if i = j then (guardD : ℂ) + center else 0) =
        ↑((entry 1 0 i j : ℝ) - if i = j then (guardD : ℝ) + center else 0) := by
      split <;> push_cast <;> rfl
    rw [he, Complex.norm_real, Real.norm_eq_abs]
  exact Finset.sum_le_sum fun k _ => (norm_add_le _ _).trans (by simp [hz])

open scoped ComplexOrder

-- Apply the row inequality at a largest coordinate of each eigenvector.
private lemma dominant {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    (h : ∀ i, ∃ d : ℝ, ∑ j, ‖A i j - (if i = j then (d : ℂ) else 0)‖ < d) : A.PosDef := by
  rw [hA.posDef_iff_eigenvalues_pos]
  intro a
  let v := (hA.eigenvectorBasis a).ofLp
  have hv : v ≠ 0 := by
    intro he
    exact hA.eigenvectorBasis.orthonormal.ne_zero a (by ext j; exact congrFun he j)
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j => ‖v j‖)
    ⟨a, Finset.mem_univ _⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  have hpos := lt_of_lt_of_le (norm_pos_iff.mpr hj) (hi j (Finset.mem_univ j))
  obtain ⟨d, hd⟩ := h i
  have he : ∑ j, (A i j - (if i = j then (d : ℂ) else 0)) * v j =
      ↑(hA.eigenvalues a - d) * v i := by
    have he' : ∑ j, A i j * v j = (hA.eigenvalues a : ℂ) * v i := by
      simpa only [Pi.smul_apply, Complex.real_smul, mulVec, dotProduct] using
        congrFun (hA.mulVec_eigenvectorBasis a) i
    simp only [sub_mul, Finset.sum_sub_distrib, he', ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Complex.ofReal_sub]
  have hlt : ‖↑(hA.eigenvalues a - d) * v i‖ < d * ‖v i‖ := by
    rw [← he]
    refine (norm_sum_le _ _).trans_lt (lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_right hd hpos))
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun k hk => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hi k hk) (norm_nonneg _)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at hlt
  linarith only [(abs_lt.mp (lt_of_mul_lt_mul_right hlt hpos.le)).1]

private lemma row_info (i : Cell) (h : rowCheck i = true) :
    0 < (weights i : ℝ) ∧ (weights i : ℝ) ≤ 300000000000 ∧
      (∑ j : Cell, (cost i j : ℝ) * weights j) + 10 * den < (center : ℝ) * weights i := by
  have hh := of_decide_eq_true h
  refine ⟨by exact_mod_cast hh.1, by exact_mod_cast hh.2.1, ?_⟩
  have hr := (Int.cast_lt (R := ℝ)).mpr hh.2.2
  simpa only [Int.cast_add, total_cast', Int.cast_mul, Int.cast_ofNat] using hr

private def change (x : Ix → ℂ) : Mat := .of fun i j =>
  if j.val = 234 then x i else if i = j then (weights i : ℂ) else 0

private def shearForm (A : Mat) (x : Ix → ℂ) : Mat :=
  (change x)ᴴ * (A * change x)

private lemma shear_cell (A : Mat) (x : Ix → ℂ) (i : Cell) (j : Ix) :
    shearForm A x i.castSucc j =
      (weights i : ℂ) * (if j.val = 234 then (A *ᵥ x) i.castSucc
        else A i.castSucc j * weights j) := by
  have hi : i.val ≠ 234 := by omega
  simp only [shearForm, Matrix.mul_apply, conjTranspose_apply, change, of_apply,
    Fin.val_castSucc, hi, ↓reduceIte, apply_ite star, star_zero, star_intCast,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ]
  split <;> simp [mulVec, dotProduct]

private lemma shear_src (A : Mat) (x : Ix → ℂ) :
    shearForm A x 234 234 = ∑ i, star (x i) * (A *ᵥ x) i := by
  simp [shearForm, Matrix.mul_apply, change, mulVec, dotProduct]

private lemma shear_hermitian {A : Mat} (hA : A.IsHermitian) (x : Ix → ℂ) :
    (shearForm A x).IsHermitian := by
  rw [shearForm, ← Matrix.mul_assoc]
  exact isHermitian_conjTranspose_mul_mul _ hA

private lemma info (h : ∀ i : Ix, pass i = true) (i : Cell) : rowCheck i = true := by
  have hi := ((Bool.and_eq_true ..).mp (h i.castSucc)).1
  simpa only [Fin.val_castSucc, ite_eq_left i.isLt] using hi

private lemma checked (h : ∀ i : Ix, pass i = true) (i : Ix) : colCheck i = true :=
  ((Bool.and_eq_true ..).mp (h i)).2

/-! ## Reduce the constant row tests by the color symmetry -/

private lemma witness_flip : ∀ i : Ix, weights (fiberFlip i) = weights i ∧
    (left ++ right)[(fiberFlip i).val]? = (left ++ right)[i.val]? := by decide +kernel

private lemma wave_flip (i : Ix) (m : ℤ) : wave (fiberFlip i) m = wave i m := by
  rw [wave, wave, (witness_flip i).2]

private lemma act_flip (i : Ix) (k m : ℤ) (hk : k ∈ band 22) :
    act (fiberFlip i) k m = act i k m := by
  rw [act_eq, act_eq, ← Equiv.sum_comp fiberFlip
    (fun j : Ix => coeffAt k (fiberFlip i) j * col j m)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he : coeffAt k (fiberFlip i) (fiberFlip j) = coeffAt k i j := by
    apply Int.cast_injective (α := ℂ)
    rw [← scale_band k hk, ← scale_band k hk, fiberBand_flip]
  simp only [he, col, (layout j).1, wave_flip]

private lemma residue_flip (i : Ix) (m : ℤ) : residue (fiberFlip i) m = residue i m := by
  have he : result (fiberFlip i) m = result i m :=
    Finset.sum_congr rfl fun k hk => act_flip i k _ hk
  simp only [residue, result_eq, he, (layout i).1, wave_flip]

private lemma small_flip (i : Ix) : (fiberFlip i).val < 2 ↔ i.val < 2 :=
  lt_iff_not_ge.trans ((not_congr (layout i).2.2.2.1).trans lt_iff_not_ge.symm)

private lemma entry_flip (i j : Ix) (k : ℕ) :
    entry 1 k (fiberFlip i) (fiberFlip j) = entry 1 k i j := by
  apply Int.cast_injective (α := ℂ)
  rw [entry_cast 1 (.inl rfl), entry_cast 1 (.inl rfl), fiberCoeff_flip]

private lemma cost_flip (i j : Ix) : cost (fiberFlip i) (fiberFlip j) = cost i j := by
  simp only [cost, entry_flip, small_flip, Fin.val_inj, Equiv.apply_eq_iff_eq]

private lemma total_cost (i : Ix) :
    total 234 (fun j => cost i j * weights j) =
      ∑ j : Ix, cost i j * weights j := by
  rw [Fin.sum_univ_castSucc, show weights (Fin.last 234).val = 0 by decide +kernel,
    mul_zero, add_zero]
  apply Int.cast_injective (α := ℝ)
  rw [total_cast', Int.cast_sum]
  rfl

private lemma pass_flip (i : Ix) : pass (fiberFlip i) = pass i := by
  have ht : total 234 (fun j => cost (fiberFlip i) j * weights j) =
      total 234 (fun j => cost i j * weights j) := by
    rw [total_cost, total_cost, ← Equiv.sum_comp fiberFlip
      (fun j : Ix => cost (fiberFlip i) j * weights j)]
    exact Finset.sum_congr rfl fun j _ => by rw [cost_flip, (witness_flip j).1]
  have hi : (fiberFlip i).val < 234 ↔ i.val < 234 := by
    have := (layout i).1
    omega
  simp only [pass, rowCheck, hi, ht, (witness_flip i).1, colCheck, small_flip, wave_flip,
    residue_flip]

/-! ## Kernel checks and assembly -/

-- Reduce the seven batches sequentially to limit peak memory.
set_option Elab.async false

set_option maxHeartbeats 200000000 in
-- Two scalar tests at each grid point.
private theorem grid_ok :
    every 449 (gridCheck 1) = true ∧ every 449 (gridCheck (-1)) = true := by decide +kernel

set_option maxHeartbeats 1000000000 in
-- Check the uniform comparison and the column residual for orbits 0 through 16.
private theorem batch0 : batch 0 = true := by decide +kernel

set_option maxHeartbeats 1000000000 in
-- Check the uniform comparison and the column residual for orbits 17 through 33.
private theorem batch1 : batch 1 = true := by decide +kernel

set_option maxHeartbeats 1000000000 in
-- Check the uniform comparison and the column residual for orbits 34 through 50.
private theorem batch2 : batch 2 = true := by decide +kernel

set_option maxHeartbeats 1000000000 in
-- Check the uniform comparison and the column residual for orbits 51 through 67.
private theorem batch3 : batch 3 = true := by decide +kernel

set_option maxHeartbeats 1000000000 in
-- Check the uniform comparison and the column residual for orbits 68 through 84.
private theorem batch4 : batch 4 = true := by decide +kernel

set_option maxHeartbeats 1000000000 in
-- Check the uniform comparison and the column residual for orbits 85 through 101.
private theorem batch5 : batch 5 = true := by decide +kernel

set_option maxHeartbeats 1000000000 in
-- Check the uniform comparison and the column residual for orbits 102 through 118.
private theorem batch6 : batch 6 = true := by decide +kernel

private theorem checks (i : Ix) : pass i = true := by
  have hb : ∀ a : ℕ, a < 7 → batch a = true := by
    intro a ha
    interval_cases a
    · exact batch0
    · exact batch1
    · exact batch2
    · exact batch3
    · exact batch4
    · exact batch5
    · exact batch6
  have hv : ∀ j : Fin 119, rep j = (orbitRep j).val := by decide +kernel
  let j := orbitIndex i
  have h := every_spec' (hb (j.val / 17) (by omega)) (j.val % 17) (by omega)
  rw [Nat.div_add_mod, hv] at h
  have he : orbitRep j = i ∨ orbitRep j = fiberFlip i := by
    exact (show ∀ a : Ix, orbitRep (orbitIndex a) = a ∨
      orbitRep (orbitIndex a) = fiberFlip a by decide +kernel) i
  rcases he with he | he
  · rwa [he] at h
  rwa [he, pass_flip] at h

private lemma form_hermitian {s : ℤ} (hs : s = 1 ∨ s = -1) (t : ℝ) (g : ℤ) :
    (form (nodePhase s t) g).IsHermitian := by
  rw [form, fiberForm, nodeSymbol_eq hs]
  apply IsHermitian.smul _ (by simp [IsSelfAdjoint])
  apply IsHermitian.sub
  · apply IsHermitian.add (symbol_isHermitian (fiberBand_symm row6_constantHermitian) _ _)
    exact isHermitian_diagonal_iff.mpr fun _ => by split <;> simp [IsSelfAdjoint]
  exact isHermitian_diagonal_iff.mpr fun _ => by simp [IsSelfAdjoint]

private def pivot (i : Cell) : ℝ := weights i * ((center : ℝ) * weights i)

private lemma cell_rows {z : ℂ} (hz : ‖z‖ = 1) (g : ℤ) (x : Ix → ℂ)
    (h : ∀ i : Cell, rowCheck i = true) (i : Cell) :
    (∑ j : Cell, ‖shearForm (form z g) x i.castSucc j.castSucc -
      (if i = j then (pivot i : ℂ) else 0)‖) + (weights i : ℝ) * (10 * den) < pivot i := by
  obtain ⟨hi, _, hb⟩ := row_info i (h i)
  apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_left hb hi)
  rw [mul_add, Finset.mul_sum]
  refine add_le_add_left ?_ _
  refine Finset.sum_le_sum fun j _ => ?_
  have hj := (row_info j (h j)).1
  rw [shear_cell, ite_eq_right (show j.castSucc.val ≠ 234 by simp; omega), Fin.val_castSucc]
  have he (A : ℂ) :
      (weights i : ℂ) * (A * weights j) - (if i = j then (pivot i : ℂ) else 0) =
        (weights i : ℂ) * ((A - (if i = j then (center : ℂ) else 0)) * weights j) := by
    split
    · subst j
      simp only [pivot, Complex.ofReal_mul, Complex.ofReal_intCast]
      ring
    simp
  rw [he, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_intCast, abs_of_pos hi,
    abs_of_pos hj]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (cell_norm hz g i j) hj.le) hi.le

private lemma cell_source {z : ℂ} (hz : ‖z‖ = 1) (g : ℤ) (h : ∀ i : Ix, pass i = true)
    (i : Cell) :
    ‖shearForm (form z g) (column z) i.castSucc 234‖ ≤ (weights i : ℝ) * (10 * den) := by
  have hi := (row_info i (info h i)).1
  rw [shear_cell, ite_eq_left (by rfl), norm_mul, Complex.norm_intCast, abs_of_pos hi]
  exact mul_le_mul_of_nonneg_left (column_bound hz g i (checked h i.castSucc)).2 hi.le

private lemma source_row {z : ℂ} (hz : ‖z‖ = 1) (g : ℤ) (h : ∀ i : Ix, pass i = true)
    (hA : (form z g).IsHermitian) (hs : 5000000000000000 * (den : ℝ) ≤
      (star (column z 234) * (form z g *ᵥ column z) 234).re) :
    let B := shearForm (form z g) (column z)
    ∑ j : Cell, ‖B 234 j.castSucc‖ < (B 234 234).re := by
  intro B
  have hd : 0 < (den : ℝ) := by norm_num [den]
  have hb : ∑ j : Cell, ‖B 234 j.castSucc‖ ≤ ∑ _ : Cell, 300000000000 * (10 * (den : ℝ)) := by
    refine Finset.sum_le_sum fun j _ => ?_
    dsimp only [B]
    rw [← (shear_hermitian hA (column z)).apply 234 j.castSucc, norm_star]
    exact (cell_source hz g h j).trans (mul_le_mul_of_nonneg_right
      (row_info j (info h j)).2.1 (by positivity))
  have hx : ∑ _ : Cell, -(10000000000 * (10 * (den : ℝ))) ≤
      ∑ j : Cell, (star (column z j.castSucc) * (form z g *ᵥ column z) j.castSucc).re := by
    refine Finset.sum_le_sum fun j _ => ?_
    obtain ⟨hv, hr⟩ := column_bound hz g j (checked h j.castSucc)
    have hm := mul_le_mul hv hr (norm_nonneg _) (by norm_num)
    refine le_trans (neg_le_neg ?_) (abs_le.mp (Complex.abs_re_le_norm _)).1
    rw [norm_mul, norm_star]
    exact hm
  dsimp only [B]
  conv_rhs => rw [shear_src, Complex.re_sum, Fin.sum_univ_castSucc]
  change _ < _ + (star (column z 234) * (form z g *ᵥ column z) 234).re
  refine hb.trans_lt (lt_of_lt_of_le ?_ (add_le_add hx hs))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  linarith only [hd]

private lemma congruent_pos {n : ℕ} {A T : Matrix (Fin n) (Fin n) ℂ}
    (h : (Tᴴ * (A * T)).PosDef) : A.PosDef := by
  have hin : Function.Injective T.mulVec := by
    intro x y he
    apply h.mulVec_injective
    simp only [← mulVec_mulVec, he]
  apply (mulVec_injective_iff_isUnit.mp hin).posDef_star_left_conjugate_iff.mp
  rwa [star_eq_conjTranspose, Matrix.mul_assoc]

private lemma border_pos {z : ℂ} (hz : ‖z‖ = 1) (g : ℤ) (h : ∀ i : Ix, pass i = true)
    (hA : (form z g).IsHermitian) (hs : 5000000000000000 * (den : ℝ) ≤
      (star (column z 234) * (form z g *ᵥ column z) 234).re) : (form z g).PosDef := by
  let B := shearForm (form z g) (column z)
  have hB : B.IsHermitian := shear_hermitian hA _
  apply congruent_pos (T := change (column z))
  apply dominant hB
  intro i
  rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
  · refine ⟨pivot i, ?_⟩
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.castSucc_inj, Fin.castSucc_ne_last, ↓reduceIte, sub_zero]
    exact lt_of_le_of_lt (add_le_add le_rfl (cell_source hz g h i))
      (cell_rows hz g _ (info h) i)
  · change ∃ d : ℝ, ∑ j, ‖B 234 j - (if (234 : Ix) = j then (d : ℂ) else 0)‖ < d
    refine ⟨(B 234 234).re, ?_⟩
    have he : ((B 234 234).re : ℂ) = B 234 234 := by
      apply Complex.ext
      · rfl
      have he := congrArg Complex.im (hB.apply 234 234)
      simp only [Complex.star_def, Complex.conj_im] at he
      rw [Complex.ofReal_im]
      linarith
    have hn (j : Cell) : (234 : Ix) ≠ j.castSucc := by
      intro e
      have := congrArg Fin.val e
      change 234 = j.val at this
      omega
    rw [Fin.sum_univ_castSucc]
    simp only [hn, show Fin.last 234 = (234 : Ix) by rfl, ↓reduceIte, he, sub_self, norm_zero,
      add_zero, sub_zero]
    exact source_row hz g h hA hs

private lemma cell_pos {z : ℂ} (hz : ‖z‖ = 1) (g : ℤ) (hA : (form z g).IsHermitian)
    (h : ∀ i : Cell, rowCheck i = true) :
    ((form z g).submatrix (Fin.castSucc : Cell → Ix) Fin.castSucc).PosDef := by
  let D : Matrix Cell Cell ℂ := diagonal fun i => (weights i : ℂ)
  let B := (shearForm (form z g) 0).submatrix (Fin.castSucc : Cell → Ix) Fin.castSucc
  have he : Dᴴ * ((form z g).submatrix Fin.castSucc Fin.castSucc * D) = B := by
    ext i j
    dsimp only [B]
    rw [submatrix_apply, shear_cell, ite_eq_right (show j.castSucc.val ≠ 234 by simp; omega)]
    simp [D]
  apply congruent_pos (T := D)
  rw [he]
  refine dominant ((shear_hermitian hA 0).submatrix Fin.castSucc) fun i => ⟨pivot i, ?_⟩
  have hw := (row_info i (h i)).1
  have hd : 0 < (den : ℝ) := by norm_num [den]
  exact lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) (cell_rows hz g 0 h i)

private lemma form_eval (z : ℂ) (g : ℤ) (v : Ix → ℂ) :
    (star v ⬝ᵥ (form z g *ᵥ v)).re =
      (den : ℝ) * row6BorderForm z ((g : ℝ) / 100000000) margin v := by
  rw [form, smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.intCast_re,
    Complex.intCast_im, zero_mul, sub_zero, fiberForm_eval]
  rfl

private lemma cell_positive {z : ℂ} (hz : ‖z‖ = 1) (g : ℤ) (hA : (form z g).IsHermitian)
    (h : ∀ i : Cell, rowCheck i = true) (v : Ix → ℂ) (hv : v 234 = 0) (hn : v ≠ 0) :
    0 < row6BorderForm z ((g : ℝ) / 100000000) margin v := by
  have hne : v ∘ (Fin.castSucc : Cell → Ix) ≠ 0 := by
    intro he
    apply hn
    funext i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · exact congrFun he j
    exact hv
  have hp := (cell_pos hz g hA h).re_dotProduct_pos hne
  have he : star v ⬝ᵥ (form z g *ᵥ v) = star (v ∘ (Fin.castSucc : Cell → Ix)) ⬝ᵥ
      ((form z g).submatrix Fin.castSucc Fin.castSucc *ᵥ (v ∘ Fin.castSucc)) := by
    simp only [dotProduct, mulVec, Pi.star_apply, Function.comp_apply, submatrix_apply]
    conv_lhs =>
      rw [Fin.sum_univ_castSucc]
      simp only [show Fin.last 234 = (234 : Ix) by rfl, hv, star_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_castSucc]
    simp only [show Fin.last 234 = (234 : Ix) by rfl, hv, mul_zero, add_zero]
  rw [← he] at hp
  change 0 < (star v ⬝ᵥ (form z g *ᵥ v)).re at hp
  rw [form_eval] at hp
  exact pos_of_mul_pos_right hp (by norm_num [den])

/-- The guarded form is strictly positive on the entire cell away from zero.
This holds throughout both charts, including between grid points. -/
theorem row6_cell_uniform (s : ℤ) (hs : s = 1 ∨ s = -1) (t : ℝ) (g : ℤ)
    (v : Fin 235 → ℂ) (hv : v 234 = 0) (hn : v ≠ 0) :
    0 < row6BorderForm (nodePhase s t) ((g : ℝ) / 100000000)
      (1 / 1000000 + (1324985344219 / 375000000000) / (8 * 448 ^ 2)) v := by
  simpa only [margin, show (10 : ℝ) ^ 6 = 1000000 by norm_num] using
    cell_positive (node_norm hs t) g (form_hermitian hs t g) (info checks) v hv hn

private lemma cell_nonneg (s : ℤ) (hs : s = 1 ∨ s = -1) (i : ℕ)
    (v : Ix → ℂ) (hv : v 234 = 0) :
    0 ≤ row6BorderForm (nodePhase s (i / (448 : ℝ))) (row6G s i)
      (1 / 1000000 + (1324985344219 / 375000000000) / (8 * 448 ^ 2)) v := by
  by_cases hn : v = 0
  · simp [hn, row6BorderForm, cellNormSq]
  exact (row6_cell_uniform s hs (i / (448 : ℝ)) (sample s i) v hv hn).le

/-- A single triangle inequality for the cell covers the entire odd sector. -/
theorem row6_odd_all_nodes (s : ℤ) (hs : s = 1 ∨ s = -1) (i : ℕ) (_hi : i ≤ 448)
    (y : Fin 116 → ℂ) :
    0 ≤ row6BorderForm (nodePhase s (i / (448 : ℝ))) (row6G s i)
      (1 / 1000000 + (1324985344219 / 375000000000) / (8 * 448 ^ 2)) (row6Odd y) :=
  cell_nonneg s hs i (row6Odd y) rfl

/-- In the scalar certificate's orbit order, coordinate two is the source.
Setting it to zero gives the 118-dimensional even cell. -/
theorem row6_even_cell_all_nodes (s : ℤ) (hs : s = 1 ∨ s = -1) (i : ℕ) (_hi : i ≤ 448)
    (x : Fin 119 → ℂ) (hx : x 2 = 0) :
    0 ≤ row6BorderForm (nodePhase s (i / (448 : ℝ))) (row6G s i)
      (1 / 1000000 + (1324985344219 / 375000000000) / (8 * 448 ^ 2)) (row6Even x) :=
  cell_nonneg s hs i (row6Even x) hx

/-- The rank-one change of basis also certifies the source direction. -/
theorem row6_even_all_nodes (s : ℤ) (hs : s = 1 ∨ s = -1) (i : ℕ) (hi : i ≤ 448)
    (x : Fin 119 → ℂ) :
    0 ≤ row6BorderForm (nodePhase s (i / (448 : ℝ))) (row6G s i)
      (1 / 1000000 + (1324985344219 / 375000000000) / (8 * 448 ^ 2)) (row6Even x) := by
  have hg : gridCheck s i = true := by
    rcases hs with rfl | rfl
    · exact every_spec' grid_ok.1 i (Nat.lt_succ_of_le hi)
    · exact every_spec' grid_ok.2 i (Nat.lt_succ_of_le hi)
  have hp := border_pos (node_norm hs (i / (448 : ℝ))) (sample s i) checks
    (form_hermitian hs _ _) (source_bound s hs i hg (checked checks 234))
  have he := (Complex.nonneg_iff.mp
    (hp.posSemidef.dotProduct_mulVec_nonneg (row6Even x))).1
  rw [form_eval] at he
  simpa only [row6G, margin, show (10 : ℝ) ^ 6 = 1000000 by norm_num] using
    nonneg_of_mul_nonneg_right he (by norm_num [den])

theorem row6FiberPos_unconditional : Row6FiberPos := by
  rw [row6FiberPos_iff_blocks]
  exact fun s hs i hi => ⟨row6_even_all_nodes s hs i hi, row6_odd_all_nodes s hs i hi⟩

theorem row6BranchAndFiberCert_unconditional : Row6BranchAndFiberCert :=
  row6BranchAndFiberCert_of_fiberPos row6FiberPos_unconditional

theorem row6ModelEdgeStmt_unconditional : Row6ModelEdgeStmt :=
  row6ModelEdgeStmt_of_fiberPos row6FiberPos_unconditional

theorem cliqueBound_c68030_of_mellinOnly (hmel : MellinOnlyOpenWordCancellationStmt) :
    paleyCliqueConst < ((68030 / 100000 : ℝ) : EReal) :=
  cliqueBound_c68030_of_mellinOnly_and_fiberPos hmel row6FiberPos_unconditional

end Paley.FreeProb.Row6FiberUniformAndShardCertPush
