/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.RadialCertificates
import all Paley.Arithmetic.LocalMonodromyCones

import Mathlib.Tactic

/-!
The six small comparisons of a cubic and a quadratic axis.
The integer witnesses come from scripts/pairs/radial_cones.py.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinBlocks.Radial

open MonodromyRecord Finset

noncomputable section

def small_2110 : Witness :=
    ⟨⟨0,12,4,[],[],[]⟩,⟨16,4,0,[[(0,2)]],[],[]⟩,⟨0,-6,[[0,-2],[0,-1],[0,-1],[1],[6],[],[0,-2]]⟩⟩

set_option maxHeartbeats 2000000 in
-- Check each block length up to the start of the affine tail.
theorem small_2110_ok : checkSmall 2 1 true false small_2110 = true := by
  decide +kernel

def small_2111 : Witness :=
    ⟨⟨0,6,4,[],[],[]⟩,⟨9,3,0,[[(2,1)]],[],[]⟩,⟨0,-3,[[0,-1],[],[],[],[3],[],[0,-1]]⟩⟩

set_option maxHeartbeats 2000000 in
-- Check each block length up to the start of the affine tail.
theorem small_2111_ok : checkSmall 2 1 true true small_2111 = true := by
  decide +kernel

def small_2011 : Witness :=
    ⟨⟨0,18,6,[[(3,12)]],[],[]⟩,⟨24,18,0,[[(2,6)]],[],[]⟩,⟨5,-3,[[0,4],[39,0,9,3,3,3,3],[0,6],[0,0,
      -6,6,-6,-6,-6],[18,0,3,6,9,12,15],[0,0,12],[-12,0,-6,-12,-18,-24,-18],[0,0,3,-6,3,-12,3],[0,
      0,0,-6,0,-12]]⟩⟩

set_option maxHeartbeats 2000000 in
-- Check each block length up to the start of the affine tail.
theorem small_2011_ok : checkSmall 2 0 true true small_2011 = true := by
  decide +kernel

def small_3110 : Witness :=
    ⟨⟨0,24,8,[[(0,6)]],[],[]⟩,⟨48,12,0,[],[],[]⟩,⟨0,-12,[[0,-2],[],[],[],[12],[],[0,-1]]⟩⟩

set_option maxHeartbeats 2000000 in
-- Check each block length up to the start of the affine tail.
theorem small_3110_ok : checkSmall 3 1 true false small_3110 = true := by
  decide +kernel

def small_3111 : Witness :=
    ⟨⟨0,6,0,[],[],[]⟩,⟨17,9,5,[],[],[]⟩,⟨0,-3,[[],[0,1],[],[-3],[],[],[0,1]]⟩⟩

set_option maxHeartbeats 2000000 in
-- Check each block length up to the start of the affine tail.
theorem small_3111_ok : checkSmall 3 1 true true small_3111 = true := by
  decide +kernel

def small_3011 : Witness :=
    ⟨⟨0,100,0,[[(0,21),(2,242)]],[],[]⟩,⟨570,543,276,[[(3,36)]],[],[]⟩,⟨0,-50,[[],[12,38],[],
      [-171],[42],[],[0,57]]⟩⟩

set_option maxHeartbeats 2000000 in
-- Check each block length up to the start of the affine tail.
theorem small_3011_ok : checkSmall 3 0 true true small_3011 = true := by
  decide +kernel

end

end Paley.Arithmetic.MellinBlocks.Radial
