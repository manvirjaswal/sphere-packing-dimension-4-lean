/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
module

public import Mathlib.Basic.Real.Basic

@[expose] public section

/-! # Slices of Table 2 -/

set_option maxRecDepth 4096

section

namespace D4Packing.CasePairs

/-- A slice of Table 2: the norm of the pole in `[ℓ, R]`, the numbers `d`, `ū` (`h`), `a`, `b` of
(6.1) and (6.2), and `j = ⌊d/δ̄⌋`, `δ̄ = 0.11525`. -/
structure Slice241 where
  /-- The lower bound on the norm of the pole. -/
  ℓ : ℝ
  /-- The upper bound on the norm of the pole. -/
  R : ℝ
  /-- The slice parameter `d` in (6.1). -/
  d : ℝ
  /-- The upper mark bound `ū` in (6.1). -/
  h : ℝ
  /-- The coefficient `a` in (6.2). -/
  a : ℝ
  /-- The coefficient `b` in (6.2). -/
  b : ℝ
  /-- The integer `⌊d/δ̄⌋` for this slice. -/
  j : ℕ

end D4Packing.CasePairs

end

section

namespace D4Packing.CasePairs

/-- Slice 1 of Table 2: `[ℓ, R] = [2.115246, 2.135]`, `d, h, a, b` as printed, `j = ⌊d/M⌋ = 2`. -/
noncomputable def s241_1 : Slice241 := ⟨(2.115246 : ℝ), (2.135 : ℝ), (0.236416 : ℝ), (0.487494 : ℝ), (0.059104 : ℝ), (0.048061 : ℝ), 2⟩
/-- Slice 2 of Table 2: `[ℓ, R] = [2.135, 2.15]`, `d, h, a, b` as printed, `j = ⌊d/M⌋ = 1`. -/
noncomputable def s241_2 : Slice241 := ⟨(2.135 : ℝ), (2.15 : ℝ), (0.218954 : ℝ), (0.52637 : ℝ), (0.054739 : ℝ), (0.043427 : ℝ), 1⟩
/-- Slice 3 of Table 2: `[ℓ, R] = [2.15, 2.17]`, `d, h, a, b` as printed, `j = ⌊d/M⌋ = 1`. -/
noncomputable def s241_3 : Slice241 := ⟨(2.15 : ℝ), (2.17 : ℝ), (0.20614 : ℝ), (0.55909 : ℝ), (0.051535 : ℝ), (0.039539 : ℝ), 1⟩
/-- Slice 4 of Table 2: `[ℓ, R] = [2.17, 2.185]`, `d, h, a, b` as printed, `j = ⌊d/M⌋ = 1`. -/
noncomputable def s241_4 : Slice241 := ⟨(2.17 : ℝ), (2.185 : ℝ), (0.189656 : ℝ), (0.607685 : ℝ), (0.047414 : ℝ), (0.035457 : ℝ), 1⟩
/-- Slice 5 of Table 2: `[ℓ, R] = [2.185, 2.2]`, `d, h, a, b` as printed, `j = ⌊d/M⌋ = 1`. -/
noncomputable def s241_5 : Slice241 := ⟨(2.185 : ℝ), (2.2 : ℝ), (0.177742 : ℝ), (0.648412 : ℝ), (0.044436 : ℝ), (0.032375 : ℝ), 1⟩
/-- Slice 6 of Table 2: `[ℓ, R] = [2.2, 2.215]`, `d, h, a, b` as printed, `j = ⌊d/M⌋ = 1`. -/
noncomputable def s241_6 : Slice241 := ⟨(2.2 : ℝ), (2.215 : ℝ), (0.166216 : ℝ), (0.693376 : ℝ), (0.041554 : ℝ), (0.029484 : ℝ), 1⟩
/-- Slice 7 of Table 2: `[ℓ, R] = [2.215, 2.23]`, `d, h, a, b` as printed, `j = ⌊d/M⌋ = 1`. -/
noncomputable def s241_7 : Slice241 := ⟨(2.215 : ℝ), (2.23 : ℝ), (0.152896 : ℝ), (0.753788 : ℝ), (0.038224 : ℝ), (0.026398 : ℝ), 1⟩
/-- Slice 8 of Table 2: `[ℓ, R] = [2.23, 2.24]`, `d, h, a, b` as printed, `j = ⌊d/M⌋ = 1`. -/
noncomputable def s241_8 : Slice241 := ⟨(2.23 : ℝ), (2.24 : ℝ), (0.14257 : ℝ), (0.808386 : ℝ), (0.035643 : ℝ), (0.024169 : ℝ), 1⟩
/-- Slice 9 of Table 2: `[ℓ, R] = [2.24, 2.25]`, `d, h, a, b` as printed, `j = ⌊d/M⌋ = 1`. -/
noncomputable def s241_9 : Slice241 := ⟨(2.24 : ℝ), (2.25 : ℝ), (0.137371 : ℝ), (0.838984 : ℝ), (0.034343 : ℝ), (0.02286 : ℝ), 1⟩
/-- Slice 10 of Table 2: `[ℓ, R] = [2.25, 2.26]`, `d, h, a, b` as printed, `j = ⌊d/M⌋ = 1`. -/
noncomputable def s241_10 : Slice241 := ⟨(2.25 : ℝ), (2.26 : ℝ), (0.12992 : ℝ), (0.887104 : ℝ), (0.03248 : ℝ), (0.021218 : ℝ), 1⟩
/-- Slice 11 of Table 2: `[ℓ, R] = [2.26, 2.27]`, `d, h, a, b` as printed, `j = ⌊d/M⌋ = 1`. -/
noncomputable def s241_11 : Slice241 := ⟨(2.26 : ℝ), (2.27 : ℝ), (0.123391 : ℝ), (0.934042 : ℝ), (0.030848 : ℝ), (0.019772 : ℝ), 1⟩
/-- Slice 12 of Table 2: `[ℓ, R] = [2.27, 2.28]`, `d, h, a, b` as printed, `j = ⌊d/M⌋ = 1`. -/
noncomputable def s241_12 : Slice241 := ⟨(2.27 : ℝ), (2.28 : ℝ), (0.117536 : ℝ), (0.980552 : ℝ), (0.029384 : ℝ), (0.018474 : ℝ), 1⟩
/-- Slice 13 of Table 2: `[ℓ, R] = [2.28, 2.292]`, `d, h, a, b` as printed, `j = ⌊d/M⌋ = 0`. -/
noncomputable def s241_13 : Slice241 := ⟨(2.28 : ℝ), (2.292 : ℝ), (0.110884 : ℝ), (1 : ℝ), (0.027721 : ℝ), (0.017009 : ℝ), 0⟩
/-- Slice 14 of Table 2: `[ℓ, R] = [2.292, 2.303]`, `d, h, a, b` as printed, `j = ⌊d/M⌋ = 0`. -/
noncomputable def s241_14 : Slice241 := ⟨(2.292 : ℝ), (2.303 : ℝ), (0.102946 : ℝ), (1 : ℝ), (0.025737 : ℝ), (0.015422 : ℝ), 0⟩
/-- Slice 15 of Table 2: `[ℓ, R] = [2.303, 2.313]`, `d, h, a, b` as printed, `j = ⌊d/M⌋ = 0`. -/
noncomputable def s241_15 : Slice241 := ⟨(2.303 : ℝ), (2.313 : ℝ), (0.095957 : ℝ), (1 : ℝ), (0.02399 : ℝ), (0.014063 : ℝ), 0⟩
/-- Slice 16 of Table 2: `[ℓ, R] = [2.313, 2.322]`, `d, h, a, b` as printed, `j = ⌊d/M⌋ = 0`. -/
noncomputable def s241_16 : Slice241 := ⟨(2.313 : ℝ), (2.322 : ℝ), (0.089887 : ℝ), (1 : ℝ), (0.022472 : ℝ), (0.012911 : ℝ), 0⟩
/-- Slice 17 of Table 2: `[ℓ, R] = [2.322, 2.332]`, `d, h, a, b` as printed, `j = ⌊d/M⌋ = 0`. -/
noncomputable def s241_17 : Slice241 := ⟨(2.322 : ℝ), (2.332 : ℝ), (0.08464 : ℝ), (1 : ℝ), (0.02116 : ℝ), (0.011888 : ℝ), 0⟩
/-- Slice 18 of Table 2: `[ℓ, R] = [2.332, 2.342]`, `d, h, a, b` as printed, `j = ⌊d/M⌋ = 0`. -/
noncomputable def s241_18 : Slice241 := ⟨(2.332 : ℝ), (2.342 : ℝ), (0.079044 : ℝ), (1 : ℝ), (0.019761 : ℝ), (0.010849 : ℝ), 0⟩
/-- Slice 19 of Table 2: `[ℓ, R] = [2.342, 2.35194]`, `d, h, a, b` as printed, `j = ⌊d/M⌋ = 0`. -/
noncomputable def s241_19 : Slice241 := ⟨(2.342 : ℝ), (2.35194 : ℝ), (0.073628 : ℝ), (1 : ℝ), (0.018407 : ℝ), (0.009872 : ℝ), 0⟩
/-- Slice 20 of Table 2: `[ℓ, R] = [2.35194, 2.361]`, `d, h, a, b` as printed, `j = ⌊d/M⌋ = 0`. -/
noncomputable def s241_20 : Slice241 := ⟨(2.35194 : ℝ), (2.361 : ℝ), (0.068498 : ℝ), (1 : ℝ), (0.017125 : ℝ), (0.008986 : ℝ), 0⟩
/-- Slice 21 of Table 2: `[ℓ, R] = [2.361, 2.37]`, `d, h, a, b` as printed, `j = ⌊d/M⌋ = 0`. -/
noncomputable def s241_21 : Slice241 := ⟨(2.361 : ℝ), (2.37 : ℝ), (0.064032 : ℝ), (1 : ℝ), (0.016008 : ℝ), (0.008218 : ℝ), 0⟩
/-- Slice 22 of Table 2: `[ℓ, R] = [2.37, 2.374]`, `d, h, a, b` as printed, `j = ⌊d/M⌋ = 0`. -/
noncomputable def s241_22 : Slice241 := ⟨(2.37 : ℝ), (2.374 : ℝ), (0.059748 : ℝ), (1 : ℝ), (0.014937 : ℝ), (0.007587 : ℝ), 0⟩
/-- Slice 23 of Table 2: `[ℓ, R] = [2.374, 2.379]`, `d, h, a, b` as printed, `j = ⌊d/M⌋ = 0`. -/
noncomputable def s241_23 : Slice241 := ⟨(2.374 : ℝ), (2.379 : ℝ), (0.057904 : ℝ), (1 : ℝ), (0.014476 : ℝ), (0.007263 : ℝ), 0⟩
/-- Slice 24 of Table 2: `[ℓ, R] = [2.379, 2.385]`, `d, h, a, b` as printed, `j = ⌊d/M⌋ = 0`. -/
noncomputable def s241_24 : Slice241 := ⟨(2.379 : ℝ), (2.385 : ℝ), (0.055644 : ℝ), (1 : ℝ), (0.013911 : ℝ), (0.006876 : ℝ), 0⟩

/-- The first 24 slices of Table 2. -/
noncomputable def tab241 : List Slice241 := [s241_1, s241_2, s241_3, s241_4, s241_5, s241_6, s241_7, s241_8, s241_9, s241_10, s241_11, s241_12, s241_13, s241_14, s241_15, s241_16, s241_17, s241_18, s241_19, s241_20, s241_21, s241_22, s241_23, s241_24]

end D4Packing.CasePairs

end

section

namespace D4Packing.CasePairs

/-- Slice 1 of the last 15 slices of Table 2. -/
noncomputable def sA_1 : Slice241 := ⟨(2.385 : ℝ), (2.398 : ℝ), (0.053468 : ℝ), (1 : ℝ), (0.013367 : ℝ), (0.006397 : ℝ), 0⟩
/-- Slice 2 of the last 15 slices of Table 2. -/
noncomputable def sA_2 : Slice241 := ⟨(2.398 : ℝ), (2.41 : ℝ), (0.049332 : ℝ), (1 : ℝ), (0.012333 : ℝ), (0.00572 : ℝ), 0⟩
/-- Slice 3 of the last 15 slices of Table 2. -/
noncomputable def sA_3 : Slice241 := ⟨(2.41 : ℝ), (2.42 : ℝ), (0.04578 : ℝ), (1 : ℝ), (0.011445 : ℝ), (0.005168 : ℝ), 0⟩
/-- Slice 4 of the last 15 slices of Table 2. -/
noncomputable def sA_4 : Slice241 := ⟨(2.42 : ℝ), (2.43 : ℝ), (0.043004 : ℝ), (1 : ℝ), (0.010751 : ℝ), (0.004724 : ℝ), 0⟩
/-- Slice 5 of the last 15 slices of Table 2. -/
noncomputable def sA_5 : Slice241 := ⟨(2.43 : ℝ), (2.44 : ℝ), (0.040396 : ℝ), (1 : ℝ), (0.010099 : ℝ), (0.004315 : ℝ), 0⟩
/-- Slice 6 of the last 15 slices of Table 2. -/
noncomputable def sA_6 : Slice241 := ⟨(2.44 : ℝ), (2.445 : ℝ), (0.037944 : ℝ), (1 : ℝ), (0.009486 : ℝ), (0.003994 : ℝ), 0⟩
/-- Slice 7 of the last 15 slices of Table 2. -/
noncomputable def sA_7 : Slice241 := ⟨(2.445 : ℝ), (2.45 : ℝ), (0.036776 : ℝ), (1 : ℝ), (0.009194 : ℝ), (0.003816 : ℝ), 0⟩
/-- Slice 8 of the last 15 slices of Table 2. -/
noncomputable def sA_8 : Slice241 := ⟨(2.45 : ℝ), (2.455 : ℝ), (0.034516 : ℝ), (1 : ℝ), (0.008629 : ℝ), (0.003528 : ℝ), 0⟩
/-- Slice 9 of the last 15 slices of Table 2. -/
noncomputable def sA_9 : Slice241 := ⟨(2.455 : ℝ), (2.46 : ℝ), (0.03234 : ℝ), (1 : ℝ), (0.008085 : ℝ), (0.003256 : ℝ), 0⟩
/-- Slice 10 of the last 15 slices of Table 2. -/
noncomputable def sA_10 : Slice241 := ⟨(2.46 : ℝ), (2.466 : ℝ), (0.030236 : ℝ), (1 : ℝ), (0.007559 : ℝ), (0.002989 : ℝ), 0⟩
/-- Slice 11 of the last 15 slices of Table 2. -/
noncomputable def sA_11 : Slice241 := ⟨(2.466 : ℝ), (2.47 : ℝ), (0.027844 : ℝ), (1 : ℝ), (0.006961 : ℝ), (0.002717 : ℝ), 0⟩
/-- Slice 12 of the last 15 slices of Table 2. -/
noncomputable def sA_12 : Slice241 := ⟨(2.47 : ℝ), (2.474 : ℝ), (0.02662 : ℝ), (1 : ℝ), (0.006655 : ℝ), (0.002566 : ℝ), 0⟩
/-- Slice 13 of the last 15 slices of Table 2. -/
noncomputable def sA_13 : Slice241 := ⟨(2.474 : ℝ), (2.48 : ℝ), (0.024748 : ℝ), (1 : ℝ), (0.006187 : ℝ), (0.00234 : ℝ), 0⟩
/-- Slice 14 of the last 15 slices of Table 2. -/
noncomputable def sA_14 : Slice241 := ⟨(2.48 : ℝ), (2.484 : ℝ), (0.022596 : ℝ), (1 : ℝ), (0.005649 : ℝ), (0.002109 : ℝ), 0⟩
/-- Slice 15 of the last 15 slices of Table 2. -/
noncomputable def sA_15 : Slice241 := ⟨(2.484 : ℝ), (2.493552 : ℝ), (0.021168 : ℝ), (1 : ℝ), (0.005292 : ℝ), (0.001916 : ℝ), 0⟩

/-- The last 15 slices of Table 2. -/
noncomputable def tabA : List Slice241 := [sA_1, sA_2, sA_3, sA_4, sA_5, sA_6, sA_7, sA_8, sA_9, sA_10, sA_11, sA_12, sA_13, sA_14, sA_15]

end D4Packing.CasePairs

end
