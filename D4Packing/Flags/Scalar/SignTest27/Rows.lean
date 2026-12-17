/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.SignTest27.Rows0
import D4Packing.Flags.Scalar.SignTest27.Rows4
import D4Packing.Flags.Scalar.SignTest27.Rows8
import D4Packing.Flags.Scalar.SignTest27.Rows12
import D4Packing.Flags.Scalar.SignTest27.Rows16
import D4Packing.Flags.Scalar.SignTest27.Rows20
import D4Packing.Flags.Scalar.SignTest27.Rows24
import D4Packing.Flags.Scalar.SignTest27.Rows28
import D4Packing.Flags.Scalar.SignTest27.Rows32
import D4Packing.Flags.Scalar.SignTest27.Rows36
import D4Packing.Flags.Scalar.SignTest27.Rows40

/-! # The coefficients of `Pₙ` -/

namespace D4Packing.Scalar

/-- The rational coefficients in index order. -/
def q7PnCoeffs : List (List ℚ) :=
  [q7PnCoeff0, q7PnCoeff1, q7PnCoeff2, q7PnCoeff3, q7PnCoeff4, q7PnCoeff5, q7PnCoeff6,
    q7PnCoeff7, q7PnCoeff8, q7PnCoeff9, q7PnCoeff10, q7PnCoeff11, q7PnCoeff12, q7PnCoeff13,
    q7PnCoeff14, q7PnCoeff15, q7PnCoeff16, q7PnCoeff17, q7PnCoeff18, q7PnCoeff19, q7PnCoeff20,
    q7PnCoeff21, q7PnCoeff22, q7PnCoeff23, q7PnCoeff24, q7PnCoeff25, q7PnCoeff26, q7PnCoeff27,
    q7PnCoeff28, q7PnCoeff29, q7PnCoeff30, q7PnCoeff31, q7PnCoeff32, q7PnCoeff33, q7PnCoeff34,
    q7PnCoeff35, q7PnCoeff36, q7PnCoeff37, q7PnCoeff38, q7PnCoeff39, q7PnCoeff40, q7PnCoeff41,
    q7PnCoeff42]

theorem q7PnCoeffs_eq : (List.range 43).map Pn = q7PnCoeffs := by
  change [Pn 0, Pn 1, Pn 2, Pn 3, Pn 4, Pn 5, Pn 6,
    Pn 7, Pn 8, Pn 9, Pn 10, Pn 11, Pn 12, Pn 13,
    Pn 14, Pn 15, Pn 16, Pn 17, Pn 18, Pn 19, Pn 20,
    Pn 21, Pn 22, Pn 23, Pn 24, Pn 25, Pn 26, Pn 27,
    Pn 28, Pn 29, Pn 30, Pn 31, Pn 32, Pn 33, Pn 34,
    Pn 35, Pn 36, Pn 37, Pn 38, Pn 39, Pn 40, Pn 41,
    Pn 42] = _
  simp only [q7PnCoeffs, q7PnCoeff0_eq, q7PnCoeff1_eq, q7PnCoeff2_eq, q7PnCoeff3_eq, q7PnCoeff4_eq, q7PnCoeff5_eq, q7PnCoeff6_eq,
    q7PnCoeff7_eq, q7PnCoeff8_eq, q7PnCoeff9_eq, q7PnCoeff10_eq, q7PnCoeff11_eq, q7PnCoeff12_eq, q7PnCoeff13_eq,
    q7PnCoeff14_eq, q7PnCoeff15_eq, q7PnCoeff16_eq, q7PnCoeff17_eq, q7PnCoeff18_eq, q7PnCoeff19_eq, q7PnCoeff20_eq,
    q7PnCoeff21_eq, q7PnCoeff22_eq, q7PnCoeff23_eq, q7PnCoeff24_eq, q7PnCoeff25_eq, q7PnCoeff26_eq, q7PnCoeff27_eq,
    q7PnCoeff28_eq, q7PnCoeff29_eq, q7PnCoeff30_eq, q7PnCoeff31_eq, q7PnCoeff32_eq, q7PnCoeff33_eq, q7PnCoeff34_eq,
    q7PnCoeff35_eq, q7PnCoeff36_eq, q7PnCoeff37_eq, q7PnCoeff38_eq, q7PnCoeff39_eq, q7PnCoeff40_eq, q7PnCoeff41_eq,
    q7PnCoeff42_eq]

end D4Packing.Scalar
