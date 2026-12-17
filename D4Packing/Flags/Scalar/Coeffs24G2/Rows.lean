/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.Coeffs24G2.Rows0
import D4Packing.Flags.Scalar.Coeffs24G2.Rows4
import D4Packing.Flags.Scalar.Coeffs24G2.Rows8
import D4Packing.Flags.Scalar.Coeffs24G2.Rows12
import D4Packing.Flags.Scalar.Coeffs24G2.Rows16
import D4Packing.Flags.Scalar.Coeffs24G2.Rows20
import D4Packing.Flags.Scalar.Coeffs24G2.Rows24
import D4Packing.Flags.Scalar.Coeffs24G2.Rows28
import D4Packing.Flags.Scalar.Coeffs24G2.Rows32
import D4Packing.Flags.Scalar.Coeffs24G2.Rows36
import D4Packing.Flags.Scalar.Coeffs24G2.Rows40

/-! # The rows of `q4G2` -/

namespace D4Packing.Scalar

/-- The rational coefficients in index order. -/
def q4G2Coeffs : List (List ℚ) :=
  [q4G2Coeff0, q4G2Coeff1, q4G2Coeff2, q4G2Coeff3, q4G2Coeff4, q4G2Coeff5, q4G2Coeff6,
    q4G2Coeff7, q4G2Coeff8, q4G2Coeff9, q4G2Coeff10, q4G2Coeff11, q4G2Coeff12, q4G2Coeff13,
    q4G2Coeff14, q4G2Coeff15, q4G2Coeff16, q4G2Coeff17, q4G2Coeff18, q4G2Coeff19, q4G2Coeff20,
    q4G2Coeff21, q4G2Coeff22, q4G2Coeff23, q4G2Coeff24, q4G2Coeff25, q4G2Coeff26, q4G2Coeff27,
    q4G2Coeff28, q4G2Coeff29, q4G2Coeff30, q4G2Coeff31, q4G2Coeff32, q4G2Coeff33, q4G2Coeff34,
    q4G2Coeff35, q4G2Coeff36, q4G2Coeff37, q4G2Coeff38, q4G2Coeff39, q4G2Coeff40, q4G2Coeff41,
    q4G2Coeff42]

theorem q4G2Coeffs_eq : (List.range 43).map g2row = q4G2Coeffs := by
  change [g2row 0, g2row 1, g2row 2, g2row 3, g2row 4, g2row 5, g2row 6,
    g2row 7, g2row 8, g2row 9, g2row 10, g2row 11, g2row 12, g2row 13,
    g2row 14, g2row 15, g2row 16, g2row 17, g2row 18, g2row 19, g2row 20,
    g2row 21, g2row 22, g2row 23, g2row 24, g2row 25, g2row 26, g2row 27,
    g2row 28, g2row 29, g2row 30, g2row 31, g2row 32, g2row 33, g2row 34,
    g2row 35, g2row 36, g2row 37, g2row 38, g2row 39, g2row 40, g2row 41,
    g2row 42] = _
  simp only [q4G2Coeffs, q4G2Coeff0_eq, q4G2Coeff1_eq, q4G2Coeff2_eq, q4G2Coeff3_eq, q4G2Coeff4_eq, q4G2Coeff5_eq, q4G2Coeff6_eq,
    q4G2Coeff7_eq, q4G2Coeff8_eq, q4G2Coeff9_eq, q4G2Coeff10_eq, q4G2Coeff11_eq, q4G2Coeff12_eq, q4G2Coeff13_eq,
    q4G2Coeff14_eq, q4G2Coeff15_eq, q4G2Coeff16_eq, q4G2Coeff17_eq, q4G2Coeff18_eq, q4G2Coeff19_eq, q4G2Coeff20_eq,
    q4G2Coeff21_eq, q4G2Coeff22_eq, q4G2Coeff23_eq, q4G2Coeff24_eq, q4G2Coeff25_eq, q4G2Coeff26_eq, q4G2Coeff27_eq,
    q4G2Coeff28_eq, q4G2Coeff29_eq, q4G2Coeff30_eq, q4G2Coeff31_eq, q4G2Coeff32_eq, q4G2Coeff33_eq, q4G2Coeff34_eq,
    q4G2Coeff35_eq, q4G2Coeff36_eq, q4G2Coeff37_eq, q4G2Coeff38_eq, q4G2Coeff39_eq, q4G2Coeff40_eq, q4G2Coeff41_eq,
    q4G2Coeff42_eq]

end D4Packing.Scalar
