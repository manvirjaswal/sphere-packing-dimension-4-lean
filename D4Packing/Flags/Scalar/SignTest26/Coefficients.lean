/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.SignTest26.FinalRows1
import D4Packing.Flags.Scalar.SignTest26.FinalRows2
import D4Packing.Flags.Scalar.SignTest26.FinalRows3
import D4Packing.Flags.Scalar.SignTest26.FinalRows4
import D4Packing.Flags.Scalar.SignTest26.FinalRows5
import D4Packing.Flags.Scalar.SignTest26.FinalRows6
import D4Packing.Flags.Scalar.SignTest26.FinalRows7
import D4Packing.Flags.Scalar.SignTest26.FinalRows8
import D4Packing.Flags.Scalar.SignTest26.FinalRows9
import D4Packing.Flags.Scalar.SignTest26.FinalRows10
import D4Packing.Flags.Scalar.SignTest26.FinalRows11
import D4Packing.Flags.Scalar.SignTest26.FinalRows12
import D4Packing.Flags.Scalar.SignTest26.FinalRows13
import D4Packing.Flags.Scalar.SignTest26.FinalRows14
import D4Packing.Flags.Scalar.SignTest26.FinalRows15
import D4Packing.Flags.Scalar.SignTest26.FinalRows16

/-! # Equality of the two coefficient lists of `Q6` -/

namespace D4Packing.Scalar

theorem q6Coefficients_eq : Q6 = q6Coefficients := by
  rw [q6Polynomial_eq]
  simpa only [List.drop_zero] using
    eq_of_drop_slices 0 3 3 rfl q6Rows_eq_0 <|
    eq_of_drop_slices 3 3 6 rfl q6Rows_eq_3 <|
    eq_of_drop_slices 6 3 9 rfl q6Rows_eq_6 <|
    eq_of_drop_slices 9 3 12 rfl q6Rows_eq_9 <|
    eq_of_drop_slices 12 3 15 rfl q6Rows_eq_12 <|
    eq_of_drop_slices 15 3 18 rfl q6Rows_eq_15 <|
    eq_of_drop_slices 18 3 21 rfl q6Rows_eq_18 <|
    eq_of_drop_slices 21 3 24 rfl q6Rows_eq_21 <|
    eq_of_drop_slices 24 3 27 rfl q6Rows_eq_24 <|
    eq_of_drop_slices 27 3 30 rfl q6Rows_eq_27 <|
    eq_of_drop_slices 30 3 33 rfl q6Rows_eq_30 <|
    eq_of_drop_slices 33 3 36 rfl q6Rows_eq_33 <|
    eq_of_drop_slices 36 3 39 rfl q6Rows_eq_36 <|
    eq_of_drop_slices 39 3 42 rfl q6Rows_eq_39 <|
    eq_of_drop_slices 42 3 45 rfl q6Rows_eq_42 <|
    eq_of_drop_slices 45 3 48 rfl q6Rows_eq_45 <|
    eq_of_drop_slices 48 3 51 rfl q6Rows_eq_48 <|
    eq_of_drop_slices 51 3 54 rfl q6Rows_eq_51 <|
    eq_of_drop_slices 54 3 57 rfl q6Rows_eq_54 <|
    eq_of_drop_slices 57 3 60 rfl q6Rows_eq_57 <|
    eq_of_drop_slices 60 3 63 rfl q6Rows_eq_60 <|
    eq_of_drop_slices 63 3 66 rfl q6Rows_eq_63 <|
    eq_of_drop_slices 66 3 69 rfl q6Rows_eq_66 <|
    eq_of_drop_slices 69 3 72 rfl q6Rows_eq_69 <|
    eq_of_drop_slices 72 3 75 rfl q6Rows_eq_72 <|
    eq_of_drop_slices 75 3 78 rfl q6Rows_eq_75 <|
    eq_of_drop_slices 78 3 81 rfl q6Rows_eq_78 <|
    eq_of_drop_slices 81 3 84 rfl q6Rows_eq_81 <|
    eq_of_drop_slices 84 3 87 rfl q6Rows_eq_84 <|
    eq_of_drop_slices 87 3 90 rfl q6Rows_eq_87 <|
    eq_of_drop_slices 90 3 93 rfl q6Rows_eq_90 <|
    q6Rows_eq_93

end D4Packing.Scalar
