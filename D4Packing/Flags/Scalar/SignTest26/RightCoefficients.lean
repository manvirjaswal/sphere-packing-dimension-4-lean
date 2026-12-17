/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.SignTest26.ListSlices
import D4Packing.Flags.Scalar.SignTest26.RightRows1
import D4Packing.Flags.Scalar.SignTest26.RightRows2
import D4Packing.Flags.Scalar.SignTest26.RightRows3
import D4Packing.Flags.Scalar.SignTest26.RightRows4
import D4Packing.Flags.Scalar.SignTest26.RightRows5
import D4Packing.Flags.Scalar.SignTest26.RightRows6
import D4Packing.Flags.Scalar.SignTest26.RightRows7
import D4Packing.Flags.Scalar.SignTest26.RightRows8
import D4Packing.Flags.Scalar.SignTest26.RightRows9
import D4Packing.Flags.Scalar.SignTest26.RightRows10
import D4Packing.Flags.Scalar.SignTest26.RightRows11
import D4Packing.Flags.Scalar.SignTest26.RightRows12

/-! # The right-half substitution for (2.6) -/

namespace D4Packing.Scalar

theorem q6RightCoefficients_eq : hxR polyQ6Z = q6RightCoefficients := by
  simpa only [List.drop_zero] using
    eq_of_drop_slices 0 4 4 rfl q6RightRows_eq_0 <|
    eq_of_drop_slices 4 4 8 rfl q6RightRows_eq_4 <|
    eq_of_drop_slices 8 4 12 rfl q6RightRows_eq_8 <|
    eq_of_drop_slices 12 4 16 rfl q6RightRows_eq_12 <|
    eq_of_drop_slices 16 4 20 rfl q6RightRows_eq_16 <|
    eq_of_drop_slices 20 4 24 rfl q6RightRows_eq_20 <|
    eq_of_drop_slices 24 4 28 rfl q6RightRows_eq_24 <|
    eq_of_drop_slices 28 4 32 rfl q6RightRows_eq_28 <|
    eq_of_drop_slices 32 4 36 rfl q6RightRows_eq_32 <|
    eq_of_drop_slices 36 4 40 rfl q6RightRows_eq_36 <|
    eq_of_drop_slices 40 4 44 rfl q6RightRows_eq_40 <|
    eq_of_drop_slices 44 4 48 rfl q6RightRows_eq_44 <|
    eq_of_drop_slices 48 4 52 rfl q6RightRows_eq_48 <|
    eq_of_drop_slices 52 4 56 rfl q6RightRows_eq_52 <|
    eq_of_drop_slices 56 4 60 rfl q6RightRows_eq_56 <|
    eq_of_drop_slices 60 4 64 rfl q6RightRows_eq_60 <|
    eq_of_drop_slices 64 4 68 rfl q6RightRows_eq_64 <|
    eq_of_drop_slices 68 4 72 rfl q6RightRows_eq_68 <|
    eq_of_drop_slices 72 4 76 rfl q6RightRows_eq_72 <|
    eq_of_drop_slices 76 4 80 rfl q6RightRows_eq_76 <|
    eq_of_drop_slices 80 4 84 rfl q6RightRows_eq_80 <|
    eq_of_drop_slices 84 4 88 rfl q6RightRows_eq_84 <|
    eq_of_drop_slices 88 4 92 rfl q6RightRows_eq_88 <|
    q6RightRows_eq_92

end D4Packing.Scalar
