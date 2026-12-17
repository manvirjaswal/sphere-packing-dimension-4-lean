import D4Packing.StatementDefs
/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
/-!
# Rational coefficients for the certificate decoder

The instance `SA Rat` supplies the rationals for the scalar interface of the decoder.
The decoder itself is in `D4Packing.StatementDefs`.
-/

namespace D4Packing.Capture.Files

/-- The rationals themselves. -/
instance : SA Rat := ⟨fun q => q⟩

open SA

variable {α : Type} [SA α]

end D4Packing.Capture.Files
