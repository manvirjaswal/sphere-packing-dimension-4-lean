import D4Packing.StatementDefs
/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
/-!
# String entries of a class B certificate

`Npy.str` reads the UTF-32 strings of an array. The base64, zip and array decoders
for the class B `.npz` files are in `D4Packing.StatementDefs`.
-/

namespace D4Packing.Capture.Files

/-- The `k`-th UTF-32 string of a `<Un` array. -/
def Npy.str (b : ByteArray) (a : Npy) (n k : Nat) : String :=
  String.ofList ((List.range n).filterMap fun c =>
    let u := le b (a.data + 4 * (n * k + c)) 4
    if u = 0 then none else some (Char.ofNat u))

end D4Packing.Capture.Files
