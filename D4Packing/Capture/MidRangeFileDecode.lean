/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
/-!
# Decoding the file of a class B certificate

The files of the class B certificates of Proposition 5.3 are NumPy `.npz` archives (uncompressed zip
with zip64 extra fields; members `.npy` of version 1.0). `include_str` reads text only, so each
archive is read through its base64 encoding. This file decodes base64, walks the local headers of
the zip archive, parses the `.npy` headers (`descr`, `fortran_order`, `shape`), and reads
little-endian int64 entries and the UTF-32 strings of `ν`. It uses core Lean only.
-/

namespace D4Packing.Capture.Files

/-- The 96 pairs of adjacent roots (inner product `1/2`), sorted. -/
def edgesB : Array (Nat × Nat) := #[(0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13),
    (0, 14), (0, 15), (1, 16), (1, 17), (1, 18), (1, 19), (1, 20), (1, 21), (1, 22), (1, 23),
    (2, 8), (2, 9), (2, 10), (2, 11), (2, 16), (2, 17), (2, 18), (2, 19), (3, 12), (3, 13),
    (3, 14), (3, 15), (3, 20), (3, 21), (3, 22), (3, 23), (4, 8), (4, 9), (4, 12), (4, 13), (4, 16),
    (4, 17), (4, 20), (4, 21), (5, 10), (5, 11), (5, 14), (5, 15), (5, 18), (5, 19), (5, 22),
    (5, 23), (6, 8), (6, 10), (6, 12), (6, 14), (6, 16), (6, 18), (6, 20), (6, 22), (7, 9), (7, 11),
    (7, 13), (7, 15), (7, 17), (7, 19), (7, 21), (7, 23), (8, 9), (8, 10), (8, 12), (8, 16),
    (9, 11), (9, 13), (9, 17), (10, 11), (10, 14), (10, 18), (11, 15), (11, 19), (12, 13), (12, 14),
    (12, 20), (13, 15), (13, 21), (14, 15), (14, 22), (15, 23), (16, 17), (16, 18), (16, 20),
    (17, 19), (17, 21), (18, 19), (18, 22), (19, 23), (20, 21), (20, 22), (21, 23), (22, 23)]
/-- The 66 free frame coordinates `(i, a)`, those that remain when the stationarity equations are
solved. -/
def freeTau : Array (Nat × Nat) := #[(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 2), (3, 0), (3, 1),
    (4, 0), (4, 1), (5, 0), (5, 1), (5, 2), (6, 1), (6, 2), (7, 0), (7, 1), (7, 2), (8, 0), (8, 1),
    (8, 2), (9, 0), (9, 1), (9, 2), (10, 0), (10, 1), (10, 2), (11, 0), (11, 1), (11, 2), (12, 0),
    (12, 1), (12, 2), (13, 0), (13, 1), (13, 2), (14, 0), (14, 1), (14, 2), (15, 0), (15, 1),
    (15, 2), (16, 0), (16, 1), (16, 2), (17, 0), (17, 1), (17, 2), (18, 0), (18, 1), (18, 2),
    (19, 0), (19, 1), (19, 2), (20, 0), (20, 1), (20, 2), (21, 0), (21, 1), (21, 2), (22, 0),
    (22, 1), (22, 2), (23, 0), (23, 1), (23, 2)]

/-- The pairs `(v, w)`, `v ≤ w < 90`, except `v = w < 24`, of the reduced monomials `x_v x_w` of
degree `2`, in the order `v` then `w`. -/
def pairs2 : Array (Nat × Nat) :=
  ((List.range 90).flatMap fun v => (List.range (90 - v)).filterMap fun d =>
    if d = 0 ∧ v < 24 then none else some (v, v + d)).toArray

/-! ### base64 -/

/-! ### Bytes, zip archives and `.npy` arrays -/

/-- The little-endian unsigned integer of `n` bytes at offset `off`. -/
def le (b : ByteArray) (off n : Nat) : Nat :=
  (List.range n).foldr (fun k acc => acc * 256 + (b.get! (off + k)).toNat) 0

/-- A little-endian int64 at byte offset `off`. -/
def int64At (b : ByteArray) (off : Nat) : Int :=
  let u := le b off 8
  if u < 2 ^ 63 then (u : Int) else (u : Int) - 2 ^ 64

/-- An `.npy` array: element type, Fortran order, shape, offset of the data in the bytes of the
archive. -/
structure Npy where
  /-- The element type, such as `<i8`. -/
  descr : String
  /-- Whether the entries are in Fortran order. -/
  fortran : Bool
  /-- The shape. -/
  shape : List Nat
  /-- The offset of the data. -/
  data : Nat

/-- The int64 entry with multi-index `idx` (C or Fortran order). -/
def Npy.at (b : ByteArray) (a : Npy) (idx : List Nat) : Int :=
  let lin := if a.fortran then
      (idx.zip a.shape).foldr (fun (i, n) acc => acc * n + i) 0
    else (idx.zip a.shape).foldl (fun acc (i, n) => acc * n + i) 0
  int64At b (a.data + 8 * lin)

/-- The `k`-th UTF-32 string of a `<Un` array. -/
def Npy.str (b : ByteArray) (a : Npy) (n k : Nat) : String :=
  String.ofList ((List.range n).filterMap fun c =>
    let u := le b (a.data + 4 * (n * k + c)) 4
    if u = 0 then none else some (Char.ofNat u))

/-- The rational `2^{−e}`. -/
def pow2neg (e : Int) : Rat :=
    if e ≥ 0 then 1 / (2 ^ e.toNat : Nat) else ((2 ^ (-e).toNat : Nat) : Rat)

/-- The arrays of the file of a class B certificate. -/
structure BFile where
  /-- The bytes of the archive. -/
  bytes : ByteArray
  /-- The factor `F` of the sum of squares `mᵗFFᵗm`. -/
  F : Npy
  /-- Its scale: `𝓠` uses `F / 2^{F_exp}`. -/
  Fexp : Int
  /-- The factor `V_a` of the Gram term of `a`. -/
  Va : Npy
  /-- Its scale exponent. -/
  Vaexp : Int
  /-- The factor `V_b` of the Gram term of `b`. -/
  Vb : Npy
  /-- Its scale exponent. -/
  Vbexp : Int
  /-- The weights `W` on pairs of adjacent pairs. -/
  W : Npy
  /-- Its scale exponent. -/
  Wexp : Int
  /-- The multipliers `z` of the products of two forms. -/
  z : Npy
  /-- Its scale exponent. -/
  zexp : Int
  /-- The constant `ν`. -/
  nu : Rat

/-- The entry `(a, k)` of `F`, an integer to be scaled by `2^{−F_exp}`. -/
def BFile.f (d : BFile) (a k : Nat) : Int := Npy.at d.bytes d.F [a, k]
/-- The entry `(v, k)` of `V_a`. -/
def BFile.va (d : BFile) (v k : Nat) : Int := Npy.at d.bytes d.Va [v, k]
/-- The entry `(v, k)` of `V_b`. -/
def BFile.vb (d : BFile) (v k : Nat) : Int := Npy.at d.bytes d.Vb [v, k]
/-- The entry `(p, q)` of `W`. -/
def BFile.w (d : BFile) (p q : Nat) : Int := Npy.at d.bytes d.W [p, q]
/-- The entry `q` of `z`. -/
def BFile.zz (d : BFile) (q : Nat) : Int := Npy.at d.bytes d.z [q]

end D4Packing.Capture.Files
