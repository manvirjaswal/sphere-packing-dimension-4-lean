/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Zonal.Expansion

/-!
# The moves of the recurrence

The four-term recurrence of `Frame`, expanded in `z, u, v` and in the Gram data, as a list of
moves: the move `⟨r, h, i, j, code, val⟩` stands for the term
`(2n − r) · val · power code · zʰ uⁱ vʲ · H_{n−r}` (`Action`), where `power code` is the monomial in
the Gram data and the volume `t` with the code `code` (`Digits`). `relation` is `t² − volSq` in the
same code.
-/
noncomputable section
namespace D4Packing.Zonal

/-- One term of the expanded recurrence. -/
structure Move where
  /-- The shift `r` of `H_{n−r}`. -/
  r : ℕ
  /-- The exponent of `z`. -/
  h : ℕ
  /-- The exponent of `u`. -/
  i : ℕ
  /-- The exponent of `v`. -/
  j : ℕ
  /-- The code of the monomial in the Gram data and the volume. -/
  code : ℕ
  /-- The integer coefficient. -/
  val : ℤ

/-- A polynomial in the Gram data and the volume, as a list of pairs (code, integer coefficient). -/
abbrev Poly := List (ℕ × ℤ)
/-- `t² − volSq`, in code. -/
def relation : Poly := [(2112,-1), (33825,2), (65538,-1), (1074855936,1), (1107298304,1),
    (34360787008,1), (34393292802,1), (35468083200,-1), (2199023255552,1)]

/-- The moves of the term with `H_{n−1}`. -/
def part1 : List Move := [
  ⟨1,0,0,0,1,-4⟩,
  ⟨1,1,0,0,1056,8⟩,
  ⟨1,1,0,0,32769,-8⟩,
  ⟨1,1,0,0,1099511627776,8⟩,
  ⟨1,0,1,0,32,-4⟩,
  ⟨1,0,0,1,1024,-4⟩,
  ⟨1,0,1,1,32768,-4⟩
]

/-- The moves of the term with `H_{n−2}`. -/
def part2 : List Move := [
  ⟨2,0,0,0,2,4⟩,
  ⟨2,0,0,0,1074790400,2⟩,
  ⟨2,1,0,0,1074823168,16⟩,
  ⟨2,2,0,0,35468083200,16⟩,
  ⟨2,0,1,0,33,8⟩,
  ⟨2,1,1,0,1107297280,-16⟩,
  ⟨2,0,2,0,64,4⟩,
  ⟨2,0,2,0,1107296256,2⟩,
  ⟨2,0,0,1,1025,8⟩,
  ⟨2,1,0,1,34360786976,-16⟩,
  ⟨2,0,1,1,1056,8⟩,
  ⟨2,0,1,1,32769,8⟩,
  ⟨2,1,1,1,34393292801,16⟩,
  ⟨2,0,2,1,32800,8⟩,
  ⟨2,0,0,2,2048,4⟩,
  ⟨2,0,0,2,34360786944,2⟩,
  ⟨2,0,1,2,33792,8⟩,
  ⟨2,0,2,2,65536,4⟩,
  ⟨2,0,2,2,34393292800,2⟩
]

/-- The moves of the term with `H_{n−3}`. -/
def part3 : List Move := [
  ⟨3,0,0,0,1074790401,-4⟩,
  ⟨3,1,0,0,1074791456,8⟩,
  ⟨3,1,0,0,1074823169,-8⟩,
  ⟨3,1,0,0,1100586418176,-8⟩,
  ⟨3,0,1,0,1074790432,-4⟩,
  ⟨3,0,2,0,1107296257,-4⟩,
  ⟨3,1,2,0,1107297312,8⟩,
  ⟨3,1,2,0,1107329025,-8⟩,
  ⟨3,1,2,0,1100618924032,-8⟩,
  ⟨3,0,3,0,1107296288,-4⟩,
  ⟨3,0,0,1,1074791424,-4⟩,
  ⟨3,0,1,1,1074823168,-4⟩,
  ⟨3,0,2,1,1107297280,-4⟩,
  ⟨3,0,3,1,1107329024,-4⟩,
  ⟨3,0,0,2,34360786945,-4⟩,
  ⟨3,1,0,2,34360788000,8⟩,
  ⟨3,1,0,2,34360819713,-8⟩,
  ⟨3,1,0,2,1133872414720,-8⟩,
  ⟨3,0,1,2,34360786976,-4⟩,
  ⟨3,0,2,2,34393292801,-4⟩,
  ⟨3,1,2,2,34393293856,8⟩,
  ⟨3,1,2,2,34393325569,-8⟩,
  ⟨3,1,2,2,1133904920576,-8⟩,
  ⟨3,0,3,2,34393292832,-4⟩,
  ⟨3,0,0,3,34360787968,-4⟩,
  ⟨3,0,1,3,34360819712,-4⟩,
  ⟨3,0,2,3,34393293824,-4⟩,
  ⟨3,0,3,3,34393325568,-4⟩
]

/-- The moves of the term with `H_{n−4}`. -/
def part4 : List Move := [
  ⟨4,0,0,0,2149580800,1⟩,
  ⟨4,0,2,0,2182086656,2⟩,
  ⟨4,0,4,0,2214592512,1⟩,
  ⟨4,0,0,2,35435577344,2⟩,
  ⟨4,0,2,2,35468083200,4⟩,
  ⟨4,0,4,2,35500589056,2⟩,
  ⟨4,0,0,4,68721573888,1⟩,
  ⟨4,0,2,4,68754079744,2⟩,
  ⟨4,0,4,4,68786585600,1⟩
]

/-- All the moves of the recurrence. -/
def moves := part1 ++ part2 ++ part3 ++ part4
end D4Packing.Zonal
