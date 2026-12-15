/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
/-!
# Decoding the files of the certificates of Proposition 5.7

A decoder of the parts of the program file and of a certificate file that the certificates of
Proposition 5.7 use: the multiplier polynomials, the blocks, the cells of the sums of squares on
pairs, the columns `G` and `h₃`, and `λ_Ω`. The functions of a certificate are written once over any
type with `+`, `−`, `×` and the rationals (`SA`), so that the same definitions are evaluated on `ℚ`
in the checks and used on `ℝ` in the statements. The polynomials `𝓐₂K` are not built here: they are
`ruleA2_k` of `D4Packing.SliceKernel` applied to the decoded blocks (`Semantic.lean`). This file
uses core Lean only.
-/

namespace D4Packing.Capture.Files

/-- A polynomial as the files write it: a list of monomials `(c, e₁, …, e_m)`. -/
abbrev SPoly := List (Rat × List Nat)

/-- A multiplier of the program: its name, its family `k` and its pairs (weight, vector). -/
structure Mult where
  /-- The name, which is also the name of its block in the certificate. -/
  name : String
  /-- The family: the number `k` of points of its sets. -/
  fam : Nat
  /-- The pairs (weight, vector of polynomials) of its sum of squares. -/
  parts : List (SPoly × List SPoly)

/-- The decoded program file, the parts that the certificates use. -/
structure Prog where
  /-- The irreducible representations `(λ₁, λ₂)` with the sizes of their blocks. -/
  irreps : List ((Nat × Nat) × Nat)
  /-- The number of zonal polynomials. -/
  nzonal : Nat
  /-- The multipliers. -/
  mults : List Mult

/-- The decoded certificate file. The blocks are stored by the rows of their upper triangles, as
written. -/
structure Cert where
  /-- The name of the certificate. -/
  tag : String
  /-- The first number of the slice, with `φ = lo + hi`. -/
  lo : Rat
  /-- The second number of the slice. -/
  hi : Rat
  /-- The exponent `P` of the common denominator `2^P`. -/
  pexp : Nat
  /-- The value `V_CERT`. -/
  vcert : Rat
  /-- The four cells `[l, u]` of `[−1, a]` for the sums of squares on pairs. -/
  cells : List (Rat × Rat)
  /-- The free integers, by name, as numerators over `2^P`. -/
  free : List (String × Int)
  /-- The blocks, by name. -/
  blocks : List (String × Array (Array Int))

/-- The fields of a line, separated by single spaces. -/
def toks (l : String) : List String := l.splitOn " "

/-- A rational field `p` or `p/q`. -/
def ratTok (s : String) : Option Rat :=
  match s.splitOn "/" with
  | [p] => do let z ← p.toInt?; pure (z : Rat)
  | [p, q] => do
      let z ← p.toInt?
      let n ← q.toNat?
      if n = 0 then none else pure ((z : Rat) / (n : Rat))
  | _ => none

/-- The number of variables of a family of `k` points. -/
def nvars : Nat → Nat
  | 1 => 1
  | 2 => 1
  | 3 => 3
  | _ => 6

/-- The nonempty lines of a file that are not comments (comments start with `#`). -/
def fileLines (s : String) : Array String :=
  ((s.splitOn "\n").filter fun l => l ≠ "" ∧ !l.startsWith "#").toArray

/-- A `POLY t` at line `i` with `nv` variables; returns the polynomial and the next line. -/
def polyAt (L : Array String) (i nv : Nat) : Option (SPoly × Nat) := do
  match toks (L.getD i "") with
  | ["POLY", t] =>
    let t ← t.toNat?
    let mut acc : SPoly := []
    for r in [0:t] do
      match toks (L.getD (i + 1 + r) "") with
      | c :: es =>
        guard (es.length = nv)
        let c ← ratTok c
        let es ← es.mapM String.toNat?
        acc := (c, es) :: acc
      | [] => none
    pure (acc.reverse, i + 1 + t)
  | _ => none

/-- The line after a `POLY t` at line `i`. -/
def skipPoly (L : Array String) (i : Nat) : Option Nat := do
  match toks (L.getD i "") with
  | ["POLY", t] => let t ← t.toNat?; pure (i + 1 + t)
  | _ => none

/-- Decode the program file. -/
def decodeProg (s : String) : Option Prog := do
  let L := fileLines s
  guard (L.getD 0 "" = "PROGRAMME n 4 t 2 N 24 a 1003/2000 d1 14 delta 16")
  let nirr ← match toks (L.getD 1 "") with
    | ["IRREPS", n] => n.toNat?
    | _ => none
  let mut i := 2
  let mut irreps : List ((Nat × Nat) × Nat) := []
  for _ in [0:nirr] do
    match toks (L.getD i "") with
    | ["IRREP", a, b, m] =>
      let a ← a.toNat?
      let b ← b.toNat?
      let m ← m.toNat?
      irreps := ((a, b), m) :: irreps
      i := i + 1 + m
    | _ => none
  let mut nz := 0
  let mut fuel := L.size
  while fuel > 0 ∧ (toks (L.getD i "")).headD "" = "ZONAL" do
    i ← skipPoly L (i + 1)
    nz := nz + 1
    fuel := fuel - 1
  let nm ← match toks (L.getD i "") with
    | ["MULTIPLIERS", n] => n.toNat?
    | _ => none
  i := i + 1
  let mut mults : List Mult := []
  for _ in [0:nm] do
    let m := (toks (L.getD i "")).toArray
    guard (m.size ≥ 6 ∧ m.getD 0 "" = "MULT" ∧ m.getD (m.size - 4) "" = "FAMILY" ∧
        m.getD (m.size - 2) "" = "RANK")
    let name := " ".intercalate ((m.extract 1 (m.size - 4)).toList)
    let fam ← (m.getD (m.size - 3) "").toNat?
    let rank ← (m.getD (m.size - 1) "").toNat?
    i := i + 1
    let mut parts : List (SPoly × List SPoly) := []
    for _ in [0:rank] do
      guard (L.getD i "" = "WEIGHT")
      let (w, i1) ← polyAt L (i + 1) (nvars fam)
      let len ← match toks (L.getD i1 "") with
        | ["VECTOR", n] => n.toNat?
        | _ => none
      let mut j := i1 + 1
      let mut vec : List SPoly := []
      for _ in [0:len] do
        let (v, j1) ← polyAt L j (nvars fam)
        vec := v :: vec
        j := j1
      parts := (w, vec.reverse) :: parts
      i := j
    mults := ⟨name, fam, parts.reverse⟩ :: mults
  guard (L.getD i "" = "END" ∧ i + 1 = L.size)
  pure ⟨irreps.reverse, nz, mults.reverse⟩

/-- Decode a certificate file. -/
def decodeCert (s : String) : Option Cert := do
  let L := fileLines s
  let tag ← match toks (L.getD 0 "") with
    | ["CERTIFICATE", t] => some t
    | _ => none
  guard (L.getD 1 "" = "N 24" ∧ L.getD 2 "" = "CAP 1003/2000" ∧ L.getD 3 "" = "DELTA 16")
  let (lo, hi) ← match toks (L.getD 4 "") with
    | ["SLICE", a, b] => do pure (← ratTok a, ← ratTok b)
    | _ => none
  let pexp ← match toks (L.getD 5 "") with
    | ["DENOM_EXP", p] => p.toNat?
    | _ => none
  let vcert ← match toks (L.getD 6 "") with
    | ["V_CERT", v] => ratTok v
    | _ => none
  guard (L.getD 7 "" = "CELLS 4")
  let mut cells : List (Rat × Rat) := []
  for r in [0:4] do
    match toks (L.getD (8 + r) "") with
    | "CELL" :: l :: u :: cs =>
      guard (cs.length = 17)
      cells := (← ratTok l, ← ratTok u) :: cells
    | _ => none
  let nf ← match toks (L.getD 12 "") with
    | ["FREE", n] => n.toNat?
    | _ => none
  let mut free : List (String × Int) := []
  for r in [0:nf] do
    match toks (L.getD (13 + r) "") with
    | [nm, z] => free := (nm, ← z.toInt?) :: free
    | _ => none
  let mut i := 13 + nf
  let nb ← match toks (L.getD i "") with
    | ["BLOCKS", n] => n.toNat?
    | _ => none
  i := i + 1
  let mut blocks : List (String × Array (Array Int)) := []
  for _ in [0:nb] do
    let b := (toks (L.getD i "")).toArray
    guard (b.size ≥ 3 ∧ b.getD 0 "" = "BLOCK")
    let name := " ".intercalate ((b.extract 1 (b.size - 1)).toList)
    let n ← (b.getD (b.size - 1) "").toNat?
    let mut rows : Array (Array Int) := #[]
    for r in [0:n] do
      let row ← (toks (L.getD (i + 1 + r) "")).mapM String.toInt?
      guard (row.length = n - r)
      rows := rows.push row.toArray
    blocks := (name, rows) :: blocks
    i := i + 1 + n
  guard (L.getD i "" = "END" ∧ i + 1 = L.size)
  pure ⟨tag, lo, hi, pexp, vcert, cells.reverse, free.reverse, blocks.reverse⟩

/-! ### Lookups -/

/-- The free integer of a name, `0` if absent. -/
def Cert.freeZ (c : Cert) (nm : String) : Int := ((c.free.find? (·.1 = nm)).map (·.2)).getD 0

/-- The block of a name, empty if absent. -/
def Cert.block (c : Cert) (nm : String) : Array (Array Int) :=
    ((c.blocks.find? (·.1 = nm)).map (·.2)).getD #[]

/-- The symmetric entry `(i, j)` of a block stored by rows of its upper triangle. -/
def symEntry (B : Array (Array Int)) (i j : Nat) : Int :=
  if i ≤ j then (B.getD i #[]).getD (j - i) 0 else (B.getD j #[]).getD (i - j) 0

/-- The common factor `2^{−P}` of the entries of a certificate. -/
def Cert.den (c : Cert) : Rat := 1 / ((2 ^ c.pexp : Nat) : Rat)

/-! ### The semantics, generic over the scalar type -/

/-- A type with `+`, `−`, `×` and the rationals. -/
class SA (α : Type) extends Add α, Mul α, Sub α where
  /-- The rationals in the type. -/
  ofRat : Rat → α

/-- The rationals themselves. -/
instance : SA Rat := ⟨fun q => q⟩

open SA

variable {α : Type} [SA α]

/-- The power `x^n`. -/
def spow (x : α) : Nat → α
  | 0 => ofRat 1
  | n + 1 => spow x n * x

/-- The value of a file polynomial at `x`. -/
def pev (p : SPoly) (x : List α) : α :=
  p.foldl (fun acc ce =>
      acc + ofRat ce.1 * (x.zip ce.2).foldl (fun m xe => m * spow xe.1 xe.2) (ofRat 1)) (ofRat 0)

/-- `(T_n(y), T_{n+1}(y))`, Chebyshev polynomials of the first kind. -/
def chebPair (y : α) : Nat → α × α
  | 0 => (ofRat 1, y)
  | n + 1 => let p := chebPair y n; (p.2, ofRat 2 * y * p.2 - p.1)

/-- The Chebyshev polynomial `T_n(y)` of the first kind. -/
def cheb (y : α) (n : Nat) : α := (chebPair y n).1

/-- The sum of squares `Σ_r w_r · v_rᵗ B v_r · 2^{−P}`, the weights and vectors already
evaluated. -/
def sosVal (den : Rat) (B : Array (Array Int)) (parts : List (α × List α)) : α :=
  parts.foldl (fun acc wv =>
    let v := wv.2.toArray
    let q := (List.range v.size).foldl (fun s i =>
      (List.range v.size).foldl (fun s2 j =>
        s2 + v.getD i (ofRat 0) * ofRat (symEntry B i j : Rat) * v.getD j (ofRat 0)) s) (ofRat 0)
    acc + wv.1 * q) (ofRat 0) * ofRat den

/-- The sum of the multiplier sums of squares of family `k` at the point `x`. -/
def sosFam (p : Prog) (c : Cert) (k : Nat) (x : List α) : α :=
  (p.mults.filter (·.fam = k)).foldl (fun acc m =>
    acc + sosVal c.den (c.block m.name)
        (m.parts.map fun wv => (pev wv.1 x, wv.2.map fun v => pev v x))) (ofRat 0)

/-- The sum of squares on pairs on the cell `ci` at `x`, from the blocks `pair ci 1` and
`pair ci 2`. -/
def sosPair (c : Cert) (ci : Nat) (x : α) : α :=
  let lu := c.cells.getD (ci - 1) (0, 1)
  let l := lu.1
  let u := lu.2
  let z := ofRat (2 / (u - l)) * x - ofRat ((l + u) / (u - l))
  sosVal c.den (c.block s!"pair {ci} 1") [(ofRat 1, (List.range 9).map fun m => cheb z m)] +
    sosVal c.den (c.block s!"pair {ci} 2") [((x - ofRat l) * (ofRat u - x),
        (List.range 8).map fun m => cheb z m)]

/-- The affine map `y_a(x) = (2x + 1 − a)/(1 + a)`, `a = 1003/2000`, onto `[−1, 1]`. -/
def ya (x : α) : α := ofRat (2 / (1 + 1003/2000)) * x + ofRat ((1 - 1003/2000) / (1 + 1003/2000))

/-- The column `G(x) = Σ_{j=9}^{16} idg_j T_j(y_a(x))`. -/
def gIdg (c : Cert) (x : α) : α :=
  (List.range 8).foldl (fun acc i =>
    acc + ofRat ((c.freeZ s!"idg_{i + 9}" : Rat) * c.den) * cheb (ya x) (i + 9)) (ofRat 0)

/-- The tuple `(i, j, k)` of a name `id4_i_j_k`. -/
def id4Tup (nm : String) : Option (Nat × Nat × Nat) :=
  if nm.startsWith "id4_" then
    match (nm.drop 4).toString.splitOn "_" with
    | [a, b, d] => do pure (← a.toNat?, ← b.toNat?, ← d.toNat?)
    | _ => none
  else none

/-- The column
`h₃(z₁, z₂, z₃) = Σ_t id4_t Σ_{σ ∈ S₃} T_{t_σ(1)}(y_a z₁) T_{t_σ(2)}(y_a z₂) T_{t_σ(3)}(y_a z₃)`. -/
def h3 (c : Cert) (z1 z2 z3 : α) : α :=
  c.free.foldl (fun acc f =>
    match id4Tup f.1 with
    | some (i, j, k) =>
      let T := fun (n : Nat) (z : α) => cheb (ya z) n
      acc + ofRat ((f.2 : Rat) * c.den) *
        (T i z1 * T j z2 * T k z3 + T i z1 * T k z2 * T j z3 + T j z1 * T i z2 * T k z3 +
         T j z1 * T k z2 * T i z3 + T k z1 * T i z2 * T j z3 + T k z1 * T j z2 * T i z3)
    | none => acc) (ofRat 0)

/-- The polynomial `p̃(t) = T₅((2t + 1 − β)/(1 + β))²`, `β = 241/441`, of the column `Ω`. -/
def pW (t : α) : α :=
  let xx := ofRat (2 / (1 + 241/441)) * t + ofRat ((1 - 241/441) / (1 + 241/441))
  let t5 := ((ofRat 16 * xx * xx - ofRat 20) * xx * xx + ofRat 5) * xx
  t5 * t5

/-- The multiplier `λ_Ω = −wrow · 2^{−P}` of the column `Ω`. -/
def Cert.lamW (c : Cert) : Rat := -((c.freeZ "wrow" : Rat) * c.den)

end D4Packing.Capture.Files
