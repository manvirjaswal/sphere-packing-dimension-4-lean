/-
Copyright (c) 2024 Sidharth Hariharan. All rights reserved.
Copyright (c) 2025 Bhavik Mehta. All rights reserved.
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal, Sidharth Hariharan, Gareth Ma, Bhavik Mehta
-/
module

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.Tactic
public import D4Packing.StatementData.Zonal
public import D4Packing.StatementData.BridgeBoxes
public import D4Packing.StatementData.PairSlices
public import D4Packing.StatementData.Capture
public import D4Packing.StatementData.SliceFiles

@[expose] public section


/-!
# Statements of the sphere packing bounds in dimension four

The declarations below are from the Lean companion to M. Jaswal,
*The sphere packing problem in dimension 4* (doi:10.5281/zenodo.25255648),
under the Apache License, Version 2.0. The packing and density definitions
are from Sphere-Packing-Lean, commit 9cc76ab7daf2fb673bdd8b27802f570042aaa890,
`SpherePacking/Basic/SpherePacking.lean` and `SpherePacking/Basic/E8.lean`.
-/

set_option maxRecDepth 4096

/-! ## Names of the class A linear forms -/

section

namespace D4Packing.Capture.Files

/-- The names of the linear forms `F_k` of the class A identities (Section D.6). -/
inductive FName
  /-- `318/625 − ⟨w_i, w_j⟩`, for adjacent labels `i`, `j`. -/
  | cap (i j : Fin 24)
  /-- The partner form `D − ½(α_j + α_{j'}) − 𝓔_{jj'}` of the opposite labels `j`, `j'`, for a
  parameter `D ≥ min{ρ², 2ᾱ}` of the identity. -/
  | defect (j : Fin 24)
  /-- `α_{i₀} − α_j`, for the index `i₀` of largest `α`. -/
  | amax (j : Fin 24)
  /-- `α_i + α_j + 2𝓔_ij = |e_i + e_j|²`. -/
  | sum (i j : Fin 24)
  /-- `α_i + α_j − 2𝓔_ij = |e_i − e_j|²`. -/
  | diff (i j : Fin 24)
  /-- The constant `1`. -/
  | one
  /-- `ᾱ − α_{i₀}`, on a cell `α̲ ≤ α_{i₀} ≤ ᾱ`. -/
  | a_hi
  /-- `α_{i₀} − α̲`, on a cell `α̲ ≤ α_{i₀} ≤ ᾱ`. -/
  | a_lo
  /-- `t − t_lo`, a lower bound on `t`. -/
  | t_lo
  /-- `ρ² − t`, an upper bound on `t`. -/
  | t_hi
  /-- `24α_{i₀} − t`. -/
  | t24
  /-- `S − Σ (1 + ⟨w_i, w_{i'}⟩)`, the sum over the twelve opposite pairs, for a parameter `S ≥ ρ²`
  of the identity. -/
  | sigma
  deriving DecidableEq, Repr

/-- Defines a value by cases on the named form of a class A certificate. -/
add_decl_doc FName.casesOn

end D4Packing.Capture.Files

end

/-! ## D4Packing.Capture.LowRange -/

section

open scoped RealInnerProductSpace
open Finset

namespace D4Packing.Capture.Files


/-- The side condition under which a named form is nonnegative: adjacency of the labels for `cap`,
and the bounds `D ≥ min{ρ², 2ᾱ}` and `S ≥ ρ²` on the constants of the partner forms and of the sum
form. -/
def NameOK (P : RowP) : FName → Prop
  | .cap i j => ∑ k, ckI i k * ckI j k = 2
  | .defect _ => min (P.rho ^ 2) (2 * P.a_hi) ≤ P.defect_max
  | .sigma => P.rho ^ 2 ≤ P.sigma_max
  | _ => True

end D4Packing.Capture.Files

end

/-! ## D4Packing.Capture.MidRange -/

section

open scoped RealInnerProductSpace
open Finset

namespace D4Packing.Capture.Files

/-- Adjacency of two roots: inner product `1/2`. -/
def Adj (i j : Fin 24) : Prop := ∑ k, ckI i k * ckI j k = 2

/-- Adjacency of two roots is decidable. -/
instance (i j : Fin 24) : Decidable (Adj i j) := by unfold Adj; infer_instance

/-- The names of the forms of a class B certificate. -/
inductive BForm
  /-- `t − T₀`. -/
  | a
  /-- `T₁ − t`. -/
  | b
  /-- The mean `c̄` of the 96 forms `c_ij` on adjacent roots. -/
  | cbar
  /-- `c_ij`, for adjacent roots `i`, `j`. -/
  | cap (i j : Fin 24)

/-- Defines a value by cases on the form of a class B certificate. -/
add_decl_doc BForm.casesOn

end D4Packing.Capture.Files

end

/-! ## D4Packing.Capture.MidRangeFileDecode -/

section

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

end

/-! ## D4Packing.SliceKernel.Model -/

section

namespace D4Packing.SliceKernel
open Finset MvPolynomial

noncomputable section

/-- An index tuple `(i, j, k)` of [dLLdMK24, §2.3]. -/
structure Tup where
  /-- The first index of the triple `(i, j, k)`. -/
  i : ℕ
  /-- The second index of the triple `(i, j, k)`. -/
  j : ℕ
  /-- The third index of the triple `(i, j, k)`. -/
  k : ℕ

end

end D4Packing.SliceKernel

end

/-! ## D4Packing.SliceKernel.Certificates.Zonal -/

section

namespace D4Packing.SlicePolynomials
open D4Packing.SliceKernel MvPolynomial

/-- The kernel signatures `λ = (λ₁, λ₂)`: `λ₁ ≥ λ₂ ≥ 0`, `λ₁ + λ₂ ≤ 14`, except `λ₁ = λ₂` odd;
increasing. -/
def lamList : List (ℕ × ℕ) :=
  (List.range 15).flatMap fun l1 =>
    ((List.range (l1 + 1)).filter fun l2 => decide (l1 + l2 ≤ 14) && !(l1 == l2 && l1 % 2 == 1)).map
      fun l2 => (l1, l2)

/-- The allowed `w` of a signature: `0 ≤ w ≤ λ₁ − λ₂` with `λ₂ + w` even. -/
def allowedW (l1 l2 : ℕ) : List ℕ := (List.range (l1 - l2 + 1)).filter fun w => (l2 + w) % 2 == 0

/-- The index tuples of a signature, in row order: `(0,0,0)` if `λ = (0,0)`; `(1,0,0)` if `λ₂ = 0`;
`(2, j, w)` for `j = 0..⌊(16 − λ₁ − λ₂)/2⌋` and allowed `w`, `j` outer. -/
def tupsRule (l1 l2 : ℕ) : List (ℕ × ℕ × ℕ) :=
  (if l1 = 0 ∧ l2 = 0 then [(0, 0, 0)] else []) ++ (if l2 = 0 then [(1, 0, 0)] else []) ++
    (List.range ((16 - l1 - l2) / 2 + 1)).flatMap fun j => (allowedW l1 l2).map fun w => (2, j, w)

/-- The deposit's polynomial of the key `(λ₁, λ₂, w₁, w₂)` (the empty list for a key not in the
table). -/
def zonalOf (l1 l2 k1 k2 : ℕ) : List Mono :=
  ((zonalTable.find? fun e => e.1 == (l1, l2, k1, k2)).map Prod.snd).getD []

end D4Packing.SlicePolynomials

end

/-! ## D4Packing.SliceKernel.Certificates.Replaced -/

section

namespace D4Packing.SlicePolynomials
open Finset D4Packing.SliceKernel

noncomputable section

/-- The index tuples of the trivial block, in row order: `(0,0,0)`, `(1,0,0)`, then `(2, j, 0)` for
`j = 0, …, 8`. -/
def tup0 (t : Fin 11) : Tup :=
  if t.val = 0 then ⟨0, 0, 0⟩ else if t.val = 1 then ⟨1, 0, 0⟩ else ⟨2, t.val - 2, 0⟩

end

end D4Packing.SlicePolynomials

end

/-! ## D4Packing.SliceKernel.Certificates.Rule -/

section

namespace D4Packing.SlicePolynomials
open D4Packing.SliceKernel

noncomputable section

/-- A set of at most two of the points `1, …, k`, with its points listed. -/
inductive LS (k : ℕ) : Type
  | empty : LS k
  | single : Fin k → LS k
  | pair : Fin k → Fin k → LS k

/-- Defines a value by cases on the size of a labeled set. -/
add_decl_doc LS.casesOn

/-- The size of a labeled set. -/
def LS.card {k : ℕ} : LS k → ℕ
  | .empty => 0
  | .single _ => 1
  | .pair _ _ => 2

/-- The kernel signatures other than `(0,0)`. -/
def lamS : Finset (ℕ × ℕ) := lamList.toFinset.erase (0, 0)

/-- The number of index tuples of a signature. -/
abbrev lenL (l : ℕ × ℕ) : ℕ := (tupsRule l.1 l.2).length

/-- The index tuple in row `r` of the block of signature `l`. -/
def tupL (l : ℕ × ℕ) (r : Fin (lenL l)) : Tup :=
  ⟨((tupsRule l.1 l.2).get r).1, ((tupsRule l.1 l.2).get r).2.1, ((tupsRule l.1 l.2).get r).2.2⟩

end

end D4Packing.SlicePolynomials

end

/-! ## D4Packing.Capture.Decode -/

section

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

/-- A type with `+`, `−`, `×` and the rationals. -/
class SA (α : Type) extends Add α, Mul α, Sub α where
  /-- The rationals in the type. -/
  ofRat : Rat → α

/-- The addition operation on certificate coefficients. -/
add_decl_doc SA.toAdd
/-- The multiplication operation on certificate coefficients. -/
add_decl_doc SA.toMul
/-- The subtraction operation on certificate coefficients. -/
add_decl_doc SA.toSub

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

end

/-! ## D4Packing.Capture.RuleGeneric -/

section

open D4Packing.SlicePolynomials D4Packing.SliceKernel

namespace D4Packing.Capture.Files

section Generic

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- `ruleMono` over `R`. -/
def ruleMonoG (l1 l2 k1 k2 : ℕ) (σ ν : Fin 4 → R) (m : Mono) : R :=
  algebraMap ℚ R m.1 * σ 0 ^ m.2.1 * σ 1 ^ m.2.2.1 * σ 2 ^ m.2.2.2.1 * σ 3 ^ m.2.2.2.2 *
    ν 0 ^ ((l1 - k1 - m.2.1 - m.2.2.2.1) / 2) * ν 1 ^ ((l2 + k1 - m.2.2.1 - m.2.2.2.2) / 2) *
    ν 2 ^ ((l1 - k2 - m.2.1 - m.2.2.1) / 2) * ν 3 ^ ((l2 + k2 - m.2.2.2.1 - m.2.2.2.2) / 2)

/-- `pFile` over `R`. -/
def pFileG (l1 l2 k1 k2 : ℕ) (σ ν : Fin 4 → R) : R :=
  ((zonalOf l1 l2 k1 k2).map (ruleMonoG l1 l2 k1 k2 σ ν)).sum

/-- `sigU` over `R`. -/
def sigUG (u : Fin 6 → R) : Fin 4 → R :=
  ![u 2 + u 3 + u 4 + u 5, u 2 + u 3 - u 4 - u 5, u 2 - u 3 + u 4 - u 5, u 2 - u 3 - u 4 + u 5]

/-- `piU` over `R`. -/
def piUG (u : Fin 6 → R) : Fin 4 → R :=
  ![2 * (1 + u 0), 2 * (1 - u 0), 2 * (1 + u 1), 2 * (1 - u 1)]

/-- `swapU` over `R`. -/
def swapUG (u : Fin 6 → R) : Fin 6 → R := ![u 1, u 0, u 2, u 4, u 3, u 5]

/-- `zRule` over `R`. -/
def zRuleG (l1 l2 w1 w2 : ℕ) (u : Fin 6 → R) : R :=
  if w2 ≤ w1 then pFileG l1 l2 w1 w2 (sigUG u) (piUG u)
  else pFileG l1 l2 w2 w1 (sigUG (swapUG u)) (piUG (swapUG u))

/-- `uRule` over `R`. -/
def uRuleG {k : ℕ} (g : Fin k → Fin k → R) : LS k → LS k → Fin 6 → R
  | .empty, .empty => ![1, 1, 1, 1, 1, 1]
  | .empty, .single i => ![1, g i i, 1, 1, 1, 1]
  | .empty, .pair i j => ![1, g i j, 1, 1, 1, 1]
  | .single i, .empty => ![g i i, 1, 1, 1, 1, 1]
  | .pair i j, .empty => ![g i j, 1, 1, 1, 1, 1]
  | .single i, .single i' => ![g i i, g i' i', g i i', g i i', g i i', g i i']
  | .single i, .pair i' j' => ![g i i, g i' j', g i i', g i j', g i i', g i j']
  | .pair i j, .single i' => ![g i j, g i' i', g i i', g i i', g j i', g j i']
  | .pair i j, .pair i' j' => ![g i j, g i' j', g i i', g i j', g j i', g j j']

/-- `ruleEntry` over `R`. -/
def ruleEntryG {k : ℕ} (g : Fin k → Fin k → R) (l1 l2 : ℕ) (t t' : Tup) (J1 J2 : LS k) : R :=
  if t.i = J1.card ∧ t'.i = J2.card then
    uRuleG g J1 J2 0 ^ t.j * uRuleG g J1 J2 1 ^ t'.j * zRuleG l1 l2 t.k t'.k (uRuleG g J1 J2)
  else 0

end Generic

/-- The numbers of a level-two certificate, rational. -/
structure QBlocks where
  /-- The kernel block `irrep λ` for `λ ≠ (0, 0)`. -/
  blk : (l : ℕ × ℕ) → Fin (lenL l) → Fin (lenL l) → ℚ
  /-- The reduced trivial block `D̂`. -/
  Dh : Fin 10 → Fin 10 → ℚ
  /-- The free vector `b`. -/
  b : Fin 11 → ℚ

/-- `padD` with rational entries: `0 ⊕ D̂`. -/
def padDQ (Dh : Fin 10 → Fin 10 → ℚ) (t t' : Fin 11) : ℚ :=
  Fin.cases 0 (fun i => Fin.cases 0 (fun j => Dh i j) t') t

/-- `vN` with rational entries: `v_N = −N e_{(0,0,0)} + e_{(1,0,0)}`. -/
def vNQ (N : ℕ) (t : Fin 11) : ℚ := if t.val = 0 then -(N : ℚ) else if t.val = 1 then 1 else 0

/-- `replBlock` with rational entries: the trivial block `0 ⊕ D̂ + v_N bᵗ + b v_Nᵗ`. -/
def replBlockQ (N : ℕ) (Dh : Fin 10 → Fin 10 → ℚ) (b : Fin 11 → ℚ) (t t' : Fin 11) : ℚ :=
  padDQ Dh t t' + vNQ N t * b t' + b t * vNQ N t'

section Generic2

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- `ruleK` over `R`. -/
def ruleKG (D : QBlocks) {k : ℕ} (g : Fin k → Fin k → R) (J1 J2 : LS k) : R :=
  ∑ l ∈ lamS, ∑ r, ∑ c,
    algebraMap ℚ R (D.blk l r c) * ruleEntryG g l.1 l.2 (tupL l r) (tupL l c) J1 J2
    + ∑ t, ∑ t', algebraMap ℚ R (replBlockQ 24 D.Dh D.b t t') * ruleEntryG g 0 0 (tup0 t)
        (tup0 t') J1 J2

/-- `ruleA2_1` over `R`. -/
def ruleA2_1G (D : QBlocks) (g : Fin 1 → Fin 1 → R) : R :=
  2 * ruleKG D g .empty (.single 0) + ruleKG D g (.single 0) (.single 0)

/-- `ruleA2_2` over `R`. -/
def ruleA2_2G (D : QBlocks) (g : Fin 2 → Fin 2 → R) : R :=
  2 * ruleKG D g .empty (.pair 0 1) + 2 * ruleKG D g (.single 0) (.single 1)
    + 2 * ruleKG D g (.single 0) (.pair 0 1) + 2 * ruleKG D g (.single 1) (.pair 0 1)
    + ruleKG D g (.pair 0 1) (.pair 0 1)

/-- `ruleA2_3` over `R`. -/
def ruleA2_3G (D : QBlocks) (g : Fin 3 → Fin 3 → R) : R :=
  2 * ruleKG D g (.single 0) (.pair 1 2) + 2 * ruleKG D g (.single 1) (.pair 0 2)
    + 2 * ruleKG D g (.single 2) (.pair 0 1) + 2 * ruleKG D g (.pair 0 1) (.pair 0 2)
    + 2 * ruleKG D g (.pair 0 1) (.pair 1 2) + 2 * ruleKG D g (.pair 0 2) (.pair 1 2)

/-- `ruleA2_4` over `R`. -/
def ruleA2_4G (D : QBlocks) (g : Fin 4 → Fin 4 → R) : R :=
  2 * ruleKG D g (.pair 0 1) (.pair 2 3) + 2 * ruleKG D g (.pair 0 2) (.pair 1 3)
    + 2 * ruleKG D g (.pair 0 3) (.pair 1 2)

/-- `gram1` over `R`. -/
def gram1G : Fin 1 → Fin 1 → R := fun _ _ => 1
/-- `gram2` over `R`. -/
def gram2G (x : R) : Fin 2 → Fin 2 → R := ![![1, x], ![x, 1]]
/-- `gram3` over `R`. -/
def gram3G (x1 x2 x3 : R) : Fin 3 → Fin 3 → R := ![![1, x1, x2], ![x1, 1, x3], ![x2, x3, 1]]
/-- `gram4` over `R`. -/
def gram4G (x1 x2 x3 x4 x5 x6 : R) : Fin 4 → Fin 4 → R :=
  ![![1, x1, x2, x3], ![x1, 1, x4, x5], ![x2, x4, 1, x6], ![x3, x5, x6, 1]]

end Generic2

/-- The numbers of a decoded certificate, rational, each entry times `2^{−P}`. -/
def Cert.toQ (c : Cert) : QBlocks where
  blk l r col := (symEntry (c.block s!"irrep {l.1} {l.2}") r.val col.val : ℚ) * c.den
  Dh i j := (symEntry (c.block "irrep 0 0") i.val j.val : ℚ) * c.den
  b t := (c.freeZ s!"b_{t.val + 1}" : ℚ) * c.den

end D4Packing.Capture.Files

end

/-! ## D4Packing.Capture.MidRangeAlgebra -/

section

open scoped RealInnerProductSpace
open Finset

namespace D4Packing.Capture.Files

/-- A point of the class B coordinates over `R`. -/
structure XBG (R : Type*) where
  /-- The normal coordinates `n_i`. -/
  n : Fin 24 → R
  /-- The tangential coordinates `τ_{i,a}`. -/
  τ : Fin 24 → Fin 3 → R

section Gen
variable {R : Type*} [CommRing R] [Algebra ℚ R]
local notation "q" => algebraMap ℚ R

/-- The coordinates of `w_i = u_i + e_i`. -/
def wG (x : XBG R) (i : Fin 24) (k : Fin 4) : R :=
  q ((ckI i k : ℚ) / 2) + x.n i * q ((ckI i k : ℚ) / 2) + ∑ a, x.τ i a * q ((frIB i a k : ℚ) / 2)

/-- `capB` over `R`. -/
def capBG (x : XBG R) (i j : Fin 24) : R := q (318 / 625) - ∑ k, wG x i k * wG x j k

/-- `tB` over `R`. -/
def tBG (x : XBG R) : R := q (-2) * ∑ i, x.n i

/-- `bval` over `R`. -/
def bvalG (T0 T1 : ℚ) (x : XBG R) : BForm → R
  | .a => tBG x - q T0
  | .b => q T1 - tBG x
  | .cbar => q (1 / 96) * ∑ i, ∑ j, if i < j ∧ Adj i j then capBG x i j else 0
  | .cap i j => capBG x i j

/-- `xFree` over `R`. -/
def xFreeG (x : XBG R) (v : Nat) : R :=
  if h : v < 24 then x.n ⟨v, h⟩ else
  match freeTau[v - 24]? with
  | some (i, a) => x.τ (Fin.ofNat 24 i) (Fin.ofNat 3 a)
  | none => 0

/-- `mB` over `R`. -/
def mBG (x : XBG R) (a : Nat) : R :=
  if a = 0 then 1 else if a ≤ 90 then xFreeG x (a - 1) else
  match pairs2[a - 91]? with
  | some (v, w) => xFreeG x v * xFreeG x w
  | none => 0

/-- `yB` over `R`. -/
def yBG (x : XBG R) (v : Nat) : R := if v = 0 then 1 else xFreeG x (v - 1)

/-- `gram91` over `R`. -/
def gram91G (V : Nat → Nat → Int) (x : XBG R) : R :=
  ∑ k ∈ range 91, (∑ v ∈ range 91, q (V v k : ℚ) * yBG x v) ^ 2

/-- The weight terms of the file, rational. -/
def wtsQ (d : BFile) : List (Fin 24 × Fin 24 × Fin 24 × Fin 24 × ℚ) :=
  (List.range 96).flatMap fun p => (List.range 96).map fun r =>
    let ep := edgesB.getD p (0, 0); let eq := edgesB.getD r (0, 0)
    (Fin.ofNat 24 ep.1, Fin.ofNat 24 ep.2, Fin.ofNat 24 eq.1, Fin.ofNat 24 eq.2,
        (d.w p r : ℚ) * pow2neg d.Wexp)

/-- The products of two forms in the file, rational. -/
def prodsQ (d : BFile) : List (BForm × BForm × ℚ) :=
  [(.b, .a, (d.zz 0 : ℚ) * pow2neg d.zexp), (.a, .cbar, (d.zz 1 : ℚ) * pow2neg d.zexp),
    (.b, .cbar, (d.zz 2 : ℚ) * pow2neg d.zexp)]

/-- The sum of squares `mᵗFFᵗm / 4^{F_exp}` over `R`. -/
def SG (d : BFile) (x : XBG R) : R :=
  (∑ k ∈ range 4162, (∑ a ∈ range 4162, q (d.f a k : ℚ) * mBG x a) ^ 2) * q (pow2neg (2 * d.Fexp))

/-- The Gram terms over `R`, each with the form that multiplies it. -/
def gramsG (d : BFile) (x : XBG R) : List (BForm × R) :=
  [(.a, gram91G d.va x * q (pow2neg (2 * d.Vaexp))),
      (.b, gram91G d.vb x * q (pow2neg (2 * d.Vbexp)))]

/-- The sum `𝓠` of the certificate over `R`. -/
def PhiG (T0 T1 : ℚ) (d : BFile) (x : XBG R) : R :=
  SG d x + ((gramsG d x).map fun g => bvalG T0 T1 x g.1 * g.2).sum +
  ((wtsQ d).map fun w => q w.2.2.2.2 * (capBG x w.1 w.2.1 * capBG x w.2.2.1 w.2.2.2.1)).sum +
  ((prodsQ d).map fun p => q p.2.2 * (bvalG T0 T1 x p.1 * bvalG T0 T1 x p.2.1)).sum

/-- The polynomials `n_i² + 2n_i + |τ_i|²` of the variety `V`. -/
def gV (x : XBG R) (i : Fin 24) : R := x.n i ^ 2 + q 2 * x.n i + ∑ a, x.τ i a ^ 2

end Gen

end D4Packing.Capture.Files

end

/-! ## Decoding the class A certificate files -/

section

open Lean

namespace D4Packing.Capture.Files

/-- The parameters of a class A identity, as rationals. -/
structure RowPQ where
  /-- The radius `ρ`. -/
  rho : Rat
  /-- The lower end `α̲` of the cell. -/
  a_lo : Rat
  /-- The upper end `ᾱ` of the cell. -/
  a_hi : Rat
  /-- The lower bound on `t`. -/
  t_lo : Rat
  /-- The constant `D` of the partner forms. -/
  defect_max : Rat
  /-- The upper bound `S` on the sum over the opposite pairs. -/
  sigma_max : Rat
  /-- The constant `γ`. -/
  gamma : Rat
  /-- The shift `ŝ`. -/
  s : Rat
  deriving DecidableEq

/-- The terms of a class A identity, expanded over the orbits, with rational coefficients. -/
structure RowDataQ where
  /-- The products of forms `(A, B, M)`. -/
  prods : List (FName × FName × Rat)
  /-- The terms `(A, p, Z)`. -/
  zs : List (FName × (Fin 24 → Fin 24) × (Fin 24 → Fin 24 → Rat))
  /-- The Cauchy–Schwarz terms `(i, j, w)`. -/
  cs : List (Fin 24 × Fin 24 × Rat)
  /-- The multiples `(i, j, μ)` of the relations. -/
  links : List (Fin 24 × Fin 24 × Rat)

end D4Packing.Capture.Files

end

/-! ## D4Packing.Capture.LowRangeFile -/

section

namespace D4Packing.Capture.Files

/-- The parameters of a class A identity, cast from `ℚ` to `ℝ`. -/
noncomputable def RowPQ.toReal (q : RowPQ) : RowP :=
  { rho := q.rho, a_lo := q.a_lo, a_hi := q.a_hi, t_lo := q.t_lo, defect_max := q.defect_max,
    sigma_max := q.sigma_max, gamma := q.gamma, s := q.s }

end D4Packing.Capture.Files

end

/-! ## D4Packing.Capture.CoeffTests -/

section

open Finset Matrix

namespace D4Packing.Capture.Files

/-- The off-diagonal absolute row sum. -/
def offAbs {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [Ring R] [LinearOrder R]
    [IsOrderedRing R] (D : Matrix (ι) (ι) R)
    (i : ι) : R :=
  ∑ j, if j = i then 0 else |D i j|

/-- The test of positive definiteness of Section D.6: an integer lower-triangular matrix `U` with
nonzero diagonal for which `UMUᵗ` is strictly diagonally dominant with positive diagonal. -/
def DomTest {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) : Prop :=
  ∃ U : Matrix (Fin n) (Fin n) ℤ, (∀ i j, i < j → U i j = 0) ∧ (∀ i, U i i ≠ 0) ∧
    ∀ i, offAbs (U.map (Int.cast : ℤ → ℚ) * M * (U.map (Int.cast : ℤ → ℚ))ᵀ) i <
      (U.map (Int.cast : ℤ → ℚ) * M * (U.map (Int.cast : ℤ → ℚ))ᵀ) i i

end D4Packing.Capture.Files

end

/-! ## D4Packing.Capture.LowRangeAlgebra -/

section

open scoped RealInnerProductSpace
open Finset

namespace D4Packing.Capture.Files

/-- The inner product `⟨f_{j,a}, u_k⟩`, a rational number. -/
def fuQ (j : Fin 24) (a : Fin 3) (k : Fin 24) : ℚ := ((∑ m, frI j a m * ckI k m : ℤ) : ℚ) / 4
/-- The inner product `⟨f_{i,a}, f_{j,b}⟩`, a rational number. -/
def ffQ (i : Fin 24) (a : Fin 3) (j : Fin 24) (b : Fin 3) : ℚ :=
    ((∑ m, frI i a m * frI j b m : ℤ) : ℚ) / 4
/-- The inner product `⟨u_i, u_j⟩`, a rational number. -/
def uuQ (i j : Fin 24) : ℚ := ((∑ m, ckI i m * ckI j m : ℤ) : ℚ) / 4

/-- A point `y = (1, c, α, X)` of the coordinates of the class A identities over `R`. -/
structure YG (R : Type*) where
  /-- The frame coordinates `c_{r,a}`. -/
  c : Fin 24 → Fin 3 → R
  /-- The squared displacements `α_r`. -/
  al : Fin 24 → R
  /-- The inner products `X_rs`, used for `r < s`. -/
  X : Fin 24 → Fin 24 → R

section Gen
variable {R : Type*} [CommRing R] [Algebra ℚ R]

local notation "q" => algebraMap ℚ R

/-- `Xv` over `R`. -/
def XvG (y : YG R) (i j : Fin 24) : R :=
    if i = j then y.al i else if i < j then y.X i j else y.X j i

/-- `utau` over `R`. -/
def utauG (y : YG R) (k j : Fin 24) : R := ∑ a, q (fuQ j a k) * y.c j a

/-- `T` over `R`. -/
def TG (y : YG R) : R := ∑ i, y.al i

/-- `pairSum` over `R`. -/
def pairSumG (y : YG R) : R :=
  ∑ i, if i < partnerT i then q (1 / 2) * y.al i + q (1 / 2) * y.al (partnerT i) +
      XvG y i (partnerT i) else 0

/-- `fval` over `R`. -/
def fvalG (P : RowPQ) (y : YG R) : FName → R
  | .cap i j => q (318 / 625 - 1 / 2) - utauG y i j - utauG y j i + q (1 / 4) * y.al i +
      q (1 / 4) * y.al j - XvG y i j
  | .defect j => q P.defect_max - q (1 / 2) * y.al j - q (1 / 2) * y.al (partnerT j) -
      XvG y j (partnerT j)
  | .amax j => y.al 0 - y.al j
  | .sum i j => y.al i + y.al j + q 2 * XvG y i j
  | .diff i j => y.al i + y.al j - q 2 * XvG y i j
  | .one => 1
  | .a_hi => q P.a_hi - y.al 0
  | .a_lo => y.al 0 - q P.a_lo
  | .t_lo => TG y - q P.t_lo
  | .t_hi => q (P.rho ^ 2) - TG y
  | .t24 => q 24 * y.al 0 - TG y
  | .sigma => q P.sigma_max - pairSumG y

/-- `link` over `R`. -/
def linkG (y : YG R) (i j : Fin 24) : R :=
  if i = j then y.al i - q (1 / 4) * y.al i ^ 2 - ∑ a, y.c i a ^ 2
  else XvG y i j - (∑ a, ∑ b, q (ffQ i a j b) * (y.c i a * y.c j b)) +
    q (1 / 2) * y.al j * utauG y j i + q (1 / 2) * y.al i * utauG y i j -
    q (uuQ i j / 4) * (y.al i * y.al j)

/-- `G` over `R`. -/
def GG (y : YG R) : R :=
  1 + ∑ r, ∑ a, y.c r a ^ 2 + ∑ r, y.al r ^ 2 + ∑ i, ∑ j, if i < j then y.X i j ^ 2 else 0

/-- `zval` over `R`, for a rational matrix `Z`. -/
def zvalG (y : YG R) (p : Fin 24 → Fin 24) (Z : Fin 24 → Fin 24 → ℚ) : R :=
  ∑ i, ∑ j, q (Z i j) * XvG y (p i) (p j)

/-- `Qd` over `R`, for rational parameters and coefficients. -/
def QdG (P : RowPQ) (D : RowDataQ) (y : YG R) : R :=
  (D.prods.map fun x => q x.2.2 * (fvalG P y x.1 * fvalG P y x.2.1)).sum +
  (D.zs.map fun z => fvalG P y z.1 * zvalG y z.2.1 z.2.2).sum +
  (D.cs.map fun w => q w.2.2 * (y.al w.1 * y.al w.2.1 - XvG y w.1 w.2.1 ^ 2)).sum +
  (D.links.map fun l => q l.2.2 * linkG y l.1 l.2.1).sum

/-- `γ − t + ŝG − Q`, which the identity of a class A certificate shows to be nonnegative at every
stationary point. -/
def RG (P : RowPQ) (D : RowDataQ) (y : YG R) : R := q P.gamma - TG y + q P.s * GG y - QdG P D y

end Gen

end D4Packing.Capture.Files

end

/-! ## D4Packing.Capture.LowRangeCoeffs -/

section

open scoped RealInnerProductSpace
open Finset MvPolynomial Matrix

namespace D4Packing.Capture.Files

/-- The index set of the coordinates `X_ij`, `i < j`. -/
abbrev Pr := {p : Fin 24 × Fin 24 // p.1 < p.2}

/-- The variables of the reduced coordinate space: `c′` (66), `α` (24), `X_{i<j}` (276). -/
abbrev Var := Fin 66 ⊕ Fin 24 ⊕ Pr

/-- The entries `⟨f_{r,a}, Ω_kl u_r⟩` of the stationarity equations. -/
def omQ (k l : Fin 4) (r : Fin 24) (a : Fin 3) : ℚ :=
    ((frI r a k * ckI r l - frI r a l * ckI r k : ℤ) : ℚ) / 4

/-- The stationarity matrix `S`, with rows indexed by `(k, l)`, zero unless `k < l`. -/
def Smat : Matrix (Fin 4 × Fin 4) (Fin 24 × Fin 3) ℚ :=
    fun kl ra => if kl.1 < kl.2 then omQ kl.1 kl.2 ra.1 ra.2 else 0

/-- The point `y = (B c′, α, X)` with polynomial coordinates. -/
noncomputable def yPoly (B : Matrix (Fin 24 × Fin 3) (Fin 66) ℚ) : YG (MvPolynomial Var ℚ) where
  c j a := ∑ f, C (B (j, a) f) * X (Sum.inl f)
  al r := X (Sum.inr (Sum.inl r))
  X i j := if h : i < j then X (Sum.inr (Sum.inr ⟨(i, j), h⟩)) else 0

/-- The vector `z = (1, c′, α, X)` of polynomial coordinates. -/
noncomputable def zP : Option Var → MvPolynomial Var ℚ
  | none => 1
  | some v => X v

/-- The main condition of `CheckAC`: the stationarity equations are solved as `c = Bc′`, and
`γ − t + ŝG − Q` at `y = (Bc′, α, X)` is `zᵗAz` with `A − κLLᵗ` weakly diagonally dominant. -/
def TestE (P : RowPQ) (D : RowDataQ) : Prop :=
  ∃ (B : Matrix (Fin 24 × Fin 3) (Fin 66) ℚ) (E : Matrix (Fin 66) (Fin 24 × Fin 3) ℚ)
    (M : Matrix (Fin 24 × Fin 3) (Fin 4 × Fin 4) ℚ), 1 - B * E = M * Smat ∧
  ∃ A : Matrix (Option Var) (Option Var) ℚ, (∀ a b, A a b = A b a) ∧
    RG P D (yPoly B) = ∑ a, ∑ b, C (A a b) * zP a * zP b ∧
  ∃ (L : Matrix (Option Var) (Option Var) ℤ) (Pexp : ℤ),
    ∀ i,
      offAbs (A - (4 : ℚ) ^ (-Pexp) • (L.map (Int.cast : ℤ → ℚ) * (L.map (Int.cast : ℤ → ℚ))ᵀ)) i ≤
      (A - (4 : ℚ) ^ (-Pexp) • (L.map (Int.cast : ℤ → ℚ) * (L.map (Int.cast : ℤ → ℚ))ᵀ)) i i

/-- The check of a class A identity on its rational parameters `P` and coefficients `D`. -/
structure CheckAC (P : RowPQ) (D : RowDataQ) : Prop where
  /-- The multipliers of the products of forms are nonnegative. -/
  prods_nn : ∀ x ∈ D.prods, 0 ≤ x.2.2
  /-- The forms in the products satisfy their side conditions. -/
  prods_ok : ∀ x ∈ D.prods, NameOK P.toReal x.1 ∧ NameOK P.toReal x.2.1
  /-- Every `Z̃` is `M·diag(d)·Mᵗ` with `d ≥ 0`. -/
  zs_ldl : ∀ z ∈ D.zs, ∃ (M : Matrix (Fin 24) (Fin 24) ℚ) (d : Fin 24 → ℚ), (∀ k, 0 ≤ d k) ∧
    ∀ i j, z.2.2 i j = ∑ k, M i k * d k * M j k
  /-- The forms multiplying the `Z̃` satisfy their side conditions. -/
  zs_ok : ∀ z ∈ D.zs, NameOK P.toReal z.1
  /-- The weights of the Cauchy–Schwarz terms are nonnegative. -/
  cs_nn : ∀ w ∈ D.cs, 0 ≤ w.2.2
  /-- The identity, with the stationarity equations solved. -/
  testE : TestE P D

end D4Packing.Capture.Files

end

/-! ## D4Packing.Capture.MidRangeCoeffs -/

section

open scoped RealInnerProductSpace
open Finset MvPolynomial Matrix

namespace D4Packing.Capture.Files

/-- The entries `⟨f_{r,a}, Ω_kl u_r⟩` of the stationarity equations in the class B frames. -/
def omQB (k l : Fin 4) (r : Fin 24) (a : Fin 3) : ℚ :=
    ((frIB r a k * ckI r l - frIB r a l * ckI r k : ℤ) : ℚ) / 4

/-- The stationarity matrix `S_B` in the class B frames, with rows indexed by `(k, l)`, zero unless
`k < l`. -/
def SmatB : Matrix (Fin 4 × Fin 4) (Fin 24 × Fin 3) ℚ :=
  fun kl ra => if kl.1 < kl.2 then omQB kl.1 kl.2 ra.1 ra.2 else 0

/-- The variables: the 24 normal coordinates `n` and the 66 free frame coordinates `τ′`. -/
abbrev VarB := Fin 24 ⊕ Fin 66

/-- The point `x = (n, Bτ′)` with polynomial coordinates. -/
noncomputable def xPoly (B : Matrix (Fin 24 × Fin 3) (Fin 66) ℚ) : XBG (MvPolynomial VarB ℚ) where
  n i := X (Sum.inl i)
  τ i a := ∑ f, C (B (i, a) f) * X (Sum.inr f)

/-- The bound `β_{deg a}` for the monomial `m_a`, of degree `0`, `1` or `2`. -/
def betaDeg {R : Type*} (β0 β1 β2 : R) (a : Fin 4162) : R :=
    if a.val = 0 then β0 else if a.val ≤ 90 then β1 else β2

/-- The main condition of `CheckBC`: the stationarity equations are solved as `τ = Bτ′`, the
identity `ν − 𝓠 = mᵗRm` holds modulo the polynomials of `V`, and the weighted row-sum bound excludes
`[T₀, T₁]`. -/
def TestB (T1 : ℚ) (T0 : ℚ) (d : BFile) : Prop :=
  ∃ (B : Matrix (Fin 24 × Fin 3) (Fin 66) ℚ) (E : Matrix (Fin 66) (Fin 24 × Fin 3) ℚ)
    (M : Matrix (Fin 24 × Fin 3) (Fin 4 × Fin 4) ℚ), 1 - B * E = M * SmatB ∧
  ∃ R : Matrix (Fin 4162) (Fin 4162) ℚ, (∀ a b, R a b = R b a) ∧
  ∃ h : Fin 24 → MvPolynomial VarB ℚ,
    C d.nu - PhiG T0 T1 d (xPoly B) =
      ∑ a, ∑ b, C (R a b) * mBG (xPoly B) a.val * mBG (xPoly B) b.val + ∑ i, h i * gV (xPoly B) i ∧
  ∃ (dv : Fin 4162 → ℚ) (β0 β1 β2 : ℚ), (∀ a, 0 < dv a) ∧ 0 ≤ β1 ∧ 0 ≤ β2 ∧
    (∀ a, ∑ b, |R a b| * dv b ≤ betaDeg β0 β1 β2 a * dv a) ∧ d.nu + β0 + β1 * T1 + β2 * T1 ^ 2 < 0

/-- The check of a class B certificate on `[T₀, T₁]` on the data of its file. -/
structure CheckBC (T0 T1 : ℚ) (d : BFile) : Prop where
  /-- The weights `W` are nonnegative. -/
  w_nn : ∀ p < 96, ∀ r < 96, 0 ≤ d.w p r
  /-- The multipliers `z` of the products are nonnegative. -/
  z_nn : ∀ k < 3, 0 ≤ d.zz k
  /-- The identity and the weighted row-sum bound. -/
  test : TestB T1 T0 d

end D4Packing.Capture.Files

end

/-! ## D4Packing.Capture.CaptureData -/

section

namespace D4Packing.Capture.Files

/-- A class A identity of Section D.6 with the real parameters `P` has a rational certificate:
rational parameters equal to `P`, the shift included, and coefficients that pass the check
`CheckAC`. -/
def ARowDataCheck (P : RowP) : Prop :=
  ∃ q d, RowPQ.toReal q = P ∧ CheckAC q d

/-- The rational certificates of the 48 class A identities on cells and of the three along
`ρ = 3/5, 9/20, 3/10`. -/
def CapADataCheck : Prop :=
  (∀ k : Fin 48, ARowDataCheck (cellP k)) ∧
    ARowDataCheck ladder1 ∧ ARowDataCheck ladder2 ∧ ARowDataCheck ladder3

/-- The three class B certificates of Section D.6, on `[49/100, 1521/2500]`, `[1521/2500, 289/400]`
and `[289/400, 3/4]`, each passing the check `CheckBC` of its identity and of the weighted row-sum
bound. -/
def CapBDataCheck : Prop :=
  (∃ d, CheckBC (49 / 100) (1521 / 2500) d) ∧
  (∃ d, CheckBC (1521 / 2500) (289 / 400) d) ∧
  (∃ d, CheckBC (289 / 400) (3 / 4) d)

end D4Packing.Capture.Files

end

/-! ## D4Packing.Capture.Naturality -/

section

namespace D4Packing.Capture.Files

open SA

/-- Polynomials over `ℚ` as scalars of the certificates, with the constants from `ℚ`. -/
noncomputable instance saMv {σ : Type} : SA (MvPolynomial σ ℚ) := ⟨MvPolynomial.C⟩

end D4Packing.Capture.Files

end

/-! ## D4Packing.Capture.Residuals -/

section

namespace D4Packing.Capture.Files

open MvPolynomial SA

/-- `𝓗(t) = (4096/81)[(t+1)(t+½)t(t−½)]²` as a polynomial. -/
noncomputable def hP {σ : Type} (t : MvPolynomial σ ℚ) : MvPolynomial σ ℚ :=
  C (4096 / 81) * ((t + 1) * (t + C (1 / 2)) * t * (t - C (1 / 2))) ^ 2

/-- The residual `r₂` on pairs with the sum of squares of the cell `ci`, in the variable
`x = X 0`. -/
noncomputable def r2P (_p : Prog) (c : Cert) (ci : Nat) : MvPolynomial (Fin 1) ℚ :=
  -(C (c.lo + c.hi) * hP (X 0) - hP (X 0) ^ 2) -
    (ruleA2_2G c.toQ (gram2G (X 0)) + sosPair c ci (X 0) - C 22 * gIdg c (X 0) +
      C c.lamW * ((C 24 + C 2 * X 0) * pW (X 0)))

/-- The affine map `z ↦ ((u − l)z + l + u)/2` of `[−1, 1]` onto the cell `[l, u]`. -/
noncomputable def affP (c : Cert) (ci : Nat) : MvPolynomial (Fin 1) ℚ :=
  C (((c.cells.getD (ci - 1) (0, 1)).2 - (c.cells.getD (ci - 1) (0, 1)).1) / 2) * X 0 +
    C (((c.cells.getD (ci - 1) (0, 1)).1 + (c.cells.getD (ci - 1) (0, 1)).2) / 2)

/-- The residual `r₂` on the cell `ci` in the coordinate `z` of the cell. -/
noncomputable def r2Z (p : Prog) (c : Cert) (ci : Nat) : MvPolynomial (Fin 1) ℚ :=
  bind₁ (fun _ => affP c ci) (r2P p c ci)

/-- The residual `r₃` on triples. -/
noncomputable def r3P (p : Prog) (c : Cert) : MvPolynomial (Fin 3) ℚ :=
  C 2 * (hP (X 0) * hP (X 1) + hP (X 0) * hP (X 2) + hP (X 1) * hP (X 2)) -
    (ruleA2_3G c.toQ (gram3G (X 0) (X 1) (X 2)) + sosFam p c 3 [X 0, X 1, X 2] +
      (gIdg c (X 0) + gIdg c (X 1) + gIdg c (X 2)) - C 21 * h3 c (X 0) (X 1) (X 2) +
      C 2 * C c.lamW * (X 0 * pW (X 1) + X 0 * pW (X 2) + X 1 * pW (X 0) + X 1 * pW (X 2) +
        X 2 * pW (X 0) + X 2 * pW (X 1)))

/-- The residual `r₄` on quadruples. -/
noncomputable def r4P (p : Prog) (c : Cert) : MvPolynomial (Fin 6) ℚ :=
  C 2 * (hP (X 0) * hP (X 5) + hP (X 1) * hP (X 4) + hP (X 2) * hP (X 3)) -
    (ruleA2_4G c.toQ (gram4G (X 0) (X 1) (X 2) (X 3) (X 4) (X 5)) +
      sosFam p c 4 [X 0, X 1, X 2, X 3, X 4, X 5] +
      (h3 c (X 0) (X 1) (X 3) + h3 c (X 0) (X 2) (X 4) + h3 c (X 1) (X 2) (X 5) +
          h3 c (X 3) (X 4) (X 5)) +
      C 2 * C c.lamW * (X 0 * pW (X 5) + X 5 * pW (X 0) + X 1 * pW (X 4) + X 4 * pW (X 1) +
        X 2 * pW (X 3) + X 3 * pW (X 2)))

/-- The sum of the absolute values of the coefficients of a polynomial. -/
noncomputable def l1 {σ : Type} (P : MvPolynomial σ ℚ) : ℚ := ∑ d ∈ P.support, |P.coeff d|

/-- The residual bound `ε̄_2`, the largest over the four cells. -/
noncomputable def eps2 (p : Prog) (c : Cert) : ℚ :=
  max (max (l1 (r2Z p c 1)) (l1 (r2Z p c 2))) (max (l1 (r2Z p c 3)) (l1 (r2Z p c 4)))
/-- The residual bound `ε̄_3`. -/
noncomputable def eps3 (p : Prog) (c : Cert) : ℚ := l1 (r3P p c)
/-- The residual bound `ε̄_4`. -/
noncomputable def eps4 (p : Prog) (c : Cert) : ℚ := l1 (r4P p c)

end D4Packing.Capture.Files

end

/-! ## D4Packing.Capture.SquareSums -/

section

namespace D4Packing.Capture.Files

open SA Matrix

/-- A stored block as a rational symmetric matrix of size `n`. -/
def symMat (B : Array (Array Int)) (n : Nat) : Matrix (Fin n) (Fin n) ℚ :=
    fun i j => (symEntry B i j : ℚ)

/-- The test of positive definiteness of a stored block of size `n`. -/
def BlockPD (B : Array (Array Int)) (n : Nat) : Prop := DomTest (symMat B n)

end D4Packing.Capture.Files

end

/-! ## D4Packing.Capture.Weights -/

section

namespace D4Packing.Capture.Files

open MvPolynomial SA Matrix
open scoped RealInnerProductSpace

local notation "aQ" => (1003 / 2000 : ℚ)

/-- The weight of a part of family 1 as a polynomial in one variable. -/
noncomputable def pevP1 (w : SPoly) : MvPolynomial (Fin 1) ℚ := pev w [X 0]
/-- The weight of a part of family 3 as a polynomial in the three inner products. -/
noncomputable def pevP3 (w : SPoly) : MvPolynomial (Fin 3) ℚ := pev w [X 0, X 1, X 2]
/-- The weight of a part of family 4 as a polynomial in the six inner products. -/
noncomputable def pevP4 (w : SPoly) : MvPolynomial (Fin 6) ℚ := pev w [X 0, X 1, X 2, X 3, X 4, X 5]

/-- `[[1,a,b],[a,1,c],[b,c,1]]`. -/
def tri3 {R : Type*} [One R] (a b c : R) : Matrix (Fin 3) (Fin 3) R := !![1, a, b; a, 1, c; b, c, 1]

/-- The `3 × 3` matrix `T` with the variables as entries. -/
noncomputable def T3P : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℚ) := tri3 (X 0) (X 1) (X 2)

/-- The `4 × 4` matrix `T` with the variables as entries. -/
noncomputable def T4P : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 6) ℚ) :=
  !![1, X 0, X 1, X 2; X 0, 1, X 3, X 4; X 1, X 3, 1, X 5; X 2, X 4, X 5, 1]

/-- The edge factor `(x + 1)(a − x)`. -/
noncomputable def edgeF {σ : Type} (i : σ) : MvPolynomial σ ℚ := (X i + 1) * (C aQ - X i)

/-- The allowed weights of family 1. -/
noncomputable def allowed1 : List (MvPolynomial (Fin 1) ℚ) := [1]

/-- The allowed weights of family 3. -/
noncomputable def allowed3 : List (MvPolynomial (Fin 3) ℚ) :=
  [1, T3P.det] ++ (List.range 3).map fun c =>
    Multiset.esymm (↑[(edgeF 0 : MvPolynomial (Fin 3) ℚ), edgeF 1,
        edgeF 2] : Multiset (MvPolynomial (Fin 3) ℚ)) (c + 1)

/-- The four `3 × 3` principal minors of `T`. -/
noncomputable def minors4 : List (MvPolynomial (Fin 6) ℚ) :=
  [(tri3 (X 0) (X 1) (X 3)).det, (tri3 (X 0) (X 2) (X 4)).det, (tri3 (X 1) (X 2) (X 5)).det,
    (tri3 (X 3) (X 4) (X 5)).det]

/-- The allowed weights of family 4. -/
noncomputable def allowed4 : List (MvPolynomial (Fin 6) ℚ) :=
  [1, T4P.det] ++
    (List.range 6).map (fun c => Multiset.esymm
      (↑[(edgeF 0 : MvPolynomial (Fin 6) ℚ), edgeF 1, edgeF 2, edgeF 3, edgeF 4,
          edgeF 5] : Multiset (MvPolynomial (Fin 6) ℚ)) (c + 1)) ++
    (List.range 4).map (fun c => Multiset.esymm (↑minors4 : Multiset (MvPolynomial (Fin 6) ℚ))
      (c + 1))

/-- An accepted weight: `0` or a nonnegative multiple of an allowed weight. -/
def WeightOK {σ : Type} (allowed : List (MvPolynomial σ ℚ)) (P : MvPolynomial σ ℚ) : Prop :=
  P = 0 ∨ ∃ c : ℚ, 0 ≤ c ∧ ∃ g ∈ allowed, P = C c * g

end D4Packing.Capture.Files

end

/-! ## D4Packing.Capture.FileCheck -/

section

namespace D4Packing.Capture.Files

open MvPolynomial SA Matrix D4Packing.SlicePolynomials
open scoped RealInnerProductSpace

/-- The residual `r₁` as a polynomial in one dummy variable, whose value at `0` is `r1Q`. -/
noncomputable def r1P (p : Prog) (c : Cert) : MvPolynomial (Fin 1) ℚ :=
  -(C (ruleA2_1G c.toQ (gram1G : Fin 1 → Fin 1 → ℚ)) + sosFam p c 1 [X 0])

/-- The four cells `[−1, −3/4]`, `[−3/4, −1/4]`, `[−1/4, 1/4]`, `[1/4, a]` of the sums of squares on
pairs. -/
def cellsStd : List (ℚ × ℚ) := [(-1, -3/4), (-3/4, -1/4), (-1/4, 1/4), (1/4, 1003/2000)]

/-- The check of a level-two certificate of Proposition 5.7 on its decoded files. -/
structure SliceCoeffCheck (p : Prog) (c : Cert) : Prop where
  /-- The four cells of the pairs are the standard ones. -/
  cells : c.cells = cellsStd
  /-- The blocks of the sums of squares on pairs are positive definite. -/
  pairPD : ∀ ci, 1 ≤ ci → ci ≤ 4 → BlockPD (c.block s!"pair {ci} 1") 9 ∧
    BlockPD (c.block s!"pair {ci} 2") 8
  /-- The multiplier blocks are positive definite, of the length of their vectors. -/
  multPD : ∀ m ∈ p.mults, ∀ wv ∈ m.parts,
    wv.2.length = (c.block m.name).size ∧ BlockPD (c.block m.name) (c.block m.name).size
  /-- The weights of the multipliers on singletons are allowed. -/
  w1 : ∀ m ∈ p.mults, m.fam = 1 → ∀ wv ∈ m.parts, WeightOK allowed1 (pevP1 wv.1)
  /-- The weights of the multipliers on triples are allowed. -/
  w3 : ∀ m ∈ p.mults, m.fam = 3 → ∀ wv ∈ m.parts, WeightOK allowed3 (pevP3 wv.1)
  /-- The weights of the multipliers on quadruples are allowed. -/
  w4 : ∀ m ∈ p.mults, m.fam = 4 → ∀ wv ∈ m.parts, WeightOK allowed4 (pevP4 wv.1)
  /-- The kernel blocks `irrep λ`, `λ ≠ (0, 0)`, are positive definite. -/
  kerPD : ∀ l ∈ lamS, BlockPD (c.block s!"irrep {l.1} {l.2}") (lenL l)
  /-- The reduced trivial block `D̂` is positive definite. -/
  trivPD : BlockPD (c.block "irrep 0 0") 10
  /-- `λ_Ω ≥ 0`. -/
  lam : 0 ≤ c.lamW
  /-- `K(∅, ∅) + 24ε̄_1 + 276ε̄_2 + 2024ε̄_3 + 10626ε̄_4 ≤ V_CERT`. -/
  vb : -48 * c.toQ.b 0 + 24 * l1 (r1P p c) + 276 * eps2 p c + 2024 * eps3 p c +
      10626 * eps4 p c ≤ c.vcert

/-- The check of a level-two certificate of Proposition 5.7 from the literal text of its two files:
they decode, `lo + hi = φ`, `V_CERT ≤ V`, and `SliceCoeffCheck` holds. -/
def SliceFileCoeff (prog cert : String) (phi V : ℚ) : Prop :=
  ∃ p c, decodeProg prog = some p ∧ decodeCert cert = some c ∧ c.lo + c.hi = phi ∧ c.vcert ≤ V ∧
    SliceCoeffCheck p c

end D4Packing.Capture.Files

end

/-! ## The kernels `Uₖ` and `Hₖ` -/

section

namespace D4Packing.TwoClass

/-- The Chebyshev polynomials of the second kind: `U_0 = 1`, `U_1 = 2x`,
`U_{k+2} = 2x U_{k+1} − U_k`. -/
def Uk : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => 2 * x
  | k + 2, x => 2 * x * Uk (k + 1) x - Uk k x

/-- The polynomials `H_k` of Section 4.1, by the recurrence `H_0 = 1`, `H_1 = z − xy` and
`(k + 2) H_{k+2} = (2k + 3)(z − xy) H_{k+1} − (k + 1)(1 − x²)(1 − y²) H_k`. -/
noncomputable def Hk : ℕ → ℝ → ℝ → ℝ → ℝ
  | 0, _, _, _ => 1
  | 1, x, y, z => z - x * y
  | k + 2, x, y, z =>
    ((2 * k + 3) * (z - x * y) * Hk (k + 1) x y z - (k + 1) *
        ((1 - x ^ 2) * (1 - y ^ 2)) * Hk k x y z) / (k + 2)

end D4Packing.TwoClass

end

/-! ## D4Packing.Basic.Weight -/

section

namespace D4Packing.PackingBounds

open Real Set

/-- Washburn's weight `G(s) = ((2.64 - s)₊/0.64)²`. -/
noncomputable def G (s : ℝ) : ℝ := (max (2.64 - s) 0 / 0.64) ^ 2

/-- The weight `K₁` of (1.1), with `δ = s - 2`; the decimals are exact. -/
noncomputable def K1 (s : ℝ) : ℝ :=
  max 0 (G s * (1 - 0.53 * (s - 2) - 0.157 * (s - 2) ^ 2)
    - (s - 2) * (0.0054 + 0.013 * G s ^ 3 + 0.13 * ((s - 2) - 0.34) ^ 2))

/-- The polynomial `P` of Lemma 2.1, copied from the paper. -/
noncomputable def P (x : ℝ) : ℝ :=
  1 - 922107 / 250000 * x + 664149 / 160000 * x ^ 2 - 72161 / 51200 * x ^ 3 + 4985 / 8192 * x ^ 4
    - 609375 / 524288 * x ^ 5 + 3046875 / 4194304 * x ^ 6 - 25390625 / 134217728 * x ^ 7

/-- The derivative `P'` of `P`. -/
noncomputable def P1 (x : ℝ) : ℝ :=
  -922107 / 250000 + 664149 / 80000 * x - 216483 / 51200 * x ^ 2 + 4985 / 2048 * x ^ 3
    - 3046875 / 524288 * x ^ 4 + 9140625 / 2097152 * x ^ 5 - 177734375 / 134217728 * x ^ 6

theorem hasDerivAt_P (x : ℝ) : HasDerivAt P (P1 x) x := by
  unfold P P1
  have := ((((((((hasDerivAt_const x (1:ℝ)).sub
    ((hasDerivAt_id x).const_mul (922107 / 250000 : ℝ))).add
    ((hasDerivAt_pow 2 x).const_mul (664149 / 160000 : ℝ))).sub
    ((hasDerivAt_pow 3 x).const_mul (72161 / 51200 : ℝ))).add
    ((hasDerivAt_pow 4 x).const_mul (4985 / 8192 : ℝ))).sub
    ((hasDerivAt_pow 5 x).const_mul (609375 / 524288 : ℝ))).add
    ((hasDerivAt_pow 6 x).const_mul (3046875 / 4194304 : ℝ))).sub
    ((hasDerivAt_pow 7 x).const_mul (25390625 / 134217728 : ℝ)))
  convert this using 1
  · ext y; simp
  · simp; ring

theorem P_at_lo : 0 < P 0.572729 := by unfold P; norm_num
theorem P_at_hi : P 0.57273 < 0 := by unfold P; norm_num

/-- `P` has a root in `(0.572729, 0.57273)`. -/
theorem P_root_exists : ∃ δ ∈ Ioo (0.572729 : ℝ) 0.57273, P δ = 0 := by
  have hc : ContinuousOn P (Icc 0.572729 0.57273) :=
    fun x _ => (hasDerivAt_P x).continuousAt.continuousWithinAt
  obtain ⟨δ, hδ, h⟩ := intermediate_value_Ioo' (by norm_num) hc ⟨P_at_hi, P_at_lo⟩
  exact ⟨δ, hδ, h⟩

/-- The root `δ₀` of `P` in `(0.572729, 0.57273)`. -/
noncomputable def δ0 : ℝ := Classical.choose P_root_exists

/-- The cutoff `ζ = 2 + δ₀`: `K₁` is positive on `[2, ζ)` and zero beyond.
See `D4Packing/Basic/Weight.lean` for `P_root_unique`, `K1_pos`, and `K1_zero`. -/
noncomputable def ζ : ℝ := 2 + δ0

end D4Packing.PackingBounds

end

/-! ## D4Packing.Counts.Defs -/

section

namespace D4Packing.PackingBounds

open Real Finset

/-- The Euclidean space `ℝ⁴`. -/
abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The weight in half-norms, `g(h) = G(2h)`, which is `((33 − 25h)/8)²` for `1 ≤ h ≤ 1.32` (Section
3). -/
noncomputable def g (h : ℝ) : ℝ := G (2 * h)

/-- `r_w = ρ/2 = √(500/447)`: a point is inner if its half-norm is at most `r_w`. -/
noncomputable def r_w : ℝ := √(500 / 447)

/-- The rows `(m, R)` of Proposition 3.5. -/
noncomputable def nearRows : List (ℕ × ℝ) :=
  [(28, 1.110), (29, 1.160), (30, 1.200), (31, 1.235), (32, 1.265)]

end D4Packing.PackingBounds

end

/-! ## D4Packing.Bridge.Defs -/

section

namespace D4Packing.Bridge
open Finset
noncomputable section

/-- Twice the coordinates of the 24 roots of D₄ scaled to norm 1: indices `0..7` are `±e_c` (index
`2c` is `+e_c`, `2c+1` is `−e_c`); indices `8..23` are `(±½, ±½, ±½, ±½)`, coordinate `c` negative
when bit `c` of `index − 8` is set. -/
def root2 (r : Fin 24) (c : Fin 4) : ℤ :=
  if r.val < 8 then (if r.val / 2 = c.val then (if r.val % 2 = 0 then 2 else -2) else 0)
  else (if (r.val - 8) / 2 ^ c.val % 2 = 0 then 1 else -1)

/-- The index of `−u_r`. -/
def negIdx (r : Fin 24) : Fin 24 :=
  if h : r.val < 8 then ⟨if r.val % 2 = 0 then r.val + 1 else r.val - 1, by split_ifs <;> omega⟩
  else ⟨31 - r.val, by omega⟩

end

end D4Packing.Bridge

end

/-! ## D4Packing.Bridge.GridCell -/

section

namespace D4Packing.Bridge
open Polynomial
noncomputable section

/-- `ChebBound g M`: `g″ = Σ_k a_k T_k` with `T_k` the Chebyshev polynomials of the first kind and
`M = Σ_k |a_k|`, the bound of Section D.6 for `max |g″|` on `[−1, 1]`. -/
def ChebBound (g : ℚ[X]) (M : ℚ) : Prop :=
  ∃ (N : ℕ) (a : Fin N → ℚ),
    derivative (derivative g) = ∑ k : Fin N, C (a k) * Chebyshev.T ℚ (k.val : ℤ) ∧ ∑ k, |a k| = M

/-- The end value at the grid point `i/D`, rounded down: `⌊(g(i/D) − M/(8D²)) · 10⁹⌋`. -/
def cellVal (g : ℚ[X]) (M : ℚ) (D i : ℤ) : ℤ :=
    ⌊(g.eval ((i : ℚ) / D) - M / (8 * (D : ℚ) ^ 2)) * 10 ^ 9⌋

/-- The lower value on the cell `[i/D, (i + 1)/D]`: the smaller of its two end values. -/
def cellLow (g : ℚ[X]) (M : ℚ) (D i : ℤ) : ℤ := min (cellVal g M D i) (cellVal g M D (i + 1))

end

end D4Packing.Bridge

end

/-! ## Multipliers for (D.3) -/

section

namespace D4Packing.Bridge
noncomputable section

/-- The degrees `k_s` of the 13 terms of the certificate of (D.3) for `m = 9`. -/
def tri9K : Fin 13 → ℕ := ![1, 1, 1, 2, 3, 3, 3, 4, 4, 5, 10, 10, 11]
/-- The numbers `v_s` of the certificate of (D.3) for `m = 9`. -/
def tri9V : Fin 13 → ℚ := ![1 / 10, -4, 4, 1, 1 / 10, 3 / 4, 4, 1, 3 / 2, 1 / 4, 1, 3 / 2, 1 / 4]
/-- The multipliers `w_s` of the certificate of (D.3) for `m = 9`. -/
def tri9W : Fin 13 → ℚ := ![62326930 / 10 ^ 9, 364503 / 10 ^ 9, 4315760 / 10 ^ 9,
    201636665 / 10 ^ 9, 53723369 / 10 ^ 9, 78521111 / 10 ^ 9, 2553392 / 10 ^ 9,
    165005465 / 10 ^ 9, 3036495 / 10 ^ 9, 79323011 / 10 ^ 9, 56024946 / 10 ^ 9,
    106054220 / 10 ^ 9, 7301024 / 10 ^ 9]

/-- The degrees `k_s` of the 11 terms of the certificate of (D.3) for `m = 10`. -/
def tri10K : Fin 11 → ℕ := ![1, 1, 1, 2, 3, 3, 4, 4, 5, 10, 11]
/-- The numbers `v_s` of the certificate of (D.3) for `m = 10`. -/
def tri10V : Fin 11 → ℚ := ![1 / 10, 1, 16, 1, 1 / 4, 1 / 2, 1, 3 / 2, 1 / 4, 3 / 2, 1 / 2]
/-- The multipliers `w_s` of the certificate of (D.3) for `m = 10`. -/
def tri10W : Fin 11 → ℚ := ![77174571 / 10 ^ 9, 10807997 / 10 ^ 9, 355524 / 10 ^ 9,
    229609554 / 10 ^ 9, 17560143 / 10 ^ 9, 159820775 / 10 ^ 9, 187998774 / 10 ^ 9,
    3371823 / 10 ^ 9, 96631878 / 10 ^ 9, 169943598 / 10 ^ 9, 11544522 / 10 ^ 9]

/-- The degrees `k_s` of the 11 terms of the certificate of (D.3) for `m = 11`. -/
def tri11K : Fin 11 → ℕ := ![1, 1, 2, 3, 3, 4, 4, 5, 9, 10, 11]
/-- The numbers `v_s` of the certificate of (D.3) for `m = 11`. -/
def tri11V : Fin 11 → ℚ := ![0, 1 / 10, 1, 1 / 4, 1 / 2, 1, 3 / 2, 1 / 4, 0, 3 / 2, 1 / 4]
/-- The multipliers `w_s` of the certificate of (D.3) for `m = 11`. -/
def tri11W : Fin 11 → ℚ := ![16429681 / 10 ^ 9, 99477434 / 10 ^ 9, 265908044 / 10 ^ 9,
    144486959 / 10 ^ 9, 84295843 / 10 ^ 9, 221058348 / 10 ^ 9, 531689 / 10 ^ 9,
    122911796 / 10 ^ 9, 20576902 / 10 ^ 9, 203781137 / 10 ^ 9, 36391675 / 10 ^ 9]

end

end D4Packing.Bridge

end

/-! ## D4Packing.Bridge.GridTri -/

section

namespace D4Packing.Bridge
open Polynomial Finset
noncomputable section
open Classical

/-- `𝓗` as a polynomial with rational coefficients. -/
def hP : ℚ[X] := C (4096 / 81) * ((X + 1) * (X + C (1 / 2)) * X * (X - C (1 / 2))) ^ 2

/-- The residual `𝓗 − 2 Σ_s w_s c_s Z_{k_s}` (`mixR`) as a polynomial with rational coefficients. -/
def mixP (T : ℕ) (kk : Fin T → ℕ) (ww cc : Fin T → ℚ) : ℚ[X] :=
  hP - C 2 * ∑ s, C (ww s * cc s / ((kk s : ℚ) + 1)) * Chebyshev.U ℚ (kk s : ℤ)

/-- A lower bound for `D² x²` on the cell `[X/D, (X + 1)/D]` of `x`. -/
def qCell (X : ℤ) : ℤ := if X ≤ 0 ∧ 0 ≤ X + 1 then 0 else min (X ^ 2) ((X + 1) ^ 2)

/-- An upper bound for `D⁴ (1 − p²)(1 − x²)` on the cells `pp` of `p ≤ 0` and `X` of `x`. -/
def radT (D pp X : ℤ) : ℤ := (D ^ 2 - (pp + 1) ^ 2) * (D ^ 2 - qCell X)

/-- A lower bound for `D² p x` on the two cells. -/
def qMin (pp X : ℤ) : ℤ := min (pp * (X + 1)) ((pp + 1) * (X + 1))

/-- An upper bound for `D² p x` on the two cells. -/
def qMax (pp X : ℤ) : ℤ := max (pp * X) ((pp + 1) * X)

/-- The cell `Y` of `y` is not excluded by `(y − px)² ≤ (1 − p²)(1 − x²)` on the cells `pp` of `p`
and `X` of `x`: neither `D² y < D² px − √rad` nor `D² y > D² px + √rad` on the whole cell. -/
def Compat (D pp X Y : ℤ) : Prop :=
  ¬ (0 ≤ qMin pp X - (Y + 1) * D ∧ radT D pp X ≤ (qMin pp X - (Y + 1) * D) ^ 2) ∧
  ¬ (0 < Y * D - qMax pp X ∧ radT D pp X < (Y * D - qMax pp X) ^ 2)

/-- The grid test of Section D.6 for the minima of (D.3), with the terms `w_s ‖F_𝖬 + v_s F_𝖴‖²`
of degrees `k_s`, `m` nearly antipodal pairs, `n` unmatched points, grid width `1/D`, `pd = −c_* D`,
`ad = ⌈aD⌉` and bound `B`: the residuals `g_𝖠 = g_𝖡 = 𝓗 − 2 Σ_s w_s Z_{k_s}`,
`g_𝖢 = 𝓗 − 2 Σ_s w_s v_s Z_{k_s}` and `g_𝖣 = 𝓗 − 2 Σ_s w_s v_s² Z_{k_s}` have Chebyshev bounds
`M_𝖠, M_𝖢, M_𝖣` for their second derivatives, with lower values `lowA`, `lowC`, `lowD` on the
cells (`cellLow`), such that for every cell `pp` of `p ∈ [−1, −c_*]`, all cells `X, Y` and
`X′, Y′` of `[−c_*, a]` with `Y` compatible with `(pp, X)` and `Y′` with `(pp, X′)`, and every
cell `Z` of `[−c_*, a]`,
`B ≤ C₀ + (m [lowA(pp) + (m − 1)(lowA(X) + lowA(Y)) + n(lowC(X′) + lowC(Y′))] +`
`n(n − 1)/2 · lowD(Z))/10⁹`, where `C₀ = −Σ_s w_s (2m + n v_s²)`. -/
def TriGridCheck (T : ℕ) (kk : Fin T → ℕ) (vv ww : Fin T → ℚ) (m n : ℕ) (D pd ad : ℤ)
    (B : ℚ) : Prop :=
  ∃ MA MC MD : ℚ,
    ChebBound (mixP T kk ww fun _ => 1) MA ∧ ChebBound (mixP T kk ww vv) MC ∧
    ChebBound (mixP T kk ww fun s => vv s ^ 2) MD ∧
    ∀ pp X Y X' Y' Z : ℤ, -D ≤ pp → pp < pd → pd ≤ X → X < ad → pd ≤ Y → Y < ad →
      pd ≤ X' → X' < ad →
      pd ≤ Y' → Y' < ad → pd ≤ Z → Z < ad → Compat D pp X Y → Compat D pp X' Y' →
      B ≤ -(∑ s, ww s * (2 * (m : ℚ) + (n : ℚ) * vv s ^ 2))
        + ((m : ℚ) * ((cellLow (mixP T kk ww fun _ => 1) MA D pp : ℚ)
              + ((m : ℚ) - 1) * ((cellLow (mixP T kk ww fun _ => 1) MA D X : ℚ)
                + (cellLow (mixP T kk ww fun _ => 1) MA D Y : ℚ))
              + (n : ℚ) * ((cellLow (mixP T kk ww vv) MC D X' : ℚ) +
                  (cellLow (mixP T kk ww vv) MC D Y' : ℚ)))
            + (n : ℚ) * ((n : ℚ) - 1) / 2 *
                (cellLow (mixP T kk ww fun s => vv s ^ 2) MD D Z : ℚ)) / 10 ^ 9

end

end D4Packing.Bridge

end

/-! ## D4Packing.Bridge.Eig -/

section

namespace D4Packing.Bridge
open Finset Module
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {n : ℕ} {T S : E →ₗ[ℝ] E}

/-- The sorted eigenvalues as a sequence, `0` from the index `n` on. -/
def eigN (hT : T.IsSymmetric) (hn : finrank ℝ E = n) (i : ℕ) : ℝ :=
  if h : i < n then hT.eigenvalues hn ⟨i, h⟩ else 0

end

end D4Packing.Bridge

end

/-! ## D4Packing.Bridge.EigMat -/

section

namespace D4Packing.Bridge
open Finset Module
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable {n : ℕ}

/-- The sorted eigenvalues `μ_0 ≥ μ_1 ≥ …` (with multiplicity) of a real symmetric matrix, as a
sequence (`0` from the index `n` on): Mathlib's `LinearMap.IsSymmetric.eigenvalues` of the operator
of `A`. -/
def eigM (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (l : ℕ) : ℝ :=
  eigN (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA) finrank_euclideanSpace_fin l

end

end D4Packing.Bridge

end

/-! ## D4Packing.Bridge.BoxDefs -/

section

namespace D4Packing.Bridge
open Polynomial Finset
noncomputable section
open Classical

/-- `o_i = μ_i − μ_{i−1}`, with `μ_{−1} = μ_{11} = 0`, for the multipliers `μ_0, …, μ_10` on
`ε_{l+1} − ε_l ≥ 0`. -/
def ordO {R : Type*} [Ring R] (u : Fin 11 → R) (i : Fin 12) : R :=
  Fin.snoc (α := fun _ => R) u 0 i - Fin.cons (α := fun _ => R) 0 u i

/-- The multipliers of a box: `z_k` (`1 ≤ k ≤ K`) on `Σ_{i<j} Z_k ≥ −12`, `w_E` on `E − e > 0`,
`w_lo` on `Σ − Σ₀ ≥ 0`, `w_hi` on `Σ₁ − Σ ≥ 0`, and `μ_0, …, μ_10` on `ε_{l+1} − ε_l ≥ 0`. -/
structure BoxMult where
  /-- The largest degree of a zonal polynomial used in the box. -/
  K : ℕ
  /-- The multipliers `z_k` for the zonal inequalities. -/
  z : ℕ → ℚ
  /-- The multiplier on the energy inequality `E − e > 0`. -/
  wE : ℚ
  /-- The multiplier on the lower bound for `Σ`. -/
  wlo : ℚ
  /-- The multiplier on the upper bound for `Σ`. -/
  whi : ℚ
  /-- The multipliers on successive differences of the ordered errors. -/
  ord : Fin 11 → ℚ

/-- `Σ_k z_k Z_k` as a rational polynomial. -/
def zonP (K : ℕ) (z : ℕ → ℚ) : ℚ[X] :=
    ∑ k ∈ Finset.Icc 1 K, C (z k / ((k : ℚ) + 1)) * Chebyshev.U ℚ (k : ℤ)

/-- `r_𝖠(p) = 𝓗(p) − Σ_k z_k Z_k(p) + (w_hi − w_lo)(1 + p)` as a polynomial with rational
coefficients. -/
def polyA (m : BoxMult) : ℚ[X] := hP - zonP m.K m.z + C (m.whi - m.wlo) * (1 + X)

/-- `𝓗(x) − Σ_k z_k Z_k(x) − (w_E/4)(x − r)²` as a polynomial with rational coefficients; for
`r ∈ {−½, 0, ½}` it is at most `r_𝖡`. -/
def polyB (m : BoxMult) (r : ℚ) : ℚ[X] := hP - zonP m.K m.z - C (m.wE / 4) * (X - C r) ^ 2

/-- The lower value of `r_𝖡` on the cell `X`: the cells below `−1/4` use `r = −½`, those of
`[−1/4, 1/4)` use `r = 0`, the others `r = ½`. -/
def btLow (m : BoxMult) (M1 M2 M3 : ℚ) (X : ℤ) : ℤ :=
  if X < -4000 then cellLow (polyB m (-1 / 2)) M1 16000 X
  else if X < 4000 then cellLow (polyB m 0) M2 16000 X
  else cellLow (polyB m (1 / 2)) M3 16000 X

/-- A lower value of `o ε` on the cell `j` of `ε`: `⌊o (j + [o < 0])/16000 · 10⁹⌋`. -/
def ordFloor (o : ℚ) (j : ℤ) : ℤ :=
    ⌊o * (((j + (if o < 0 then 1 else 0) : ℤ) : ℚ) / 16000) * 10 ^ 9⌋

/-- The ranges `[lo_i, hi_i]` of the defects in a box (`Σ ∈ [Σ₀, Σ₁]`, `ε_10 ∈ [l, u]`) obtained by
the narrowing of item (c): start from `[0, 13/100]` (and `[l, u] ∩ [0, 13/100]` for `i = 10`);
`lo_i` may be replaced by `max{lo_i, lo_j}` for `j ≤ i` and by
`max{lo_i, (Σ₀ − Σ_{j>i} hi_j)/(i + 1)}`, and `hi_i` by `min{hi_i, hi_j}` for `j ≥ i` and by
`min{hi_i, (Σ₁ − Σ_{j<i} lo_j)/(12 − i)}`. -/
inductive Narrow (s0 s1 l u : ℚ) : (Fin 12 → ℚ) → (Fin 12 → ℚ) → Prop
  | base : Narrow s0 s1 l u (fun i => if i = 10 then max l 0 else 0)
      (fun i => if i = 10 then min u (13 / 100) else 13 / 100)
  | ordLo {lo hi : Fin 12 → ℚ} (i j : Fin 12) (hji : j ≤ i) (h : Narrow s0 s1 l u lo hi) :
      Narrow s0 s1 l u (Function.update lo i (max (lo i) (lo j))) hi
  | ordHi {lo hi : Fin 12 → ℚ} (i j : Fin 12) (hij : i ≤ j) (h : Narrow s0 s1 l u lo hi) :
      Narrow s0 s1 l u lo (Function.update hi i (min (hi i) (hi j)))
  | sumLo {lo hi : Fin 12 → ℚ} (i : Fin 12) (h : Narrow s0 s1 l u lo hi) :
      Narrow s0 s1 l u
        (Function.update lo i
            (max (lo i) ((s0 - ∑ j, if i < j then hi j else 0) / ((i : ℚ) + 1)))) hi
  | sumHi {lo hi : Fin 12 → ℚ} (i : Fin 12) (h : Narrow s0 s1 l u lo hi) :
      Narrow s0 s1 l u lo
        (Function.update hi i (min (hi i) ((s1 - ∑ j, if j < i then lo j else 0) / (12 - (i : ℚ)))))

/-- The grid test of a box (item (c) and Section D.6), with multipliers `m`, `Σ ∈ [s0, s1]`,
`ε_10 ∈ [l, u]`, gap `e`, cap `κ̄` for the cross inner products and bound `T`, on the grid of width
`1/16000`, where `ε` has the cells `0 ≤ j < 2080` (`ε ∈ [j/16000, (j + 1)/16000]`, so `p = ε − 1`
is in the cell `j − 16000`) grouped in bins `⌊j/8⌋` of width `1/2000`, and the cross inner products
have the cells `−⌈16000 κ̄⌉ ≤ X < 8141`: there are Chebyshev bounds for the second derivatives of
`r_𝖠` and of the three pieces of `r_𝖡`, and ranges `[lo_i, hi_i]` given by the narrowing with
`κ_a(hi_10) ≤ κ̄` (or `κ̄ ≥ c_*`), such that for all cells `j_0, …, j_11` in their ranges with
nondecreasing bins whose sum lies between `⌊2000 s0⌋ − 12` and `⌊2000 s1⌋`, and all cells `X_i, Y_i`
with `Y_i` compatible with `(j_i − 16000, X_i)`,
`T ≤ C₀ + Σ_i [lowA(j_i − 16000) + 2(11 − i)(lowB(X_i) + lowB(Y_i)) +`
`⌊o_i (j_i + [o_i < 0])/16000 · 10⁹⌋]/10⁹`, where `C₀ = −12 Σ_k z_k + w_E e + w_lo s0 − w_hi s1`. -/
def BoxGridCheck (m : BoxMult) (s0 s1 l u e cap T : ℚ) : Prop :=
  ∃ MA M1 M2 M3 : ℚ, ChebBound (polyA m) MA ∧ ChebBound (polyB m (-1 / 2)) M1 ∧
    ChebBound (polyB m 0) M2 ∧
    ChebBound (polyB m (1 / 2)) M3 ∧
  ∃ lo hi : Fin 12 → ℚ, Narrow s0 s1 l u lo hi ∧
    (87 / 100 ≤ cap ∨ (0 ≤ cap - 318 / 625 * (1 - hi 10) ∧
        (1 - (318 / 625) ^ 2) * hi 10 * (2 - hi 10) ≤ (cap - 318 / 625 * (1 - hi 10)) ^ 2)) ∧
    ∀ j X Y : Fin 12 → ℤ,
      (∀ i, 0 ≤ j i ∧ j i < 2080 ∧ ⌊lo i * 16000⌋ ≤ j i ∧ j i ≤ ⌊hi i * 16000⌋) →
      (∀ i i', i ≤ i' → j i / 8 ≤ j i' / 8) →
      ⌊s0 * 2000⌋ - 12 ≤ ∑ i, j i / 8 → ∑ i, j i / 8 ≤ ⌊s1 * 2000⌋ →
      (∀ i, -⌈cap * 16000⌉ ≤ X i ∧ X i < 8141 ∧ -⌈cap * 16000⌉ ≤ Y i ∧ Y i < 8141
        ∧ Compat 16000 (j i - 16000) (X i) (Y i)) →
      T ≤ -12 * ∑ k ∈ Finset.Icc 1 m.K, m.z k + m.wE * e + m.wlo * s0 - m.whi * s1
        + (∑ i : Fin 12, ((cellLow (polyA m) MA 16000 (j i - 16000) : ℚ)
            + 2 * (11 - ((i : ℕ) : ℚ)) *
                ((btLow m M1 M2 M3 (X i) : ℚ) + (btLow m M1 M2 M3 (Y i) : ℚ))
            + (ordFloor (ordO m.ord i) (j i) : ℚ))) / 10 ^ 9

end

end D4Packing.Bridge

namespace D4Packing.Bridge
noncomputable section


/-- The multipliers of a stored box. -/
def BoxRaw.mult (r : BoxRaw) : BoxMult :=
  ⟨r.K, fun k => (r.zn k : ℚ) / 10 ^ 9, (r.wEn : ℚ) / 10 ^ 9, (r.wlon : ℚ) / 10 ^ 9,
      (r.whin : ℚ) / 10 ^ 9, fun l => (r.ordn l : ℚ) / 10 ^ 9⟩

/-- The gap of a stored box. -/
def BoxRaw.e (r : BoxRaw) : ℚ := (r.en : ℚ) / 100

/-- The cap of a stored box. -/
def BoxRaw.cap (r : BoxRaw) : ℚ := (r.capn : ℚ) / (r.capd : ℚ)

end

end D4Packing.Bridge

end

/-! ## D4Packing.Bridge.EigCert -/

section

namespace D4Packing.Bridge
open Finset Module
noncomputable section

variable {n : ℕ}

/-- `(Ẑᵗ A Ẑ)_ab = Σ_i Σ_l Ẑ_ia A_il Ẑ_lb`. -/
def congrM {K : Type*} [CommRing K] (Z A : Matrix (Fin n) (Fin n) K) (a b : Fin n) : K :=
  ∑ i, ∑ l, Z i a * A i l * Z l b

/-- `(Ẑᵗ Ẑ)_ab`. -/
def gramCol {K : Type*} [CommRing K] (Z : Matrix (Fin n) (Fin n) K) (a b : Fin n) : K :=
  ∑ i, Z i a * Z i b

/-- The eigenvalue certificate for an integer symmetric matrix `T` and a rational `tot`, as the
deposit's functions `phi_low` (`check_lines.py`) and `rawphi_low` (`checker.py`) test it: there are
an integer matrix `Z` (the eigenvectors scaled by `2^60`), rationals `e, f, R` and an order `σ` of
the columns with `(e·2^120)² ≥ Σ_{a≠b} (ZᵗTZ)_ab²`, `(f·2^120)² ≥ Σ_{a,b} ((ZᵗZ)_ab − 2^120 δ_ab)²`,
`f < 1`, `R` at least every absolute row sum of `T`, the diagonal `c_k = (ZᵗTZ)_σ(k)σ(k) / 2^120` in
decreasing order, and `tot ≤ Σ_{k<4} max(−c_k − δ, 0)² + Σ_{k≥4} max(|c_k| − δ, 0)²` with
`δ = e + R f`. -/
def PhiCert (T : Matrix (Fin 12) (Fin 12) ℤ) (tot : ℚ) : Prop :=
  ∃ (Z : Matrix (Fin 12) (Fin 12) ℤ) (σ : Equiv.Perm (Fin 12)) (e f R : ℚ),
    0 ≤ e ∧ 0 ≤ f ∧ f < 1
    ∧ ((∑ a, ∑ b, (if a = b then 0 else congrM Z T a b) ^ 2 : ℤ) : ℚ) ≤ (e * 2 ^ 120) ^ 2
    ∧ ((∑ a, ∑ b, (gramCol Z a b - if a = b then 2 ^ 120 else 0) ^ 2 : ℤ) : ℚ) ≤ (f * 2 ^ 120) ^ 2
    ∧ (∀ i, ((∑ j, |T i j| : ℤ) : ℚ) ≤ R)
    ∧ (∀ a b : Fin 12, a ≤ b → congrM Z T (σ b) (σ b) ≤ congrM Z T (σ a) (σ a))
    ∧ tot ≤ ∑ k : Fin 12, (max ((if (k : ℕ) < 4 then -((congrM Z T (σ k) (σ k) : ℤ) : ℚ) / 2 ^ 120
        else |((congrM Z T (σ k) (σ k) : ℤ) : ℚ) / 2 ^ 120|) - (e + R * f)) 0) ^ 2

end

end D4Packing.Bridge

end

/-! ## D4Packing.Bridge.RowCert -/

section

namespace D4Packing.Bridge
open Finset
noncomputable section
open Classical

/-- `⟨X, Y⟩ = Σ_{i,j} X_ij Y_ij` for rational matrices. -/
def frobQ (X Y : Matrix (Fin 12) (Fin 12) ℚ) : ℚ := ∑ i, ∑ j, X i j * Y i j

/-- The lower end of the cell of the entry `l` at cap `c` (rational form of `cellLo`). -/
def cellLoQ (l c : ℚ) : ℚ := if l = -(1 / 2) then -c else if l = 0 then -(1 / 4) else 1 / 4

/-- The upper end of the cell of the entry `l` at cap `c` (rational form of `cellHi`). -/
def cellHiQ (l c : ℚ) : ℚ := if l = -(1 / 2) then -(1 / 4) else if l = 0 then 1 / 4 else c

/-- The matrix `B` of (D.5) for rational `L`, `Y`, `c` (rational form of `cellB`). -/
def cellBQ (L Y : Matrix (Fin 12) (Fin 12) ℚ) (c : ℚ) : Matrix (Fin 12) (Fin 12) ℚ :=
  Matrix.of fun i j => if i = j then 1 else
    if 0 ≤ Y i j then cellHiQ (L i j) c else cellLoQ (L i j) c

/-- `⟨u_r, u_s⟩` as a rational number. -/
def rootG (r s : Fin 24) : ℚ := ((∑ c, root2 r c * root2 s c : ℤ) : ℚ) / 4

/-- The Gram matrix `G⁰ = U Uᵗ` of the rows `u_ρ(0), …, u_ρ(11)`, as a rational matrix. -/
def gramQ (ρ : Fin 12 → Fin 24) : Matrix (Fin 12) (Fin 12) ℚ :=
    Matrix.of fun i j => rootG (ρ i) (ρ j)

/-- The integer matrix `y` at the scale `s`, as a rational matrix `y/s`. -/
def yQ (y : Matrix (Fin 12) (Fin 12) ℤ) (s : ℚ) : Matrix (Fin 12) (Fin 12) ℚ :=
  Matrix.of fun i j => (y i j : ℚ) / s

/-- The certificate of a row of the line tables that excludes the pattern `L`, as the deposit's
function `dead_bound` tests it: a symmetric integer matrix `y` (`Y = y/2^30`), an integer matrix
`T = D·(L − Y/2)` with `D > 0`, an eigenvalue certificate for `T` with value `tot`, and
`b < tot/(2D²) + ½⟨Y, L⟩ − ⅛‖Y‖_F² − ½⟨Y, B⟩`, `B` the ends of the cells of `L` at cap `c` chosen by
the sign of `Y`. -/
def DeadCert (L : Matrix (Fin 12) (Fin 12) ℚ) (c b : ℚ) : Prop :=
  ∃ (y T : Matrix (Fin 12) (Fin 12) ℤ) (Dn : ℕ) (tot : ℚ),
    (∀ i j, y i j = y j i) ∧ 0 < Dn
    ∧ (∀ i j, (T i j : ℚ) = Dn * (L i j - (y i j : ℚ) / 2 ^ 30 / 2))
    ∧ PhiCert T tot
    ∧ b < tot / (2 * (Dn : ℚ) ^ 2) + 1 / 2 * frobQ (yQ y (2 ^ 30)) L
        - 1 / 8 * frobQ (yQ y (2 ^ 30)) (yQ y (2 ^ 30))
        - 1 / 2 * frobQ (yQ y (2 ^ 30)) (cellBQ L (yQ y (2 ^ 30)) c)

/-- `μ = 1 + 2^30/λ̂` for the integer `λ̂` of the certificate. -/
def muQ (lam : ℕ) : ℚ := 1 + 2 ^ 30 / (lam : ℚ)

/-- `W = μL − G⁰ − Y′/2`, `Y′ = y/λ̂`. -/
def wQ (L : Matrix (Fin 12) (Fin 12) ℚ) (ρ : Fin 12 → Fin 24) (lam : ℕ)
    (y : Matrix (Fin 12) (Fin 12) ℤ) :
    Matrix (Fin 12) (Fin 12) ℚ :=
  Matrix.of fun i j => muQ lam * L i j - rootG (ρ i) (ρ j) - (y i j : ℚ) / (lam : ℚ) / 2

/-- The certificate of a row of the line tables with a half-frame for the pattern `L`, as the
deposit's functions `halfframe` and `alive_bound` test it: twelve roots `u_ρ(i)`, no two equal or
opposite (`G⁰` their Gram matrix), an integer `λ̂ > 0` (`μ = 1 + 2^30/λ̂`), a symmetric integer
matrix `y` (`Y′ = y/λ̂`), an integer matrix `T = D·W/(μ − 1)` with `W = μL − G⁰ − Y′/2`, an
eigenvalue certificate for `T` with value `tot`, and
`−(μ − 1) tot/(2D²) + ‖W‖_F²/(2(μ − 1)) + ½‖G⁰‖_F² − (μ/2)‖L‖_F² + μb + ½⟨Y′, B⟩ ≤ lim`. -/
def AliveCert (L : Matrix (Fin 12) (Fin 12) ℚ) (c b lim : ℚ) : Prop :=
  ∃ (ρ : Fin 12 → Fin 24) (lam : ℕ) (y T : Matrix (Fin 12) (Fin 12) ℤ) (Dn : ℕ) (tot : ℚ),
    (∀ i j, i ≠ j → ρ i ≠ ρ j ∧ ρ i ≠ negIdx (ρ j)) ∧ 0 < lam ∧ (∀ i j, y i j = y j i) ∧ 0 < Dn
    ∧ (∀ i j, (T i j : ℚ) = Dn * (wQ L ρ lam y i j / (muQ lam - 1)))
    ∧ PhiCert T tot
    ∧ -(muQ lam - 1) * (tot / (2 * (Dn : ℚ) ^ 2)) + frobQ (wQ L ρ lam y)
        (wQ L ρ lam y) / (2 * (muQ lam - 1))
        + 1 / 2 * frobQ (gramQ ρ) (gramQ ρ) - muQ lam / 2 * frobQ L L + muQ lam * b
        + 1 / 2 * frobQ (yQ y lam) (cellBQ L (yQ y lam) c) ≤ lim

/-- The certificate of the row of a pattern equal to the Gram matrix of a half-frame: twelve roots,
no two equal or opposite, with Gram matrix `L`, and `b ≤ lim`. -/
def HalfFrameCert (L : Matrix (Fin 12) (Fin 12) ℚ) (b lim : ℚ) : Prop :=
  ∃ ρ : Fin 12 → Fin 24, (∀ i j, i ≠ j → ρ i ≠ ρ j ∧ ρ i ≠ negIdx (ρ j))
    ∧ (∀ i j, L i j = rootG (ρ i) (ρ j)) ∧ b ≤ lim

/-- The certificate of the row `(c, b)` of the line tables for the patterns `Ls`, with value `X`
(Section D.6, "Line tables"), as `check_lines.py` tests it: every pattern has a certificate that
excludes it, or one with a half-frame or as the Gram matrix of a half-frame, with bound at most
`X + 10⁻⁶`. -/
def LineRowCheck {ι : Type} (Ls : ι → Matrix (Fin 12) (Fin 12) ℚ) (c b X : ℚ) : Prop :=
  ∀ k : ι, DeadCert (Ls k) c b ∨ AliveCert (Ls k) c b (X + 1 / 10 ^ 6) ∨
      HalfFrameCert (Ls k) b (X + 1 / 10 ^ 6)

end

end D4Packing.Bridge

end

/-! ## D4Packing.Bridge.Cuts -/

section

namespace D4Packing.Bridge
open Finset
noncomputable section
open Classical

/-- The integer matrix `h` of a cut as the rational matrix `Ξ = h/2^25`. -/
def hQ (h : Matrix (Fin 12) (Fin 12) ℤ) : Matrix (Fin 12) (Fin 12) ℚ :=
    Matrix.of fun i j => (h i j : ℚ) / 2 ^ 25

/-- `1` if `l > 0`, else `−1`. -/
def sgnQ (l : ℚ) : ℚ := if 0 < l then 1 else -1

/-- The coefficient `(θ_i b_i − a) sgn(L_{i j(i)})/2` of a defect cut at the index `i`, `0` if `i`
is not used. -/
def defC (L : Matrix (Fin 12) (Fin 12) ℚ) (act : Fin 12 → Bool) (jj : Fin 12 → Fin 12)
    (bb KK : Fin 12 → ℚ)
    (i : Fin 12) : ℚ :=
  if act i then (KK i * bb i - 318 / 625) * sgnQ (L i (jj i)) / 2 else 0

/-- The exact matrix `H` of a defect cut: `H_{i j(i)}` and `H_{j(i) i}` each get
`(θ_i b_i − a) sgn(L_{i j(i)})/2`. -/
def defH (L : Matrix (Fin 12) (Fin 12) ℚ) (act : Fin 12 → Bool) (jj : Fin 12 → Fin 12)
    (bb KK : Fin 12 → ℚ) :
    Matrix (Fin 12) (Fin 12) ℚ :=
  Matrix.of fun p q => ∑ i, defC L act jj bb KK i
    * ((if p = i ∧ q = jj i then 1 else 0) + (if p = jj i ∧ q = i then 1 else 0))

/-- A far cut (Section D.4, method (ii), "Far cuts"), as the deposit's function `check_cut` tests
it: twelve roots, no two equal or opposite, with Gram matrix `G⁰`, `C = L − G⁰`, and the cut
`⟨Ξ, G⟩ ≤ r` with `r ≥ −(ℓ − e + ⟨C, L⟩ − ½‖C‖_F²) + Σ|Ξ_ij + C_ij|`, `ℓ` a rational lower bound for
`L_lim`. -/
def FarCut (L : Matrix (Fin 12) (Fin 12) ℚ) (E ll : ℚ) (h : Matrix (Fin 12) (Fin 12) ℤ)
    (r : ℚ) : Prop :=
  ∃ ρ : Fin 12 → Fin 24, (∀ i j, i ≠ j → ρ i ≠ ρ j ∧ ρ i ≠ negIdx (ρ j))
    ∧ -(ll - E + frobQ (L - gramQ ρ) L - frobQ (L - gramQ ρ) (L - gramQ ρ) / 2)
      + ∑ p, ∑ q, |hQ h p q - (-(L - gramQ ρ)) p q| ≤ r

/-- A defect cut (Section D.4, method (ii), "Defect cuts"), as the deposit's function `check_cut`
tests it: the indices `i` with `act i`, each with one `j(i) ≠ i`, `L_{i j(i)} ≠ 0`, `a < b_i < 1`,
`θ_i ≥ 0` and `θ_i²(1 − b_i²) ≥ 1 − a²`, and the cut `⟨Ξ, G⟩ ≤ r` with
`r ≥ Σ̄ + Σ_i (θ_i − 1) + Σ|Ξ − H|`. -/
def DefCut (L : Matrix (Fin 12) (Fin 12) ℚ) (s : ℚ) (h : Matrix (Fin 12) (Fin 12) ℤ)
    (r : ℚ) : Prop :=
  ∃ (act : Fin 12 → Bool) (jj : Fin 12 → Fin 12) (bb KK : Fin 12 → ℚ),
    (∀ i, act i = true → i ≠ jj i ∧ L i (jj i) ≠ 0 ∧ 318 / 625 < bb i ∧ bb i < 1 ∧ 0 ≤ KK i
      ∧ 1 - (318 / 625 : ℚ) ^ 2 ≤ KK i ^ 2 * (1 - bb i ^ 2))
    ∧ s + ∑ i, (if act i then KK i - 1 else 0) + ∑ p, ∑ q, |hQ h p q - defH L act jj bb KK p q| ≤ r

/-- `M = Y + 2 Σ_t w_t Ξ_t` with `Y = y/2^30`, `w_t = k_t/2^30`, `Ξ_t = h_t/2^25`. -/
def mQ {N : ℕ} (y : Matrix (Fin 12) (Fin 12) ℤ) (h : Fin N → Matrix (Fin 12) (Fin 12) ℤ)
    (km : Fin N → ℕ) :
    Matrix (Fin 12) (Fin 12) ℚ :=
  Matrix.of fun i j => (y i j : ℚ) / 2 ^ 30 + 2 * ∑ t, (km t : ℚ) / 2 ^ 30 * hQ (h t) i j

/-- The ends of a box `[lo, hi]` chosen by the sign of `Y`. -/
def boxB (lo hi Y : Matrix (Fin 12) (Fin 12) ℚ) : Matrix (Fin 12) (Fin 12) ℚ :=
  Matrix.of fun i j => if 0 ≤ Y i j then hi i j else lo i j

/-- The exclusion of the pattern `L` at `e` by (D.5) with cuts (Section D.4, method (ii)), as the
deposit's functions `check_cut`, `contains` and `leaf_bound` test it: cuts `(h_t, r_t)`, each a far
cut or a defect cut, with symmetric `h_t`; a box `[lo, hi]` containing the cells of `L` at cap `c`,
with unit diagonal; a symmetric integer matrix `y`; multipliers `k_t`; an integer matrix
`T = D (L − M/2)`; an eigenvalue certificate for `T` with value `tot`; and
`e < tot/(2D²) + ½⟨M, L⟩ − ⅛‖M‖_F² − ½⟨Y, B⟩ − Σ_t w_t r_t`. -/
def ExclCert (L : Matrix (Fin 12) (Fin 12) ℚ) (c s E ll : ℚ) : Prop :=
  ∃ (N : ℕ) (h : Fin N → Matrix (Fin 12) (Fin 12) ℤ) (r : Fin N → ℚ) (km : Fin N → ℕ)
    (lo hi : Matrix (Fin 12) (Fin 12) ℚ) (y T : Matrix (Fin 12) (Fin 12) ℤ) (Dn : ℕ) (tot : ℚ),
    (∀ t i j, h t i j = h t j i)
    ∧ (∀ t, FarCut L E ll (h t) (r t) ∨ DefCut L s (h t) (r t))
    ∧ (∀ i j, i ≠ j → lo i j ≤ cellLoQ (L i j) c ∧ cellHiQ (L i j) c ≤ hi i j)
    ∧ (∀ i, lo i i = 1 ∧ hi i i = 1)
    ∧ (∀ i j, y i j = y j i) ∧ 0 < Dn
    ∧ (∀ i j, (T i j : ℚ) = Dn * (L i j - mQ y h km i j / 2))
    ∧ PhiCert T tot
    ∧ E < tot / (2 * (Dn : ℚ) ^ 2) +
        1 / 2 * frobQ (mQ y h km) L - 1 / 8 * frobQ (mQ y h km) (mQ y h km)
        - 1 / 2 * frobQ (yQ y (2 ^ 30)) (boxB lo hi (yQ y (2 ^ 30)))
        - ∑ t, (km t : ℚ) / 2 ^ 30 * r t

/-- The pattern `c` of the 28 as a rational matrix. -/
def classQ (c : Fin 28) : Matrix (Fin 12) (Fin 12) ℚ := Matrix.of fun i j => (class2 c i j : ℚ) / 2

/-- The pattern `c` of the 4 at `18/100` as a rational matrix. -/
def classQ18 (c : Fin 4) : Matrix (Fin 12) (Fin 12) ℚ :=
    Matrix.of fun i j => (class18 c i j : ℚ) / 2

/-- The certificate of a gap `e` at `(Σ̄, 3/4)` by exclusion (Section D.6, "Gaps by exclusion"), as
the deposit's function `check_file` tests it: a cap `c` allowed by Lemma D.2 (`c ≥ c_*`, or
`Σ̄/2 ≤ 1 − a` and `κ_a(Σ̄/2) ≤ c`), a rational `t ≥ 0` with `t² ≤ 3` and `t ≤ t_0`
(`ℓ = 3t² − t⁴/2`), both in a form without square roots, and for each of the 28 patterns either
twelve roots, no two equal or opposite, with Gram matrix the pattern and `e ≤ ℓ`, or an exclusion
`ExclCert`. -/
def ExclCheck (s E : ℚ) : Prop :=
  ∃ c t : ℚ,
    (87 / 100 ≤ c ∨ (s / 2 ≤ 1 - 318 / 625 ∧ 0 ≤ c - 318 / 625 * (1 - s / 2)
      ∧ (1 - (318 / 625 : ℚ) ^ 2) * (s / 2) * (2 - s / 2) ≤ (c - 318 / 625 * (1 - s / 2)) ^ 2))
    ∧ 0 ≤ t ∧ t ^ 2 ≤ 3 ∧ 0 ≤ 2 * (3 / 4 : ℚ) - 2 * s - 4 * t ^ 2 - 2 * s
    ∧ 32 * t ^ 2 * s ≤ (2 * (3 / 4 : ℚ) - 2 * s - 4 * t ^ 2 - 2 * s) ^ 2
    ∧ ∀ k : Fin 28, HalfFrameCert (classQ k) E (3 * t ^ 2 - t ^ 4 / 2)
        ∨ ExclCert (classQ k) c s E (3 * t ^ 2 - t ^ 4 / 2)

end

end D4Packing.Bridge

end

/-! ## The finite bridge checks -/

section

namespace D4Packing.Bridge

/-- The check of the row `m = 9` (Section D.6, "Bounds on 𝓕"): the grid test `TriGridCheck`
passes for the 13 terms for (D.3) with `m = 9`, `n = 6`, grid width `1/8000`, the cells
`−8000 ≤ pp < −6960` of `p ∈ [−1, −c_*]` and `−6960 ≤ X < 4071` of `[−c_*, a]`, and the bound
`1.5991602`. (Asserted by the deposit program `tri_check.py` run on `tri_9.json` at
`D = 8000` with cap `318/625`, which prints the rational bound `159916023381/10¹¹`: its end
values, its Chebyshev bounds for `|g″|`, its integer enclosure of `y` and its minimum over cells are
the ones quantified here, and a cell `Y` compatible here lies in the program's range of `y` for
every integer root it may use.) -/
def TriM9Check : Prop := TriGridCheck 13 tri9K tri9V tri9W 9 6 8000 (-6960) 4071 (15991602 / 10 ^ 7)

/-- The check of the row `m = 10`: as `TriM9Check`, for the 11 terms for (D.3) with `m = 10`,
`n = 4` and the bound `1.4082434` (`tri_10.json`; the program prints
`140824342191/10¹¹`). -/
def TriM10Check : Prop :=
    TriGridCheck 11 tri10K tri10V tri10W 10 4 8000 (-6960) 4071 (14082434 / 10 ^ 7)

/-- The check of the row `m = 11`: as `TriM9Check`, for the 11 terms for (D.3) with `m = 11`,
`n = 2` and the bound `1.0769207` (`tri_11.json`; the program prints
`107692076607/10¹¹`). -/
def TriM11Check : Prop :=
    TriGridCheck 11 tri11K tri11V tri11W 11 2 8000 (-6960) 4071 (10769207 / 10 ^ 7)

/-- The check of the row `m = 12`, `Σ ≤ 3/10` (Section D.5, item (c), and Section D.6): for each of
the 132 boxes `Σ ∈ [j/100, (j + 1)/100]`, `ε₁₀ ∈ [k/50, min((k + 1)/50, 13/100)]` with
`0 ≤ j < 30`, `0 ≤ k < 7` and `4k ≤ j + 1`, the grid test `BoxGridCheck` of item (c) passes with
the multipliers, gap and cap in `D4Packing.StatementData.BridgeBoxes` and the bound `1.1184144`. (Asserted by the deposit
program `check_rank_s.py`, with `rank_bands.py`, run
on each box of `boxes.json` at `D = 16000` by `recompute_h.py`, which compares each value
with `box_bounds.txt`, and `check_boxes.py`, whose least value is `699009/625000 = 1.1184144`: the
Chebyshev bounds are `maxabs`, the end values `lower_grid`, the ranges `rank_ranges`, each of whose
steps is one of the narrowing rules, the cap test `abscap(rr[10][1]) <= cap`, the enclosure of `y`
as in `TriM9Check`, the order terms the floors `fl(order[i]*(j+(order[i]<0))/D*SCALE)`, and the
minimum over nondecreasing bins with the two bounds on their sum the program's dynamic
program.) -/
def BoxesCheck : Prop :=
  ∀ j k : ℕ, j < 30 → k < 7 → 4 * k ≤ j + 1 →
    BoxGridCheck (boxRaw j k).mult ((j : ℚ) / 100) (((j : ℚ) + 1) / 100) ((k : ℚ) / 50)
      (min (((k : ℚ) + 1) / 50) (13 / 100)) (boxRaw j k).e (boxRaw j k).cap (11184144 / 10 ^ 7)

/-- The values `X`, upper bounds on `E_all`, of the rows `(c, b) = (3564/4096, n/100)` of the line
tables that the boxes use (Section D.6, "Line tables"; in the deposit, `line_table.out`). -/
def lineX : ℕ → ℚ
  | 7 => 70000 / 10 ^ 6
  | 10 => 100000 / 10 ^ 6
  | 11 => 110000 / 10 ^ 6
  | 12 => 158843 / 10 ^ 6
  | 13 => 215498 / 10 ^ 6
  | 14 => 252671 / 10 ^ 6
  | 15 => 283691 / 10 ^ 6
  | 16 => 311123 / 10 ^ 6
  | 17 => 337017 / 10 ^ 6
  | _ => 0

/-- The check of the ten rows of the line tables that the boxes use (Section D.6, "Line tables"):
for the row `c = 2458/4096`, `b = 26/100`, with the 28 patterns (`classQ`) and the value
`X = 0.573281`, and for the rows `c = 3564/4096`, `b = n/100`, `n ∈ {7, 10, 11, …, 17}`, with the
4 patterns at `18/100` (`classQ18`) and the values `lineX n`, every pattern has a certificate
`DEAD` (a Lagrangian bound (D.5) above `b`, with the eigenvalue certificate `PhiCert`), `ALIVE`
(a half-frame and the line-table inequality with value at most `X + 10⁻⁶`), or `D4` (the pattern
is the Gram matrix of a half-frame and `b ≤ X + 10⁻⁶`). (Asserted by the deposit program
`check_lines.py` on the files `lines_<c>_<n>.cert`: `dead_bound`, `alive_bound`, `halfframe`,
`phi_low`, and the test that every bound is at most `X + 10⁻⁶`.) -/
def LineRowsCheck : Prop :=
  LineRowCheck classQ (2458 / 4096) (26 / 100) (573281 / 10 ^ 6)
  ∧ ∀ n : ℕ, n ∈ ({7, 10, 11, 12, 13, 14, 15, 16, 17} : Finset ℕ) →
      LineRowCheck classQ18 (3564 / 4096) ((n : ℚ) / 100) (lineX n)

/-- The check of the six gaps that the boxes use (Section D.6, "Gaps by exclusion"): the gaps
`13/50` at `Σ̄ = 1/25`, `23/100` at `1/20`, `21/100` at `3/50`, `19/100` at `17/200`, `9/50` at
`19/200` and `2/25` at `23/100`, all at `R² = 3/4`, each have an exclusion certificate `ExclCheck`:
a cap allowed by Lemma D.2, a rational `t ≤ t_0`, and for each of the 28 patterns either a
half-frame with that Gram matrix or a Lagrangian bound (D.5) above the gap with defect cuts and far
cuts. (Asserted by the deposit programs `checker.py`, through `check_file`, `check_cut`,
`contains`, `leaf_bound`, `rawphi_low`, `half_frame` and the tests of `TOP` and `LIMIT`, and
`budgets_used.py`, on the six files `A_*.cert.gz` listed in `exclusion_gaps.txt`; in these files
every pattern has one node, with no sign split, and every cut is `FAR1` or `DEFECT`.) -/
def ExclChecks : Prop :=
  ExclCheck (1 / 25) (13 / 50) ∧ ExclCheck (1 / 20) (23 / 100) ∧ ExclCheck (3 / 50) (21 / 100)
  ∧ ExclCheck (17 / 200) (19 / 100) ∧ ExclCheck (19 / 200) (9 / 50) ∧ ExclCheck (23 / 100) (2 / 25)

end D4Packing.Bridge

end

/-! ## D4Packing.Bridge.CoverBlock -/

section

namespace D4Packing.Bridge
open Finset
noncomputable section

/-- An integer matrix as a real matrix. -/
def castZ {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j => (T i j : ℝ)

/-- An eigenvalue enclosure: the integer matrix `T` is symmetric and its `l`-th largest eigenvalue
(with multiplicity, `l = 0, …, n − 1`) lies in `[lo_l, hi_l]`, as the deposit's function
`rawphi_lower` derives from enclosures of the roots of the exact characteristic polynomial. -/
def EigEncl {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) (lo hi : Fin n → ℚ) : Prop :=
  ∃ hT : (castZ T).IsHermitian, ∀ l : Fin n,
    (lo l : ℝ) ≤ eigM (castZ T) hT l.val ∧ eigM (castZ T) hT l.val ≤ (hi l : ℝ)

/-- The term of `rawphi_lower` for the `l`-th largest eigenvalue with enclosure `[lo, hi]`: for
`l ≥ 4`, `lo²` if `lo > 0`, else `hi²` if `hi < 0`, else `0`; for `l < 4`, `hi²` if `hi < 0`, else
`0`. -/
def rawTerm (l : ℕ) (lo hi : ℚ) : ℚ :=
  if 4 ≤ l then (if 0 < lo then lo ^ 2 else if hi < 0 then hi ^ 2
      else 0) else (if hi < 0 then hi ^ 2 else 0)

/-- The value of `rawphi_lower`: a lower bound for `2𝒟(T) = Σ_{l<4} min{μ_l, 0}² + Σ_{l≥4} μ_l²`
from the enclosures of the eigenvalues `μ_l`. -/
def rawLow {n : ℕ} (lo hi : Fin n → ℚ) : ℚ := ∑ l : Fin n, rawTerm l.val (lo l) (hi l)

/-- An eigenvalue enclosure of `T` whose bound `rawLow` exceeds `b`, so that `2𝒟(T) > b`. -/
def RawPhiGt {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) (b : ℚ) : Prop :=
  ∃ lo hi : Fin n → ℚ, EigEncl T lo hi ∧ b < rawLow lo hi

/-- The cap `a = 891/1024 = 3564/4096` of Lemma D.6. -/
def a26 : ℚ := 891 / 1024

/-- The end `B_ij` of the cell of the letter `l ∈ {−1, 0, 1}` chosen by the sign of `y ≠ 0`, as in
the deposit's function `check_lagr`: for `y > 0` the upper end (`a`, `¼`, `−¼` for `l = 1, 0, −1`),
for `y < 0` the lower end (`¼`, `−¼`, `−a`). -/
def endB (l y : ℤ) : ℚ :=
  if 0 < y then (if l = 1 then a26 else if l = 0 then 1 / 4 else -(1 / 4))
  else (if l = 1 then 1 / 4 else if l = 0 then -(1 / 4) else -a26)

/-- A Lagrangian discard, as the deposit's function `check_lagr` tests it: a symmetric integer
matrix `y` (`Y = y/2^q`) with an eigenvalue enclosure of `T = 2^q U − y = 2^{q+1}(L − Y/2)`
(`L = U/2`) such that `b < rawLow(T)/(2·4^{q+1}) + lin/(2·2^q) − sq/(8·4^q)`, where
`lin = Σ_{i≠j, y_ij≠0} y_ij (U_ij/2 − B_ij)` and `sq = Σ_{i,j} y_ij²`; the right side is at most
`𝒟(L − Y/2) + ½⟨Y, L − B⟩ − ⅛‖Y‖_F²`, the right side of (D.5) with `M = Y`. -/
def LagGt {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) (b : ℚ) : Prop :=
  ∃ (q : ℕ) (y : Matrix (Fin n) (Fin n) ℤ) (lo hi : Fin n → ℚ),
    (∀ i j, y i j = y j i)
    ∧ EigEncl (Matrix.of fun i j => 2 ^ q * U i j - y i j) lo hi
    ∧ b < rawLow lo hi / (2 * 4 ^ (q + 1))
        + (∑ i, ∑ j, if i = j ∨ y i j = 0 then 0
            else (y i j : ℚ) * ((U i j : ℚ) / 2 - endB (U i j) (y i j))) / (2 * 2 ^ q)
        - (∑ i, ∑ j, (y i j : ℚ) ^ 2) / (8 * 4 ^ q)

end

end D4Packing.Bridge

end

/-! ## Certificates for the search in Lemma D.6 -/

section

namespace D4Packing.Bridge
noncomputable section

/-- A `12 × 12` integer matrix of letters: twice a rounding (`−1, 0, 1` for `−½, 0, ½`, diagonal
`2`). -/
abbrev M12 := Matrix (Fin 12) (Fin 12) ℤ

/-- The `n × n` block of `C` on the indices `e 0, …, e (n−1)`. -/
def blockZ {n : ℕ} (C : M12) (e : Fin n → Fin 12) : Matrix (Fin n) (Fin n) ℤ :=
    Matrix.of fun a b => C (e a) (e b)

/-- The indices `0, …, n − 1` (for `n ≤ 12`). -/
def lev (n : ℕ) : Fin n → Fin 12 := fun a => ⟨a.val % 12, Nat.mod_lt _ (by norm_num)⟩

/-- The indices `0, …, m, kk` (for `m < kk`): the first `m + 1` vectors and the added one. -/
def pre (m : ℕ) (kk : Fin 12) : Fin (m + 2) → Fin 12 :=
  fun a => if a.val ≤ m then ⟨a.val % 12, Nat.mod_lt _ (by norm_num)⟩ else kk

/-- The extension of the matrix `P` of level `kk` by the row `r`: `P` on the indices `< kk`, `r` in
row and column `kk`, and `2` at `(kk, kk)`. -/
def extZ (P : M12) (kk : Fin 12) (r : Fin 12 → ℤ) : M12 := Matrix.of fun i j =>
  if i.val < kk.val ∧ j.val < kk.val then P i j
  else if i.val < kk.val ∧ j = kk then r i
  else if i = kk ∧ j.val < kk.val then r j
  else if i = j then 2 else 0

/-- The test `valid_letters` of the deposit's program, applied to every matrix of every level: on
the indices `< k` the matrix is symmetric, has diagonal `2` and off-diagonal entries in
`{−1, 0, 1}`. -/
def Valid (k : ℕ) (P : M12) : Prop :=
  (∀ i j : Fin 12, i.val < k → j.val < k → P i j = P j i) ∧ (∀ i : Fin 12, i.val < k → P i i = 2)
    ∧ ∀ i j : Fin 12, i.val < k → j.val < k → i ≠ j → P i j = -1 ∨ P i j = 0 ∨ P i j = 1

/-- The rows the program adds to a matrix of level `k`: entries in `{−1, 0, 1}`, an entry `−1` only
after a nonzero entry (so the first nonzero entry is `+1`), and entries with index `≥ k` equal to
`0` (unused). -/
def RowOK (k : ℕ) (r : Fin 12 → ℤ) : Prop :=
  (∀ i, r i = -1 ∨ r i = 0 ∨ r i = 1) ∧ (∀ i : Fin 12, k ≤ i.val → r i = 0)
    ∧ ∀ i, r i = -1 → ∃ j, j < i ∧ r j ≠ 0

/-- A permutation and sign changes carrying the matrix `C` of level `k` to `U`: a permutation `p` of
the indices `< k` and signs `d` with `U_ij = d_i d_j C_{p(i) p(j)}`. -/
def SignedPerm (k : ℕ) (C U : M12) : Prop :=
  ∃ (p : Equiv.Perm (Fin 12)) (d : Fin 12 → ℤ), (∀ i : Fin 12, k ≤ i.val → p i = i) ∧
    (∀ i, d i = 1 ∨ d i = -1)
    ∧ ∀ i j : Fin 12, i.val < k → j.val < k → U i j = d i * d j * C (p i) (p j)

/-- `β_k = E₀ k (k − 1)/132`, the bound on the line energy of the first `k` vectors in the proof of
Lemma D.6. -/
def beta (E0 : ℚ) (k : ℕ) : ℚ := E0 * k * (k - 1) / 132

/-- The steps of the search. For every matrix `P` of level `k = 1, …, 11` and every row `r` that may
be added: either the first entries `r_0 … r_m` (`m < k`) are discarded, the block on the indices
`0, …, m` and the added one having `2𝒟 > 8 β_{k+1}` by an eigenvalue enclosure; or a permutation and
sign changes carry the extension to a matrix `U` with valid letters which is in level `k + 1` or is
discarded by a Lagrangian bound `> β_{k+1}` at the cap `891/1024`. -/
def StepOK (E0 : ℚ) (R : ℕ → List M12) : Prop :=
  ∀ k, 1 ≤ k → ∀ hk : k < 12, ∀ P ∈ R k, ∀ r : Fin 12 → ℤ, RowOK k r →
    (∃ m, m < k ∧ RawPhiGt (blockZ (extZ P ⟨k, hk⟩ r) (pre m ⟨k, hk⟩)) (8 * beta E0 (k + 1)))
    ∨ ∃ U : M12, SignedPerm (k + 1) (extZ P ⟨k, hk⟩ r) U ∧ Valid (k + 1) U
        ∧ (U ∈ R (k + 1) ∨ LagGt (blockZ U (lev (k + 1))) (beta E0 (k + 1)))

/-- The certificate of the search for Lemma D.6 at the bound `E0` and the cap `891/1024`, as
`c26_levels.py` tests it: lists `R 1, …, R 12` with `R 1` containing the matrix `[2]`, the steps
`StepOK`, and every matrix of level 12 carried by a permutation and sign changes to one of the
matrices `Ls c` of the patterns (`Ls_c[i][j] d_i d_j = P[p_i][p_j]`). -/
def CoverCheck {ι : Type} (Ls : ι → Fin 12 → Fin 12 → ℤ) (E0 : ℚ) : Prop :=
  ∃ R : ℕ → List M12, (∃ P, P ∈ R 1 ∧ Valid 1 P) ∧ StepOK E0 R
    ∧ ∀ P ∈ R 12, ∃ (c : ι) (p : Equiv.Perm (Fin 12)) (d : Fin 12 → ℤ), (∀ i, d i = 1 ∨ d i = -1)
        ∧ ∀ i j, Ls c i j * d i * d j = P (p i) (p j)

end

end D4Packing.Bridge

end

/-! ## D4Packing.Bridge.FromChecks -/

section

namespace D4Packing.Bridge
noncomputable section

/-- The search of Lemma D.6 at `13/50`: the certificate of the search for the 28 patterns (`class2`,
the entries doubled) at the bound `13/50` and the cap `891/1024 = 3564/4096` exists, with its level
lists, eigenvalue enclosures, Lagrangian discards and signed permutations as `CoverCheck` states
them (the test of the deposit's `c26_levels.py`). -/
def C26CoverCheck : Prop := CoverCheck class2 (13 / 50)

/-- The search of Lemma D.6 at `18/100`: the same for the 4 patterns `class18` at the bound `18/100`
and the cap `891/1024`. -/
def C18CoverCheck : Prop := CoverCheck class18 (18 / 100)

end

end D4Packing.Bridge

end

/-! ## D4Packing.Cases.Common -/

section

namespace D4Packing.Cases

open D4Packing.PackingBounds Real Finset
open scoped InnerProductSpace

/-- `κ(y, z) = (y² + z² − 4)/(2yz)`, as in (4.1). -/
noncomputable def kap (y z : ℝ) : ℝ := (y ^ 2 + z ^ 2 - 4) / (2 * y * z)

end D4Packing.Cases

end

/-! ## D4Packing.Cases.Pairs.Basic -/

section

namespace D4Packing.CasePairs

open D4Packing.PackingBounds Real Finset D4Packing.Cases

variable {κ : Type*}

/-- The mark set `{0 ≤ u_i ≤ ū_{r_i}, Σ u_i = 1}` of Lemma 4.2. -/
def Ubox {n : ℕ} (cls : Fin n → κ) (h : κ → ℝ) : Set (Fin n → ℝ) :=
  {u | (∀ i, 0 ≤ u i ∧ u i ≤ h (cls i)) ∧ ∑ i, u i = 1}

/-- The caps (4.2) with constants `b_rs` in place of `κ(a_r, a_s)`:
`min{κ(v_r, v_s), b_rs + w_rs u + w_sr u', 1 − 2/2.64²}`. -/
noncomputable def capGen (v : κ → ℝ) (b w : κ → κ → ℝ) (r s : κ) (u u' : ℝ) : ℝ :=
  min (kap (v r) (v s)) (min (b r s + w r s * u + w s r * u') (1 - 2 / 2.64 ^ 2))

/-- `T = Σ_r n_r K₁(a_r) − 24 + σ`, written as a sum over the points. -/
noncomputable def chordT {n : ℕ} (cls : Fin n → κ) (a : κ → ℝ) (σ : ℝ) : ℝ :=
  ∑ i, K1 (a (cls i)) - 24 + σ

/-- `A_r = (K₁(a_r) − K₁(v_r))/T`. -/
noncomputable def chordA (a v : κ → ℝ) (T : ℝ) (r : κ) : ℝ := (K1 (a r) - K1 (v r)) / T

/-- `d_r = (v_r − a_r)/A_r` (`0` when `a_r = v_r`). -/
noncomputable def chordD (a v : κ → ℝ) (T : ℝ) (r : κ) : ℝ := (v r - a r) / chordA a v T r

/-- `w_rs = (d_r/(2a_s))(1 + (4 − a_s²)/(a_r v_r))`, as `wcap` of `Cases/Steps.lean`. -/
noncomputable def slopeW (a v d : κ → ℝ) (r s : κ) : ℝ :=
  d r / (2 * a s) * (1 + (4 - a s ^ 2) / (a r * v r))

/-- The constants `κ(a_r, a_s)` of (4.2). -/
noncomputable def kapA (a : κ → ℝ) (r s : κ) : ℝ := kap (a r) (a s)

end D4Packing.CasePairs

end

/-! ## D4Packing.Cases.Pairs.Hyps -/

section

namespace D4Packing.CasePairs

open D4Packing.PackingBounds Real Finset D4Packing.Cases

variable {κ : Type*}

/-- The mark bounds `ū_r = min{1, (v_r − a_r)/d_r}` of Lemma 6.3. -/
noncomputable def stepH (a v d : κ → ℝ) (r : κ) : ℝ := min 1 ((v r - a r) / d r)
/-- The shortened upper ends `v'_r = min{v_r, a_r + d_r}` of Lemma 6.3. -/
noncomputable def stepV (a v d : κ → ℝ) (r : κ) : ℝ := min (v r) (a r + d r)

end D4Packing.CasePairs

end

/-! ## D4Packing.Hypotheses.Pole -/

section

namespace D4Packing.Hypotheses

open D4Packing.Capture D4Packing.Capture.Files

/-- The certificate checks of Section 5 and Appendix D. Each field states that data passing the
printed tests exist; the three slice fields are statements about the texts `data/slices/*.txt`,
which the Lean files read. -/
structure PoleChecks : Prop where
  /-- Proposition 5.3, the range `t_σ(W) ≤ 49/100` (Section D.6): the 48 cell rows and the three
  ladder rows have checked coefficient data. -/
  captureA : CapADataCheck
  /-- Proposition 5.3, the range `49/100 ≤ t_σ(W) ≤ 3/4` (Section D.6): the three certificates on
  `[49/100, 1521/2500]`, `[1521/2500, 289/400]` and `[289/400, 3/4]`. -/
  captureB : CapBDataCheck
  /-- Lemma D.6: the rounding-search certificate at `E₀ = 13/50` and cap `891/1024`, with 28
  classes. -/
  cover26 : D4Packing.Bridge.C26CoverCheck
  /-- Lemma D.6: the rounding-search certificate at `E₀ = 18/100`, with 4 classes. -/
  cover18 : D4Packing.Bridge.C18CoverCheck
  /-- Section D.2: (D.3) with the stored multipliers gives `𝓕 ≥ 1.5991602` (the paper prints `1.59`)
  for `m = 9`. -/
  tri9 : D4Packing.Bridge.TriM9Check
  /-- Section D.2: (D.3) with the stored multipliers gives `𝓕 ≥ 1.4082434` (the paper prints `1.40`)
  for `m = 10`. -/
  tri10 : D4Packing.Bridge.TriM10Check
  /-- Section D.2: (D.3) with the stored multipliers gives `𝓕 ≥ 1.0769207` (the paper prints `1.07`)
  for `m = 11`. -/
  tri11 : D4Packing.Bridge.TriM11Check
  /-- Section D.5: the 132 boxes for `Σ ≤ 3/10` give `𝓕 ≥ 1.1184144` (the paper prints `1.11`). -/
  boxes : D4Packing.Bridge.BoxesCheck
  /-- Section D.6, line tables: the ten pairs `(c, b)` that the boxes use, with the values `X` of
  the certificate package (which the paper does not print). -/
  lines : D4Packing.Bridge.LineRowsCheck
  /-- Section D.6, gaps by exclusion: the six gaps at `R² = 3/4`. -/
  exclusions : D4Packing.Bridge.ExclChecks
  /-- Proposition 5.7 for `φ = 17/5`: the certificate `lo.txt` passes its checks with `V_CERT ≤ 2`.
  -/
  lo : SliceFileCoeff fileProg fileCertLo (17 / 5) 2
  /-- Proposition 5.7 for `φ = 89/10`: the certificate `hi.txt` passes its checks with
  `V_CERT ≤ 25/2`. -/
  hi : SliceFileCoeff fileProg fileCertHi (89 / 10) (25 / 2)
  /-- Proposition 5.7 for `φ = 154/5`: the certificate `top.txt` passes its checks with
  `V_CERT ≤ 150`. -/
  top : SliceFileCoeff fileProg fileCertTop (154 / 5) 150

end D4Packing.Hypotheses

end

/-! ## D4Packing.Cases.Pairs.Chord -/

section

namespace D4Packing.CasePairs

open D4Packing.PackingBounds Real Finset D4Packing.Cases

/-- The classes: the first `N` points in class `0`, the others in class `1`. -/
def cls2 {n : ℕ} (N : ℕ) : Fin n → Fin 2 := fun i => if i.val < N then 0 else 1

/-- The lower window ends `a₀ = 2` and `a₁ = 2.115246`. -/
noncomputable def aStd (r : Fin 2) : ℝ := if r = 0 then 2 else 2.115246
/-- The upper window ends `v₀ = 2.11525` and `v₁ = 2.572730`. -/
noncomputable def vStd (r : Fin 2) : ℝ := if r = 0 then 2.11525 else 2.572730

/-- `T = N + m K₁(2.115246) − 24 + σ` of Lemma 4.2 for the two classes. -/
noncomputable def Tstd (N m : ℕ) (σ : ℝ) : ℝ := N + m * K1 2.115246 - 24 + σ

/-- The mark bounds `ū_r = min{1, A_r}` for the two classes. -/
noncomputable def hStd (N m : ℕ) (σ : ℝ) (r : Fin 2) : ℝ := min 1 (chordA aStd vStd (Tstd N m σ) r)

end D4Packing.CasePairs

end

/-! ## D4Packing.Cases.Pairs.FixedSteps -/

section

namespace D4Packing.CasePairs

open D4Packing.PackingBounds Real Finset D4Packing.Cases

/-- The lower window ends of Lemma 6.6: `2` for the 23 points, `2.115` for the two others. -/
noncomputable def a2302 (r : Fin 2) : ℝ := if r = 0 then 2 else 2.115
/-- The upper window ends of Lemma 6.6: `2.11525` and `2.64`. -/
noncomputable def v2302 (r : Fin 2) : ℝ := if r = 0 then 2.11525 else 2.64
/-- The steps of Lemma 6.6: `0.12162` and `0.159`. -/
noncomputable def d2302 (r : Fin 2) : ℝ := if r = 0 then 0.12162 else 0.159

end D4Packing.CasePairs

end

/-! ## D4Packing.Cases.Pairs.Pair2725 -/

section

namespace D4Packing.CasePairs

open D4Packing.PackingBounds Real Finset D4Packing.Cases

/-- The constants `(b₀₀, b₀₁, b₁₁) = (0.5, 0.528812, 0.553)` of the certificate of Proposition
6.1. -/
noncomputable def b2725 (r s : Fin 2) : ℝ :=
    if r = 0 ∧ s = 0 then 0.5 else if r = 1 ∧ s = 1 then 0.553 else 0.528812

/-- The slopes `w = ((0.174718, 0.146679), (0.410867, 0.354625))` of the certificate, row `r`,
column `s`. -/
noncomputable def w2725 (r s : Fin 2) : ℝ :=
  if r = 0 then (if s = 0 then 0.174718 else 0.146679) else (if s = 0 then 0.410867 else 0.354625)

/-- The mark bounds `ū = (0.164909, 0.278366)` of the certificate. -/
noncomputable def h2725 (r : Fin 2) : ℝ := if r = 0 then 0.164909 else 0.278366

end D4Packing.CasePairs

end

/-! ## D4Packing.Cases.Pairs.ChordGen -/

section

namespace D4Packing.CasePairs

open D4Packing.PackingBounds Real Finset D4Packing.Cases

/-- The mark bounds `ū_r = min{1, A_r}`, the least that Lemma 4.2 allows. -/
noncomputable def hmin {κ : Type} {n : ℕ} (cls : Fin n → κ) (a v : κ → ℝ) (σ : ℝ) (r : κ) : ℝ :=
  min 1 (chordA a v (chordT cls a σ) r)

/-- The function on two classes with values `x`, `y`. -/
noncomputable def f2 (x y : ℝ) : Fin 2 → ℝ := fun r => if r = 0 then x else y
/-- The function on three classes with values `x`, `y`, `z`. -/
noncomputable def f3 (x y z : ℝ) : Fin 3 → ℝ := fun r => if r = 0 then x else if r = 1 then y else z

end D4Packing.CasePairs

end

/-! ## D4Packing.Cases.Pairs.Pair2724 -/

section

namespace D4Packing.CasePairs

open D4Packing.PackingBounds Real Finset D4Packing.Cases

/-- Three classes on 27 points: the first 24, the 25th, and the last two. -/
def cls3 : Fin 27 → Fin 3 := fun i => if i.val < 24 then 0 else if i.val < 25 then 1 else 2

/-- The windows `[a, b]` of the least outer norm in the first five pieces. -/
noncomputable def win2724A : List (ℝ × ℝ) :=
  [(2.115246, 2.14), (2.14, 2.16), (2.16, 2.18), (2.18, 2.20), (2.20, 2.22)]

/-- The windows `[a, b]` of the least outer norm in the four pieces with three classes. -/
noncomputable def win2724B : List (ℝ × ℝ) :=
    [(2.22, 2.24), (2.24, 2.26), (2.26, 2.28), (2.28, 2.30)]

end D4Packing.CasePairs

end

/-! ## D4Packing.Cases.Pairs.Ladders -/

section

namespace D4Packing.CasePairs

open D4Packing.PackingBounds Real Finset D4Packing.Cases

/-- The rows `(m, R_m, η_m)` of Table 3 for 21 inner points and `m = 6, …, 9`. -/
noncomputable def rungs21 : List (ℕ × ℝ × ℝ) :=
  [(6, 2.425, 0.1416), (7, 2.45, 0.08042), (8, 2.470, 0.03345), (9, 2.492, 0.00008)]

/-- The rows `(m, R_m, η_m)` of Table 3 for 22 inner points and `m = 6, …, 9`. -/
noncomputable def rungs22 : List (ℕ × ℝ × ℝ) :=
  [(6, 2.485, 0.0622), (7, 2.500, 0.0332), (8, 2.517, 0.01265), (9, 2.535, 0.00008)]

end D4Packing.CasePairs

end

/-! ## D4Packing.Cases.Pairs.Assembly -/

section

namespace D4Packing.CasePairs

open D4Packing.PackingBounds Real Finset D4Packing.Cases

/-- The 23 ordinary pairs of Section 6.1 closed by `StdCheck`: `(28,25)`–`(31,25)`,
`(29,24)`–`(31,24)`, `(26,25)`, `(27,26)`, `(28,26)`–`(31,26)`, `(28,27)`–`(31,27)` and
`(32,22)`–`(32,27)`. -/
def stdPairs : List (ℕ × ℕ) :=
  [(28, 25), (29, 25), (30, 25), (31, 25), (29, 24), (30, 24), (31, 24),
   (26, 25), (27, 26), (28, 26), (29, 26), (30, 26), (31, 26), (28, 27), (29, 27), (30, 27),
       (31, 27),
   (32, 22), (32, 23), (32, 24), (32, 25), (32, 26), (32, 27)]

end D4Packing.CasePairs

end

/-! ## D4Packing.Cases.Pairs.Pair2824 -/

section

namespace D4Packing.CasePairs

open D4Packing.PackingBounds Real Finset D4Packing.Cases

/-- The windows `[a, b]` of the least outer norm in the first five pieces of `(28,24)`. -/
noncomputable def win2824 : List (ℝ × ℝ) :=
  [(2.115246, 2.16), (2.16, 2.19), (2.19, 2.22), (2.22, 2.235), (2.235, 2.25)]

end D4Packing.CasePairs

end

/-! ## D4Packing.Cases.Pairs.LemmaE1c.Main -/

section

namespace D4Packing.CasePairs

open D4Packing.PackingBounds Real Finset D4Packing.Cases

/-- The rows of Table 3 for 23 inner points as `(m − 2, R_m, η_m, d_m)`. -/
noncomputable def rungs23d : List (ℕ × ℝ × ℝ × ℝ) :=
  [(1, 2.455, 0.039, 0.284066), (2, 2.520, 0.0195, 0.510426), (3, 2.545, 0.0105, 0.759886),
   (4, 2.556, 0.0054, 1.016693), (5, 2.563, 0.0025, 1.277182), (6, 2.566, 0.00008, 1.535100)]

end D4Packing.CasePairs

end

/-! ## D4Packing.Engine.Positivity -/

section

namespace D4Packing.Engine
open Matrix Finset D4Packing.PackingBounds

/-- The zonal harmonics of `S³` normalized by `Z_k(1) = 1`: `Z_k = U_k/(k + 1)`, `U_k` the Chebyshev
polynomials of the second kind. -/
noncomputable def Zk (k : ℕ) (x : ℝ) : ℝ := D4Packing.TwoClass.Uk k x / (k + 1)

/-- The polynomials `H_k` of Section 4.1, by the properties printed there: `H_0 = 1`, `H_1 = z − xy`
and `(k + 1) H_{k+1} = (2k + 1)(z − xy) H_k − k(1 − x²)(1 − y²) H_{k−1}` (`Hk_zero`, `Hk_one`,
`Hk_rec`). -/
noncomputable abbrev Hk (k : ℕ) (x y z : ℝ) : ℝ := D4Packing.TwoClass.Hk k x y z

/-- The left side of Lemma 4.1 (b),
`eᵀFe + 2 Σ_{j ≠ i} eᵀFq_j + Σ_{j,l ≠ i} q_jᵀFq_l H_k(x_ij, x_il, x_jl)`, for the fixed index `i`
(`q i` is not used). -/
noncomputable def formB {ι m : Type*} [Fintype ι] [DecidableEq ι] [Fintype m] (x : ι → E4) (i : ι)
    (F : Matrix m m ℝ) (q : ι → m → ℝ) (k : ℕ) (e : m → ℝ) : ℝ :=
  e ⬝ᵥ F *ᵥ e + 2 * ∑ j ∈ univ.erase i, e ⬝ᵥ F *ᵥ q j
    + ∑ j ∈ univ.erase i, ∑ l ∈ univ.erase i,
        (q j ⬝ᵥ F *ᵥ q l) * Hk k (inner ℝ (x i) (x j)) (inner ℝ (x i) (x l)) (inner ℝ (x j) (x l))

end D4Packing.Engine

end

/-! ## D4Packing.Engine.ThreePointForms -/

section

namespace D4Packing.Engine
open Finset Matrix D4Packing.PackingBounds
open scoped Classical

variable {ι C : Type*} [Fintype ι] [Fintype C]

/-- The number of powers `1, x, …, x^{D−k}` (none if `D < k`). -/
def blen (D : ℤ) (k : ℕ) : ℕ := (D - k + 1).toNat

/-- The index set of `F_{α,r,k}`: a first coordinate, for `k = 0` only, and for each class `s` a
block for the powers `x⁰, …, x^{D[r,s]−k}` (`D s` stands for `D_α[r,s]`, with `r` fixed). -/
abbrev IdxA (C : Type*) [Fintype C] (D : C → ℤ) (k : ℕ) : Type _ :=
  Fin (if k = 0 then 1 else 0) ⊕ (Σ s : C, Fin (blen (D s) k))

/-- The vector `e`: any value on the first coordinate (present for `k = 0` only), `0` elsewhere. -/
def eA {D : C → ℤ} {k : ℕ} (a : Fin (if k = 0 then 1 else 0) → ℝ) : IdxA C D k → ℝ := Sum.elim a 0

/-- The vector `q_j` of Lemma 4.4 (a) at the root `i`: `(1, x_ij, …, x_ij^{D[r, r_j]−k})` in the
block of the class of `j`. -/
noncomputable def qA (D : C → ℤ) (k : ℕ) (cls : ι → C) (x : ι → E4) (i j : ι) : IdxA C D k → ℝ
  | Sum.inl _ => 0
  | Sum.inr ⟨s, t⟩ => if cls j = s then (inner ℝ (x i) (x j)) ^ (t : ℕ) else 0

/-- The weights of Lemma 4.4 (a): `ω_0(i) = 1 − u_i/ū_r` (or `1` if `ū_r = 0`) and
`ω_1(i) = u_i`. -/
noncomputable def omega (h : C → ℝ) (r : C) (u : ι → ℝ) (α : Fin 2) (i : ι) : ℝ :=
  if α = 0 then (if h r = 0 then 1 else 1 - u i / h r) else u i

/-- The index set of `F′`: as in (a), with `D′[r,s]` in place of `D_α[r,s]`, and a further block of
the same powers for the marked point of each class `s` with `ū_s > 0`. -/
abbrev IdxB (C : Type*) [Fintype C] (h : C → ℝ) (D : C → ℤ) (k : ℕ) : Type _ :=
  Fin (if k = 0 then 1 else 0) ⊕
      ((Σ s : C, Fin (blen (D s) k)) ⊕ (Σ s : {s : C // 0 < h s}, Fin (blen (D s.1) k)))

/-- The vector `e` of Lemma 4.4 (b): any value on the first coordinate (present for `k = 0` only),
`0` elsewhere. -/
def eB {h : C → ℝ} {D : C → ℤ} {k : ℕ} (a : Fin (if k = 0 then 1 else 0) → ℝ) : IdxB C h D k → ℝ :=
  Sum.elim a 0

/-- The vector `q_j` of Lemma 4.4 (b) at the root `i` and the marked point `M`: the powers of `x_ij`
in the block of the class of `j` and, if `j = M`, also in the further block of that class. -/
noncomputable def qB (h : C → ℝ) (D : C → ℤ) (k : ℕ) (cls : ι → C) (x : ι → E4) (i M j : ι) :
    IdxB C h D k → ℝ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl ⟨s, t⟩) => if cls j = s then (inner ℝ (x i) (x j)) ^ (t : ℕ) else 0
  | Sum.inr (Sum.inr ⟨s, t⟩) => if j = M ∧ cls j = s.1 then (inner ℝ (x i) (x j)) ^ (t : ℕ) else 0

end D4Packing.Engine

end

/-! ## D4Packing.Engine.PoleTerms -/

section

namespace D4Packing.Engine
open Finset D4Packing.PackingBounds

/-- The data of the system (𝒮) of Section 4.3: a class `cls i` for each point, mark bounds `h r`
(the paper's `ū_r`), a set `U` of mark vectors (the paper's `𝒰`) and functions `β r s u v` (the
paper's `β_rs(u, v)`). The paper also asks that `0 ≤ u_i ≤ ū_{r_i}` and `Σ u_i = 1` on `𝒰`, that `𝒰`
be invariant under permutations within classes, and that `β_rs(u, v) = β_sr(v, u)`; the lemmas here
do not use these, so they are not fields. -/
structure SysS (ι C : Type*) where
  cls : ι → C
  h : C → ℝ
  /-- The admissible mark vectors `𝒰` for the system. -/
  U : Set (ι → ℝ)
  β : C → C → ℝ → ℝ → ℝ

/-- The coefficient of a count: a constant `c ≥ 0`, or an affine function `a + b u_*` of the pole's
mark that is nonnegative on `𝒰`. -/
def CountCoef {ι C : Type*} (S : SysS ι C) (pole : ι) (c : ℝ → ℝ) : Prop :=
  (∃ c₀ : ℝ, 0 ≤ c₀ ∧ ∀ t, c t = c₀) ∨
  (∃ a b : ℝ, (∀ t, c t = a + b * t) ∧ ∀ u ∈ S.U, 0 ≤ a + b * u pole)

end D4Packing.Engine

end

/-! ## D4Packing.Marked.Defs -/

section

namespace D4Packing.Marked

open Finset Matrix D4Packing.PackingBounds
open scoped Classical

/-- The data of the system (𝒮): the class `r_i` of each point, the mark bounds `ū_r` (`h r`), the
set `𝒰` of mark vectors, and the functions `β_rs`. -/
structure System (C ι : Type) where
  /-- The class of each point. -/
  cls : ι → C
  /-- The upper mark bound `ū_r` for each class `r`. -/
  h : C → ℝ
  /-- The admissible mark vectors `𝒰` for the system. -/
  U : Set (ι → ℝ)
  /-- The bound `β_rs(u, v)` for points in classes `r, s` with marks `u, v`. -/
  β : C → C → ℝ → ℝ → ℝ

variable {C ι : Type} [Fintype C] [Fintype ι]

namespace System

/-- The same data as a `D4Packing.Engine.SysS`. -/
def toSysS (S : System C ι) : D4Packing.Engine.SysS ι C := ⟨S.cls, S.h, S.U, S.β⟩

/-- The labels: plain `r` (second component `false`) for every class, and marked `r′` (second
component `true`) for the classes with `ū_r > 0` only. -/
def Lab (S : System C ι) : Type := {l : C × Bool // l.2 = true → 0 < S.h l.1}

/-- The finite type of plain and marked labels of the system. -/
noncomputable instance (S : System C ι) : Fintype S.Lab :=
  @Fintype.ofFinite _ (Subtype.finite)

/-- The plain label `r`. -/
def plain (S : System C ι) (r : C) : S.Lab := ⟨(r, false), fun hh => absurd hh (by simp)⟩

/-- The marked label `r′` of a class with `ū_r > 0`. -/
def marked (S : System C ι) (r : C) (hr : 0 < S.h r) : S.Lab := ⟨(r, true), fun _ => hr⟩

/-- The label `ℓ^M_i` of Lemma 4.3: `r_i′` if `i = M` and `r_i` otherwise, where `ū_{r_M} > 0`. -/
noncomputable def lab (S : System C ι) (M : ι) (hM : 0 < S.h (S.cls M)) (i : ι) : S.Lab :=
  if i = M then S.marked (S.cls M) hM else S.plain (S.cls i)

/-- The vector `p_i = (1 − u_i) e_{r_i} + u_i e_{r_i′}` of Lemma 4.3 (without the second term when
`ū_{r_i} = 0`, as there is no marked label then). -/
noncomputable def pvec (S : System C ι) (u : ι → ℝ) (i : ι) : S.Lab → ℝ := fun l =>
  if l.1 = (S.cls i, false) then 1 - u i else if l.1 = (S.cls i, true) then u i else 0

/-- The random form `G_k^rand = Σ_M u_M Σ_{i,j} Q[ℓ^M_i, ℓ^M_j] Z_k(x_ij)` of Lemma 4.3, `M` running
over the points of classes with `ū_r > 0` and the inner sums over all ordered pairs, `i = j`
included. -/
noncomputable def Grand (S : System C ι) (k : ℕ) (Q : Matrix S.Lab S.Lab ℝ) (x : ι → E4)
    (u : ι → ℝ) : ℝ :=
  ∑ M, if hM : 0 < S.h (S.cls M) then
      u M * ∑ i, ∑ j, Q (S.lab M hM i) (S.lab M hM j) * D4Packing.Engine.Zk k (inner ℝ (x i) (x j))
    else 0

/-- The mean form `G_k^mean = Σ_{i,j} p_iᵗ Q p_j Z_k(x_ij)` of Lemma 4.3. -/
noncomputable def Gmean (S : System C ι) (k : ℕ) (Q : Matrix S.Lab S.Lab ℝ) (x : ι → E4)
    (u : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, (S.pvec u i ⬝ᵥ Q *ᵥ S.pvec u j) * D4Packing.Engine.Zk k (inner ℝ (x i) (x j))

/-- The numbers `γ_1 = 0.93`, `γ_2 = (4 · 0.93² − 1)/3` and `γ_k = 1/(0.3675(k + 1))` for `k ≥ 3` of
Lemma C.1. -/
noncomputable def γ (k : ℕ) : ℝ :=
  if k = 1 then 0.93 else if k = 2 then (4 * 0.93 ^ 2 - 1) / 3 else 1 / (0.3675 * (k + 1))

/-- `max_s ū_s` (`0` if there is no class). -/
noncomputable def hmax (S : System C ι) : ℝ :=
  if hne : (univ : Finset C).Nonempty then univ.sup' hne S.h else 0

/-- `V_k(r, s) = Q[r′, s′] − Q[r′, s] − Q[r, s′] + Q[r, s]` (C.2), for classes with
`ū_r, ū_s > 0`. -/
def V (S : System C ι) (Q : Matrix S.Lab S.Lab ℝ) (r s : C) (hr : 0 < S.h r) (hs : 0 < S.h s) : ℝ :=
  Q (S.marked r hr) (S.marked s hs) - Q (S.marked r hr) (S.plain s) - Q (S.plain r) (S.marked s hs)
    + Q (S.plain r) (S.plain s)

/-- The condition of Lemma C.1 (b) on the discounts:
`0 ≤ δ_{r,k} ≤ (1 − ū_r − max_s ū_s)₊ (1 − γ_k)` for each class with `ū_r > 0`. -/
def DiscountOK (S : System C ι) (k : ℕ) (δ : C → ℝ) : Prop :=
  ∀ r, 0 < S.h r → 0 ≤ δ r ∧ δ r ≤ max 0 (1 - S.h r - S.hmax) * (1 - γ k)

/-- The discount form `G_k^disc = G_k^rand − Σ_i u_i δ_{r_i,k} V_k(r_i, r_i)` of Lemma C.1 (b), the
sum running over the points of classes with `ū_r > 0`. -/
noncomputable def Gdisc (S : System C ι) (k : ℕ) (Q : Matrix S.Lab S.Lab ℝ) (δ : C → ℝ) (x : ι → E4)
    (u : ι → ℝ) : ℝ :=
  S.Grand k Q x u
    - ∑ i, if hi : 0 < S.h (S.cls i) then u i * δ (S.cls i) * S.V Q (S.cls i) (S.cls i) hi hi else 0

/-- The three-point form of Lemma 4.4 (a): `Σ_{r_i = r} ω_α(i) Ψ_i`. -/
noncomputable def RootA (S : System C ι) (r : C) (α : Fin 2) (k : ℕ) (D : C → ℤ)
    (F : Matrix (D4Packing.Engine.IdxA C D k) (D4Packing.Engine.IdxA C D k) ℝ)
        (a : Fin (if k = 0 then 1 else 0) → ℝ)
    (x : ι → E4) (u : ι → ℝ) : ℝ :=
  ∑ i ∈ univ.filter (fun i => S.cls i = r),
    D4Packing.Engine.omega S.h r u α i * D4Packing.Engine.formB x i F
        (D4Packing.Engine.qA D k S.cls x i) k (D4Packing.Engine.eA a)

/-- The three-point form of Lemma 4.4 (b): `Σ_{r_i = r} Σ_M u_M Ψ^M_i`, `M` running over the points
of classes with `ū_s > 0`. -/
noncomputable def RootB (S : System C ι) (r : C) (k : ℕ) (D : C → ℤ)
    (F : Matrix (D4Packing.Engine.IdxB C S.h D k) (D4Packing.Engine.IdxB C S.h D k) ℝ)
        (a : Fin (if k = 0 then 1 else 0) → ℝ)
    (x : ι → E4) (u : ι → ℝ) : ℝ :=
  ∑ i ∈ univ.filter (fun i => S.cls i = r), ∑ M ∈ univ.filter (fun M => 0 < S.h (S.cls M)),
    u M * D4Packing.Engine.formB x i F (D4Packing.Engine.qB S.h D k S.cls x i M) k
        (D4Packing.Engine.eB a)

/-- A polynomial of degree at most `2` in the marks: `c + Σ_i b_i u_i + Σ_{i,j} A_ij u_i u_j`. -/
def poly2 (c : ℝ) (b : ι → ℝ) (A : ι → ι → ℝ) (u : ι → ℝ) : ℝ :=
  c + ∑ i, b i * u i + ∑ i, ∑ j, A i j * u i * u j

/-- The count of Lemma C.3, `c(u_*) (J̄ − Σ_i J(x_{i*}, u_i))` with pole `*`, the sum running over
the points `i` of class `s`. -/
noncomputable def Count (S : System C ι) (pole : ι) (s : C) (Jbar : ℝ) (J : ℝ → ℝ → ℝ) (c : ℝ → ℝ)
    (x : ι → E4) (u : ι → ℝ) : ℝ :=
  c (u pole) * (Jbar - ∑ i ∈ univ.filter (fun i => S.cls i = s), J (inner ℝ (x i) (x pole)) (u i))

/-- The ordered pairs of distinct points with classes `(r, s)`. -/
noncomputable def pairTuples (S : System C ι) (r s : C) : Finset (ι × ι) :=
  univ.filter fun p => p.1 ≠ p.2 ∧ S.cls p.1 = r ∧ S.cls p.2 = s

/-- The ordered triples of distinct points with classes `(r, s, t)`. -/
noncomputable def tripleTuples (S : System C ι) (r s t : C) : Finset (ι × ι × ι) :=
  univ.filter fun p => p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2 ∧ S.cls p.1 = r ∧ S.cls p.2.1 = s ∧
      S.cls p.2.2 = t

end System

/-- A pair row: its type `(r, s)`, the row `R_τ(x_ij, u_i, u_j)`, the set `𝒟_τ` and the bound
`L_τ`. -/
structure PairRow (C : Type) where
  /-- The class of the first point in the pair. -/
  r : C
  /-- The class of the second point in the pair. -/
  s : C
  /-- The row function of the pair's inner product and two marks. -/
  R : ℝ → ℝ → ℝ → ℝ
  /-- The domain `𝒟_τ` of the inner product and marks for this row. -/
  D : Set (ℝ × ℝ × ℝ)
  /-- The bound `L_τ` for this row. -/
  L : ℝ

/-- A triple row: its type `(r, s, t)`, the row `R_τ(x_ij, x_il, x_jl, u_i, u_j, u_l)`, the set
`𝒟_τ` and the bound `L_τ`. -/
structure TripleRow (C : Type) where
  /-- The class of the first point in the triple. -/
  r : C
  /-- The class of the second point in the triple. -/
  s : C
  /-- The class of the third point in the triple. -/
  t : C
  /-- The row function of the three inner products and three marks. -/
  R : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ
  /-- The domain `𝒟_τ` of the inner products and marks for this row. -/
  D : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))
  /-- The bound `L_τ` for this row. -/
  L : ℝ

namespace System

/-- `𝔼_τ R_τ` for a pair row: the mean of `R_τ(x_ij, u_i, u_j)` over the pairs of type `τ`. -/
noncomputable def pairMean (S : System C ι) (ρ : PairRow C) (x : ι → E4) (u : ι → ℝ) : ℝ :=
  (∑ p ∈ S.pairTuples ρ.r ρ.s, ρ.R (inner ℝ (x p.1) (x p.2)) (u p.1) (u p.2)) /
      (S.pairTuples ρ.r ρ.s).card

/-- `𝔼_τ R_τ` for a triple row: the mean of `R_τ(x_ij, x_il, x_jl, u_i, u_j, u_l)` over the triples
of type `τ`. -/
noncomputable def tripleMean (S : System C ι) (ρ : TripleRow C) (x : ι → E4) (u : ι → ℝ) : ℝ :=
  (∑ p ∈ S.tripleTuples ρ.r ρ.s ρ.t,
      ρ.R (inner ℝ (x p.1) (x p.2.1)) (inner ℝ (x p.1) (x p.2.2)) (inner ℝ (x p.2.1) (x p.2.2))
        (u p.1) (u p.2.1) (u p.2.2)) / (S.tripleTuples ρ.r ρ.s ρ.t).card

end System

end D4Packing.Marked

end

/-! ## D4Packing.Marked.Conditions -/

section

namespace D4Packing.Marked

open Finset D4Packing.PackingBounds
open scoped Classical

variable {C ι : Type} [Fintype C] [Fintype ι]

/-- `R_τ ≤ L_τ` on `𝒟_τ`, for every row. -/
def RowsBounded (P : List (PairRow C)) (T : List (TripleRow C)) : Prop :=
  (∀ ρ ∈ P, ∀ d ∈ ρ.D, ρ.R d.1 d.2.1 d.2.2 ≤ ρ.L) ∧
    ∀ ρ ∈ T, ∀ d ∈ ρ.D, ρ.R d.1.1 d.1.2.1 d.1.2.2 d.2.1 d.2.2.1 d.2.2.2 ≤ ρ.L

/-- `C + Σ_τ L_τ < 0`. -/
def BoundNegative (c : ℝ) (P : List (PairRow C)) (T : List (TripleRow C)) : Prop :=
  c + (P.map fun ρ => ρ.L).sum + (T.map fun ρ => ρ.L).sum < 0

end D4Packing.Marked

end

/-! ## D4Packing.Cases.Pairs.EngineBridge -/

section

namespace D4Packing.CasePairs

open D4Packing.PackingBounds Real Finset D4Packing.Cases

/-- The system (𝒮) with classes `cls`, mark bounds `ū_r` (`h`), mark set
`{0 ≤ u_i ≤ ū_{r_i}, Σ u_i = 1}` and caps `β`, as a `System`. -/
def sysOf {κ : Type} {n : ℕ} (cls : Fin n → κ) (h : κ → ℝ) (β : κ → κ → ℝ → ℝ → ℝ) :
    D4Packing.Marked.System κ (Fin n) :=
  ⟨cls, h, Ubox cls h, β⟩

/-- The classes of (6.2): the `N` points form class `0`, the pole `x_*` (index `N`) class `1`. -/
def poleCls (N : ℕ) (i : Fin (N + 1)) : Fin 2 := if i.val < N then 0 else 1

/-- The caps of (6.2): `1/2 + a(u + u')` between two of the `N` points and `R/4 + bu` between a
point and the pole, whose mark is `0`. -/
noncomputable def poleCap (a b R : ℝ) (r s : Fin 2) (u u' : ℝ) : ℝ :=
  if r = 0 ∧ s = 0 then 1 / 2 + a * (u +
      u') else if r = 0 then R / 4 + b * u else if s = 0 then R / 4 + b * u'
  else 1

end D4Packing.CasePairs

end

/-! ## D4Packing.Engine.Radial.Basic -/

section

namespace D4Packing.Radial
open Finset Matrix D4Packing.PackingBounds

/-- `Z_k = U_k/(k + 1)`, the zonal harmonic of degree `k` on `S³` normalized by `Z_k(1) = 1`, with
`U_k` the Chebyshev polynomial of the second kind `D4Packing.TwoClass.Uk`. -/
noncomputable def Zk (k : ℕ) (x : ℝ) : ℝ := D4Packing.TwoClass.Uk k x / ((k : ℝ) + 1)

end D4Packing.Radial

end

/-! ## D4Packing.Engine.Radial.Radial -/

section

namespace D4Packing.Radial
open Finset Matrix D4Packing.PackingBounds

/-- Two classes, of `n0` and `n1` points, with half-norm intervals
`[h̲_r, h̄_r] = [hlo r, hhi r]`. -/
structure RadClasses where
  /-- The number of points in class 0. -/
  n0 : ℕ
  /-- The number of points in class 1. -/
  n1 : ℕ
  /-- The lower end of the half-norm interval for each class. -/
  hlo : Fin 2 → ℝ
  /-- The upper end of the half-norm interval for each class. -/
  hhi : Fin 2 → ℝ

namespace RadClasses
variable (C : RadClasses)

/-- The number `n_r` of points of class `r`. -/
def n (r : Fin 2) : ℕ := if r = 0 then C.n0 else C.n1

/-- The points: class `0` indexed by `Fin n0`, class `1` (the outer points) by `Fin n1`. -/
abbrev Pt := Fin C.n0 ⊕ Fin C.n1

/-- The half-norm `h = h̲_r + ξ (h̄_r − h̲_r)` with coordinate `ξ` in class `r`. -/
def hOf (r : Fin 2) (ξ : ℝ) : ℝ := C.hlo r + ξ * (C.hhi r - C.hlo r)

end RadClasses

variable {C : RadClasses}

/-- The rank `i` of a point among the outer points: `0` in class `0`, and `i + 1` for the outer
point labeled `i : Fin n1`. -/
def rank : C.Pt → ℕ
  | Sum.inl _ => 0
  | Sum.inr i => i.val + 1

/-- The index set of `β ∈ ℝ^{1+2m}`: `none` is the reserved coordinate `0`, and `some (r, j)` is
entry `j + 1` of block `r`. -/
abbrev I0 (m : ℕ) := Option (Fin 2 × Fin m)
/-- The index set of `α̃ ∈ ℝ^{2m+2}`: `(r, j)` is entry `j` of block `r`, for `j = 0, …, m`. -/
abbrev I1 (m : ℕ) := Fin 2 × Fin (m + 1)

/-- The unit vector `e` of the coordinate `0`. -/
def eV (m : ℕ) : I0 m → ℝ := fun i => if i = none then 1 else 0

/-- The vector `β_y`, with the entries `(ξ − r)^k`, `k = 1, …, m`, in block `r` and zero
elsewhere. -/
def betaV (m : ℕ) (r : Fin 2) (ξ : ℝ) : I0 m → ℝ
  | none => 0
  | some p => if p.1 = r then (ξ - (r.val : ℝ)) ^ (p.2.val + 1) else 0

/-- The vector `α̃_y`, with the entries `(ξ − r)^k`, `k = 0, …, m`, in block `r` and zero
elsewhere. -/
def alphaV (m : ℕ) (r : Fin 2) (ξ : ℝ) : I1 m → ℝ :=
  fun p => if p.1 = r then (ξ - (r.val : ℝ)) ^ p.2.val else 0

/-- A radial certificate: matrices `M₀` of size `1 + 2m` and `M_k` of size `2m + 2` for
`1 ≤ k ≤ k_max`, functions `f_rl(ξ)` (polynomials in the paper), and numbers `β*_i` and `ε_τ` for
the three types of pairs (positive semidefiniteness is `RadCert.psd`). -/
structure RadCert (m : ℕ) where
  /-- The largest positive degree used in the certificate. -/
  kmax : ℕ
  /-- The degree-zero certificate matrix. -/
  M0 : Matrix (I0 m) (I0 m) ℝ
  /-- The certificate matrices indexed by positive degree. -/
  M : ℕ → Matrix (I1 m) (I1 m) ℝ
  /-- The coefficient functions `f_rl(ξ)` indexed by the classes `r, l`. -/
  f : Fin 2 → Fin 2 → ℝ → ℝ
  /-- The scalars `β*_i` of the certificate. -/
  bstar : ℕ → ℝ
  /-- The error allowance for a pair of points in class 0. -/
  eps00 : ℝ
  /-- The error allowance for a pair with one point in each class. -/
  eps01 : ℝ
  /-- The error allowance for a pair of points in class 1. -/
  eps11 : ℝ

namespace RadCert
variable {m : ℕ} (R : RadCert m)

/-- The number `ε_rl = ε_τ` of the type `τ = {r, l}`. -/
def eps (r l : Fin 2) : ℝ :=
    if r = 0 ∧ l = 0 then R.eps00 else if r = 1 ∧ l = 1 then R.eps11 else R.eps01

/-- The matrices `M₀` and `M_k`, `1 ≤ k ≤ k_max`, are positive semidefinite. -/
def psd : Prop := R.M0.PosSemidef ∧ ∀ k ∈ Icc 1 R.kmax, (R.M k).PosSemidef

end RadCert

variable {m : ℕ}

/-- The one-point row `R_r(ξ)` of Section E.5 for a point of rank `i`, with a function `K` in place
of `K₁`. -/
def rowD (C : RadClasses) (R : RadCert m) (K : ℝ → ℝ) (r : Fin 2) (i : ℕ) (ξ : ℝ) : ℝ :=
  K (2 * C.hOf r ξ) + 2 * (eV m ⬝ᵥ (R.M0 *ᵥ betaV m r ξ)) + betaV m r ξ ⬝ᵥ (R.M0 *ᵥ betaV m r ξ)
    + ∑ k ∈ Icc 1 R.kmax, alphaV m r ξ ⬝ᵥ (R.M k *ᵥ alphaV m r ξ)
    + 2 * ∑ l : Fin 2, ((C.n l : ℝ) - if l = r then 1 else 0) * R.f r l ξ - R.bstar i

/-- The pair row `R_rl(ξ, ξ', x)` of Section E.5. -/
noncomputable def rowP (R : RadCert m) (r l : Fin 2) (ξ ξ' x : ℝ) : ℝ :=
  betaV m r ξ ⬝ᵥ (R.M0 *ᵥ betaV m l ξ')
    + ∑ k ∈ Icc 1 R.kmax, Zk k x * (alphaV m r ξ ⬝ᵥ (R.M k *ᵥ alphaV m l ξ'))
    - R.f r l ξ - R.f l r ξ' - R.eps r l

/-- The bound `(h² + h'² − 1)/(2hh')` that separation gives on the cosine at half-norms `h`,
`h'`. -/
noncomputable def kappaH (h h' : ℝ) : ℝ := (h ^ 2 + h' ^ 2 - 1) / (2 * h * h')

variable (C)

end D4Packing.Radial

end

/-! ## D4Packing.Engine.Radial.Level -/

section

namespace D4Packing.Radial
open Finset Matrix D4Packing.PackingBounds

variable {m : ℕ}

/-- `T_Γ = Σ_r n_r Γ(2h̲_r) − 24`. -/
def TG (C : RadClasses) (Γ : ℝ → ℝ) : ℝ := ∑ r : Fin 2, (C.n r : ℝ) * Γ (2 * C.hlo r) - 24

/-- `L = Γ(2h̲_r) − Γ(2h)` for the half-norm `h` with coordinate `ξ` in class `r`. -/
def LG (C : RadClasses) (Γ : ℝ → ℝ) (r : Fin 2) (ξ : ℝ) : ℝ := Γ (2 * C.hlo r) - Γ (2 * C.hOf r ξ)

/-- The row `R°_r`: the row `R_r` with `Γ(2h)` in place of `K₁(2h)` and the further term
`2(T_Γ − L)Ω_r(ξ)`. -/
def rowDo (C : RadClasses) (R : RadCert m) (Γ : ℝ → ℝ) (Ω : Fin 2 → ℝ → ℝ) (r : Fin 2) (i : ℕ)
    (ξ : ℝ) : ℝ :=
  rowD C R Γ r i ξ + 2 * (TG C Γ - LG C Γ r ξ) * Ω r ξ

/-- The row `R°_rl`: the row `R_rl` with the further terms `−L'Ω_r(ξ) − LΩ_l(ξ')`, where `L` and
`L'` belong to the first and the second point of the pair. -/
noncomputable def rowPo (C : RadClasses) (R : RadCert m) (Γ : ℝ → ℝ) (Ω : Fin 2 → ℝ → ℝ)
    (r l : Fin 2)
    (ξ ξ' x : ℝ) : ℝ :=
  rowP R r l ξ ξ' x - LG C Γ l ξ' * Ω r ξ - LG C Γ r ξ * Ω l ξ'

variable (C : RadClasses)

end D4Packing.Radial

end

/-! ## D4Packing.Reduction.Defs -/

section

namespace D4Packing.Reduction

open Real Finset D4Packing.PackingBounds

/-- Musin's polynomial `f_M`:
`500 f_M(t) = 26880t⁹ − 53760t⁷ + 35280t⁵ + 8192t⁴ − 4916t³ − 2064t² − 217t − 8`. -/
noncomputable def fM (t : ℝ) : ℝ :=
  (26880 * t ^ 9 - 53760 * t ^ 7 + 35280 * t ^ 5 + 8192 * t ^ 4 - 4916 * t ^ 3 - 2064 * t ^ 2
      - 217 * t - 8) / 500

/-- `D(x) = 11x/10 + 19x²/5`. -/
noncomputable def D (x : ℝ) : ℝ := 11 * x / 10 + 19 * x ^ 2 / 5

/-- `r₀ = 607/1000`. -/
noncomputable def r0 : ℝ := 607 / 1000

/-- `𝒢_c(x, t) = f_M(t + D(x))₊ / 6.1` if `−t − D(x) ≥ r₀`, and `0` otherwise (Section 3.2). -/
noncomputable def Gc (x t : ℝ) : ℝ := if r0 ≤ -t - D x then max (fM (t + D x)) 0 / 6.1 else 0

/-- The Chebyshev polynomials of the second kind: `U_0 = 1`, `U_1 = 2x`,
`U_(k+2) = 2x U_(k+1) − U_k`. -/
def Uk : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => 2 * x
  | k + 2, x => 2 * x * Uk (k + 1) x - Uk k x

/-- `Z_k = U_k/(k + 1)`, the zonal harmonics of `S³` normalized by `Z_k(1) = 1` (Section 4.1). -/
noncomputable def Zk (k : ℕ) (t : ℝ) : ℝ := Uk k t / (k + 1)

/-- The polynomials `H_k` of Section 4.1, by their recurrence: `H_0 = 1`, `H_1 = z − xy`,
`(k+1) H_(k+1) = (2k+1)(z − xy) H_k − k(1 − x²)(1 − y²) H_(k−1)`. -/
noncomputable def Hk : ℕ → ℝ → ℝ → ℝ → ℝ
  | 0, _, _, _ => 1
  | 1, x, y, z => z - x * y
  | k + 2, x, y, z =>
    ((2 * k + 3) * (z - x * y) * Hk (k + 1) x y z
        - (k + 1) * ((1 - x ^ 2) * (1 - y ^ 2)) * Hk k x y z) / (k + 2)

/-- The bilinear form `uᵗ Q v = Σ_{a,b} u_a Q_{ab} v_b`. -/
def bil {α β : Type*} [Fintype α] [Fintype β] (Q : Matrix α β ℝ) (u : α → ℝ) (v : β → ℝ) : ℝ :=
  ∑ a, ∑ b, u a * Q a b * v b

/-- `v(a) = (1, a, …, a^(ℓ−1))ᵗ / (1 + a)²`. -/
noncomputable def vvec (ℓ : ℕ) (a : ℝ) : Fin ℓ → ℝ := fun i => a ^ (i : ℕ) / (1 + a) ^ 2

/-- `𝒦(a, d, t) = Σ_{n=0}^{p} ((1+a)(1+d))^(n/2) v(a)ᵗ A_n v(d) Z_n(t)` (Section 3.3), with the
power written `(√((1+a)(1+d)))^n`. -/
noncomputable def Kker {ℓ : ℕ} (p : ℕ) (A : ℕ → Matrix (Fin ℓ) (Fin ℓ) ℝ) (a d t : ℝ) : ℝ :=
  ∑ n ∈ range (p + 1), √((1 + a) * (1 + d)) ^ n * bil (A n) (vvec ℓ a) (vvec ℓ d) * Zk n t

/-- The block matrix `M₀ = [[c, bᵗ], [b, A₀]]` of Lemma 3.4. -/
def M0 {ℓ : ℕ} (c : ℝ) (b : Fin ℓ → ℝ) (A0 : Matrix (Fin ℓ) (Fin ℓ) ℝ) :
    Matrix (Unit ⊕ Fin ℓ) (Unit ⊕ Fin ℓ) ℝ :=
  Matrix.fromBlocks (Matrix.of fun _ _ => c) (Matrix.of fun _ j => b j) (Matrix.of
      fun i _ => b i) A0

/-- The matrices of a certificate of Lemma 3.4: `M₀ = [[c, bᵗ], [b, A 0]]` and `A 1, …, A p`, all
of order `ℓ` except `M₀`. -/
structure RadialData where
  /-- The order `ℓ` of the matrices `A_n`. -/
  ℓ : ℕ
  /-- The largest degree `p` in `𝒦`. -/
  p : ℕ
  /-- The corner entry `c` of `M₀`. -/
  c : ℝ
  /-- The vector `b` of `M₀`. -/
  b : Fin ℓ → ℝ
  /-- The matrices `A_0, …, A_p` (only these are used). -/
  A : ℕ → Matrix (Fin ℓ) (Fin ℓ) ℝ

/-- `M₀` and `A_1, …, A_p` are positive semidefinite. -/
def RadialData.PSD (X : RadialData) : Prop :=
  (M0 X.c X.b (X.A 0)).PosSemidef ∧ ∀ n, 1 ≤ n → n ≤ X.p → (X.A n).PosSemidef

/-- The kernel `𝒦` of a certificate. -/
noncomputable def RadialData.K (X : RadialData) (a d t : ℝ) : ℝ := Kker X.p X.A a d t

/-- `bᵗ v(a)`. -/
noncomputable def RadialData.bv (X : RadialData) (a : ℝ) : ℝ := ∑ i, X.b i * vvec X.ℓ a i

/-- The Chebyshev polynomials of the first kind: `T_0 = 1`, `T_1 = x`,
`T_(k+2) = 2x T_(k+1) − T_k`. -/
def Tk : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => x
  | k + 2, x => 2 * x * Tk (k + 1) x - Tk k x

/-- `V_j(t) = T_j((8t + 1)/7)`. -/
noncomputable def Vj (j : ℕ) (t : ℝ) : ℝ := Tk j ((8 * t + 1) / 7)

/-- The matrices of a three-point certificate, in blocks:
`J₀ = [[J_*, J_{*0}], [J_{*0}ᵗ, J̄₀]]` with `e` extra first coordinates, and `J̄_m = J_m` for
`1 ≤ m ≤ d`, with the vectors `V^(m)` they act on. -/
structure TripleData where
  /-- The largest index `d` of the matrices `J_m`. -/
  d : ℕ
  /-- The number of extra first coordinates of `J₀` (the order of `J_*`). -/
  e : ℕ
  /-- `s m` is the length of the vector `V^(m)`. -/
  s : ℕ → ℕ
  /-- The block `J_*` of `J₀`. -/
  Jstar : Matrix (Fin e) (Fin e) ℝ
  /-- The block `J_{*0}` of `J₀`. -/
  Jstar0 : Matrix (Fin e) (Fin (s 0)) ℝ
  /-- The matrices `J̄_m`: the block `J̄₀` of `J₀`, and `J_m` for `m ≥ 1`. -/
  Jb : (m : ℕ) → Matrix (Fin (s m)) (Fin (s m)) ℝ
  /-- The vectors `V^(m)(t)`. -/
  V : (m : ℕ) → ℝ → Fin (s m) → ℝ

/-- The matrix `J₀ = [[J_*, J_{*0}], [J_{*0}ᵗ, J̄₀]]`. -/
def TripleData.J0 (T : TripleData) : Matrix (Fin T.e ⊕ Fin (T.s 0)) (Fin T.e ⊕ Fin (T.s 0)) ℝ :=
  Matrix.fromBlocks T.Jstar T.Jstar0 T.Jstar0.transpose (T.Jb 0)

/-- `J_0, …, J_d` are positive semidefinite. -/
def TripleData.PSD (T : TripleData) : Prop :=
  T.J0.PosSemidef ∧ ∀ m, 1 ≤ m → m ≤ T.d → (T.Jb m).PosSemidef

/-- `C(x, y, z) = Σ_{m=0}^{d} H_m(x, y, z) V^(m)(x)ᵗ J̄_m V^(m)(y)`. -/
noncomputable def TripleData.C (T : TripleData) (x y z : ℝ) : ℝ :=
  ∑ m ∈ range (T.d + 1), Hk m x y z * bil (T.Jb m) (T.V m x) (T.V m y)

end D4Packing.Reduction

end

/-! ## D4Packing.Reduction.Checks -/

section

namespace D4Packing.Reduction

open Real Finset D4Packing.PackingBounds

/-- The left side of the first hypothesis of Lemma 3.4 without `g(h)`:
`2bᵗv(a) + 𝒦(a, a, 1) + H(a)`, `a = h² − 1`. -/
noncomputable def onePt (X : RadialData) (Hf : ℝ → ℝ) (h : ℝ) : ℝ :=
  2 * X.bv (h ^ 2 - 1) + X.K (h ^ 2 - 1) (h ^ 2 - 1) 1 + Hf (h ^ 2 - 1)

/-- The right side `½(H(a)𝒢_c(k − 1, t) + H(d)𝒢_c(h − 1, t))` of the second hypothesis of
Lemma 3.4, `a = h² − 1`, `d = k² − 1`. -/
noncomputable def capCredit (Hf : ℝ → ℝ) (h k t : ℝ) : ℝ :=
  (Hf (h ^ 2 - 1) * Gc (k - 1) t + Hf (k ^ 2 - 1) * Gc (h - 1) t) / 2

/-- The hypotheses of Lemma 3.4 for data `X`, a function `H`, a radius `R` and numbers `β₀, β₁`:
`M₀` and `A_1, …, A_p` are positive semidefinite, `H ≥ 0` on `[0, R² − 1]`, and for
`1 ≤ h, k ≤ R`, `2bᵗv(a) + 𝒦(a, a, 1) + H(a) + g(h) ≤ β_l`, with `l = 0` for `h ≤ r_w` and `l = 1`
for `h ≥ r_w`, and `𝒦(a, d, t) ≤ ½(H(a)𝒢_c(k − 1, t) + H(d)𝒢_c(h − 1, t))` for
`−1 ≤ t ≤ (1 + a + d)/(2hk)`. -/
def RadialCapTests (X : RadialData) (Hf : ℝ → ℝ) (R β0 β1 : ℝ) : Prop :=
  X.PSD ∧ (∀ a, 0 ≤ a → a ≤ R ^ 2 - 1 → 0 ≤ Hf a) ∧
  (∀ h, 1 ≤ h → h ≤ R → (h ≤ r_w → onePt X Hf h + g h ≤ β0) ∧
      (r_w ≤ h → onePt X Hf h + g h ≤ β1)) ∧
  (∀ h k t, 1 ≤ h → h ≤ R → 1 ≤ k → k ≤ R → -1 ≤ t →
      t ≤ (1 + (h ^ 2 - 1) + (k ^ 2 - 1)) / (2 * h * k) →
    X.K (h ^ 2 - 1) (k ^ 2 - 1) t ≤ capCredit Hf h k t)

/-- The certificates of Proposition 3.5: for each row `(m, R)`, the hypotheses of Lemma 3.4 hold for
some data, a polynomial `H` and numbers `β₀, β₁` with `c + m·max{β₀, β₁} < 24`. -/
def NearCheck : Prop :=
  ∀ r ∈ nearRows, ∃ (X : RadialData) (H : Polynomial ℝ) (β0 β1 : ℝ),
    RadialCapTests X (fun a => H.eval a) r.2 β0 β1 ∧ X.c + r.1 * max β0 β1 < 24

/-- The left side `Ω₁(h) + H(a) + g(h)` of the one-point test in the proof of Proposition 3.7, where
`Ω₁(h) = 2bᵗv(a) + 𝒦(a, a, 1) + μ_h ξ_hᵗJ_*ξ_h − (n − 1)F(δ_h) − (L − δ_h)Q(δ_h)` as after (B.5),
with the weight `μ_h`, the number `δ_h` and the vector `ξ_h` written `Mw h`, `τ h` and `ξ h`. -/
noncomputable def mixedOne (X : RadialData) (T : TripleData) (Hf F Q Mw τ : ℝ → ℝ)
    (ξ : ℝ → Fin T.e → ℝ) (n L h : ℝ) : ℝ :=
  Mw h * bil T.Jstar (ξ h) (ξ h) + onePt X Hf h + g h - (n - 1) * F (τ h) - (L - τ h) * Q (τ h)

/-- `Ω₂(h, k, t) − 𝒦(a, d, t)`, with `Ω₂` as after (B.5) in the proof of Proposition 3.7:
`μ_hμ_k[½(μ_h + μ_k)C(t, t, 1) + (ξ_h + ξ_k)ᵗJ_{*0}V^(0)(t)] + μ_hμ_k(W − μ_h − μ_k)S(t)
+ ½[F(δ_h) + F(δ_k) + δ_hQ(δ_k) + δ_kQ(δ_h)]`, with `μ_h`, `δ_h`, `ξ_h` written `Mw h`, `τ h`,
`ξ h` and the constant `W = Σ_i μ_i` written `Mtot`. -/
noncomputable def mixedExtra (T : TripleData) (S F Q Mw τ : ℝ → ℝ) (ξ : ℝ → Fin T.e → ℝ)
    (Mtot h k t : ℝ) : ℝ :=
  Mw h * Mw k * ((Mw h + Mw k) / 2 * T.C t t 1 + bil T.Jstar0 (ξ h + ξ k) (T.V 0 t)
      + (Mtot - Mw h - Mw k) * S t)
    + (F (τ h) + F (τ k) + τ h * Q (τ k) + τ k * Q (τ h)) / 2

/-- The one-point, pair and triple tests of the proof of Proposition 3.7 for given data, with
`n = |𝒵|` and the constant `W` written `Mtot`. -/
structure MixedTests (X : RadialData) (T : TripleData) (Hf S F Q Mw τ : ℝ → ℝ)
    (ξ : ℝ → Fin T.e → ℝ) (R n Mtot L ε β0 β1 : ℝ) : Prop where
  /-- `M₀` and `A_1, …, A_p` are positive semidefinite. -/
  psdX : X.PSD
  /-- `J_0, …, J_d` are positive semidefinite. -/
  psdT : T.PSD
  /-- `H ≥ 0` on `[0, R² − 1]`. -/
  Hnonneg : ∀ a, 0 ≤ a → a ≤ R ^ 2 - 1 → 0 ≤ Hf a
  /-- The one-point test `Ω₁(h) + H(a) + g(h) ≤ β` for `1 ≤ h ≤ R`, with `β₀` for `h ≤ r_w` and
  `β₁` for `h ≥ r_w` (the paper tests `β₀` on `[1, 1.057624]` and `β₁` on `[1.057623, R]`, which
  contain these). -/
  one : ∀ h, 1 ≤ h → h ≤ R →
    (h ≤ r_w → mixedOne X T Hf F Q Mw τ ξ n L h ≤ β0) ∧ (r_w ≤ h →
        mixedOne X T Hf F Q Mw τ ξ n L h ≤ β1)
  /-- The pair test `Ω₂(h, k, t) ≤ ½(H(a)𝒢_c(k − 1, t) + H(d)𝒢_c(h − 1, t)) + ε` for
  `1 ≤ h, k ≤ R` and `−1 ≤ t ≤ (1 + a + d)/(2hk)`. -/
  pair : ∀ h k t, 1 ≤ h → h ≤ R → 1 ≤ k → k ≤ R → -1 ≤ t →
    t ≤ (1 + (h ^ 2 - 1) + (k ^ 2 - 1)) / (2 * h * k) →
    X.K (h ^ 2 - 1) (k ^ 2 - 1) t + mixedExtra T S F Q Mw τ ξ Mtot h k t ≤ capCredit Hf h k t + ε
  /-- The triple test `Ω₃(x, y, z) = C(x, y, z) + C(x, z, y) + C(y, z, x) − S(x) − S(y) − S(z) ≤ 0`
  for `x, y, z ∈ [−1, 1 − 1/(2R²)]` with nonnegative Gram determinant `1 + 2xyz − x² − y² − z²`. -/
  triple : ∀ x y z, -1 ≤ x → x ≤ 1 - 1 / (2 * R ^ 2) → -1 ≤ y → y ≤ 1 - 1 / (2 * R ^ 2) → -1 ≤ z →
    z ≤ 1 - 1 / (2 * R ^ 2) → 0 ≤ 1 + 2 * x * y * z - x ^ 2 - y ^ 2 - z ^ 2 →
    T.C x y z + T.C x z y + T.C y z x ≤ S x + S y + S z

/-- The length of `V^(m) = (V_0, …, V_(d−m))`, where `V^(0)` has two more entries. -/
def sizeB (d m : ℕ) : ℕ := if m = 0 then d + 3 else d + 1 - m

/-- `V^(m)(t) = (V_0(t), …, V_(d−m)(t))ᵗ` with `V_j(t) = T_j((8t + 1)/7)`, for `m = 0` followed by
`25(t − 1/2)₊` and `25(t − R/2)₊`. -/
noncomputable def VB (d : ℕ) (R : ℝ) (m : ℕ) (t : ℝ) : Fin (sizeB d m) → ℝ :=
  fun j => if (j : ℕ) ≤ d then Vj j t
    else if (j : ℕ) = d + 1 then 25 * max (t - 1 / 2) 0 else 25 * max (t - R / 2) 0

/-- The three-point data of the proof of Proposition 3.7: the matrices `J_0, …, J_d`, with `J_*` of
order 2, and the vectors `V^(m)`. -/
noncomputable def tripleB (d : ℕ) (R : ℝ) (Jstar : Matrix (Fin 2) (Fin 2) ℝ)
    (Jstar0 : Matrix (Fin 2) (Fin (sizeB d 0)) ℝ)
    (Jb : (m : ℕ) → Matrix (Fin (sizeB d m)) (Fin (sizeB d m)) ℝ) : TripleData :=
  ⟨d, 2, sizeB d, Jstar, Jstar0, Jb, VB d R⟩

/-- `δ_h = (1 − g(h))/(1 − g(R))`, as chosen in part (a) of the proof of Proposition 3.7. -/
noncomputable def tauf (R h : ℝ) : ℝ := (1 - g h) / (1 - g R)

/-- `ξ_h = (1, δ_h)ᵗ`, as chosen in part (a) of the proof of Proposition 3.7. -/
noncomputable def xif (R h : ℝ) : Fin 2 → ℝ := ![1, tauf R h]

/-- `L = (n − 24)/(1 − g(R))`, the value of `Σ_i δ_i` when `Σ g = 24`. -/
noncomputable def Lf (n R : ℝ) : ℝ := (n - 24) / (1 - g R)

/-- The certificates of Proposition 3.7 (a): for each row `(|𝒵|, R)` of `(25, 1.021)`,
`(26, 1.070)`, `(27, 1.100)`, some data pass the one-point, pair and triple tests with the choices
of part (a) of the proof (`μ_h = 1`, `W = n`, `δ_h`, `ξ_h` and `L` as above, `ε = 0` and
`β₀ = β₁ = β`) and have `c + nβ < 24` (the paper's `F` and `Q` are quadratic polynomials without
constant term, here any functions; the two extra entries of `V^(0)` come last). -/
def MixedACheck : Prop :=
  ∀ (k : ℕ) (R : ℝ), (k, R) ∈ ([(25, 1.021), (26, 1.070), (27, 1.100)] : List (ℕ × ℝ)) →
    ∃ (X : RadialData) (H : Polynomial ℝ) (S F Q : ℝ → ℝ) (β : ℝ) (d : ℕ) (Jstar :
        Matrix (Fin 2) (Fin 2) ℝ)
      (Jstar0 : Matrix (Fin 2) (Fin (sizeB d 0)) ℝ)
      (Jb : (m : ℕ) → Matrix (Fin (sizeB d m)) (Fin (sizeB d m)) ℝ),
      MixedTests X (tripleB d R Jstar Jstar0 Jb) (fun a =>
          H.eval a) S F Q (fun _ => 1) (tauf R) (xif R)
        R k k (Lf k R) 0 β β ∧
      X.c + k * β < 24

/-- The certificates of Proposition 3.7 (b): for each row `(|𝒵|, n₀, R)` of `(28, 19, 1.32)`,
`(29, 19, 1.32)`, `(30, 20, 1.32)`, `(31, 20, 1.32)`, `(32, 21, 1.32)`, some data as in (a) pass the
one-point, pair and triple tests with the choices of part (b) of the proof (`μ_h = g(h)`, `W = 24`,
`δ_h`, `ξ_h` and `L` as in (a), `ε = 10⁻⁶`) and have `β₁ ≤ β₀` and
`c + n₀β₀ + (n − n₀)β₁ + εn(n − 1) < 24` (the paper has `β₀ > β₁`). -/
def MixedBCheck : Prop :=
  ∀ (k a : ℕ) (R : ℝ),
    (k, a, R) ∈ ([(28, 19, 1.32), (29, 19, 1.32), (30, 20, 1.32),
        (31, 20, 1.32), (32, 21, 1.32)] :
      List (ℕ × ℕ × ℝ)) →
    ∃ (X : RadialData) (H : Polynomial ℝ) (S F Q : ℝ → ℝ) (β0 β1 : ℝ) (d : ℕ)
      (Jstar : Matrix (Fin 2) (Fin 2) ℝ) (Jstar0 : Matrix (Fin 2) (Fin (sizeB d 0)) ℝ)
      (Jb : (m : ℕ) → Matrix (Fin (sizeB d m)) (Fin (sizeB d m)) ℝ),
      MixedTests X (tripleB d R Jstar Jstar0 Jb) (fun a => H.eval a) S F Q g (tauf R) (xif R)
        R k 24 (Lf k R) (1 / 10 ^ 6) β0 β1 ∧
      β1 ≤ β0 ∧ X.c + a * β0 + ((k : ℝ) - a) * β1 + 1 / 10 ^ 6 * ((k : ℝ) * ((k : ℝ) - 1)) < 24

/-- The certificate of Proposition 3.8: `M₀` and `A_1, …, A_p` positive semidefinite with
`c < 37.09697`; `𝒦(a, d, t) ≤ 0` for `1 ≤ h, k ≤ 1.3` and `−1 ≤ t ≤ (1 + a + d)/(2hk)`; and, for
`(μ, α, λ, β) = (1, −0.387246, 0, −0.423031)` and `(41/40, −0.456650, 0.75, −0.443919)`, with
`B_μ(τ) = K₁(2h) + 2μbᵗv(a) + 𝒦(a, a, 1)` and `τ = h − 1 ∈ [0, 0.286365]`, `B_μ(τ) ≤ α − λτ` for
inner and `B_μ(τ) ≤ β` for outer points (the paper's certificate has `p = 10` and positive definite
matrices of orders 4 and 3; here `p` and the orders are any). -/
def ThirtyThreeCheck : Prop :=
  ∃ X : RadialData, X.PSD ∧ X.c < 37.09697 ∧
    (∀ h k t, 1 ≤ h → h ≤ 1.3 → 1 ≤ k → k ≤ 1.3 → -1 ≤ t →
      t ≤ (1 + (h ^ 2 - 1) + (k ^ 2 - 1)) / (2 * h * k) → X.K (h ^ 2 - 1) (k ^ 2 - 1) t ≤ 0) ∧
    (∀ p ∈ ([(1, -0.387246, 0, -0.423031),
        (41 / 40, -0.456650, 0.75, -0.443919)] : List (ℝ × ℝ × ℝ × ℝ)),
      ∀ h, 1 ≤ h → h ≤ 1.286365 →
        (h ≤ r_w → K1 (2 * h) + 2 * p.1 * X.bv (h ^ 2 - 1) + X.K (h ^ 2 - 1) (h ^ 2 - 1) 1
            ≤ p.2.1 - p.2.2.1 * (h - 1)) ∧
        (r_w < h → K1 (2 * h) + 2 * p.1 * X.bv (h ^ 2 - 1) + X.K (h ^ 2 - 1) (h ^ 2 - 1) 1
            ≤ p.2.2.2))

end D4Packing.Reduction

end

/-! ## D4Packing.Cases.Pairs.FromCertificates -/

section

namespace D4Packing.CasePairs

open D4Packing.PackingBounds Real Finset D4Packing.Cases
open scoped Matrix

/-- The classes of Section E.5: inner half-norms in `[1, 1.057624]`, outer ones in
`[1.057623, 1.286365]`. -/
noncomputable def radC (n0 n1 : ℕ) :
    D4Packing.Radial.RadClasses := ⟨n0, n1, f2 1 1.057623, f2 1.057624 1.286365⟩

/-- The floors `φ_i` of `(31,21)`: `1.110`, `1.160`, `1.200`, `1.235` for the four last ranks,
`1.057623` for the others. -/
noncomputable def φ3121 (i : Fin (radC 21 10).n1) : ℝ :=
  if i.val = 6 then 1.110 else if i.val = 7 then 1.160 else if i.val = 8 then 1.200
  else if i.val = 9 then 1.235 else 1.057623

/-- The floors `φ_i` of `(29,20)`: `1.110`, `1.160` for the two last ranks, `1.057623` for the
others. -/
noncomputable def φ2920 (i : Fin (radC 20 9).n1) : ℝ :=
  if i.val = 7 then 1.110 else if i.val = 8 then 1.160 else 1.057623

/-- A certificate of Proposition E.4 for `(31,21)`: `k_max = 12`, `m = 2`, positive semidefinite
matrices, the rows `R_r` (by rank, with the floors) and `R_rl` nonpositive on their domains, and the
right side below `23.9999`. -/
def RadCert3121 : Prop :=
  ∃ R : D4Packing.Radial.RadCert 2, R.kmax = 12 ∧ R.psd ∧
    (∀ ξ ∈ Set.Icc (0 : ℝ) 1, D4Packing.Radial.rowD (radC 21 10) R K1 0 0 ξ ≤ 0) ∧
    (∀ i : Fin (radC 21 10).n1, ∀ ξ ∈ Set.Icc (0 : ℝ) 1, φ3121 i ≤ (radC 21 10).hOf 1 ξ →
      D4Packing.Radial.rowD (radC 21 10) R K1 1 (i.val + 1) ξ ≤ 0) ∧
    (∀ (r l : Fin 2) (ξ ξ' x : ℝ), ξ ∈ Set.Icc (0 : ℝ) 1 → ξ' ∈ Set.Icc (0 : ℝ) 1 → -1 ≤ x →
      x ≤ D4Packing.Radial.kappaH ((radC 21 10).hOf r ξ) ((radC 21 10).hOf l ξ') →
          D4Packing.Radial.rowP R r l ξ ξ' x ≤ 0) ∧
    D4Packing.Radial.eV 2 ⬝ᵥ (R.M0 *ᵥ D4Packing.Radial.eV 2) + ∑ a : (radC 21 10).Pt,
        R.bstar (D4Packing.Radial.rank a)
      + 2 * (((radC 21 10).n0.choose 2 : ℝ) * R.eps00 +
          (((radC 21 10).n0 : ℝ) * (radC 21 10).n1) * R.eps01
        + ((radC 21 10).n1.choose 2 : ℝ) * R.eps11) < 23.9999

/-- The weight `Γ(s) = P(s − 2) + 10⁻⁶` of Proposition E.5 for `(29,20)`. -/
noncomputable def Γ2920 (s : ℝ) : ℝ := P (s - 2) + 1 / 1000000

/-- A certificate of Proposition E.5 for `(29,20)`: the weight `Γ`, functions `Ω₀`, `Ω₁`, the rows
`R°_r` and `R°_rl` nonpositive on their domains, and the left side of (E.3) below `24`. -/
def LevelCert2920 : Prop :=
  ∃ (m : ℕ) (R : D4Packing.Radial.RadCert m) (Ω : Fin 2 → ℝ → ℝ), R.psd ∧
    (∀ ξ ∈ Set.Icc (0 : ℝ) 1, D4Packing.Radial.rowDo (radC 20 9) R Γ2920 Ω 0 0 ξ ≤ 0) ∧
    (∀ i : Fin (radC 20 9).n1, ∀ ξ ∈ Set.Icc (0 : ℝ) 1, φ2920 i ≤ (radC 20 9).hOf 1 ξ →
      D4Packing.Radial.rowDo (radC 20 9) R Γ2920 Ω 1 (i.val + 1) ξ ≤ 0) ∧
    (∀ (r l : Fin 2) (ξ ξ' x : ℝ), ξ ∈ Set.Icc (0 : ℝ) 1 → ξ' ∈ Set.Icc (0 : ℝ) 1 → -1 ≤ x →
      x ≤ D4Packing.Radial.kappaH ((radC 20 9).hOf r ξ) ((radC 20 9).hOf l ξ') →
      D4Packing.Radial.rowPo (radC 20 9) R Γ2920 Ω r l ξ ξ' x ≤ 0) ∧
    D4Packing.Radial.eV m ⬝ᵥ (R.M0 *ᵥ D4Packing.Radial.eV m) + ((radC 20 9).n0 : ℝ) * R.bstar 0
      + ∑ i ∈ Icc 1 (radC 20 9).n1, R.bstar i
      + 2 * (((radC 20 9).n0.choose 2 : ℝ) * R.eps00 +
          (((radC 20 9).n0 : ℝ) * (radC 20 9).n1) * R.eps01
        + ((radC 20 9).n1.choose 2 : ℝ) * R.eps11) < 24

end D4Packing.CasePairs

end

/-! ## D4Packing.Cases.Pairs.Pair2624Weights -/

section

namespace D4Packing.CasePairs

open D4Packing.PackingBounds Real Finset D4Packing.Cases

/-- The weight `J(s) = G(s)(1 − 0.45δ)`, `δ = s − 2`. -/
noncomputable def Jw (s : ℝ) : ℝ := G s * (1 - 0.45 * (s - 2))
/-- The weight `K₀(s) = G(s)(1 − 0.53δ − 0.157δ²)`, `δ = s − 2`. -/
noncomputable def K0w (s : ℝ) : ℝ := G s * (1 - 0.53 * (s - 2) - 0.157 * (s - 2) ^ 2)

end D4Packing.CasePairs

end

/-! ## D4Packing.Cases.LemmaE2 -/

section

namespace D4Packing.Cases

open D4Packing.PackingBounds Real Finset
open scoped InnerProductSpace

/-- `t_rs = max{w_rs ū_r, w_sr ū_s}`, as in Lemma E.2. -/
noncomputable def tb {κ : Type*} (h : κ → ℝ) (w : κ → κ → ℝ) (r s : κ) :
    ℝ := max (w r s * h r) (w s r * h s)

/-- `c_rs = d_r d_s (a_r v_r + a_s v_s + 4)/(2a_r v_r a_s v_s)`, as in Lemma E.2. -/
noncomputable def cb {κ : Type*} (a v d : κ → ℝ) (r s : κ) : ℝ :=
  d r * d s * (a r * v r + a s * v s + 4) / (2 * a r * v r * (a s * v s))

/-- The right side `b + t − γ (t − t_*)₊` of (E.2). -/
noncomputable def bentRHS (b t γ ts : ℝ) : ℝ := b + t - γ * max (t - ts) 0

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The hypotheses of Lemma E.2 on the numbers: windows `[a_r, v_r] ⊂ [2, 2.64]` with `a_r < v_r`
(the points and classes are `Classes`), `d_r > 0`, `ū_r ∈ [0, 1]`, `b_rs = b_sr`, `γ_rs = γ_sr`, and
(E.1). -/
structure BentHyp (a v d h : κ → ℝ) (b w γ : κ → κ → ℝ) : Prop where
  /-- `a_r < v_r`. -/
  win_lt : ∀ r, a r < v r
  /-- `d_r > 0`. -/
  d_pos : ∀ r, 0 < d r
  /-- `ū_r ∈ [0, 1]`. -/
  h_mem : ∀ r, 0 ≤ h r ∧ h r ≤ 1
  /-- `b_rs = b_sr`. -/
  b_symm : ∀ r s, b r s = b s r
  /-- `γ_rs = γ_sr`. -/
  γ_symm : ∀ r s, γ r s = γ s r
  /-- (E.1): `b_rs ≥ κ(a_r, a_s)`. -/
  b_ge : ∀ r s, kap (a r) (a s) ≤ b r s
  /-- (E.1): `w_rs ≥ (d_r/(2a_s))(1 + (4 − a_s²)/(a_r v_r))`. -/
  w_ge : ∀ r s, d r / (2 * a s) * (1 + (4 - a s ^ 2) / (a r * v r)) ≤ w r s
  /-- (E.1): `0 ≤ γ_rs < 1`. -/
  γ_mem : ∀ r s, 0 ≤ γ r s ∧ γ r s < 1
  /-- (E.1): `γ_rs w_rs w_sr ≤ t_rs c_rs`. -/
  γ_le : ∀ r s, γ r s * w r s * w s r ≤ tb h w r s * cb a v d r s

end D4Packing.Cases

end

/-! ## D4Packing.Cases.Pairs.Pair2624Caps -/

section

namespace D4Packing.CasePairs

open D4Packing.PackingBounds Real Finset D4Packing.Cases

/-- The classes of (26,24): the 24 inner points (class 0) and the two outer points (class 1, indices
24, 25). -/
abbrev cls26 : Fin 26 → Fin 2 := cls2 (n := 26) 24

/-- The index of the first outer point, the paper's point 25. -/
def i24 : Fin 26 := ⟨24, by norm_num⟩
/-- The index of the second outer point, the paper's point 26. -/
def i25 : Fin 26 := ⟨25, by norm_num⟩

/-- The mark set `𝒰_{ℓ₀,ℓ} = {0 ≤ u_i ≤ ū_{r_i}, Σ u_i = 1, min{u₂₅, u₂₆} ≥ ℓ₀, max{u₂₅, u₂₆} ≥ ℓ}`
of the slices (the paper's points 25 and 26 are the indices 24 and 25). -/
def Ufl (h : Fin 2 → ℝ) (ℓ0 ℓ : ℝ) : Set (Fin 26 → ℝ) :=
  {u | ((∀ i, 0 ≤ u i ∧ u i ≤ h (cls26 i)) ∧ ∑ i, u i = 1) ∧ ℓ0 ≤ min (u i24) (u i25) ∧
    ℓ ≤ max (u i24) (u i25)}

/-- The caps (E.2): `β_rs(u, u') = b_rs + t − γ_rs (t − t_rs)₊` with `t = w_rs u + w_sr u'` and
`t_rs = max{w_rs ū_r, w_sr ū_s}`. -/
noncomputable def bentCap (h : Fin 2 → ℝ) (b w γ : Fin 2 → Fin 2 → ℝ) (r s : Fin 2)
    (u u' : ℝ) : ℝ :=
  bentRHS (b r s) (w r s * u + w s r * u') (γ r s) (tb h w r s)

/-- The lower window ends `a = (2, 2.115)` of the slices. -/
noncomputable def aSl : Fin 2 → ℝ := f2 2 2.115
/-- The upper window ends `v = (2.11525, q₁)` of the slices. -/
noncomputable def vSl (q1 : ℝ) : Fin 2 → ℝ := f2 2.11525 q1
/-- The steps `d_r = (v_r − a_r)T/(Γ(a_r) − Γ(v_r))`, `T = 2Γ(2.115) + σ`, of Lemma E.2 (c) (i). -/
noncomputable def dSl (Γ : ℝ → ℝ) (σ q1 : ℝ) (r : Fin 2) : ℝ :=
  (vSl q1 r - aSl r) * (2 * Γ 2.115 + σ) / (Γ (aSl r) - Γ (vSl q1 r))

end D4Packing.CasePairs

end

/-! ## The two Tammes bounds -/

section

namespace D4Packing.Radial

/-- The Tammes values of Section C.3, from K. Schütte and B. L. van der Waerden, Math. Ann. 123
(1951), 96–124, §§7–8 and 11: among any `7` points of `S²` two have cosine at least `θ₆ = 0.210`,
and among any `8` points two have cosine at least `θ₇ = 0.2612` (the optimal values `0.21013…` and
`(2√2 − 1)/7 = 0.261203…` rounded down; `S²` is the unit sphere of `EuclideanSpace ℝ (Fin 3)`, and
two points are two distinct indices). -/
def TammesValues : Prop :=
  (∀ p : Fin 7 → EuclideanSpace ℝ (Fin 3), (∀ i, ‖p i‖ = 1) →
      ∃ i j, i ≠ j ∧ (0.210 : ℝ) ≤ inner ℝ (p i) (p j)) ∧
  (∀ p : Fin 8 → EuclideanSpace ℝ (Fin 3), (∀ i, ‖p i‖ = 1) →
      ∃ i j, i ≠ j ∧ (0.2612 : ℝ) ≤ inner ℝ (p i) (p j))

end D4Packing.Radial

end

/-! ## D4Packing.Engine.Radial.Counts -/

section

namespace D4Packing.Radial
open Real Finset D4Packing.PackingBounds

/-- The values `θ₆ = 0.210` and `θ₇ = 0.2612` of Section C.3. -/
noncomputable def thetaC (m : ℕ) : ℝ := if m = 6 then 0.210 else 0.2612
/-- The numbers `r̃₆ = 0.4335` and `r̃₇ = 0.417` of Section C.3. -/
noncomputable def rtC (m : ℕ) : ℝ := if m = 6 then 0.4335 else 0.417
/-- The number `λ = (½ − q'²)/(1 − q'²)` of the count test. -/
noncomputable def Acoef (q : ℝ) : ℝ := (1 / 2 - q ^ 2) / (1 - q ^ 2)
/-- The number `B = α'/(1 − q'²)` of the count test. -/
noncomputable def Bcoef (q α : ℝ) : ℝ := α / (1 - q ^ 2)

/-- `(q', m', α')` passes the count test (C.4): `½ + α' < q' < 1`, `0 < λ < θ_{m'}`, `λ + B < 1` and
`(θ_{m'} − λ)² (1 − (λ + B)²) > r̃_{m'}² B² (1 − λ²)`. (With `m' ∈ {6, 7}` and `q', α' > 0`, which
the paper assumes in the text before (C.4).) -/
def CountTest (q : ℝ) (m : ℕ) (α : ℝ) : Prop :=
  (m = 6 ∨ m = 7) ∧ 0 < q ∧ 0 < α ∧ 1 / 2 + α < q ∧ q < 1 ∧ 0 < Acoef q ∧ Acoef q < thetaC m ∧
    Acoef q + Bcoef q α < 1 ∧
    rtC m ^ 2 * Bcoef q α ^ 2 * (1 - Acoef q ^ 2) <
        (thetaC m - Acoef q) ^ 2 * (1 - (Acoef q + Bcoef q α) ^ 2)

end D4Packing.Radial

end

/-! ## D4Packing.Marked.Explicit -/

section

namespace D4Packing.MarkedExplicit

open Finset D4Packing.PackingBounds D4Packing.Marked
open scoped Classical

variable {C ι : Type} [Fintype C] [Fintype ι]

/-- (C.1) read off the caps: `β_{r_i r_j}(a, b) ≤ 1 − 2/2.64²` for `i ≠ j` and marks `a`, `b` in
their intervals. -/
def CapsS3 (S : System C ι) : Prop :=
  ∀ i j, i ≠ j → ∀ a b : ℝ, 0 ≤ a → a ≤ S.h (S.cls i) → 0 ≤ b → b ≤ S.h (S.cls j) →
    S.β (S.cls i) (S.cls j) a b ≤ 1 - 2 / 2.64 ^ 2

/-- The hypotheses of Lemma C.4 read off the caps, for the pole `pole` and the class `s`. -/
structure PoleCountOK (S : System C ι) (pole : ι) (s : C) (α0 : ℝ) : Prop where
  /-- The pole is not of class `s`. -/
  ne : S.cls pole ≠ s
  /-- `α₀ > 0`. -/
  pos : 0 < α0
  /-- `β_ss(a, b) ≤ ½ + α₀(a + b)` for marks in `[0, ū_s]`. -/
  cap : ∀ a b : ℝ, 0 ≤ a → a ≤ S.h s → 0 ≤ b → b ≤ S.h s → S.β s s a b ≤ 1 / 2 + α0 * (a + b)
  /-- `β_{s r_*}(a, b) < 1` for `a ∈ [0, ū_s]` and `b ∈ [0, ū_{r_*}]`, so that `x_{i*} < 1`. -/
  below : ∀ a b : ℝ, 0 ≤ a → a ≤ S.h s → 0 ≤ b → b ≤ S.h (S.cls pole) → S.β s (S.cls pole) a b < 1

/-- The function `J(x, u) = [x > q']` of the count of Lemma C.4 (b). -/
noncomputable def Jb (q : ℝ) (x _u : ℝ) : ℝ := if q < x then 1 else 0

/-- The function `J(x, u) = [x > q'](1 − u/v')₊` of the count of Lemma C.5 (a). -/
noncomputable def Jc (q v : ℝ) (x u : ℝ) : ℝ := if q < x then max (1 - u / v) 0 else 0

/-- The function `J(x, u) = (1 − ε/v')₊`, with `ε = (u − min{L₋(x − q'), L₊(x − q')})₊`, of the
count of Lemma C.5 (b). -/
noncomputable def Jd (q v Lm Lp : ℝ) (x u : ℝ) : ℝ :=
  max (1 - max (u - min (Lm * (x - q)) (Lp * (x - q))) 0 / v) 0

/-- The terms of a certificate for (𝒮) with conditions on their data that do not mention the
solutions: (G), (R), (N) as in `System.IsTerm`, except that the discount form asks `CapsS3`, and (L)
a count of Lemma C.3 whose `J` comes from Lemma C.4 (b) or Lemma C.5 (a), (b). -/
inductive IsTermF (S : System C ι) : ((ι → E4) → (ι → ℝ) → ℝ) → Prop
  /-- (G), the random form of Lemma 4.3. -/
  | globalRand (k : ℕ) (hk : 1 ≤ k) (Q : Matrix S.Lab S.Lab ℝ) (hQ : Q.PosSemidef) : IsTermF S
      (S.Grand k Q)
  /-- (G), the mean form of Lemma 4.3. -/
  | globalMean (k : ℕ) (hk : 1 ≤ k) (Q : Matrix S.Lab S.Lab ℝ) (hQ : Q.PosSemidef) : IsTermF S
      (S.Gmean k Q)
  /-- (G), the discount form of Lemma C.1 (b), with (C.1) read off the caps. -/
  | globalDisc (k : ℕ) (hk : 1 ≤ k) (Q : Matrix S.Lab S.Lab ℝ) (hQ : Q.PosSemidef) (δ : C → ℝ)
      (hδ : S.DiscountOK k δ) (hS3 : CapsS3 S) : IsTermF S (S.Gdisc k Q δ)
  /-- (R), the three-point form of Lemma 4.4 (a). -/
  | rootA (r : C) (α : Fin 2) (hα : α = 1 → 0 < S.h r) (k : ℕ) (D : C → ℤ)
      (F : Matrix (D4Packing.Engine.IdxA C D k) (D4Packing.Engine.IdxA C D k) ℝ) (hF : F.PosSemidef)
      (a : Fin (if k = 0 then 1 else 0) → ℝ) : IsTermF S (S.RootA r α k D F a)
  /-- (R), the three-point form of Lemma 4.4 (b). -/
  | rootB (r : C) (k : ℕ) (D : C → ℤ)
      (F : Matrix (D4Packing.Engine.IdxB C S.h D k) (D4Packing.Engine.IdxB C S.h D k) ℝ)
          (hF : F.PosSemidef)
      (a : Fin (if k = 0 then 1 else 0) → ℝ) : IsTermF S (S.RootB r k D F a)
  /-- (N), a mark moment. -/
  | moment (c : ℝ) (b : ι → ℝ) (A : ι → ι → ℝ) (hN : ∀ u ∈ S.U, 0 ≤ System.poly2 c b A u) :
      IsTermF S (fun _ u => System.poly2 c b A u)
  /-- (L) with Lemma C.4 (b): `(q', m', α₀)` passes the count test, `J = [x > q']` and `J̄ = m'`. -/
  | countB (pole : ι) (s : C) (α0 : ℝ) (hP : PoleCountOK S pole s α0) (c : ℝ → ℝ)
      (hc : D4Packing.Engine.CountCoef S.toSysS pole c) (q : ℝ) (m : ℕ)
          (hct : D4Packing.Radial.CountTest q m α0) :
      IsTermF S (S.Count pole s (m : ℝ) (Jb q) c)
  /-- (L) with Lemma C.5 (a): `v' > 0`, `(q', 7, α₀)` and `(q', 6, α₀v')` pass the count test,
`J = [x > q'](1 − u/v')₊` and `J̄ = 6`. -/
  | countC (pole : ι) (s : C) (α0 : ℝ) (hP : PoleCountOK S pole s α0) (c : ℝ → ℝ)
      (hc : D4Packing.Engine.CountCoef S.toSysS pole c) (q v : ℝ) (hv : 0 < v)
          (h7 : D4Packing.Radial.CountTest q 7 α0)
      (h6 : D4Packing.Radial.CountTest q 6 (α0 * v)) : IsTermF S (S.Count pole s 6 (Jc q v) c)
  /-- (L) with Lemma C.5 (b), with `q̲ = q' − v'/L₋` and `C₀ = ½ + α₀`, and `J̄ = 6`. -/
  | countD (pole : ι) (s : C) (α0 : ℝ) (hP : PoleCountOK S pole s α0) (c : ℝ → ℝ)
      (hc : D4Packing.Engine.CountCoef S.toSysS pole c) (q v Lm Lp : ℝ) (hLm : 0 < Lm)
          (hLpm : Lp ≤ Lm) (hLp : 0 ≤ Lp)
      (hv : 0 < v) (hCh : 1 / 2 + α0 < q - v / Lm) (hhq : q - v / Lm < q)
      (h3 : (1 / 2 + α0) * (1 + 2 * (q - v / Lm) ^ 2) < 3 * (q - v / Lm) ^ 2)
      (h4 : q ≤ 2 * Lm * α0 * (1 - q ^ 2))
      (h5 : Lp * α0 * (1 - (q - v / Lm) ^ 2) ^ 2 ≤ (q - v / Lm) * (1 - (1 / 2 + α0)) * (1 - q ^ 2))
      (h7 : D4Packing.Radial.CountTest (q - v / Lm) 7 α0)
          (h6 : D4Packing.Radial.CountTest q 6 (α0 * v)) :
      IsTermF S (S.Count pole s 6 (Jd q v Lm Lp) c)

/-- A certificate for (𝒮) whose terms are those of `IsTermF`. -/
def IsCertificateF (S : System C ι) (Υ : (ι → E4) → (ι → ℝ) → ℝ) : Prop :=
  ∃ ts : List ((ι → E4) → (ι → ℝ) → ℝ), (∀ t ∈ ts, IsTermF S t) ∧ ∀ x u,
      Υ x u = (ts.map fun t => t x u).sum

/-- Marks of sum `1` that vanish on every point of a class with `ū_r = 0`. -/
def MarkShape (S : System C ι) (u : ι → ℝ) : Prop :=
  (∀ i, S.h (S.cls i) = 0 → u i = 0) ∧ ∑ i, u i = 1

/-- The identity (4.3) on the domain of Theorem 4.5: every type of the lists occurs, and
`Υ = C + Σ_τ 𝔼_τ R_τ` for all unit vectors `x_1, …, x_n` of `ℝ⁴` and all marks of `MarkShape`. -/
def RowIdentity (S : System C ι) (Υ : (ι → E4) → (ι → ℝ) → ℝ) (c : ℝ) (P : List (PairRow C))
    (T : List (TripleRow C)) : Prop :=
  (∀ ρ ∈ P, (S.pairTuples ρ.r ρ.s).Nonempty) ∧ (∀ ρ ∈ T, (S.tripleTuples ρ.r ρ.s ρ.t).Nonempty) ∧
    ∀ x u, (∀ i, ‖x i‖ = 1) → MarkShape S u →
      Υ x u = c + (P.map fun ρ => S.pairMean ρ x u).sum + (T.map fun ρ => S.tripleMean ρ x u).sum

/-- The set `𝒟_τ(𝒮)` of a pair type `(r, s)`: the cosine in `[−1, β_rs(a, b)]`, and `(a, b)` the
marks of two distinct points of classes `r`, `s` in some `u ∈ 𝒰`. -/
def pairDom (S : System C ι) (r s : C) : Set (ℝ × ℝ × ℝ) :=
  {d | -1 ≤ d.1 ∧ d.1 ≤ S.β r s d.2.1 d.2.2 ∧
    ∃ u ∈ S.U, ∃ i j, i ≠ j ∧ S.cls i = r ∧ S.cls j = s ∧ u i = d.2.1 ∧ u j = d.2.2}

/-- The set `𝒟_τ(𝒮)` of a triple type `(r, s, t)`: each cosine in `[−1, β]`, the Gram determinant
`1 + 2xyz − x² − y² − z²` nonnegative, and the marks those of three distinct points of classes `r`,
`s`, `t` in some `u ∈ 𝒰`. -/
def tripleDom (S : System C ι) (r s t : C) : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
  {d | (-1 ≤ d.1.1 ∧ d.1.1 ≤ S.β r s d.2.1 d.2.2.1) ∧
      (-1 ≤ d.1.2.1 ∧ d.1.2.1 ≤ S.β r t d.2.1 d.2.2.2) ∧
    (-1 ≤ d.1.2.2 ∧ d.1.2.2 ≤ S.β s t d.2.2.1 d.2.2.2) ∧
    0 ≤ 1 + 2 * d.1.1 * d.1.2.1 * d.1.2.2 - d.1.1 ^ 2 - d.1.2.1 ^ 2 - d.1.2.2 ^ 2 ∧
    ∃ u ∈ S.U, ∃ i j l, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ S.cls i = r ∧ S.cls j = s ∧ S.cls l = t ∧
      u i = d.2.1 ∧ u j = d.2.2.1 ∧ u l = d.2.2.2}

/-- Each row's set `𝒟_τ` contains `𝒟_τ(𝒮)`. -/
def DomainsContain (S : System C ι) (P : List (PairRow C)) (T : List (TripleRow C)) : Prop :=
  (∀ ρ ∈ P, pairDom S ρ.r ρ.s ⊆ ρ.D) ∧ ∀ ρ ∈ T, tripleDom S ρ.r ρ.s ρ.t ⊆ ρ.D

/-- The hypotheses of Theorem 4.5 (b) on a certificate, none of them quantified over the solutions
of (𝒮): `IsCertificateF`, `RowIdentity`, `DomainsContain`, `RowsBounded` and `BoundNegative`. -/
def MarkedData (S : System C ι) (Υ : (ι → E4) → (ι → ℝ) → ℝ) (c : ℝ) (P : List (PairRow C))
    (T : List (TripleRow C)) : Prop :=
  IsCertificateF S Υ ∧ RowIdentity S Υ c P T ∧ DomainsContain S P T ∧ RowsBounded P T ∧
      BoundNegative c P T

end D4Packing.MarkedExplicit

end

/-! ## D4Packing.Cases.Pairs.ExplicitCertificates -/

section

namespace D4Packing.CasePairsData

open D4Packing.PackingBounds Real Finset D4Packing.Cases D4Packing.CasePairs

/-- A certificate for the system with classes `cls`, mark bounds `ū_r` (`h`) and caps `β`, in
explicit form: data `Υ`, `C` and rows `(R_τ, L_τ, D_τ)` meeting `MarkedData`. -/
def MarkedCertF {κ : Type} [Fintype κ] {n : ℕ} (cls : Fin n → κ) (h : κ → ℝ)
    (β : κ → κ → ℝ → ℝ → ℝ) : Prop :=
  ∃ (Υ : (Fin n → E4) → (Fin n → ℝ) → ℝ) (c : ℝ) (P : List (D4Packing.Marked.PairRow κ))
      (T : List (D4Packing.Marked.TripleRow κ)),
    D4Packing.MarkedExplicit.MarkedData (sysOf cls h β) Υ c P T

/-- A certificate for the system of Lemma 6.3, as `StepCert`, in explicit form: mark bounds `h` in
`[min{1, (v_r − a_r)/d_r}, 1]` and a certificate in explicit form for the system with them. -/
def StepCertF {κ : Type} [Fintype κ] {n : ℕ} (cls : Fin n → κ) (a v d : κ → ℝ) : Prop :=
  ∃ h : κ → ℝ, (∀ r, stepH a v d r ≤ h r ∧ h r ≤ 1) ∧
    MarkedCertF cls h (capGen (stepV a v d) (kapA a) (slopeW a (stepV a v d) d))

/-- A certificate for the system of Lemma 4.2, as `ChordCert`, in explicit form: mark bounds `h` in
`[min{1, A_r}, 1]` and a certificate in explicit form for the system with them. -/
def ChordCertF {κ : Type} [Fintype κ] {n : ℕ} (cls : Fin n → κ) (a v : κ → ℝ) (σ : ℝ) : Prop :=
  ∃ h : κ → ℝ, (∀ r, hmin cls a v σ r ≤ h r ∧ h r ≤ 1) ∧
    MarkedCertF cls h (capGen v (kapA a) (slopeW a v (chordD a v (chordT cls a σ))))

/-- A certificate for the system (6.2), as `PoleCert`, in explicit form. -/
def PoleCertF (N : ℕ) (h a b R : ℝ) : Prop :=
  MarkedCertF (poleCls N) (fun r => if r = 0 then h else 0) (poleCap a b R)

/-- The certificate of Lemma 6.6, in explicit form. -/
def Cert2302F : Prop := StepCertF (cls2 (n := 25) 23) a2302 v2302 d2302
/-- The certificates of the first 24 slices of Table 2 (Lemma 6.7 (a)), in explicit form. -/
def Cert241F : Prop := ∀ e ∈ tab241, PoleCertF 24 e.h e.a e.b e.R
/-- The certificate of row (i) of the proof of Proposition 6.10, in explicit form. -/
def Cert25iF : Prop := PoleCertF 24 0.238282 0.062951 0.057504 2.060
/-- The certificate of Proposition 6.1, in explicit form. -/
def Cert2725F : Prop := MarkedCertF (cls2 (n := 27) 25) h2725 (capGen vStd b2725 w2725)
/-- The ten certificates of Proposition 6.2, in explicit form. -/
def Cert2724F : Prop :=
  (∀ p ∈ win2724A, ChordCertF (cls2 (n := 27) 25) (f2 2 p.1) (f2 p.2 2.572730) 0) ∧
  (∀ p ∈ win2724B, ChordCertF cls3 (f3 2 p.1 p.1) (f3 2.11525 p.2 2.572730) 0) ∧
  ChordCertF (cls2 (n := 27) 24) (f2 2 2.30) (f2 2.11525 2.572730) 0
/-- The five certificates of the ladder of 21 inner points (Lemma E.1 (a)), in explicit form. -/
def CertLadder21F : Prop :=
  ChordCertF (cls2 (n := 21 + 5) 21) aStd (f2 2.112042 2.279325) 0.22314 ∧
  ∀ r ∈ rungs21, ChordCertF (cls2 (n := 21 + r.1) 21) aStd (f2 2.11525 r.2.1) r.2.2
/-- The four certificates of the ladder of 22 inner points (Lemma E.1 (b)), in explicit form. -/
def CertLadder22F : Prop :=
  ∀ r ∈ rungs22, ChordCertF (cls2 (n := 22 + r.1) 22) aStd (f2 2.11525 r.2.1) r.2.2
/-- The three step certificates of 22 inner points (Section E.4), in explicit form. -/
def Cert22F : Prop :=
  StepCertF (cls2 (n := 22 + 3) 22) (f2 2 2.115) (f2 2.11525 2.64) (f2 0.04577 0.05688) ∧
  StepCertF (cls2 (n := 22 + 4) 22) (f2 2 2.115) (f2 2.11525 2.42) (f2 0.24358 0.38082) ∧
  StepCertF (cls2 (n := 22 + 5) 22) (f2 2 2.115) (f2 2.11525 2.43249) (f2 0.3850791 0.7129518)

/-- The certificate of an ordinary pair of Section 6.1, in explicit form. -/
def CertStdF (n N : ℕ) : Prop :=
  MarkedCertF (cls2 (n := n) N) (hStd N (n - N) 0)
    (capGen vStd (kapA aStd) (slopeW aStd vStd
        (chordD aStd vStd (chordT (cls2 (n := n) N) aStd 0))))
/-- The six certificates of the pair (28,24) (Section 6.1), in explicit form. -/
def Cert2824F : Prop :=
  (∀ p ∈ win2824, ChordCertF (cls2 (n := 28) 25) (f2 2 p.1) (f2 p.2 2.572730) 0) ∧
  ChordCertF (cls2 (n := 28) 24) (f2 2 2.25) (f2 2.11525 2.572730) 0
/-- The two step certificates of the pair (27,20) (Section E.3), in explicit form. -/
def Cert2720F : Prop :=
  StepCertF (cls2 (n := 27) 20) (f2 2 2.115) (f2 2.11525 2.35) (f2 0.25017 0.35753) ∧
  StepCertF (cls2 (n := 26) 20) (f2 2 2.115) (f2 2.11525 2.64) (f2 0.0844 0.128)
/-- The three step certificates of the pair (28,20) (Table 5), in explicit form. -/
def Cert2820F : Prop :=
  StepCertF (cls2 (n := 28) 20) (f2 2 2.115) (f2 2.11525 2.42) (f2 0.4864564 0.760537) ∧
  StepCertF (cls2 (n := 27) 20) (f2 2 2.115) (f2 2.11525 2.34) (f2 0.2913716 0.4113637) ∧
  StepCertF (cls2 (n := 26) 20) (f2 2 2.115) (f2 2.11525 2.2912661) (f2 0.1322255 0.1762661)
/-- The certificates of the last 15 slices of Table 2, in explicit form. -/
def CertAF : Prop := ∀ e ∈ tabA, PoleCertF 24 e.h e.a e.b e.R

end D4Packing.CasePairsData

end

/-! ## D4Packing.Marked.ExplicitSlices -/

section

namespace D4Packing.MarkedExplicit

open Finset D4Packing.PackingBounds D4Packing.Marked
open scoped Classical

variable {C ι : Type} [Fintype C] [Fintype ι]

/-- The terms of `IsTermF` and the counts of the last assertion of Lemma C.5 (for the count of Lemma
C.5 (a), only the test with `m' = 7` uses `S`). -/
inductive IsTermF2 (S : System C ι) : ((ι → E4) → (ι → ℝ) → ℝ) → Prop
  /-- A term of `IsTermF`. -/
  | base {t : (ι → E4) → (ι → ℝ) → ℝ} (h : IsTermF S t) : IsTermF2 S t
  /-- (L) with Lemma C.4 (b) and the mark sum `Σ_{r_i = s} u_i ≤ S` on `𝒰`: `(q', m', α₀S)` passes
the count test, `J = [x > q']` and `J̄ = m'`. -/
  | countBS (pole : ι) (s : C) (α0 : ℝ) (hP : PoleCountOK S pole s α0) (c : ℝ → ℝ)
      (hc : D4Packing.Engine.CountCoef S.toSysS pole c) (q : ℝ) (m : ℕ) (Sb : ℝ) (hS0 : 0 < Sb)
          (hS1 : Sb ≤ 1)
      (hsum : ∀ u ∈ S.U, ∑ i ∈ univ.filter (fun i => S.cls i = s), u i ≤ Sb)
      (hct : D4Packing.Radial.CountTest q m (α0 * Sb)) : IsTermF2 S
          (S.Count pole s (m : ℝ) (Jb q) c)
  /-- (L) with Lemma C.5 (a) and the mark sum `Σ_{r_i = s} u_i ≤ S` on `𝒰`: `(q', 7, α₀S)` and
`(q', 6, α₀v')` pass the count test, `J = [x > q'](1 − u/v')₊` and `J̄ = 6`. -/
  | countCS (pole : ι) (s : C) (α0 : ℝ) (hP : PoleCountOK S pole s α0) (c : ℝ → ℝ)
      (hc : D4Packing.Engine.CountCoef S.toSysS pole c) (q v Sb : ℝ) (hS0 : 0 < Sb) (hS1 : Sb ≤ 1)
      (hsum : ∀ u ∈ S.U, ∑ i ∈ univ.filter (fun i => S.cls i = s), u i ≤ Sb)
      (hv : 0 < v) (h7 : D4Packing.Radial.CountTest q 7 (α0 * Sb))
          (h6 : D4Packing.Radial.CountTest q 6 (α0 * v)) :
      IsTermF2 S (S.Count pole s 6 (Jc q v) c)

/-- A certificate for (𝒮) whose terms are those of `IsTermF2`. -/
def IsCertificateF2 (S : System C ι) (Υ : (ι → E4) → (ι → ℝ) → ℝ) : Prop :=
  ∃ ts : List ((ι → E4) → (ι → ℝ) → ℝ), (∀ t ∈ ts, IsTermF2 S t) ∧ ∀ x u,
      Υ x u = (ts.map fun t => t x u).sum

/-- `MarkedData` with the terms of `IsTermF2`. -/
def MarkedData2 (S : System C ι) (Υ : (ι → E4) → (ι → ℝ) → ℝ) (c : ℝ) (P : List (PairRow C))
    (T : List (TripleRow C)) : Prop :=
  IsCertificateF2 S Υ ∧ RowIdentity S Υ c P T ∧ DomainsContain S P T ∧ RowsBounded P T ∧
      BoundNegative c P T

end D4Packing.MarkedExplicit

end

/-! ## D4Packing.Cases.Pairs.Pair2624Explicit -/

section

namespace D4Packing.CasePairsData

open D4Packing.PackingBounds Real Finset D4Packing.Cases D4Packing.CasePairs
open scoped Classical

/-- The system of a slice of Table 4: classes `cls26`, mark bounds `ū_r`, the mark set with the
floors and the caps (E.2). -/
noncomputable def bentSys (h : Fin 2 → ℝ) (ℓ0 ℓ : ℝ) (b w γ : Fin 2 → Fin 2 → ℝ) :
    D4Packing.Marked.System (Fin 2) (Fin 26) :=
  ⟨cls26, h, Ufl h ℓ0 ℓ, bentCap h b w γ⟩

/-- A certificate of a slice of Table 4 as `BentCertF`, with `MarkedData2`, which admits the counts
with a bound on the mark sum. -/
def BentCertF2 (a v d : Fin 2 → ℝ) (ℓ0 ℓ : ℝ) : Prop :=
  ∃ (b w γ : Fin 2 → Fin 2 → ℝ) (h : Fin 2 → ℝ), BentHyp a v d h b w γ ∧
    (∀ r, min 1 ((v r - a r) / d r) ≤ h r) ∧ ℓ ≤ h 1 ∧ 1 ≤ 24 * h 0 + 2 * h 1 ∧
    ∃ (Υ : (Fin 26 → E4) → (Fin 26 → ℝ) → ℝ) (c : ℝ) (P : List (D4Packing.Marked.PairRow (Fin 2)))
      (T : List (D4Packing.Marked.TripleRow (Fin 2))),
          D4Packing.MarkedExplicit.MarkedData2 (bentSys h ℓ0 ℓ b w γ) Υ c P T

/-- The certificates of the pair (26,24) as `Cert2624F`, rows 2–13 with `BentCertF2`. -/
structure Cert2624F2 : Prop where
  /-- Row 1 of Table 4, through Lemma 6.3. -/
  r1 : StepCertF cls26 aSl (vSl (9/4 : ℝ)) (dSl G 0 (9/4 : ℝ))
  /-- Row 2 of Table 4. -/
  r2 : BentCertF2 aSl (vSl (91/40 : ℝ)) (dSl G 0 (91/40 : ℝ)) 0 (224081/1000000 : ℝ)
  /-- Row 3 of Table 4. -/
  r3 : BentCertF2 aSl (vSl (23/10 : ℝ)) (dSl G 0 (23/10 : ℝ)) 0 (258321/1000000 : ℝ)
  /-- Row 4 of Table 4. -/
  r4 : BentCertF2 aSl (vSl (231/100 : ℝ)) (dSl G 0 (231/100 : ℝ)) 0 (145147/500000 : ℝ)
  /-- Row 5 of Table 4. -/
  r5 : BentCertF2 aSl (vSl (1159/500 : ℝ)) (dSl G 0 (1159/500 : ℝ)) 0 (18903/62500 : ℝ)
  /-- Row 6 of Table 4. -/
  r6 : BentCertF2 aSl (vSl (233/100 : ℝ)) (dSl G 0 (233/100 : ℝ)) 0 (311911/1000000 : ℝ)
  /-- Row 7 of Table 4. -/
  r7 : BentCertF2 aSl (vSl (471/200 : ℝ)) (dSl G 0 (471/200 : ℝ)) 0 (81417/250000 : ℝ)
  /-- Row 8 of Table 4. -/
  r8 : BentCertF2 aSl (vSl (477/200 : ℝ)) (dSl G 0 (477/200 : ℝ)) 0 (352653/1000000 : ℝ)
  /-- Row 9 of Table 4. -/
  r9 : BentCertF2 aSl (vSl (12/5 : ℝ)) (dSl G 0 (12/5 : ℝ)) 0 (9551/25000 : ℝ)
  /-- Row 10 of Table 4. -/
  r10 : BentCertF2 aSl (vSl (121/50 : ℝ)) (dSl Jw 0 (121/50 : ℝ)) 0 (204821/500000 : ℝ)
  /-- Row 11 of Table 4. -/
  r11 : BentCertF2 aSl (vSl (243/100 : ℝ)) (dSl K0w (1/12500 : ℝ) (243/100 : ℝ))
      (247413/1000000 : ℝ)
    (10743/25000 : ℝ)
  /-- Row 12 of Table 4. -/
  r12 : BentCertF2 aSl (vSl (61/25 : ℝ)) (dSl K1 (1/12500 : ℝ) (61/25 : ℝ)) (371647/1000000 : ℝ)
    (87711/200000 : ℝ)
  /-- Row 13 of Table 4. -/
  r13 : BentCertF2 aSl (vSl (489/200 : ℝ)) (dSl K1 (1/12500 : ℝ) (489/200 : ℝ)) (97717/250000 : ℝ)
    (111281/250000 : ℝ)
  /-- The last 15 slices of Table 2. -/
  pA : CertAF

end D4Packing.CasePairsData

end

/-! ## D4Packing.Cases.Pairs.Theorem612 -/

section

namespace D4Packing.CasePairsData

open D4Packing.PackingBounds Real D4Packing.Cases D4Packing.CasePairs

/-- For each rung of Lemma E.1 (c) (Table 3, 23 inner points), a certificate in explicit form for
the system of Lemma 6.3 with windows `[2, 2.11525]` and `[2.115246, R_m]` and steps `d_m` and
`d_m/0.56`. -/
def Cert23StepsF : Prop :=
  ∀ r ∈ rungs23d, StepCertF (cls2 (n := 23 + (r.1 + 2)) 23) (f2 2 2.115246) (f2 2.11525 r.2.1)
    (f2 r.2.2.2 (r.2.2.2 / 0.56))

end D4Packing.CasePairsData

end

/-! ## D4Packing.Hypotheses.Counts -/

section

namespace D4Packing.Hypotheses

open D4Packing D4Packing.CasePairs D4Packing.CasePairsData

/-- The checks of the reduction of Section 3. -/
structure ReductionChecks : Prop where
  /-- Proposition 3.5: for each of its five rows `(m, R)`, data satisfying the hypotheses of Lemma
  3.4 with `c + m·max{β₀, β₁} < 24`. -/
  near : Reduction.NearCheck
  /-- Proposition 3.7 (a): for the rows `(25, 1.021)`, `(26, 1.070)`, `(27, 1.100)`, data passing
  the one-point, pair and triple tests of Appendix B with the choices of part (a) and `c + nβ < 24`.
  -/
  mixedA : Reduction.MixedACheck
  /-- Proposition 3.7 (b): for the five rows `(n, n₀, 1.32)`, data passing the same tests with the
  choices of part (b) and `c + n₀β₀ + (n − n₀)β₁ + εn(n − 1) < 24`. -/
  mixedB : Reduction.MixedBCheck
  /-- Proposition 3.8: the matrices and the bounds of its proof (`c < 37.09697`, the two quadruples
  for `B_μ`). -/
  thirtyThree : Reduction.ThirtyThreeCheck

/-- The certificates of the 51 cases of Theorem 6.12. Each field asserts that a system of Theorem
4.5 (or of a step, ladder, pole, radial or level form of it) has a certificate with the printed
windows and constants. -/
structure CaseChecks : Prop where
  /-- Lemma 6.6: the step certificate for 23 inner and 2 outer points. -/
  c2302 : Cert2302F
  /-- Lemma 6.7 (a): the pole certificates of the first 24 slices of Table 2. -/
  c241 : Cert241F
  /-- Proposition 6.10, row (i): the pole certificate with `ū = 0.238282`, `a = 0.062951`,
  `b = 0.057504`, `R = 2.060`. -/
  c25i : Cert25iF
  /-- Proposition 6.1: the certificate of the pair (27,25). -/
  c2725 : Cert2725F
  /-- Proposition 6.2: the ten chord certificates of the pair (27,24). -/
  c2724 : Cert2724F
  /-- Lemma E.1 (a): the ladder for 21 inner points. -/
  ladder21 : CertLadder21F
  /-- Lemma E.1 (b): the ladder for 22 inner points. -/
  ladder22 : CertLadder22F
  /-- Section E.4: the three step certificates for 22 inner and 3, 4, 5 outer points. -/
  c22 : Cert22F
  /-- Lemma E.1 (c): the step certificate of each rung for 23 inner points. -/
  steps23 : Cert23StepsF
  /-- Section 6.1: the certificate of each of the 23 ordinary pairs of Table 1. -/
  ordinary : ∀ n N, (n, N) ∈ stdPairs → CertStdF n N
  /-- Section 6.1: the six chord certificates of the pair (28,24), for the least outer norm in
  `[2.115246, 2.16]`, `[2.16, 2.19]`, `[2.19, 2.22]`, `[2.22, 2.235]`, `[2.235, 2.25]` and above
  `2.25`. -/
  c2824 : Cert2824F
  /-- Section E.3: the two step certificates of the pair (27,20). -/
  c2720 : Cert2720F
  /-- Section E.3 (Table 5): the three step certificates of the pair (28,20). -/
  c2820 : Cert2820F
  /-- Proposition E.4: the certificate of the radial bound for the pair (31,21). -/
  radial : RadCert3121
  /-- Proposition E.5: the certificate of the level bound for the pair (29,20). -/
  level : LevelCert2920
  /-- Section E.2: the 13 rows of Table 4 and the pole certificates of the last 15 slices of Table
  2. -/
  c2624 : Cert2624F2

end D4Packing.Hypotheses

end

/-! ## D4Packing.Flags.Scalar.IntegralTest -/

section

namespace D4Packing.Scalar.Dep

/-- The scale `10²²`: every coefficient is rounded to a multiple of `10⁻²²` (Appendix A.5). -/
def Sc : ℤ := 10 ^ 22
/-- The scale `10⁶` of the coefficient vectors of `𝓑_𝐠`. -/
def Dm : ℤ := 10 ^ 6
/-- `π₋ = 3141592653589793238462643383279/10³⁰ < π` (Appendix A.5). -/
def pi0 : ℚ := 3141592653589793238462643383279 / 10 ^ 30
/-- `π₊ = π₋ + 10⁻³⁰ > π` (Appendix A.5). -/
def pi1 : ℚ := pi0 + 1 / 10 ^ 30
/-- `A = 1179/100`. -/
def A45 : ℚ := 1179 / 100
/-- The coefficient vector `co` of `P_w` (Appendix A.2). -/
def co45 : List ℤ := [1000000, 954024, 911474, 902793, 584468, 1520818, 723031, -6547590,
    31214065, -77538076,
  144779104, -206270905, 230724510, -205849328, 128801311, -59777808]
/-- The coefficient vector `𝐩` of `C(b)` (Section 2.4). -/
def C45 : List ℤ := [100, 42530, 64312, 66830, 80605, 80605, 80605, 80605]

/-- `⌊10²² q⌋`, the rounding down to a multiple of `10⁻²²`, scaled by `10²²`. -/
def lowerZ (q : ℚ) : ℤ := ⌊q * Sc⌋
/-- `⌈10²² q⌉`, the rounding up to a multiple of `10⁻²²`, scaled by `10²²`. -/
def upperZ (q : ℚ) : ℤ := -lowerZ (-q)

/-- The binomial coefficient by the product formula (equal to `Nat.choose`, `bin_choose`); this form
reduces fast in the kernel. -/
def bin (n k : ℕ) : ℕ := (List.range k).foldl (fun acc i => acc * (n - i) / (i + 1)) 1

/-- `∫₀¹ λ^(2+2j) (1−λ²)ⁱ dλ`, from its value `1/(2j+3)` at `i = 0` and the ratios
`2i/(2i+2j+3)` (Appendix A.1). -/
def angV (i j : ℕ) : ℚ :=
  (List.range i).foldl (fun v k =>
      v * (2 * ((k : ℚ) + 1)) / (3 + 2 * j + 2 * ((k : ℚ) + 1))) (1 / (3 + 2 * j))

/-- `α_ij` of (A.2) with `π` replaced by `pi`:
`(3A/(2 pi²)) (i+j+1) C(i+j,i) 2^(−i−j) ∫₀¹ λ^(2+2j)(1−λ²)ⁱ dλ`. -/
def angular (i j : ℕ) (pi : ℚ) : ℚ :=
  3 / 2 * A45 * angV i j * (i + j + 1) * (bin (i + j) i) / 2 ^ (i + j) / pi ^ 2

/-- `Z_j` of (A.2) with `π` replaced by `pi`: `((A−8)/(8 pi)) (2j+1) C(2j,j)/4ʲ`. -/
def cap (j : ℕ) (pi : ℚ) : ℚ := (A45 - 8) * ((2 * j + 1) * (bin (2 * j) j) / 4 ^ j) / (8 * pi)

/-- The sum of two polynomials. -/
def padd : List ℤ → List ℤ → List ℤ
  | [], m => m
  | l, [] => l
  | a :: l, b :: m => (a + b) :: padd l m

/-- A polynomial multiplied by the integer `c`. -/
def psmul (c : ℤ) (l : List ℤ) : List ℤ := l.map (c * ·)

/-- The product of two polynomials. -/
def pmul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: l, m => padd (psmul a m) (0 :: pmul l m)

/-- The `n`-th power of a polynomial. -/
def ppow (l : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | n + 1 => pmul (ppow l n) l

/-- The polynomial `X`. -/
def pX : List ℤ := [0, 1]
/-- The constant polynomial `c`. -/
def pC (c : ℤ) : List ℤ := [c]
/-- The monomial `Xᵏ`. -/
def pmon (k : ℕ) : List ℤ := List.replicate k 0 ++ [1]

/-- The coefficient of `Xᵏ`, zero beyond the list. -/
def coef (l : List ℤ) (k : ℕ) : ℤ := l.getD k 0

/-- Exact division by `1 − X` of a polynomial vanishing at `1`: the quotient's coefficients are the
prefix sums (`evZ_divOneSubX`). -/
def divOneSubX (l : List ℤ) : List ℤ :=
  ((List.range (l.length - 1)).map fun k => ((List.range (k + 1)).map (coef l)).sum)

/-- `Σᵢ csᵢ C(n,i) xⁱ (y − x)ⁿ⁻ⁱ` for polynomials `x`, `y`, where `n + 1` is the length of `cs`. -/
def series (cs : List ℤ) (x y : List ℤ) : List ℤ :=
  let n := cs.length - 1
  ((List.range cs.length).map fun i =>
    psmul (coef cs i * (bin n i : ℤ))
        (pmul (ppow x i) (ppow (padd y (psmul (-1) x)) (n - i)))).foldl padd []

/-- `Σᵢ coᵢ C(15,i) (1−B)ⁱ B¹⁵⁻ⁱ = 10⁶ P_w(1 − B)`, as a polynomial in `B`. -/
def pwB : List ℤ := series co45 (padd (pC 1) (psmul (-1) pX)) (pC 1)

/-- `2/3`, the bound `T₃ ≤ 2/3` of (A.1). -/
def T23 : ℚ := 2 / 3

/-- The radial part of the coefficient of `S_j(r)` in `R_*` (Appendix A.3), scaled by `10²²` and
rounded down: `Z_j (B² P_w(1−B) − Bʲ)/(1−B)`, less `ε₂` for `j = 0`, as a polynomial in `B`. -/
def radial (N j : ℕ) : List ℤ :=
  let num := padd (pmul (pmon 2) pwB) (psmul (-(co45.headD 0)) (pmon j))
  let f := divOneSubX num
  let z := f.map fun b => lowerZ ((b : ℚ) / (co45.headD 0) * cap j (if 0 ≤ b then pi1 else pi0))
  if j = 0 then
    let loss : ℚ := 4 * ((N : ℚ) + 2) / 6 * T23 ^ (N + 1) / (1 - T23 * ((N : ℚ) + 3) /
        ((N : ℚ) + 2))
    padd z (pC (-(upperZ loss)))
  else z

/-- An upper bound for `q_j⁺ = Z_j − Σ_{i ≤ N−j} α_ij` of Lemma A.1, with `π₋` in `Z_j` and `π₊` in
the `α_ij`. -/
def qplus (N j : ℕ) : ℚ := cap j pi0 - ((List.range (N + 1 - j)).map fun i => angular i j pi1).sum

/-- `ε₁` of Appendix A.1 at `ν = N`. -/
def eps1 (N : ℕ) : ℚ :=
  ((N : ℚ) + 1) * ((N : ℚ) + 2) / 6 * T23 ^ (N + 1) / (1 - T23 * ((N : ℚ) + 3) / ((N : ℚ) + 1))

/-- The bracket of the term `j` of `R_*` (Appendix A.3), scaled by `10²²`, rounded down and divided
by `j + 1` with rounding down, as a polynomial in `B`. -/
def Rj (N j : ℕ) : List ℤ :=
  let R := ((List.range (N - j)).map fun i' =>
    let i := i' + 1
    psmul (lowerZ (angular i j pi1)) (pmul (pmon j) (List.replicate i 1))).foldl padd (radial N j)
  R.map fun c => Int.fdiv c ((j : ℤ) + 1)

/-- A term `(m, x, p)`, standing for `S_m(r) ξˣ p(B)` with `S_m(r) = 1 + r + ⋯ + rᵐ`. -/
abbrev Term := ℕ × ℕ × List ℤ

/-- The polynomial `2 + X`. -/
def two_plus_X : List ℤ := [2, 1]

/-- The inner sum `Σ_{i=j+1}^{N} q_i⁺ (2/3)^(i−1−j)/(i+1)` of `J_*` (Appendix A.3). -/
def betaJ (N j : ℕ) : ℚ :=
  ((List.range (N - j)).map fun i' => let i :=
      j + 1 + i'; qplus N i * T23 ^ (i - 1 - j) / ((i : ℚ) + 1)).sum

/-- The terms of `(2−T₃) p₃(b)(1+b−a) R_* + (2−T₃) J_*` (Appendix A.3), multiplied by
`10²² (2+B)^(N+2)`, with `(2−T₃) p₃(b)(1+b−a) = (1+B)T₃ − ½(3+B)T₃²` and `T₃ = 2Bξ/(2+B)`; the
factor `(2+B+Bξ)^N` is applied by `convert`. -/
def termsBJ (N : ℕ) : List Term :=
  let L := N + 2
  let perJ := (List.range (N + 1)).flatMap fun j =>
    let R := Rj N j
    let t1 : Term := (j, j + 1,
        pmul (pmul (pmul R [1, 1]) (pmon 1)) (psmul (2 ^ (j + 1)) (ppow two_plus_X (L - j - 1))))
    let t2 : Term := (j, j + 2,
        pmul (pmul (pmul R [-3, -1]) (pmon 2)) (psmul (2 ^ (j + 1)) (ppow two_plus_X (L - j - 2))))
    let tb : List Term := if j < N then
        let u := upperZ (betaJ N j / 3)
        [(0, 4), (1, -4), (2, 1)].map fun (kd : ℕ × ℤ) =>
          (j, j + kd.1,
              psmul (-u * kd.2) (pmul (ppow [0, 2] (j + kd.1)) (ppow two_plus_X (L - j - kd.1))))
      else []
    t1 :: t2 :: tb
  let e := eps1 N
  perJ ++ [(0, 0, psmul (-(upperZ (2 * e))) (ppow two_plus_X L)),
           (0, 1, psmul (-(upperZ (-e))) (pmul [0, 2] (ppow two_plus_X (L - 1))))]

/-- The terms of the second integrand of Appendix A.3,
`(2−T₃) p₃(b)(1+b−a) R_* + (2−T₃)(J_* − C(b))` with `C(b) = 𝓑_𝐩(3T₃/2)`, multiplied by
`10²² (2+B)^(N+2)`; the factor `(2+B+Bξ)^N` is applied by `convert`. -/
def termsB (N : ℕ) : List Term :=
  let m := C45.length - 1
  let p := pmul (psmul (Sc / (Dm * 2 ^ m)) (series C45 (psmul 3 pX) (pC 2))) [2, -1]
  termsBJ N ++ (List.range p.length).map fun k =>
    (0, k, psmul (-(coef p k)) (pmul (ppow [0, 2] k) (ppow two_plus_X (N + 2 - k))))

/-- The coefficients in the basis `tⁱ(1−t)ⁿ⁻ⁱ` of a polynomial of degree at most `n`, given by its
monomial coefficients (`change_eval`). -/
def change (n : ℕ) (v : List ℤ) : List ℤ :=
  (List.range (n + 1)).map fun i =>
    ((List.range (i + 1)).map fun j => (bin (n - j) (i - j) : ℤ) * coef v j).sum

/-- A matrix as a list of rows. -/
abbrev Mat := List (List ℤ)

/-- The transpose of a matrix, with `ncols` columns and missing entries read as zero. -/
def transpose (M : Mat) (ncols : ℕ) : Mat := (List.range ncols).map fun j => M.map fun r => coef r j

/-- The Bernstein coefficients in `(η, ξ, B)`, of degrees `(N, 2N+2, 3N+4)`, of
`(2+B+Bξ)^N Σ S_m(r) ξˣ p(B)` over the terms `(m, x, p)` of `t`, where `r = η(2+B)/(2+B+Bξ)`.
Row `i` holds the coefficients of `ηⁱ(1−η)ᴺ⁻ⁱ`, a flattened `(2N+3) × (3N+5)` matrix in `(ξ, B)`;
all bases are unnormalized. -/
def convert (t : List Term) (N : ℕ) : Mat :=
  let dx := 2 * N + 2
  let db := 3 * N + 4
  let extra := (List.range (N + 1)).map fun l => pmul (pmon l) (ppow two_plus_X (N - l))
  -- the coefficient of `ηᵏ`, from `rᵏ (2+B+Bξ)^N = ηᵏ (2+B)ᵏ (2+B+Bξ)^(N−k)`
  let rowFor : ℕ → List ℤ := fun k =>
    let base : ℕ → List ℤ := fun x =>
      ((t.filter fun tm => decide (k ≤ tm.1) && tm.2.1 == x).map fun tm => tm.2.2).foldl padd []
    let columns : List (List ℤ) := (List.range (dx + 1)).map fun xc =>
      ((List.range (N - k + 1)).flatMap fun l =>
        if l ≤ xc ∧ xc - l ≤ N + 2 then
          [psmul (bin (N - k) l : ℤ) (pmul (extra.getD l []) (base (xc - l)))]
        else []).foldl padd []
    -- to the Bernstein bases in `B` (entries) and in `ξ` (columns)
    let colsB := columns.map (change db)
    let W := transpose (transpose colsB (db + 1) |>.map (change dx)) (dx + 1)
    W.flatten
  let rows := (List.range (N + 1)).map rowFor
  -- to the Bernstein basis in `η`, across rows
  let width := (dx + 1) * (db + 1)
  let cols := transpose rows width
  transpose (cols.map (change N)) (N + 1)

/-- For `θ = p/q` in lowest terms and `M = lcm(1, 3, …, 2n+1)`, entry `j` is
`M qⁿ C(n,j) ∫₀¹ (1−θω²)ʲ (θω²)ⁿ⁻ʲ dω` (`weight_eq`), as in the display of Appendix A.5. -/
def weight (n : ℕ) (θ : ℚ) : List ℤ :=
  let p := θ.num
  let q : ℤ := θ.den
  let d : ℕ := (List.range (n + 1)).foldl (fun a k => Nat.lcm a (2 * k + 1)) 1
  (List.range (n + 1)).map fun j =>
    (bin n j : ℤ) * ((List.range (j + 1)).map fun i =>
      (-1) ^ i * (bin j i : ℤ) * p ^ (n - j + i) * q ^ (j - i) *
          ((d / (2 * (n - j + i) + 1) : ℕ) : ℤ)).sum

/-- `Σⱼ bⱼ (weight n θ)ⱼ` with the running minima `bⱼ = min_{i ≤ j} i!(n−i)! vᵢ`, which is
`M qⁿ ∫₀¹ g_*(1 − θω²) dω` in the notation of Appendix A.5. -/
def bound (v : List ℤ) (θ : ℚ) : ℤ :=
  let n := v.length - 1
  let w := weight n θ
  let step := fun (acc : ℤ × ℤ) (jv : ℕ × ℤ) =>
    let z := min acc.1 (jv.2 * (Nat.factorial jv.1 : ℤ) * (Nat.factorial (n - jv.1) : ℤ))
    (z, acc.2 + z * coef w jv.1)
  ((List.range v.length).zip v).foldl step (coef v 0 * (Nat.factorial n : ℤ), 0) |>.2

/-- The left de Casteljau half: for `p` with coefficients `v` in the basis `tⁱ(1−t)ⁿ⁻ⁱ`, the
coefficients of `2ⁿ p(s/2)`, namely `Σ_{i ≤ j} 2^(n−j) C(n−i, j−i) vᵢ`. -/
def halfL (v : List ℤ) : List ℤ :=
  let n := v.length - 1
  (List.range (n + 1)).map fun j =>
    ((List.range (j + 1)).map fun i => 2 ^ (n - j) * (bin (n - i) (j - i) : ℤ) * coef v i).sum

/-- The right de Casteljau half: the coefficients of `2ⁿ p((1+s)/2)`. -/
def halfR (v : List ℤ) : List ℤ := (halfL v.reverse).reverse

/-- Halves a tensor in `B` (`axis = true`) or in `ξ` (`axis = false`), keeping the left half
(`side = false`) or the right half, rescaled to `[0, 1]`. -/
def splitT (U : Mat) (n r : ℕ) (axis : Bool) (side : Bool) : Mat :=
  U.map fun row =>
    let V : Mat := (List.range (n + 1)).map fun k => (row.drop (k * (r + 1))).take (r + 1)
    let h := if side then halfR else halfL
    let W : Mat := if axis then V.map h else transpose ((transpose V (r + 1)).map h) (n + 1)
    W.flatten

/-- `ϑ = Bξ/(2 + B + 2Bξ)` of Appendix A.3, at `ξ = x`. -/
def thetaOf (x B : ℚ) : ℚ := B * x / (2 + B + 2 * B * x)

end D4Packing.Scalar.Dep

end

/-! ## Consistency checks for the scalar integral test -/

section

namespace D4Packing.Scalar.Dep

/-- The checks on `convert`: the terms with `m ≤ N` have `ξ` power at most `N + 2`, and for each `k`
every column of the coefficient of `ηᵏ` has degree at most `3N + 4` in `B`. -/
def convertOK (t : List Term) (N : ℕ) : Bool :=
  let dx := 2 * N + 2
  let db := 3 * N + 4
  let extra := (List.range (N + 1)).map fun l => pmul (pmon l) (ppow two_plus_X (N - l))
  let colsOK : ℕ → Bool := fun k =>
    let base : ℕ → List ℤ := fun x =>
      ((t.filter fun tm => decide (k ≤ tm.1) && tm.2.1 == x).map fun tm => tm.2.2).foldl padd []
    let columns : List (List ℤ) := (List.range (dx + 1)).map fun xc =>
      ((List.range (N - k + 1)).flatMap fun l =>
        if l ≤ xc ∧ xc - l ≤ N + 2 then
          [psmul (bin (N - k) l : ℤ) (pmul (extra.getD l []) (base (xc - l)))]
        else []).foldl padd []
    columns.all fun c => (c.drop (db + 1)).all (· == 0)
  (t.all fun tm => decide (tm.1 ≤ N) → decide (tm.2.1 ≤ N + 2)) && (List.range (N + 1)).all colsOK

/-- The check on `weight n θ`: the integrals `outⱼ` of the basis are nonnegative and
`Σⱼ C(n,j) outⱼ = qⁿ d`, with `θ = p/q` and `d = lcm(1, 3, …, 2n+1)`. -/
def weightOK (n : ℕ) (θ : ℚ) : Bool :=
  let p := θ.num
  let q : ℤ := θ.den
  let d : ℕ := (List.range (n + 1)).foldl (fun a k => Nat.lcm a (2 * k + 1)) 1
  let out := (List.range (n + 1)).map fun j =>
    ((List.range (j + 1)).map fun i =>
      (-1) ^ i * (bin j i : ℤ) * p ^ (n - j + i) * q ^ (j - i) *
          ((d / (2 * (n - j + i) + 1) : ℕ) : ℤ)).sum
  out.all (0 ≤ ·) && (((List.range (n + 1)).map fun j =>
      (bin n j : ℤ) * coef out j).sum == q ^ n * d)

/-- `bound m θ`, provided that `weightOK` holds. -/
def boundC (m : List ℤ) (θ :
    ℚ) : Option ℤ := if weightOK (m.length - 1) θ then some (bound m θ) else none

/-- `boxMissed` with the check `weightOK` wherever `bound` is used. -/
def boxMissedC (U : Mat) (n r : ℕ) (x B dx dB : ℚ) : Option ℕ :=
  let θ := thetaOf x B
  let ncol := (n + 1) * (r + 1)
  (List.range ncol).foldl (fun acc j =>
    acc.bind fun miss =>
      let m := U.map fun row => coef row j
      if m.all (0 ≤ ·) then some miss
      else (boundC m θ).bind fun v =>
        if 0 ≤ v then some miss
        else
          let k := j / (r + 1)
          let l := j % (r + 1)
          if (k = 0 ∨ k = n) ∧ (l = 0 ∨ l = r) then
            let a := x + (if k = n then dx else 0)
            let b := B + (if l = r then dB else 0)
            (boundC m (thetaOf a b)).bind fun w => if 0 ≤ w then some (miss + 1) else none
          else some (miss + 1)) (some 0)

/-- `boxes` with its checks: the length of the rows, `weightOK`, the corners and the depth. -/
def boxesC (n r : ℕ) : ℕ → Mat → ℕ → ℚ → ℚ → ℚ → ℚ → Option (ℕ × ℕ)
  | 0, _, _, _, _, _, _ => none
  | fuel + 1, U, plen, x, B, dx, dB =>
    if !(U.all fun row => row.length == (n + 1) * (r + 1)) then none else
    match boxMissedC U n r x B dx dB with
    | none => none
    | some 0 => some (1, plen)
    | some _ =>
      if 12 ≤ plen then none
      else
        let axisB : Bool := plen % 2 == 0
        let dx' := if axisB then dx else dx / 2
        let dB' := if axisB then dB / 2 else dB
        let k0 := boxesC n r fuel (splitT U n r axisB false) (plen + 1) x B dx' dB'
        let k1 := boxesC n r fuel (splitT U n r axisB true) (plen + 1)
          (if axisB then x else x + dx') (if axisB then B + dB' else B) dx' dB'
        match k0, k1 with
        | some (a, d), some (b, e) => some (a + b, max d e)
        | _, _ => none

/-- The test of (2.5) at order `N` with its checks: `convertOK` holds and the subdivision passes. -/
def ineq25Test (N : ℕ) : Bool :=
  convertOK (termsB N) N && (boxesC (2 * N + 2) (3 * N + 4) 13 (convert (termsB N) N) 0 0 0 1
      1).isSome

end D4Packing.Scalar.Dep

end

/-! ## The scalar sign-check hypothesis -/

section

namespace D4Packing.Scalar

/-- The integral test of Appendix A.5 for (2.5) at `ν = 42`: the Bernstein coefficients in
`(η, ξ, B)`, of degrees `(42, 86, 130)`, pass on a subdivision of `[0, 1]²` in `(ξ, B)`. -/
def Ineq25Check : Prop := D4Packing.Scalar.Dep.ineq25Test 42 = true

end D4Packing.Scalar

end

/-! ## D4Packing.Basic.Defs -/

section

open BigOperators MeasureTheory Metric
open scoped ENNReal
open BigOperators Pointwise Filter Module

section Definitions

/-- A sphere packing in `ℝ^d`: a set of centres at mutual distances at least `separation > 0`.
Its balls have radius `separation / 2`. -/
structure SpherePacking (d : ℕ) where
  /-- The centres of the balls. -/
  centers : Set (EuclideanSpace ℝ (Fin d))
  /-- The lower bound on distances between distinct centres, equal to twice the ball radius. -/
  separation : ℝ
  separation_pos : 0 < separation := by positivity
  centers_dist : Pairwise (separation ≤ dist · · : centers → centers → Prop)

/-- A sphere packing whose set of centres is invariant under translation by a lattice of `ℝ^d` (a
discrete subgroup of full rank). -/
structure PeriodicSpherePacking (d : ℕ) extends SpherePacking d where
  lattice : Submodule ℤ (EuclideanSpace ℝ (Fin d))
  lattice_action : ∀ ⦃x y⦄, x ∈ lattice → y ∈ centers → x + y ∈ centers
  lattice_discrete : DiscreteTopology lattice := by infer_instance
  lattice_isZLattice : IsZLattice ℝ lattice := by infer_instance

/-- The underlying sphere packing with its periodicity data forgotten. -/
add_decl_doc PeriodicSpherePacking.toSpherePacking

variable {d : ℕ}

/-- The union of the open balls of radius `separation / 2` about the centres. -/
noncomputable abbrev SpherePacking.balls (S : SpherePacking d) : Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ x : S.centers, ball (x : EuclideanSpace ℝ (Fin d)) (S.separation / 2)

/-- For `R > 0`, the fraction of `B(0, R)` covered by the balls of the packing. -/
noncomputable def SpherePacking.finiteDensity (S : SpherePacking d) (R : ℝ) : ℝ≥0∞ :=
  volume (S.balls ∩ ball 0 R) / (volume (ball (0 : EuclideanSpace ℝ (Fin d)) R))

/-- The density of a packing, `limsup_{R → ∞}` of its finite density: the upper density of the
paper. -/
noncomputable def SpherePacking.density (S : SpherePacking d) : ℝ≥0∞ :=
  limsup S.finiteDensity atTop

end Definitions

noncomputable section Density

/-- The `SpherePackingConstant` in dimension d is the supremum of the density of all packings. -/
def SpherePackingConstant (d : ℕ) : ℝ≥0∞ :=
  ⨆ S : SpherePacking d, S.density

end Density

/-- The coordinatewise cast `(ι → ℤ) → (ι → R)` as a `ℤ`-linear map. Transcribed from
`SpherePacking/Basic/E8.lean` (same commit, lines 50–60). -/
@[simps]
def LinearMap.intCast {ι : Type*} (R : Type*) [Ring R] : (ι → ℤ) →ₗ[ℤ] (ι → R) where
  toFun f := fun i ↦ Int.cast (f i)
  map_add' f g := by ext i; simp
  map_smul' c f := by ext i; simp

/-- `Submodule.evenLatticeInt n = {v ∈ ℤⁿ : Σ vᵢ even}`, transcribed from
`SpherePacking/Basic/E8.lean` (same commit, lines 62–78, file md5 bfa5f4b3416a11845db0df21fcfe82bd);
the proofs of the closure fields are our own. -/
def Submodule.evenLatticeInt (n : ℕ) : Submodule ℤ (Fin n → ℤ) where
  carrier := {v | ∑ i, v i ≡ 0 [PMOD 2]}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Finset.sum_add_distrib] at *
    simpa using ha.add hb
  zero_mem' := by simp
  smul_mem' := by
    intro c a ha
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at *
    have := (ha.zsmul (z := c)).of_zsmul
    simpa [Finset.mul_sum] using this

/-- The vectors of `ℤⁿ` with even coordinate sum, as vectors with entries in `R`. -/
def Submodule.evenLattice (R : Type*) (n : ℕ) [Ring R] : Submodule ℤ (Fin n → R) :=
  (evenLatticeInt n).map (LinearMap.intCast R)

end

/-! ## D4Packing.Basic.DensityStatement -/

section

open Real

namespace D4Packing

/-- The point set `√2 D₄ = {√2 v : v ∈ ℤ⁴, v₁ + v₂ + v₃ + v₄ even}` in `EuclideanSpace ℝ (Fin 4)`.
-/
noncomputable def D4set : Set (EuclideanSpace ℝ (Fin 4)) :=
  {x | ∃ v ∈ Submodule.evenLattice ℝ 4, x = √2 • (WithLp.equiv 2 (Fin 4 → ℝ)).symm v}

end D4Packing

end

/-! ## D4Packing.Hypotheses.Main -/

section

namespace D4Packing.Hypotheses

open D4Packing.PackingBounds

/-- The certificate checks of the paper, one field per part of the proof. -/
structure CertificateChecks : Prop where
  /-- (2.5): the sign test of Section A.5 at order `ν = 42`, as the certificate package's program
  runs it.
  -/
  scalar : D4Packing.Scalar.Ineq25Check
  /-- The checks of Propositions 3.5, 3.7 and 3.8. -/
  reduction : ReductionChecks
  /-- The checks behind Lemma 5.8. -/
  pole : PoleChecks
  /-- The certificates of the 51 cases. -/
  cases : CaseChecks

end D4Packing.Hypotheses

end
