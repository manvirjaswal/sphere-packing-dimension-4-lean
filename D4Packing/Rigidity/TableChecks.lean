/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Rigidity.Data

/-!
# Checkers on the integer tables of the rigidity operator

Boolean checkers on the tables of `D4Packing.Rigidity.Data`, written for kernel reduction with Lean
core only (structural recursion on lists, `Int` and `Nat`): dot products of integer lists, the
orthogonality of the rows of a table, and the entries of `4M` on a displacement, where `M` is the
rigidity operator of the proof of Lemma 5.4.
-/

namespace D4Packing.Rigidity

/-- Dot product of two integer lists (to the shorter length). -/
def dotL : List Int → List Int → Int
  | a :: as, b :: bs => a * b + dotL as bs
  | _, _ => 0

/-- Dot product of two lists of blocks, block by block. -/
def dotLL : List (List Int) → List (List Int) → Int
  | a :: as, b :: bs => dotL a b + dotLL as bs
  | _, _ => 0

/-- The check that row `k` of `R` is orthogonal to the other rows among the first `n` and has
squared norm `d[k]`. -/
def gramRow (R : List (List (List Int))) (d : List Int) (n k : Nat) : Bool :=
  (List.range n).all fun l =>
    dotLL (R.getD k []) (R.getD l []) == (if k = l then d.getD k 0 else 0)

/-- Entry `(i, j)` of `4Mv` in the doubled roots `U_i = 2u_i`:
`⟨2U_j − U_i, v_i⟩ + ⟨2U_i − U_j, v_j⟩` at an adjacent pair (`⟨U_i, U_j⟩ = 2`), and `0`
elsewhere. -/
def mentry (v : List (List Int)) (i j : Nat) : Int :=
  if dotL (U2L.getD i []) (U2L.getD j []) = 2 then
    (2 * (U2L.getD j []).getD 0 0 - (U2L.getD i []).getD 0 0) * (v.getD i []).getD 0 0
      + (2 * (U2L.getD j []).getD 1 0 - (U2L.getD i []).getD 1 0) * (v.getD i []).getD 1 0
      + (2 * (U2L.getD j []).getD 2 0 - (U2L.getD i []).getD 2 0) * (v.getD i []).getD 2 0
      + (2 * (U2L.getD j []).getD 3 0 - (U2L.getD i []).getD 3 0) * (v.getD i []).getD 3 0
      + ((2 * (U2L.getD i []).getD 0 0 - (U2L.getD j []).getD 0 0) * (v.getD j []).getD 0 0
      + (2 * (U2L.getD i []).getD 1 0 - (U2L.getD j []).getD 1 0) * (v.getD j []).getD 1 0
      + (2 * (U2L.getD i []).getD 2 0 - (U2L.getD j []).getD 2 0) * (v.getD j []).getD 2 0
      + (2 * (U2L.getD i []).getD 3 0 - (U2L.getD j []).getD 3 0) * (v.getD j []).getD 3 0)
  else 0

/-- The check that row `k` of `ABl` is `4M` applied to row `k` of `Bl`. -/
def applyRow (k : Nat) : Bool :=
  (List.range 24).all fun i => (List.range 24).all fun j =>
    mentry (Bl.getD k []) i j == ((ABl.getD k []).getD i []).getD j 0

/-- The squared norms of the rows of `ABl`, `16 · 2λ_k · d_k`: the rows run over ordered pairs,
which count each edge twice. -/
def gl : List Int := List.zipWith (fun l d => 16 * l * d) lam2l dl

/-- The check that `R` has `n` rows, each of `m` blocks of length `w`. -/
def shapeOK (R : List (List (List Int))) (n m w : Nat) : Bool :=
  R.length == n && R.all fun r => r.length == m && r.all fun b => b.length == w

end D4Packing.Rigidity

namespace D4Packing.Rigidity

/-- The index of the root `u_j - u_i` (0 if it is not a root). -/
def subN (j i : Nat) : Nat :=
  ((List.range 24).find? fun k =>
    U2L.getD k [] == List.zipWith (fun x y => x - y) (U2L.getD j []) (U2L.getD i [])).getD 0

end D4Packing.Rigidity
