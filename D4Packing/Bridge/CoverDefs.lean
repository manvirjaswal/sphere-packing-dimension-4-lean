/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib
import D4Packing.Bridge.CoverBlock

/-!
# The certificate of the search for Lemma D.6

The finite statement behind Lemma D.6 (Section D.6): `CoverCheck Ls E0` says that a certificate of
the search of its proof exists, in the form the deposit's program `c26_levels.py` tests it. The
certificate consists of lists of matrices of letters (twice a rounding) for `k = 1, …, 12` vectors;
for every matrix of level `k` and every row that may be added to it, either an eigenvalue enclosure
discards the first entries of the row, or a signed permutation carries the extended matrix to one of
level `k + 1` or to one discarded by a Lagrangian bound; at level 12 signed permutations carry every
matrix to one of the matrices `Ls`. It mentions no vectors. A matrix of level `k` is stored as a
`12 × 12` integer matrix of which only the entries with both indices `< k` are used.
-/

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
