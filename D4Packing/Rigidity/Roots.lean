/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Rigidity.TableKernel

/-!
# The roots of `D₄` scaled to norm 1

The roots `u_1, …, u_24` of Section 5.1, the vertices of the 24-cell, read from the integer table
`U2L` of doubled roots; adjacency (inner product `1/2`); and the finite facts about them, each
checked by kernel reduction on the table. Opposite roots have the indices `2j` and `2j + 1`. The
hexagon through an adjacent pair is the one of the proof of Lemma 5.4.
-/

open Matrix Finset

namespace D4Packing.Rigidity

/-- The doubled roots: `U2 i a = 2 (u_i)_a`, an integer. -/
def U2 (i : Fin 24) (a : Fin 4) : ℤ := (U2L.getD i.val []).getD a.val 0

/-- The 24 roots of `D₄` scaled to norm 1, the vertices of the 24-cell: the 8 vectors `±e_a` and
the 16 vectors `(±1/2, ±1/2, ±1/2, ±1/2)`. -/
noncomputable def u (i : Fin 24) : Fin 4 → ℝ := fun a => (U2 i a : ℝ) / 2

/-- Adjacency of two roots on the integer table: `⟨2u_i, 2u_j⟩ = 2`. -/
def adjZ (i j : Fin 24) : Prop := dotL (U2L.getD i.val []) (U2L.getD j.val []) = 2

instance : DecidableRel adjZ := fun i j =>
  inferInstanceAs (Decidable (dotL (U2L.getD i.val []) (U2L.getD j.val []) = 2))

/-- The index of the opposite root. -/
def negIdx (i : Fin 24) : Fin 24 :=
  ⟨if i.val % 2 = 0 then i.val + 1 else i.val - 1, by have := i.isLt; split <;> omega⟩

/-- The index of the root `u_j - u_i` (for adjacent `i`, `j`). -/
def sub (j i : Fin 24) : Fin 24 := ⟨subN j.val i.val % 24, Nat.mod_lt _ (by norm_num)⟩

theorem U2_gram : ∀ i j : Fin 24,
    U2 i 0 * U2 j 0 + U2 i 1 * U2 j 1 + U2 i 2 * U2 j 2 + U2 i 3 * U2 j 3
      = dotL (U2L.getD i.val []) (U2L.getD j.val []) := by decide +kernel

theorem U2_norm :
    ∀ i : Fin 24, dotL (U2L.getD i.val []) (U2L.getD i.val []) = 4 := by decide +kernel

theorem U2_neg : ∀ (i : Fin 24) (a : Fin 4), U2 (negIdx i) a = - U2 i a := by decide +kernel

theorem negIdx_invol : ∀ i : Fin 24, negIdx (negIdx i) = i := by decide +kernel

theorem U2_mom2 : ∀ a b : Fin 4, (∑ i : Fin 24, U2 i a * U2 i b) = if a = b then 24 else 0 := by
  decide +kernel

theorem U2_sub : ∀ i j : Fin 24, adjZ i j → ∀ a : Fin 4, U2 (sub j i) a = U2 j a - U2 i a := by
  decide +kernel

theorem adjZ_irrefl : ∀ i : Fin 24, ¬ adjZ i i := by decide +kernel

theorem adjZ_symm : ∀ i j : Fin 24, adjZ i j → adjZ j i := by decide +kernel

theorem adjZ_degree : ∀ i : Fin 24, (∑ j : Fin 24, if adjZ i j then (1 : ℤ) else 0) = 8 := by
  decide +kernel

/-- The hexagon through an adjacent pair `(i, j)`: with `c₀ = i`, `c₁ = j` and `c_{m+1}` the index
of the root `u_{c_m} − u_{c_{m−1}}`, the pairs `(c_m, c_{m+1})` are adjacent, `c₆ = i` and
`c₇ = j`. -/
theorem hexagon_closes : ∀ i j : Fin 24, adjZ i j →
    adjZ j (sub j i) ∧ adjZ (sub j i) (sub (sub j i) j)
      ∧ adjZ (sub (sub j i) j) (sub (sub (sub j i) j) (sub j i))
      ∧ adjZ (sub (sub (sub j i) j) (sub j i)) (sub (sub (sub (sub j i) j) (sub j i))
          (sub (sub j i) j))
      ∧ adjZ (sub (sub (sub (sub j i) j) (sub j i)) (sub (sub j i) j)) i
      ∧ sub (sub (sub (sub (sub j i) j) (sub j i))
          (sub (sub j i) j)) (sub (sub (sub j i) j) (sub j i)) = i
      ∧ sub i (sub (sub (sub (sub j i) j) (sub j i)) (sub (sub j i) j)) = j := by
  decide +kernel

/-- One step along the hexagon of an adjacent ordered pair, `(i, j) ↦ (j, sub j i)`; the identity
on the other pairs. -/
def phi (e : Fin 24 × Fin 24) : Fin 24 × Fin 24 := if adjZ e.1 e.2 then (e.2, sub e.2 e.1) else e

/-- The inverse of `phi`. -/
def psi (e : Fin 24 × Fin 24) : Fin 24 × Fin 24 := if adjZ e.1 e.2 then (sub e.1 e.2, e.1) else e

theorem psi_phi : ∀ e : Fin 24 × Fin 24, psi (phi e) = e := by decide +kernel
theorem phi_psi : ∀ e : Fin 24 × Fin 24, phi (psi e) = e := by decide +kernel
theorem adjZ_phi :
    ∀ e : Fin 24 × Fin 24, adjZ (phi e).1 (phi e).2 ↔ adjZ e.1 e.2 := by decide +kernel

/-- The step along hexagons as a permutation of ordered pairs. -/
def phiEquiv : Equiv.Perm (Fin 24 × Fin 24) := ⟨phi, psi, psi_phi, phi_psi⟩

end D4Packing.Rigidity
