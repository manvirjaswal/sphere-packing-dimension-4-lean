/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Counts.Defs

/-!
# The configurations and statements of Section 3

The configuration predicates and the contraction statement of Lemma 3.3. The scalar
functions and certificate data used in Section 3 are in `D4Packing.StatementDefs`.
-/

namespace D4Packing.Reduction

open Real Finset D4Packing.PackingBounds

/-! ## Musin's polynomial and the function `𝒢_c` (Section 3.2) -/


/-- `g_M(t) = f_M(−t)`. -/
noncomputable def gM (t : ℝ) : ℝ := fM (-t)

/-- **Lemma 3.2.** If unit vectors `x_1, …, x_m` of `ℝ⁴` have pairwise inner products at most
`1/2` and `e` is a unit vector, then `Σ_{i : ⟨e, x_i⟩ ≥ 0} max{g_M(⟨e, x_i⟩), 0} ≤ 6.1`. -/
def CapHyp : Prop :=
  ∀ (m : ℕ) (x : Fin m → E4) (e : E4), (∀ i, ‖x i‖ = 1) → ‖e‖ = 1 →
    (∀ i j, i ≠ j → inner ℝ (x i) (x j) ≤ 1 / 2) →
    ∑ i ∈ univ.filter (fun i => 0 ≤ inner ℝ e (x i)), max (gM (inner ℝ e (x i))) 0 ≤ 6.1

/-! ## The polynomials of Lemma 4.1 (Section 4.1) -/

/-- **Lemma 4.1 (a), first claim.** Let `x_1, …, x_n` be unit vectors in `ℝ⁴`. Let `Q` be a
positive semidefinite matrix and `p_1, …, p_n` vectors of its size. Then for `k ≥ 1`,
`Σ_{i,j} p_iᵗ Q p_j Z_k(x_ij) ≥ 0`, the sum running over all ordered pairs, `i = j` included. -/
def PosAHyp : Prop :=
  ∀ (ℓ : ℕ) (Q : Matrix (Fin ℓ) (Fin ℓ) ℝ), Q.PosSemidef → ∀ k : ℕ, 1 ≤ k →
    ∀ (n : ℕ) (x : Fin n → E4) (p : Fin n → Fin ℓ → ℝ), (∀ i, ‖x i‖ = 1) →
      0 ≤ ∑ i, ∑ j, bil Q (p i) (p j) * Zk k (inner ℝ (x i) (x j))

/-- **Lemma 4.1 (b), for `k ≥ 1`.** Fix an index `i`. Let `F` be a positive semidefinite matrix,
let `q_j` for `j ≠ i` be vectors of its size and let `k ≥ 1`. Then
`Σ_{j,l ≠ i} q_jᵗ F q_l H_k(x_ij, x_il, x_jl) ≥ 0`, the sum running over ordered pairs, `j = l`
included. (For `k ≥ 1` the vector `e` of the lemma is `0`. Here `x_i` is any unit vector `r` and
the other points are `x_j`, `j ∈ Fin n`.) -/
def PosBHyp : Prop :=
  ∀ (ℓ : ℕ) (F : Matrix (Fin ℓ) (Fin ℓ) ℝ), F.PosSemidef → ∀ k : ℕ, 1 ≤ k →
    ∀ (n : ℕ) (r : E4) (x : Fin n → E4) (q : Fin n → Fin ℓ → ℝ), ‖r‖ = 1 → (∀ j, ‖x j‖ = 1) →
      0 ≤ ∑ j, ∑ l, bil F (q j) (q l) * Hk k (inner ℝ r (x j)) (inner ℝ r (x l)) (inner ℝ
          (x j) (x l))

/-! ## The kernel `𝒦` of Section 3.3 -/

/-! ## Configurations -/

/-- Points `z_i = h_i x_i` with unit vectors `x_i`, norms `h_i ∈ [1, R]` and mutual distances at
least `1`, the last written `2 h_i h_j ⟨x_i, x_j⟩ ≤ h_i² + h_j² − 1` (the law of cosines). -/
structure Config {ι : Type} (R : ℝ) (h : ι → ℝ) (x : ι → E4) : Prop where
  /-- Each direction `x_i` is a unit vector. -/
  unit : ∀ i, ‖x i‖ = 1
  /-- Each norm `h_i` is at least `1`. -/
  lo : ∀ i, 1 ≤ h i
  /-- Each norm `h_i` is at most `R`. -/
  hi : ∀ i, h i ≤ R
  /-- Mutual distances at least `1`: `|z_i − z_j|² ≥ 1` for `i ≠ j`, by the law of cosines. -/
  sep : ∀ i j, i ≠ j → 2 * h i * h j * inner ℝ (x i) (x j) ≤ h i ^ 2 + h j ^ 2 - 1

/-- **Lemma 3.3.** Let `z_i = h_i x_i` be points with unit vectors `x_i`, norms `h_i = |z_i|` in
`[1, 1.32]` and mutual distances at least `1`, and let `ω` be a unit vector. Then
`Σ_i 𝒢_c(h_i − 1, ⟨ω, x_i⟩) ≤ 1`. (The points form a `Config` over a finite index type.) -/
def ContractStmt : Prop :=
  ∀ (ι : Type) [Fintype ι] (h : ι → ℝ) (x : ι → E4), Config 1.32 h x → ∀ ω : E4, ‖ω‖ = 1 →
    ∑ i, Gc (h i - 1) (inner ℝ ω (x i)) ≤ 1

/-! ## The three-point form of the proof of Proposition 3.7 (Appendix B) -/

end D4Packing.Reduction
