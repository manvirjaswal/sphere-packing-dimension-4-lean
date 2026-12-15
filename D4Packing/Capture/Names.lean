/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
/-!
# The names of the linear forms of the class A identities

The forms `F_k` of the proof of Proposition 5.3 (Section D.6, the range `t_σ(W) ≤ 49/100`), each
nonnegative under the hypotheses of its identity; `LowRange.lean` gives their values. This file uses
core Lean only.
-/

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

end D4Packing.Capture.Files
