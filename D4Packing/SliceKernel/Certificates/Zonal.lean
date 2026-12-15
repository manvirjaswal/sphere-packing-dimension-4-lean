/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib
import D4Packing.SliceKernel.Model
import D4Packing.SliceKernel.ZonalMatrixFacts
import D4Packing.SliceKernel.ZonalStatement
import D4Packing.SliceKernel.Certificates.ZonalData

/-!
# The deposit's zonal polynomials by the evaluation rule

The evaluation rule `pFile` for the zonal polynomials of the level-two certificates of
Proposition 5.7 (Section D.6), applied to the deposit's 490 polynomials, copied in `ZonalData`. The
index sets are given by rule: the kernel signatures `lamList`, the index tuples `tupsRule` (694 in
all) and the keys `keysRule`; kernel computations check that the deposit's table has exactly these
keys and that every exponent of the rule is exact. The zonal identity is proved here for the block
`(0,0,0,0)`.
-/

namespace D4Packing.SlicePolynomials
open D4Packing.SliceKernel MvPolynomial

/-! ### The index sets -/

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

/-- The keys `(λ₁, λ₂, w₁, w₂)`, `w₁ ≥ w₂` allowed, sorted. -/
def keysRule : List (ℕ × ℕ × ℕ × ℕ) :=
  lamList.flatMap fun l => (allowedW l.1 l.2).flatMap fun w1 =>
    ((allowedW l.1 l.2).filter fun w2 => decide (w2 ≤ w1)).map fun w2 => (l.1, l.2, w1, w2)

/-! ### The evaluation rule -/

/-- The deposit's polynomial of the key `(λ₁, λ₂, w₁, w₂)` (the empty list for a key not in the
table). -/
def zonalOf (l1 l2 k1 k2 : ℕ) : List Mono :=
  ((zonalTable.find? fun e => e.1 == (l1, l2, k1, k2)).map Prod.snd).getD []

/-- One monomial by the rule: `c σ₀^e₁ σ₁^e₂ σ₂^e₃ σ₃^e₄ ν₀^… ν₁^… ν₂^… ν₃^…`. -/
noncomputable def ruleMono (l1 l2 k1 k2 : ℕ) (σ ν : Fin 4 → ℝ) (m : Mono) : ℝ :=
  (m.1 : ℝ) * σ 0 ^ m.2.1 * σ 1 ^ m.2.2.1 * σ 2 ^ m.2.2.2.1 * σ 3 ^ m.2.2.2.2 *
    ν 0 ^ ((l1 - k1 - m.2.1 - m.2.2.2.1) / 2) * ν 1 ^ ((l2 + k1 - m.2.2.1 - m.2.2.2.2) / 2) *
    ν 2 ^ ((l1 - k2 - m.2.1 - m.2.2.1) / 2) * ν 3 ^ ((l2 + k2 - m.2.2.2.1 - m.2.2.2.2) / 2)

/-- The evaluation rule applied to the deposit's polynomial of the block `(λ₁, λ₂, w₁, w₂)` (with
`σ`, `ν` in place of the six inner products). -/
noncomputable def pFile (l1 l2 k1 k2 : ℕ) (σ ν : Fin 4 → ℝ) : ℝ :=
  ((zonalOf l1 l2 k1 k2).map (ruleMono l1 l2 k1 k2 σ ν)).sum

/-! ### The identity for the block `(0,0,0,0)` -/

theorem zonalOf_0000 : zonalOf 0 0 0 0 = [((1 : ℚ), 0, 0, 0, 0)] := by
  decide +kernel

theorem pFile_0000 (σ ν : Fin 4 → ℝ) : pFile 0 0 0 0 σ ν = 1 := by
  rw [pFile, zonalOf_0000]
  simp [ruleMono]

theorem Zfr_0000 (a b a' b' : R4) : Zfr 0 0 0 0 a b a' b' = 1 := by
  simp [Zfr, gen, hermRe, wt, mon]
  norm_num

/-- The zonal identity at the block `(0,0,0,0)`: the deposit's polynomial `P_{(0,0),0,0}` by the
rule equals the frame kernel at every pair of frames. -/
theorem zonal_identity_0000 (a b a' b' : R4) :
    pFile 0 0 0 0 ![dot a a', dot b a', dot a b', dot b b']
        ![dot a a, dot b b, dot a' a', dot b' b']
      = Zfr 0 0 0 0 a b a' b' := by
  rw [pFile_0000, Zfr_0000]

end D4Packing.SlicePolynomials
