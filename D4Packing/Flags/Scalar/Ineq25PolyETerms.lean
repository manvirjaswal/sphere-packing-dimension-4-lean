/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.Ineq25PolyE

/-!
# The terms of `E`

The certificate package's list of the terms of `E`, and the value of `E` grouped into the terms from
`𝓡_*`, from `𝒥_*`, with `ε₁` and with `C(b)`.
-/

namespace D4Packing.Scalar

open D4Packing.CellBounds Real Finset Dep D4Packing.PackingBounds

/-- `10²² (2 − T₃) C(b)` as a polynomial in `T₃`, where `C(b) = 𝓑_p(3T₃/2)`. -/
def Cp : List ℤ := pmul (psmul (Dep.Sc / (Dep.Dm * 2 ^ (Dep.C45.length - 1)))
  (Dep.series Dep.C45 (psmul 3 pX) (pC 2))) [2, -1]

/-- The terms of index `j` of `E`: two from `𝓡_*`, with `Rj(j)`, and for `j < N` three from `𝒥_*`,
with `β_j`. -/
def perJ (N j : ℕ) : List Term :=
  ((j, j + 1,
      pmul (pmul (pmul (Dep.Rj N j) [1, 1]) (pmon 1))
      (psmul (2 ^ (j + 1)) (ppow two_plus_X (N + 2 - j - 1)))) : Term) ::
  ((j, j + 2,
      pmul (pmul (pmul (Dep.Rj N j) [-3, -1]) (pmon 2))
      (psmul (2 ^ (j + 1)) (ppow two_plus_X (N + 2 - j - 2)))) : Term) ::
  (if j < N then ([(0, 4), (1, -4), (2, 1)] : List (ℕ × ℤ)).map fun (kd : ℕ × ℤ) =>
      ((j, j + kd.1, psmul (-(Dep.upperZ (Dep.betaJ N j / 3)) * kd.2)
        (pmul (ppow [0, 2] (j + kd.1)) (ppow two_plus_X (N + 2 - j - kd.1)))) : Term)
   else [])

/-- The two terms of `E` with `ε₁`, from `−(2+B)^(N+2) (2 − T₃) ε₁`. -/
def epsT (N : ℕ) : List Term :=
  [(0, 0, psmul (-(Dep.upperZ (2 * Dep.eps1 N))) (ppow two_plus_X (N + 2))),
   (0, 1, psmul (-(Dep.upperZ (-Dep.eps1 N))) (pmul [0, 2] (ppow two_plus_X (N + 2 - 1))))]

/-- The terms of `E` from `−(2+B)^(N+2) p(T₃)` with `T₃ = 2Bξ/(2+B)`, for `p = Cp`. -/
def CT (N : ℕ) (p : List ℤ) : List Term := (List.range p.length).map fun k =>
    (0, k, psmul (-(coef p k)) (pmul (ppow [0, 2] k) (ppow two_plus_X (N + 2 - k))))

theorem termsB_eq (N : ℕ) : Dep.termsB N = ((List.range (N + 1)).flatMap (perJ N) ++ epsT
    N) ++ CT N Cp := rfl

theorem Edep_map (f : ℕ → Term) (r ξ B : ℝ) (n : ℕ) : Edep ((List.range n).map f) r ξ B =
    ∑ k ∈ range n, evZ (f k).2.2 B * ξ ^ (f k).2.1 * Sr (f k).1 r := by
  unfold Edep; rw [List.map_map, lsum_range]; rfl

theorem Edep_perJ (j : ℕ) (hj : j ≤ 42) (r ξ B : ℝ) : Edep (perJ 42 j) r ξ B =
    evZ (Dep.Rj 42 j) B * 2 ^ j * ξ ^ j * (2 + B) ^ (42 - j) * Sr j r *
        (2 * B * ξ * ((1 + B) * (2 + B) - (3 + B) * B * ξ)) +
    (if j < 42 then -(Dep.upperZ (Dep.betaJ 42 j / 3) : ℝ) * (2 * B * ξ) ^ j * (2 + B) ^ (42 - j) *
        Sr j r *
        (2 * (2 + B) - 2 * B * ξ) ^ 2 else 0) := by
  unfold perJ
  rw [Edep_cons, Edep_cons, ← add_assoc, Edep_t12 j hj]
  congr 1
  split_ifs with h
  · exact Edep_tb j h _ r ξ B
  · exact Edep_nil r ξ B

/-- The value of `E`, grouped into the terms from `𝓡_*`, from `𝒥_*`, with `ε₁` and with `C(b)`. -/
theorem Edep_termsB (r ξ B : ℝ) : Edep (Dep.termsB 42) r ξ B =
    (∑ j ∈ range 43, evZ (Dep.Rj 42 j) B * 2 ^ j * ξ ^ j * (2 + B) ^ (42 - j) * Sr j r *
        (2 * B * ξ * ((1 + B) * (2 + B) - (3 + B) * B * ξ)))
    + (∑ j ∈ range 42, -(Dep.upperZ (Dep.betaJ 42 j / 3) : ℝ) * (2 * B * ξ) ^ j * (2 + B) ^
        (42 - j) * Sr j r *
        (2 * (2 + B) - 2 * B * ξ) ^ 2)
    + (-(Dep.upperZ (2 * Dep.eps1 42) : ℝ) * (2 + B) ^ (42 + 2) * Sr 0 r
        + -(Dep.upperZ (-Dep.eps1 42) : ℝ) * ((2 * B) * (2 + B) ^ (42 + 2 - 1)) * ξ * Sr 0 r)
    + ∑ k ∈ range Cp.length, -(coef Cp k : ℝ) * ((2 * B) ^ k * (2 + B) ^
        (42 + 2 - k)) * ξ ^ k * Sr 0 r := by
  rw [termsB_eq, Edep_append, Edep_append, Edep_flatMap, lsum_range]
  have h1 : ∀ j ∈ range (42 + 1), Edep (perJ 42 j) r ξ B = _ := fun j hj =>
    Edep_perJ j (by simp only [mem_range] at hj; omega) r ξ B
  rw [sum_congr rfl h1, sum_add_distrib]
  congr 1
  · congr 1
    · congr 1
      rw [sum_range_succ, ite_eq_right (lt_irrefl _), add_zero]
      apply sum_congr rfl
      intro j hj
      rw [ite_eq_left (mem_range.mp hj)]
    · unfold epsT
      rw [Edep_cons, Edep_cons, Edep_nil]
      simp only [evZ_psmul, evZ_pmul, evZ_ppow, ev_02, ev_two_plus_X]
      push_cast
      ring
  · unfold CT
    rw [Edep_map]
    apply sum_congr rfl
    intro k _
    simp only [evZ_psmul, evZ_pmul, evZ_ppow, ev_02, ev_two_plus_X]
    push_cast
    ring

end D4Packing.Scalar
