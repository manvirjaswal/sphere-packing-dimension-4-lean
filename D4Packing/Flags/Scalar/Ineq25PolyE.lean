/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.Ineq25RCoeffs

/-!
# The certificate package's polynomial `E`

The certificate package gives the second integrand of Appendix A.3, multiplied by `(2+B)⁴⁴` and with
rounded coefficients, as a list of terms `p(B) ξˣ S_j(r)`. This file defines its value `E(r, ξ, B)`
and groups the terms that come from `𝓡_*` and from `𝒥_*`.
-/

namespace D4Packing.Scalar

open D4Packing.CellBounds Real Finset Dep D4Packing.PackingBounds

/-- `S_j(r) = 1 + r + ⋯ + rʲ`, as in Appendix A.3. -/
noncomputable def Sr (j : ℕ) (r : ℝ) : ℝ := ∑ k ∈ range (j + 1), r ^ k

/-- The value `Σ p(B) ξˣ S_j(r)` of a list of terms `(j, x, p)`. -/
noncomputable def Edep (ts : List Term) (r ξ B : ℝ) : ℝ :=
  (ts.map fun t => evZ t.2.2 B * ξ ^ t.2.1 * Sr t.1 r).sum

theorem Edep_append (l m : List Term) (r ξ B :
    ℝ) : Edep (l ++ m) r ξ B = Edep l r ξ B + Edep m r ξ B := by
  unfold Edep; rw [List.map_append, List.sum_append]

theorem Edep_flatMap (f : ℕ → List Term) (r ξ B : ℝ) : ∀ l : List ℕ,
    Edep (l.flatMap f) r ξ B = (l.map fun x => Edep (f x) r ξ B).sum
  | [] => by simp [Edep]
  | a :: l => by rw [List.flatMap_cons, Edep_append, Edep_flatMap f r ξ B l, List.map_cons,
      List.sum_cons]

theorem Edep_cons (t : Term) (l : List Term) (r ξ B : ℝ) :
    Edep (t :: l) r ξ B = evZ t.2.2 B * ξ ^ t.2.1 * Sr t.1 r + Edep l r ξ B := by
  unfold Edep; rw [List.map_cons, List.sum_cons]

theorem Edep_nil (r ξ B : ℝ) : Edep [] r ξ B = 0 := by simp [Edep]

theorem ev_two_plus_X (B : ℝ) : evZ two_plus_X B = 2 + B := by simp [two_plus_X]

theorem ev_02 (B : ℝ) : evZ [0, 2] B = 2 * B := by simp; ring

/-- The two terms of index `j` with `Rj(j)`, from `(2+B)⁴⁴ ((1+B)T₃ − ½(3+B)T₃²) 𝓡_*`, as one
product. -/
theorem Edep_t12 (j : ℕ) (hj : j ≤ 42) (r ξ B : ℝ) :
    evZ (pmul (pmul (pmul (Dep.Rj 42 j) [1, 1]) (pmon 1))
        (psmul (2 ^ (j + 1)) (ppow two_plus_X (42 + 2 - j - 1))))
        B * ξ ^ (j + 1) * Sr j r +
      evZ (pmul (pmul (pmul (Dep.Rj 42 j) [-3, -1]) (pmon 2))
          (psmul (2 ^ (j + 1)) (ppow two_plus_X (42 + 2 - j - 2))))
        B * ξ ^ (j + 2) * Sr j r =
      evZ (Dep.Rj 42 j) B * 2 ^ j * ξ ^ j * (2 + B) ^ (42 - j) * Sr j r *
        (2 * B * ξ * ((1 + B) * (2 + B) - (3 + B) * B * ξ)) := by
  simp only [evZ_pmul, evZ_psmul, evZ_ppow, evZ_pmon, ev_two_plus_X, evZ_cons, evZ_nil]
  rw [show 42 + 2 - j - 1 = (42 - j) + 1 by omega, show 42 + 2 - j - 2 = 42 - j by omega]
  push_cast
  ring

/-- The three terms of index `j < 42` with `β_j`, from `(2+B)⁴⁴ (2−T₃) 𝒥_*`, as one product with
`(2+B)²(2−T₃)² = (2(2+B) − 2Bξ)²`. -/
theorem Edep_tb (j : ℕ) (hj : j < 42) (u : ℤ) (r ξ B : ℝ) :
    Edep (([(0, 4), (1, -4), (2, 1)] : List (ℕ × ℤ)).map fun (kd : ℕ × ℤ) =>
        ((j, j + kd.1,
            psmul (-u * kd.2)
            (pmul (ppow [0, 2] (j + kd.1)) (ppow two_plus_X (42 + 2 - j - kd.1)))) : Term))
      r ξ B =
      -(u : ℝ) * (2 * B * ξ) ^ j * (2 + B) ^ (42 - j) * Sr j r * (2 * (2 + B) - 2 * B * ξ) ^ 2 := by
  simp only [List.map_cons, List.map_nil, Edep_cons, Edep_nil, evZ_psmul, evZ_pmul, evZ_ppow, ev_02,
      ev_two_plus_X]
  rw [show 42 + 2 - j - 0 = (42 - j) + 2 by omega, show 42 + 2 - j - 1 = (42 - j) + 1 by omega,
    show 42 + 2 - j - 2 = 42 - j by omega]
  push_cast
  ring

end D4Packing.Scalar
