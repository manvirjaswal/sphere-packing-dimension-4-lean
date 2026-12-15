/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.Ineq26Quotient

/-!
# The value of the polynomial of (2.6)

The real value of `Q6` at `(ξ, η)`, term by term: `(4−ξ)⁷ C(c)`, `W⁶ H(d)`, `W⁴¹ Gt` at `T₄ = ξ/2`,
`T₅ = 2ξη/W`, and the factor `N W`.
-/

namespace D4Packing.Scalar

open D4Packing.CellBounds Real Finset D4Packing.PackingBounds

theorem ev2q_acc2 (f : ℕ → P2) (x y : ℝ) : ∀ k : ℕ,
    ev2q (acc2 f k) x y = ∑ i ∈ range (k + 1), ev2q (f i) x y
  | 0 => by simp [acc2]
  | k + 1 => by rw [acc2, ev2q_add, ev2q_acc2 f x y k, sum_range_succ (n := k + 1)]

theorem evq_BpQ {ξ : ℝ} (hξ : ξ < 4) : evq BpQ ξ = (4 - ξ) ^ 7 * bern pC (3 * ξ / (4 - ξ)) := by
  have h4 : (4 - ξ) ≠ 0 := by linarith
  set t := 3 * ξ / (4 - ξ) with ht
  have e1 : (4 - ξ) * t = 3 * ξ := by rw [ht]; field_simp
  have e2 : (4 - ξ) * (1 - t) = 4 - 4 * ξ := by rw [mul_sub, e1]; ring
  unfold BpQ bern
  rw [evq_accQ, mul_sum, mul_sum]
  have hl : pC.length = 8 := rfl
  rw [hl]
  apply sum_congr rfl
  intro i hi
  have hi7 : i ≤ 7 := by simp at hi; omega
  rw [evq_smul, evq_mul, evq_pow, evq_pow]
  have f1 : evq [0, 3] ξ = 3 * ξ := by simp [evq, pv]; ring
  have f2 : evq [4, -4] ξ = 4 - 4 * ξ := by simp [evq, pv]; ring
  rw [f1, f2, ← e1, ← e2, mul_pow, mul_pow]
  have hp : (4 - ξ) ^ 7 = (4 - ξ) ^ i * (4 - ξ) ^ (7 - i) := by rw [← pow_add]; congr 1; omega
  rw [hp, show 8 - 1 - i = 7 - i by omega, show 8 - 1 = 7 by rfl]
  push_cast
  ring

theorem ev2q_HrQ {ξ η W : ℝ} (hW : W = 4 + ξ) (hW0 : 0 < W) :
    ev2q HrQ ξ η = W ^ 6 * bern rH (5 * ξ * η / W) := by
  set t := 5 * ξ * η / W with ht
  have e1 : W * t = 5 * ξ * η := by rw [ht]; field_simp
  have e2 : W * (1 - t) = 4 + ξ * (1 - 5 * η) := by rw [mul_sub, e1, hW]; ring
  unfold HrQ bern
  rw [ev2q_acc2, mul_sum, mul_sum]
  have hl : rH.length = 7 := rfl
  rw [hl]
  apply sum_congr rfl
  intro i hi
  have hi6 : i ≤ 6 := by simp at hi; omega
  rw [ev2q_smul, ev2q_mul, ev2q_pow, ev2q_pow]
  have f1 : ev2q [[], [0, 5]] ξ η = 5 * ξ * η := by simp only [ev2q, evq, pv]; push_cast; ring
  have f2 : ev2q [[4], [1, -5]] ξ η = 4 + ξ * (1 - 5 * η) := by
    simp only [ev2q, evq, pv]; push_cast; ring
  rw [f1, f2, ← e1, ← e2, mul_pow, mul_pow]
  have hp : W ^ 6 = W ^ i * W ^ (6 - i) := by rw [← pow_add]; congr 1; omega
  rw [hp, show 7 - 1 - i = 6 - i by omega, show 7 - 1 = 6 by rfl]
  push_cast
  ring

theorem Gt_length : Gt.length ≤ 42 := by unfold Gt; exact List.length_take_le _ _

/-- The value of `Q6` at `(ξ, η)`, term by term. -/
theorem ev2q_Q6 {ξ η W : ℝ} (hW : W = 4 + ξ) (hW0 : 0 < W) (hξ : ξ < 4) :
    ev2q Q6 ξ η =
      -1 / 2 * (1 - ξ / 2) * (4 - ξ) ^ 7 * (16 + ξ * (4 - 20 * η + ξ * (4 * η))) *
          (W ^ 41 * ev2q Gt (2 * ξ * η / W) (ξ / 2 - 1 / 2))
      - epsQ * (4 - ξ) ^ 7 * (16 + ξ * (4 - 20 * η + ξ * (4 * η))) * W ^ 41
      + ξ / 2 * ((4 - ξ) ^ 7 * bern pC (3 * ξ / (4 - ξ))) * (16 + ξ *
          (4 - 20 * η + ξ * (4 * η))) * W ^ 41
      - W ^ 6 * bern rH (5 * ξ * η / W) * (2 - ξ) * (8 + ξ * (2 - 6 * η)) * (4 -
          ξ) ^ 7 * W ^ 35 := by
  have hK : ev2q K7 ξ η = (4 - ξ) ^ 7 := by
    unfold K7; rw [ev2q_liftX, evq_pow]; simp [evq, pv]; ring
  have hN : ev2q NWp ξ η = 16 + ξ * (4 - 20 * η + ξ *
      (4 * η)) := by simp only [ev2q, NWp, evq, pv]; push_cast; ring
  have hWm : ∀ m, ev2q (Wm m) ξ η = W ^ m := by
    intro m; unfold Wm; rw [ev2q_liftX, evq_pow]; simp [evq, pv]; rw [hW]
  have hH : ev2q HomG ξ η = W ^ 41 * ev2q Gt (2 * ξ * η / W) (ξ / 2 - 1 / 2) := by
    unfold HomG
    rw [ev2q_homAux 41 hW hW0 0 Gt (by have := Gt_length; omega)]
    simp [ev2q]
  unfold Q6 T1p T2p T3p T4p
  rw [ev2q_add, ev2q_add, ev2q_add, ev2q_smul, ev2q_mul, ev2q_mul, ev2q_mul, ev2q_smul, ev2q_mul,
      ev2q_mul,
    ev2q_mul, ev2q_liftX, ev2q_mul, ev2q_smul, ev2q_mul, ev2q_mul, ev2q_mul, ev2q_liftX, ev2q_mul,
    ev2q_HrQ hW hW0, hK, hN, hWm, hWm, hH, ev2q_liftX, evq_mul, evq_BpQ hξ]
  have g1 : evq [1, -1 / 2] ξ = 1 - ξ / 2 := by simp [evq, pv]; ring
  have g2 : evq [0, 1 / 2] ξ = ξ / 2 := by simp [evq, pv]; ring
  have g3 : evq [2, -1] ξ = 2 - ξ := by simp [evq, pv]; ring
  have g4 : ev2q [[8], [2, -6]] ξ η = 8 + ξ * (2 - 6 * η) := by
    simp only [ev2q, evq, pv]; push_cast; ring
  rw [g1, g2, g3, g4]
  push_cast
  ring

end D4Packing.Scalar
