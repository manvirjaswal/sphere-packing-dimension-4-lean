/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib
import D4Packing.Bridge.FirstFamily

/-!
# The multipliers of (D.3) for `m = 9, 10, 11`

The multipliers of the certificates of (D.3) for `m = 9, 10, 11`, where term `s` is
`w_s ‖F_𝖬 + v_s F_𝖴‖²` at degree `k_s` and `w_s` is an integer multiple of `10⁻⁹`; and
`TriangleMin`, the statement that the minima in (D.3) give a bound `B`.
-/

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

/-- The minima in (D.3) give the bound `B`, for the residual `r_𝖠 = r_𝖡` on 𝖠 and 𝖡, `r_𝖢` on 𝖢,
`r_𝖣` on 𝖣 and the constant `C₀`: there are `μ` and `ν` with
`μ ≤ r_𝖠(p) + (m − 1)(r_𝖡(x) + r_𝖡(y)) + n(r_𝖢(x′) + r_𝖢(y′))` for all `p ∈ [−1, −c_*]` and
`x, y, x′, y′ ∈ [−c_*, a]` with `(y − px)² ≤ (1 − p²)(1 − x²)` and
`(y′ − px′)² ≤ (1 − p²)(1 − x′²)`, `ν ≤ r_𝖣` on `[−c_*, a]`, and `B ≤ C₀ + m μ + n(n − 1)/2 · ν`. -/
def TriangleMin (rAB rC rD : ℝ → ℝ) (C0 m n B : ℝ) : Prop :=
  ∃ μ ν : ℝ,
    (∀ p x1 y1 x2 y2 : ℝ, -1 ≤ p → p ≤ -(87 / 100 : ℝ) →
      -(87 / 100 : ℝ) ≤ x1 → x1 ≤ 318 / 625 → -(87 / 100 : ℝ) ≤ y1 → y1 ≤ 318 / 625 →
      -(87 / 100 : ℝ) ≤ x2 → x2 ≤ 318 / 625 → -(87 / 100 : ℝ) ≤ y2 → y2 ≤ 318 / 625 →
      (y1 - p * x1) ^ 2 ≤ (1 - p ^ 2) * (1 - x1 ^ 2) →
      (y2 - p * x2) ^ 2 ≤ (1 - p ^ 2) * (1 - x2 ^ 2) →
      μ ≤ rAB p + (m - 1) * (rAB x1 + rAB y1) + n * (rC x2 + rC y2))
    ∧ (∀ x : ℝ, -(87 / 100 : ℝ) ≤ x → x ≤ 318 / 625 → ν ≤ rD x)
    ∧ B ≤ C0 + m * μ + n * (n - 1) / 2 * ν

end

end D4Packing.Bridge
