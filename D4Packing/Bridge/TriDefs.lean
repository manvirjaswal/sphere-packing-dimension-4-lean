/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Bridge.FirstFamily

/-!
# The minimum bound of (D.3)

`TriangleMin` states the residual bound for the minima of (D.3). The multipliers for
`m = 9, 10, 11` are in `D4Packing.StatementDefs`.
-/

namespace D4Packing.Bridge
noncomputable section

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
