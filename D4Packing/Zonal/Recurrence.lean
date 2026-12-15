/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Zonal.Quartic

/-!
# The four-term recurrence of the moments

If `f`, `g` are quadratic forms with matrices `F`, `G` and the characteristic polynomial of `FG` is
`x⁴ + a x³ + b x² + c x + d`, the moments `H_n = moment f g n` satisfy, for `n > 0`,
`2n H_n + (2n−1) a H_{n−1} + (2n−2) b H_{n−2} + (2n−3) c H_{n−3} + (2n−4) d H_{n−4} = 0`, with
`H_m = 0` for `m < 0` (`moment_rec`). The proof eliminates the matrices `auxM` by the
Cayley–Hamilton theorem (`eliminate`).
-/

noncomputable section
namespace D4Packing.Zonal
open D4Packing.SliceKernel Matrix
set_option maxHeartbeats 1800000

/-- `H(n − i)` if `i ≤ n`, and `0` otherwise. -/
def lag {A : Type} [Zero A] (H : ℕ → A) (n i : ℕ) : A := if i ≤ n then H (n-i) else 0

/-- The four-term recurrence
`2n H_n + (2n−1) a H_{n−1} + (2n−2) b H_{n−2} + (2n−3) c H_{n−3} + (2n−4) d H_{n−4} = 0`
for every `n > 0`. -/
def Rec4 (a b c d : ℂ) (H : ℕ → ℂ) : Prop :=
  ∀ n : ℕ, 0 < n →
    2*(n:ℂ)*H n + (2*n-1)*a*lag H n 1 + (2*n-2)*b*lag H n 2 +
      (2*n-3)*c*lag H n 3 + (2*n-4)*d*lag H n 4 = 0

theorem eliminate {M : Mat} {a b c d : ℂ} {R : ℕ → Mat} {H : ℕ → ℂ}
    (ch : M.charpoly = quart a b c d)
    (ini : R 0 = H 0 • (1:Mat))
    (step : ∀ n, R (n+1) = H (n+1) • (1:Mat) + M * R n)
    (tr : ∀ n, (R n).trace = (4 + 2 * (n:ℂ)) * H n) : Rec4 a b c d H := by
  intro n hn
  have go : ∀ i, lag R n i = lag H n i • (1:Mat) + M * lag R n (i+1) := by
    intro i
    unfold lag
    split_ifs with h k
    · rw [show n-i = (n-(i+1))+1 by omega, step]
    · rw [show n-i = 0 by omega, ini, mul_zero, add_zero]
    · omega
    · simp
  have tr' : ∀ i, (lag R n i).trace = (4 + 2 * (n:ℂ) - 2 * i) * lag H n i := by
    intro i
    unfold lag
    split
    · rw [tr, Nat.cast_sub (by assumption)]
      ring
    · simp
  let T (j i : ℕ) := (M^j * lag R n i).trace
  have t0 : ∀ i, T 0 i = (4 + 2 * (n:ℂ) - 2 * i) * lag H n i := by
    intro i
    simpa only [T, pow_zero, one_mul] using tr' i
  have nxt (j i : ℕ) :
      T (j+1) (i+1) = T j i - lag H n i * (M^j).trace := by
    unfold T
    rw [go i, mul_add, Matrix.mul_smul, mul_one, trace_add, trace_smul, smul_eq_mul,
        pow_succ, mul_assoc]
    ring
  have e : T 4 4 + a*T 3 4 + b*T 2 4 + c*T 1 4 + d*T 0 4 = 0 := by
    have h := congrArg (fun A : Mat => (A * lag R n 4).trace) (cayley ch)
    simpa only [T, pow_zero, pow_one, add_mul, Matrix.smul_mul, trace_add, trace_smul,
      smul_eq_mul, zero_mul, trace_zero] using h
  obtain ⟨u,v,w⟩ := traces ch
  rw [nxt 3 3, nxt 2 2, nxt 1 1, nxt 0 0,
      nxt 2 3, nxt 1 2, nxt 0 1, nxt 1 3, nxt 0 2, nxt 0 3] at e
  simp only [t0, w, v, pow_one, u, pow_zero, trace_one, Fintype.card_fin,
    Nat.cast_ofNat, Nat.cast_zero, show lag H n 0 = H n by simp [lag]] at e
  linear_combination e

theorem moment_rec {f g : P4} {F G : Mat} {a b c d : ℂ}
    (hf : Quad f F) (hg : Quad g G) (ch : (F*G).charpoly = quart a b c d) :
    Rec4 a b c d (moment f g) := by
  rw [charpoly_mul_comm] at ch
  exact eliminate ch (by simp) (aux_linear hf hg) (aux_trace hg f)

end D4Packing.Zonal
