/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Zonal.Polar

/-!
# The recurrence of the frame moments

For orthogonal pairs `(a, b)`, `(c, d)`, the moments `mm a b c d z u v` of `bar (polar a b z u)` and
`polar c d 1 v` satisfy the four-term recurrence with the coefficients `ca`, `cb`, `cc`, `N²` at the
polynomials `s`, `E ∓ vol`, `l`, `N`, `W` of the Gram data (`frame_rec`).
-/

noncomputable section
namespace D4Packing.Zonal
open D4Packing.SliceKernel Matrix
open scoped Matrix
set_option maxHeartbeats 2200000

theorem lin_norm {a b : R4} (h : dot a b = 0) (u : ℝ) :
    dot (lin a b u) (lin a b u) = dot a a + u^2 * dot b b := by
  simp [lin, dot, Fin.sum_univ_four] at *
  linear_combination 2*u*h

/-- The moments of `bar (polar a b z u)` and `polar c d 1 v`. -/
def mm (a b c d : R4) (z u v : ℝ) := moment (bar (polar a b z u)) (polar c d 1 v)

/-- `H` satisfies the four-term recurrence with the coefficients `ca (s u v) z (E − t)`,
`cb (s u v) z (l u v) (N u v) W`, `cc (s u v) z (E + t) (N u v)` and `(N u v)²` of the Gram data
`g`, `t` standing for the volume. -/
def Data.matchesRec (g : Data) (t z u v : ℂ) (H : ℕ → ℂ) : Prop :=
  Rec4 (ca (g.s u v) z (g.E-t)) (cb (g.s u v) z (g.l u v) (g.N u v) g.W)
    (cc (g.s u v) z (g.E+t) (g.N u v)) ((g.N u v)^2) H

theorem frame_rec {a b c d : R4} (h : dot a b = 0) (k : dot c d = 0) (z u v : ℝ) :
    (gram a b c d).matchesRec (vol a b c d) z u v (mm a b c d z u v) := by
  let g := gram a b c d
  let x := lin a b u
  let y := lin c d v
  have hs : (dot x y : ℂ) = g.s u v := by
    simp [g, gram, Data.s, x, y, lin, dot, Fin.sum_univ_four]
    ring
  have hp : (dot (turn a b u) y : ℂ) = g.p u v := by
    simp [g, gram, Data.p, y, lin, turn, dot, Fin.sum_univ_four]
    ring
  have hq : (dot x (turn c d v) : ℂ) = g.q u v := by
    simp [g, gram, Data.q, x, lin, turn, dot, Fin.sum_univ_four]
    ring
  have hl : (dot (turn a b u) (turn c d v) : ℂ) = g.l u v := by
    have he : ∀ (x y : R4) (t r : ℝ) (w : R4),
        dot (t • x - r • y) w = t * dot x w - r * dot y w := by
      intro x' y' t r w
      simp [dot, Fin.sum_univ_four]
      ring
    rw [turn, turn, he, dot_comm b (_ • d - _ • c), dot_comm a (_ • d - _ • c), he, he,
        dot_comm d b, dot_comm c b, dot_comm d a, dot_comm c a]
    simp [g, gram, Data.l]
    ring
  apply moment_rec (left_quad h z u) (right_quad k v)
  apply block_quart _ _ _ _ _ _ _ _ _ _ (g.p u v) (g.q u v) _ (prod_traceless h) (prod_traceless k)
  · rw [transpose_transpose, ← prodQ_def, prod_trace, hs]
  · rw [mix_eq, h, k]
    simp [gram, Data.E]
  · rw [transpose_transpose, ← prodQ_def, prod_det, lin_norm h, lin_norm k]
    simp [gram, Data.N]
  · rw [prod_det, prod_det]
    simp [gram, Data.W, mul_assoc]
  · rw [transpose_transpose, ← prodQ_def, skew_left h, hp]
  · rw [transpose_transpose, ← prodQ_def, skew_right k, hq]
  · rw [transpose_transpose, ← prodQ_def, triple_turn h k, hl]
  · exact g.cross_id u v _

end D4Packing.Zonal
