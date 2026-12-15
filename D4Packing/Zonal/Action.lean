/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Zonal.Merge

/-!
# The recurrence in coded form

`act g t H n ms` is the sum, over the moves `m` of `ms`, of
`(2n − r) · val · power code · zʰ uⁱ vʲ · H_{n−r}` at the Gram data `g` and the volume `t`. For the
moves `part1`, …, `part4` it gives the four terms of the recurrence of `Frame` (`act1`, …, `act4`),
so for orthogonal pairs the moment polynomials satisfy `2n · moments_n + act moves = 0`
(`action_eq`).
-/

noncomputable section
namespace D4Packing.Zonal
open MvPolynomial D4Packing.SliceKernel
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

/-- The integer factor `(2n − r) · val` of a move at step `n`. -/
def mult (n : ℕ) (m : Move) : ℤ := (2*(n:ℤ) - m.r) * m.val
/-- The sum of the terms of the moves `ms` at step `n`, applied to the sequence `H`. -/
def act (g : Data) (t : ℂ) (H : ℕ → P3) (n : ℕ) (ms : List Move) : P3 :=
  (ms.map fun m => term m.h m.i m.j ((mult n m:ℂ) * power g t m.code) * lag H n m.r).sum

theorem act_append (g : Data) (t : ℂ) (H : ℕ → P3) (n : ℕ) (ms ns : List Move) :
    act g t H n (ms++ns) = act g t H n ms + act g t H n ns := by simp [act]

theorem act1 (g : Data) (t z u v : ℂ) (H : ℕ → P3) (n : ℕ) :
    eval ![z,u,v] (act g t H n part1) =
    (2*(n:ℂ)-1)*ca (g.s u v) z (g.E-t)*eval ![z,u,v] (lag H n 1) := by
  norm_num [act, part1, mult, eval_term, power, digit, ca, Data.s, Data.E]
  ring

theorem act2 (g : Data) (t z u v : ℂ) (H : ℕ → P3) (n : ℕ) :
    eval ![z,u,v] (act g t H n part2) =
    (2*(n:ℂ)-2)*cb (g.s u v) z (g.l u v) (g.N u v) g.W*eval ![z,u,v] (lag H n 2) := by
  norm_num [act, part2, mult, eval_term, power, digit, cb, Data.s, Data.l, Data.N, Data.W]
  ring

theorem act3 (g : Data) (t z u v : ℂ) (H : ℕ → P3) (n : ℕ) :
    eval ![z,u,v] (act g t H n part3) =
    (2*(n:ℂ)-3)*cc (g.s u v) z (g.E+t) (g.N u v)*eval ![z,u,v] (lag H n 3) := by
  norm_num [act, part3, mult, eval_term, power, digit, cc, Data.s, Data.E, Data.N]
  ring

theorem act4 (g : Data) (t z u v : ℂ) (H : ℕ → P3) (n : ℕ) :
    eval ![z,u,v] (act g t H n part4) =
    (2*(n:ℂ)-4)*(g.N u v)^2*eval ![z,u,v] (lag H n 4) := by
  norm_num [act, part4, mult, eval_term, power, digit, Data.N]
  ring

theorem eval_lag (a b c d : R4) (z u v : ℝ) (n i : ℕ) :
    eval ![(z:ℂ),(u:ℂ),(v:ℂ)] (lag (moments a b c d) n i) =
      lag (mm a b c d z u v) n i := by
  unfold lag
  split
  · apply moments_eval
  · exact map_zero _

theorem action_eq {a b c d : R4} (h : dot a b = 0) (k : dot c d = 0)
    {n : ℕ} (hn : 0 < n) :
    C (2*(n:ℂ)) * moments a b c d n +
      act (gram a b c d) (vol a b c d) (moments a b c d) n moves = 0 := by
  apply extReal
  intro z u v
  have e := frame_rec h k z u v n hn
  simp only [moves, act_append, map_add, map_mul, map_zero, eval_C, act1, act2, act3, act4,
    eval_lag, moments_eval]
  linear_combination e

end D4Packing.Zonal
