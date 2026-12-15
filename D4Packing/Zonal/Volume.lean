/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Zonal.Spin

/-!
# Gram data and the volume

For two orthogonal pairs `(a, b)`, `(c, d)` of vectors of `ℝ⁴`, the Gram data
`gram a b c d = (|a|², |b|², |c|², |d|², ⟨a,c⟩, ⟨b,c⟩, ⟨a,d⟩, ⟨b,d⟩)` determine the square of the
volume `vol a b c d = det[a b c d]` (`vol_sq`), and `mix` of `prodQ a b` and `prodQ c d` is
`⟨a,c⟩⟨b,d⟩ − ⟨b,c⟩⟨a,d⟩ − ⟨a,b⟩⟨c,d⟩ − vol` (`mix_eq`). The polynomials `E`, `W`, `s`, `l`, `p`,
`q`, `N` in the Gram data are the ingredients of the coefficients of the recurrence in `Frame`.
-/

noncomputable section
namespace D4Packing.Zonal
open Matrix D4Packing.SliceKernel
open scoped Matrix
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

/-- The matrix with rows `a, b, c, d`. -/
def rows (a b c d : R4) : Mat := of fun i j => ((![a,b,c,d] i j : ℝ) : ℂ)
/-- The volume `det[a b c d]`. -/
def vol (a b c d : R4) := (rows a b c d).det

theorem mix_eq (a b c d : R4) : mix (prodQ a b) (prodQ c d) =
    ((dot a c * dot b d - dot b c * dot a d - dot a b * dot c d : ℝ) : ℂ) -
      vol a b c d := by
  rw [vol, det4]
  apply Complex.ext <;>
    simp [mix, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, prodQ, spin, al, be,
      rows, dot, Fin.sum_univ_four, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im] <;> ring

theorem vol_kap (a b c d : R4) :
    vol (kapPt a) (kapPt b) (kapPt c) (kapPt d) = -vol a b c d := by
  simp [vol, det4, rows, kapPt]
  ring

/-- The Gram data of two orthogonal pairs `(a, b)`, `(c, d)`, as eight complex numbers. -/
structure Data where
  /-- `|a|²`. -/
  A : ℂ
  /-- `|b|²`. -/
  B : ℂ
  /-- `|c|²`. -/
  C : ℂ
  /-- `|d|²`. -/
  D : ℂ
  /-- `⟨a,c⟩`. -/
  x : ℂ
  /-- `⟨b,c⟩`. -/
  y : ℂ
  /-- `⟨a,d⟩`. -/
  z : ℂ
  /-- `⟨b,d⟩`. -/
  w : ℂ

/-- The Gram data of `a, b, c, d`. -/
def gram (a b c d : R4) : Data :=
  ⟨dot a a, dot b b, dot c c, dot d d, dot a c, dot b c, dot a d, dot b d⟩

theorem gram_kap (a b c d : R4) :
    gram (kapPt a) (kapPt b) (kapPt c) (kapPt d) = gram a b c d := by
  simp [gram, dot_kap]

namespace Data
variable (g : Data)
/-- `E = xw − yz = ⟨a,c⟩⟨b,d⟩ − ⟨b,c⟩⟨a,d⟩`. -/
def E := g.x*g.w - g.y*g.z
/-- `W = ABCD`. -/
def W := g.A*g.B*g.C*g.D
/-- `W − BDx² − ADy² − BCz² − ACw² + E²`, the square of the volume for orthogonal pairs. -/
def volSq := g.W - g.B*g.D*g.x^2 - g.A*g.D*g.y^2 -
    g.B*g.C*g.z^2 - g.A*g.C*g.w^2 + g.E^2
/-- `⟨a + ub, c + vd⟩`. -/
def s (u v : ℂ) := g.x + u*g.y + v*g.z + u*v*g.w
/-- `⟨turn a b u, turn c d v⟩`. -/
def l (u v : ℂ) := g.A*g.C*g.w - u*g.B*g.C*g.z - v*g.A*g.D*g.y + u*v*g.B*g.D*g.x
/-- `⟨turn a b u, c + vd⟩`. -/
def p (u v : ℂ) := g.A*(g.y + v*g.w) - u*g.B*(g.x + v*g.z)
/-- `⟨a + ub, turn c d v⟩`. -/
def q (u v : ℂ) := g.C*(g.z + u*g.w) - v*g.D*(g.x + u*g.y)
/-- `|a + ub|² |c + vd|²` for orthogonal pairs. -/
def N (u v : ℂ) := (g.A + u^2*g.B)*(g.C + v^2*g.D)

theorem cross_id (u v t : ℂ) :
    2*(g.s u v*g.l u v - g.p u v*g.q u v) =
      g.N u v * ((g.E-t)+(g.E+t)) := by
  unfold s l p q N E
  ring
end Data

theorem vol_sq {a b c d : R4} (h : dot a b = 0) (k : dot c d = 0) :
    vol a b c d ^ 2 = (gram a b c d).volSq := by
  let g := gram a b c d
  have m : rows a b c d * (rows a b c d)ᵀ =
      (!![g.A, 0, g.x, g.z; 0, g.B, g.y, g.w; g.x, g.y, g.C, 0; g.z, g.w, 0, g.D] : Mat) := by
    have e : ∀ i j, (rows a b c d * (rows a b c d)ᵀ) i j =
        ((dot (![a,b,c,d] i) (![a,b,c,d] j)) : ℂ) := by
      intro i j
      simp [rows, Matrix.mul_apply, dot]
    ext i j
    rw [e]
    fin_cases i <;> fin_cases j <;>
      simp [g, gram, dot_comm b a, dot_comm c a, dot_comm d a, dot_comm c b, dot_comm d b,
        dot_comm d c, h, k]
  rw [vol, pow_two]
  have e := congrArg Matrix.det m
  rw [det_mul, det_transpose] at e
  rw [e, det4]
  simp [Data.volSq, Data.W, Data.E, g, gram]
  ring

end D4Packing.Zonal
