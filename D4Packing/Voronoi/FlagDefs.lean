/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Voronoi.Partition
import D4Packing.Voronoi.Circumcenter
import D4Packing.Cells.Flags.Defs

/-!
# Flags, apexes and the truncated cells

The objects of Sections 2.3 and 2.5: flags, apexes, the truncated cell `Z_p`, the set `U_p`, the
fractions of directions `Ω` and `Θ`, and the three formulas of Lemma 2.3. Two facts are proved here:
the identity (2.2) between these formulas and the `F` of (2.1), and `Σ_p vol Z_p ≤ V` over the
sites `p` of a period.

An order of a set `S` of `k + 1` sites is an injective family `x : Fin (k + 1) → ℝ⁴`, with
`S = Set.range x`. The circumcenter `cc` and the squared circumradius `cr2` are those of
`D4Packing.Voronoi.Circ`; the factor `Dfun`, the function `Fs`, the constant `Acst`, the mean `Etri`
and the structure `SmallSet` are those of `D4Packing.CellBounds`.
-/

namespace D4Packing.Voronoi

open MeasureTheory Metric Set Real D4Packing.CellBounds D4Packing.PackingBounds

noncomputable section

/-! ### Circumcenters, initial faces, flags -/

/-- The set `{x₀, …, x_i}` of the first `i + 1` sites of an order (all of them if `i ≥ k`). -/
def pre {k : ℕ} (x : Fin (k + 1) → E4) (i :
    ℕ) : Set E4 := {y | ∃ j : Fin (k + 1), (j : ℕ) ≤ i ∧ x j = y}

/-- `s_i`: the squared circumradius of `{x₀, …, x_i}` for `i ≤ k`, and `2` for `i > k`. -/
def sI {k : ℕ} (x : Fin (k + 1) → E4) (i : ℕ) : ℝ := if i ≤ k then cr2 (pre x i) else 2

/-- `q_i`: the circumcenter of `{x₀, …, x_i}` for `i ≤ k`, and the point `a` (the apex) for
`i > k`. -/
def qI {k : ℕ} (x : Fin (k + 1) → E4) (a : E4) (i : ℕ) : E4 := if i ≤ k then cc (pre x i) else a

/-- `e` is an apex direction of `S`: a unit vector orthogonal to the affine span of `S`. -/
def IsApexDir {k : ℕ} (x : Fin (k + 1) → E4) (e : E4) : Prop :=
  ‖e‖ = 1 ∧ ∀ w ∈ (affineSpan ℝ (Set.range x)).direction, inner ℝ e w = 0

/-- The apex `q + √(2 - r_S²) e` of `S` in the direction `e`. -/
def apex {k : ℕ} (x : Fin (k + 1) → E4) (e : E4) : E4 := qI x 0 k + √(2 - sI x k) • e

/-- The flag `conv{x₀, q₁, q₂, q₃, q₄}` of an order, with apex `a` (not used when `k = 4`). -/
def flag {k : ℕ} (x : Fin (k + 1) → E4) (a : E4) : Set E4 :=
  convexHull ℝ {x 0, qI x a 1, qI x a 2, qI x a 3, qI x a 4}

/-- The face `conv{q₁, q₂, q₃, q₄}` of the flag opposite `x₀`. -/
def flagFace {k : ℕ} (x : Fin (k + 1) → E4) (a : E4) : Set E4 :=
  convexHull ℝ {qI x a 1, qI x a 2, qI x a 3, qI x a 4}

/-! ### Fractions of directions -/

/-- The directions at `c` along which rays from `c` enter `K`. -/
def dirCone (c : E4) (K : Set E4) : Set E4 := {u | ∃ t : ℝ, 0 < t ∧ c + t • u ∈ K}

/-- The fraction of the unit 3-sphere of directions at `c` along which rays from `c` enter `K`, as
the fraction of the unit ball filled by the cone of these directions. -/
def dirFrac (c : E4) (K : Set E4) : ℝ :=
  volume.real (dirCone c K ∩ ball 0 1) / volume.real (ball (0 : E4) 1)

/-- The hyperplane of the vectors orthogonal to `n`, with its own three-dimensional volume. -/
abbrev perpSp (n : E4) : Submodule ℝ E4 := (Submodule.span ℝ {n})ᗮ

/-- The fraction of the unit 2-sphere of directions at `c` orthogonal to `n` along which rays from
`c` enter `K`, as the fraction of the unit ball of `n^⊥` filled by the cone of these directions. -/
def dirFracPerp (n c : E4) (K : Set E4) : ℝ :=
  volume.real {w : perpSp n | ‖w‖ < 1 ∧ ∃ t : ℝ, 0 < t ∧ c + t • (w : E4) ∈ K} /
    volume.real (ball (0 : perpSp n) 1)

/-- The measure of a set `Γ` of apex directions of `S`: counting measure for `k = 3`, length on the
unit circle for `k = 2`, area on the unit 2-sphere for `k = 1`. In each case it is `4 - k` (the
dimension of the space orthogonal to `S`) times the volume, in that space, of the cone
`{t e : 0 < t < 1, e ∈ Γ}`. -/
def apexMeas {k : ℕ} (x : Fin (k + 1) → E4) (Γ : Set E4) : ℝ :=
  (4 - k : ℝ) * volume.real {w : (affineSpan ℝ (Set.range x)).directionᗮ |
    ∃ e ∈ Γ, ∃ t ∈ Ioo (0 : ℝ) 1, (w : E4) = t • e}

/-! ### The formulas of Lemma 2.3 -/

/-- `t = √(f₂² + f₃²u² + f₄²v²)`, with `f_i² = s_i - s_{i-1}`. -/
def tt (s1 s2 s3 s4 u v : ℝ) : ℝ := √((s2 - s1) + (s3 - s2) * u ^ 2 + (s4 - s3) * v ^ 2)

/-- `𝔼 ∫₀¹ λ² dλ / (h² + λ²t²)²`, with `h = √s₁`. -/
def IΩ (s1 s2 s3 s4 : ℝ) : ℝ :=
  Etri fun u v => ∫ l in (0 : ℝ)..1, l ^ 2 / (√s1 ^ 2 + l ^ 2 * tt s1 s2 s3 s4 u v ^ 2) ^ 2

/-- `𝔼 t⁻³`. -/
def IΘ (s1 s2 s3 s4 : ℝ) : ℝ := Etri fun u v => tt s1 s2 s3 s4 u v ^ (-3 : ℤ)

/-- `Ξ = D h / 24`, the volume of a flag in Lemma 2.3. -/
def Vform (k : ℕ) (s1 s2 s3 s4 : ℝ) : ℝ := Dfun k s1 s2 s3 s4 * √s1 / 24

/-- `Ω = D h / (4π²) · 𝔼 ∫₀¹ λ² dλ / (h² + λ²t²)²`, the formula of Lemma 2.3. -/
def Ωform (k : ℕ) (s1 s2 s3 s4 : ℝ) : ℝ := Dfun k s1 s2 s3 s4 * √s1 / (4 * π ^ 2) * IΩ s1 s2 s3 s4

/-- `Θ = D / (8π) · 𝔼 t⁻³`, the formula of Lemma 2.3. -/
def Θform (k : ℕ) (s1 s2 s3 s4 : ℝ) : ℝ := Dfun k s1 s2 s3 s4 / (8 * π) * IΘ s1 s2 s3 s4

/-- **(2.2).** `Ξ − A Ω + (A − 8)/24 · w(h) Θ = D h/24 · F` for one flag. (Here `Ξ`, `Ω`, `Θ` are
the formulas of Lemma 2.3, `Vform`, `Ωform`, `Θform`, and `w(h) = K₁(2h)`.) -/
theorem flagscore (k : ℕ) (s1 s2 s3 s4 : ℝ) (h1 : 0 < s1) :
    Vform k s1 s2 s3 s4 - Acst * Ωform k s1 s2 s3 s4
        + (Acst - 8) / 24 * K1 (2 * √s1) * Θform k s1 s2 s3 s4
      = Dfun k s1 s2 s3 s4 * √s1 / 24 * Fs s1 s2 s3 s4 := by
  have hs : √s1 ≠ 0 := (Real.sqrt_pos.2 h1).ne'
  have hpi : π ≠ 0 := Real.pi_ne_zero
  unfold Vform Ωform Θform Fs IΩ IΘ tt
  field_simp
  ring

/-! ### The truncated cell and the set `U_p` -/

/-- `Z_p`: the Voronoi cell of `p` intersected with the closed ball of radius `√2` about `p`. -/
def Zcell (X : Set E4) (p : E4) : Set E4 := voronoiCell X p ∩ closedBall p √2

/-- The directions of the rays from `p` that reach the sphere of radius `√2` inside the cell. -/
def Udirs (X : Set E4) (p : E4) : Set E4 := {u | ‖u‖ = 1 ∧ p + √2 • u ∈ voronoiCell X p}

/-- `U_p`: the set swept by the segments of length `√2` from `p` in these directions. -/
def Uset (X : Set E4) (p : E4) : Set E4 :=
  {y | ∃ u ∈ Udirs X p, ∃ t ∈ Icc (0 : ℝ) √2, y = p + t • u}

/-- The apex directions of `S` that occur: those along which the segment of length `√(2 - r_S²)`
from `q_S` stays in the Voronoi face of `S` (equivalently, its end point, the apex, lies in the cell
of every site of `S`). -/
def apexDirs {k : ℕ} (X : Set E4) (x : Fin (k + 1) → E4) : Set E4 :=
  {e | IsApexDir x e ∧ ∀ i, apex x e ∈ voronoiCell X (x i)}

/-- The part of space filled by the flags of an order: the flag itself for `k = 4`, the union of
the flags over the apex directions that occur for `k ≤ 3`. -/
def piece {k : ℕ} (X : Set E4) (x : Fin (k + 1) → E4) : Set E4 :=
  if k = 4 then flag x 0 else ⋃ e ∈ apexDirs X x, flag x (apex x e)

/-- The same for the faces opposite `x₀`. -/
def pieceFace {k : ℕ} (X : Set E4) (x : Fin (k + 1) → E4) : Set E4 :=
  if k = 4 then flagFace x 0 else ⋃ e ∈ apexDirs X x, flagFace x (apex x e)

/-- The orders that begin at the site `p`: injective families of `k + 1` sites of `X`, lying on a
sphere of radius less than `√2`, with first site `p`. -/
abbrev Ord (X : Set E4) (p : E4) (k : ℕ) : Type := {x : Fin (k + 1) → E4 // SmallSet X x ∧ x 0 = p}

/-- All orders that begin at `p`, for `k = 1, …, 4` (`SmallSet` forces `1 ≤ k ≤ 4`). -/
abbrev OrdAll (X : Set E4) (p : E4) : Type := Σ k : ℕ, Ord X p k

/-- `Σ_p vol Z_p ≤ V` over the sites `p` of a period, the step `Σ_p vol Z_p ≤ Σ_p vol 𝒱_p = V` of
the proof of (1.2). -/
theorem sum_volume_Zcell_le (D : PeriodicSet) : ∑ p ∈ D.P, volume.real (Zcell D.X p) ≤ D.V := by
  rcases D.P.eq_empty_or_nonempty with h | hne
  · have := D.disc
    have := D.zlat
    rw [h, Finset.sum_empty]
    exact (ZLattice.covolume_pos D.Λ volume).le
  · rw [← periodicSet_sum_volume_real_voronoiCell D hne]
    refine Finset.sum_le_sum fun p hp => ?_
    exact ENNReal.toReal_mono (periodicSet_volume_voronoiCell_ne_top D hne hp)
      (measure_mono inter_subset_left)

end

end D4Packing.Voronoi
