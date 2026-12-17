/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import D4Packing.Cells.Flags.Sites
import D4Packing.Basic.Weight

/-!
# Flags and orders: the statements of Lemma 2.7, (2.4)–(2.7) and Theorem 2.4

The function `F` of (2.1), the factor `D` of Section 2.3, the sum over the orders of a set of sites,
and the statements of Lemma 2.7 (`LemLaw`), of the inequalities (2.4)–(2.7) for this `F`
(`Ineqs24to27`) and of Theorem 2.4 (`ThmFlags`). An order of a set `S` of `k + 1` sites is a listing
`x₀, …, x_k`; every quantity attached to it (`h`, `f₂`, `f₃`, `f₄`, `D`, `F`) depends only on the
squared circumradii `s₁, …, s₄` of its initial faces `{x₀, …, x_i}`, with `s_i = 2` for `i > k`. The
`(k + 1)!` orders are listed by choosing `x_k`, then `x_{k−1}`, …, then `x₂`, each a site of the
current face, and the last two sites in either order; the two orders of the last edge have the same
values `s_i` and give the factor `2`.
-/

namespace D4Packing.CellBounds

open D4Packing.PackingBounds

open Real Finset MeasureTheory intervalIntegral

/-- The constant `A = 1179/100` of Section 2. -/
noncomputable def Acst : ℝ := 1179 / 100

/-- The expectation `𝔼` under the uniform probability on the triangle `0 ≤ v ≤ u ≤ 1`, of
density `2`. -/
noncomputable def Etri (φ : ℝ → ℝ → ℝ) : ℝ := 2 * ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..u, φ u v

/-- `F` of (2.1) as a function of `s₁, …, s₄`: `h = √s₁`, `t² = f₂² + f₃²u² + f₄²v²` with
`f₂² = s₂ − s₁`, `f₃² = s₃ − s₂`, `f₄² = s₄ − s₃`, and `w(h) = K₁(2h)`. -/
noncomputable def Fs (s1 s2 s3 s4 : ℝ) : ℝ :=
  1 - 6 * Acst / π ^ 2 *
      Etri (fun u v => ∫ l in (0 : ℝ)..1,
        l ^ 2 / (√s1 ^ 2 + l ^ 2 * √((s2 - s1) + (s3 - s2) * u ^ 2 + (s4 - s3) * v ^ 2) ^ 2) ^ 2)
    + (Acst - 8) / (8 * π * √s1) * K1 (2 * √s1) *
      Etri (fun u v => √((s2 - s1) + (s3 - s2) * u ^ 2 + (s4 - s3) * v ^ 2) ^ (-3 : ℤ))

/-- `F` as a function of `(a, b, c, d)` (Section 2.4): `h² = 1 + a`, `s₂ = 2 − L₃(b)`,
`s₃ = 2 − L₄(c)`, `s₄ = 2 − L₅(d)`. -/
noncomputable def Fabcd (a b c d : ℝ) : ℝ := Fs (1 + a) (2 - Lm 3 b) (2 - Lm 4 c) (2 - Lm 5 d)

/-- **(2.4)–(2.7).** The four inequalities of Proposition 2.8 for the `F` of (2.1), proved in
Appendix A. -/
def Ineqs24to27 : Prop := ScalarIneqs Fabcd

/-- `D = 2f₂³, f₂f₃², f₂f₃f₄, f₂f₃f₄` for `k = 1, 2, 3, 4`, with `fᵢ = √(sᵢ − sᵢ₋₁)`. -/
noncomputable def Dfun (k : ℕ) (s1 s2 s3 s4 : ℝ) : ℝ :=
  if k = 1 then 2 * √(s2 - s1) ^ 3
  else if k = 2 then √(s2 - s1) * √(s3 - s2) ^ 2
  else √(s2 - s1) * √(s3 - s2) * √(s4 - s3)

/-- The sum of `Φ(s₁, s₂, s₃, s₄)` over the `(k+1)!` orders of the set `v` (`2 ≤ k + 1 ≤ 5`). -/
noncomputable def orderSum {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → V4)
    (Φ : ℝ → ℝ → ℝ → ℝ → ℝ) : ℝ :=
  if Fintype.card ι = 2 then 2 * Φ (sOf v) 2 2 2
  else if Fintype.card ι = 3 then ∑ i, 2 * Φ (sOf (del v i)) (sOf v) 2 2
  else if Fintype.card ι = 4 then
    ∑ i, ∑ j, 2 * Φ (sOf (del (del v i) j)) (sOf (del v i)) (sOf v) 2
  else ∑ i, ∑ j, ∑ l, 2 * Φ (sOf
      (del (del (del v i) j) l)) (sOf (del (del v i) j)) (sOf (del v i)) (sOf v)

/-- A set of `k + 1` sites, `1 ≤ k ≤ 4`, of a packing set, lying on a sphere of radius less than
`√2` about some point, as in Theorem 2.4. -/
structure SmallSet {ι : Type} [Fintype ι] (X : Set V4) (v : ι → V4) : Prop where
  /-- `X` is a packing set. -/
  packing : PackingSet X
  /-- The sites are distinct. -/
  inj : Function.Injective v
  /-- The sites lie in `X`. -/
  mem : ∀ i, v i ∈ X
  /-- There are at least two sites. -/
  card2 : 2 ≤ Fintype.card ι
  /-- There are at most five sites. -/
  card5 : Fintype.card ι ≤ 5
  /-- The sites lie on a sphere of radius `r < √2` about a point `o`. -/
  small : ∃ o : V4, ∃ r < √2, ∀ i, dist (v i) o = r

/-- **Lemma 2.7.** Give each order of `S` a probability proportional to `Dh`. Then the initial faces
of a random order arise by successive deletion: starting from `S`, the face with `ℓ − 1` sites is
obtained from the face with `ℓ ≥ 3` sites by deleting its site `vᵢ` with probability `zᵢ/N_s`, with
`z` and `N_s` as in Lemma 2.6 for that face, and the two orders of the last edge are equally likely.
(Stated as: there is `K > 0` with `Dh = K · Π zᵢ/N_s · 1/2` for every order, the product running
over the deletions down to the last edge.) -/
def LemLaw : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (X : Set V4) (v : ι → V4), SmallSet X v →
    ∃ K > 0,
      (Fintype.card ι = 2 →
        Dfun 1 (sOf v) 2 2 2 * √(sOf v) = K * (1 / 2)) ∧
      (Fintype.card ι = 3 → ∀ i,
        Dfun 2 (sOf (del v i)) (sOf v) 2 2 * √(sOf (del v i)) = K * (wOf v i * (1 / 2))) ∧
      (Fintype.card ι = 4 → ∀ i j,
        Dfun 3 (sOf (del (del v i) j)) (sOf (del v i)) (sOf v) 2 * √(sOf (del (del v i) j)) =
          K * (wOf v i * wOf (del v i) j * (1 / 2))) ∧
      (Fintype.card ι = 5 → ∀ i j l,
        Dfun 4 (sOf (del (del (del v i) j) l)) (sOf (del (del v i) j)) (sOf (del v i)) (sOf v) *
            √(sOf (del (del (del v i) j) l)) =
          K * (wOf v i * wOf (del v i) j * wOf (del (del v i) j) l * (1 / 2)))

/-- **Theorem 2.4.** For every set `S` of `k + 1` sites, `1 ≤ k ≤ 4`, lying on a sphere of radius
less than `√2` about some point, and for `k ≤ 3` every apex of `S`, the sum of `Dh F` over the
`(k + 1)!` orders of `S` is nonnegative. (`D`, `h` and `F` do not depend on the apex, so the apex
does not appear.) -/
def ThmFlags : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (X : Set V4) (v : ι → V4), SmallSet X v →
    0 ≤ orderSum v (fun s1 s2 s3 s4 => Dfun (Fintype.card ι - 1) s1 s2 s3 s4 * √s1 * Fs s1 s2 s3 s4)

end D4Packing.CellBounds
