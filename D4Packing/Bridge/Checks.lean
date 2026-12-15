/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib
import D4Packing.Bridge.GridTri
import D4Packing.Bridge.LemmaD5Statement
import D4Packing.Bridge.BoxData
import D4Packing.Bridge.Cuts

/-!
# The finite checks of Proposition 5.5

The six finite checks that the proof of Proposition 5.5 takes besides the two of Lemma D.6
(`FromChecks`): the grid tests of the rows `m = 9, 10, 11`, the grid test of the boxes, the line
tables and the gaps by exclusion (Section D.6). Each is a closed statement that rational data exist
which pass these tests at the printed constants. The deposit's programs check explicit data on the
stated grids, patterns and gaps; Lean assumes that such data exist, and a theorem that uses a check
takes it as a hypothesis, by name. The certificates proved in Lean (the row `m ≤ 8`, item (a) for
`Σ ≥ 3/10`, Lemma 5.6) are not here.
-/

namespace D4Packing.Bridge

/-- The check of the row `m = 9` (Section D.6, "Bounds on 𝓕"): the grid test `TriGridCheck`
passes for the 13 terms of `TriDefs` with `m = 9`, `n = 6`, grid width `1/8000`, the cells
`−8000 ≤ pp < −6960` of `p ∈ [−1, −c_*]` and `−6960 ≤ X < 4071` of `[−c_*, a]`, and the bound
`1.5991602`. (Asserted by the deposit program `tri_check.py` run on `tri_9.json` at
`D = 8000` with cap `318/625`, which prints the rational bound `159916023381/10¹¹`: its end
values, its Chebyshev bounds for `|g″|`, its integer enclosure of `y` and its minimum over cells are
the ones quantified here, and a cell `Y` compatible here lies in the program's range of `y` for
every integer root it may use.) -/
def TriM9Check : Prop := TriGridCheck 13 tri9K tri9V tri9W 9 6 8000 (-6960) 4071 (15991602 / 10 ^ 7)

/-- The check of the row `m = 10`: as `TriM9Check`, for the 11 terms of `TriDefs` with `m = 10`,
`n = 4` and the bound `1.4082434` (`tri_10.json`; the program prints
`140824342191/10¹¹`). -/
def TriM10Check : Prop :=
    TriGridCheck 11 tri10K tri10V tri10W 10 4 8000 (-6960) 4071 (14082434 / 10 ^ 7)

/-- The check of the row `m = 11`: as `TriM9Check`, for the 11 terms of `TriDefs` with `m = 11`,
`n = 2` and the bound `1.0769207` (`tri_11.json`; the program prints
`107692076607/10¹¹`). -/
def TriM11Check : Prop :=
    TriGridCheck 11 tri11K tri11V tri11W 11 2 8000 (-6960) 4071 (10769207 / 10 ^ 7)

/-- The check of the row `m = 12`, `Σ ≤ 3/10` (Section D.5, item (c), and Section D.6): for each of
the 132 boxes `Σ ∈ [j/100, (j + 1)/100]`, `ε₁₀ ∈ [k/50, min((k + 1)/50, 13/100)]` with
`0 ≤ j < 30`, `0 ≤ k < 7` and `4k ≤ j + 1`, the grid test `BoxGridCheck` of item (c) passes with
the multipliers, gap and cap of `BoxData` and the bound `1.1184144`. (Asserted by the deposit
program `check_rank_s.py`, with `rank_bands.py`, run
on each box of `boxes.json` at `D = 16000` by `recompute_h.py`, which compares each value
with `box_bounds.txt`, and `check_boxes.py`, whose least value is `699009/625000 = 1.1184144`: the
Chebyshev bounds are `maxabs`, the end values `lower_grid`, the ranges `rank_ranges`, each of whose
steps is one of the narrowing rules, the cap test `abscap(rr[10][1]) <= cap`, the enclosure of `y`
as in `TriM9Check`, the order terms the floors `fl(order[i]*(j+(order[i]<0))/D*SCALE)`, and the
minimum over nondecreasing bins with the two bounds on their sum the program's dynamic
program.) -/
def BoxesCheck : Prop :=
  ∀ j k : ℕ, j < 30 → k < 7 → 4 * k ≤ j + 1 →
    BoxGridCheck (boxRaw j k).mult ((j : ℚ) / 100) (((j : ℚ) + 1) / 100) ((k : ℚ) / 50)
      (min (((k : ℚ) + 1) / 50) (13 / 100)) (boxRaw j k).e (boxRaw j k).cap (11184144 / 10 ^ 7)

/-- The values `X`, upper bounds on `E_all`, of the rows `(c, b) = (3564/4096, n/100)` of the line
tables that the boxes use (Section D.6, "Line tables"; in the deposit, `line_table.out`). -/
def lineX : ℕ → ℚ
  | 7 => 70000 / 10 ^ 6
  | 10 => 100000 / 10 ^ 6
  | 11 => 110000 / 10 ^ 6
  | 12 => 158843 / 10 ^ 6
  | 13 => 215498 / 10 ^ 6
  | 14 => 252671 / 10 ^ 6
  | 15 => 283691 / 10 ^ 6
  | 16 => 311123 / 10 ^ 6
  | 17 => 337017 / 10 ^ 6
  | _ => 0

/-- The check of the ten rows of the line tables that the boxes use (Section D.6, "Line tables"):
for the row `c = 2458/4096`, `b = 26/100`, with the 28 patterns (`classQ`) and the value
`X = 0.573281`, and for the rows `c = 3564/4096`, `b = n/100`, `n ∈ {7, 10, 11, …, 17}`, with the
4 patterns at `18/100` (`classQ18`) and the values `lineX n`, every pattern has a certificate
`DEAD` (a Lagrangian bound (D.5) above `b`, with the eigenvalue certificate `PhiCert`), `ALIVE`
(a half-frame and the line-table inequality with value at most `X + 10⁻⁶`), or `D4` (the pattern
is the Gram matrix of a half-frame and `b ≤ X + 10⁻⁶`). (Asserted by the deposit program
`check_lines.py` on the files `lines_<c>_<n>.cert`: `dead_bound`, `alive_bound`, `halfframe`,
`phi_low`, and the test that every bound is at most `X + 10⁻⁶`.) -/
def LineRowsCheck : Prop :=
  LineRowCheck classQ (2458 / 4096) (26 / 100) (573281 / 10 ^ 6)
  ∧ ∀ n : ℕ, n ∈ ({7, 10, 11, 12, 13, 14, 15, 16, 17} : Finset ℕ) →
      LineRowCheck classQ18 (3564 / 4096) ((n : ℚ) / 100) (lineX n)

/-- The check of the six gaps that the boxes use (Section D.6, "Gaps by exclusion"): the gaps
`13/50` at `Σ̄ = 1/25`, `23/100` at `1/20`, `21/100` at `3/50`, `19/100` at `17/200`, `9/50` at
`19/200` and `2/25` at `23/100`, all at `R² = 3/4`, each have an exclusion certificate `ExclCheck`:
a cap allowed by Lemma D.2, a rational `t ≤ t_0`, and for each of the 28 patterns either a
half-frame with that Gram matrix or a Lagrangian bound (D.5) above the gap with defect cuts and far
cuts. (Asserted by the deposit programs `checker.py`, through `check_file`, `check_cut`,
`contains`, `leaf_bound`, `rawphi_low`, `half_frame` and the tests of `TOP` and `LIMIT`, and
`budgets_used.py`, on the six files `A_*.cert.gz` listed in `exclusion_gaps.txt`; in these files
every pattern has one node, with no sign split, and every cut is `FAR1` or `DEFECT`.) -/
def ExclChecks : Prop :=
  ExclCheck (1 / 25) (13 / 50) ∧ ExclCheck (1 / 20) (23 / 100) ∧ ExclCheck (3 / 50) (21 / 100)
  ∧ ExclCheck (17 / 200) (19 / 100) ∧ ExclCheck (19 / 200) (9 / 50) ∧ ExclCheck (23 / 100) (2 / 25)

end D4Packing.Bridge
