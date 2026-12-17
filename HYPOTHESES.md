# The hypotheses

Every main theorem takes `a : D4Packing.Hypotheses.CertificateChecks`, a structure of 34 propositions; all but
Corollary 1.3 also take `b : D4Packing.Radial.TammesValues`, two classical facts. Lean proves that these
propositions imply the theorems. **Lean checks none of the 34 fields.** Each says that certificate data with the
properties the paper's tests check exist, and the evidence for it is a program of the certificate package that
accepts the certificate files. That the program's acceptance implies the Lean proposition is argued in the paper
and, for `tri9`, `tri10`, `tri11`, `boxes`, `lines` and `exclusions`, in the docstring of the field's proposition in [`D4Packing/StatementDefs.lean`](D4Packing/StatementDefs.lean) ([lines 2146–2230](D4Packing/StatementDefs.lean#L2146-L2230)).
The argument is outside the Lean formalization.

The fields are of four kinds:

- **one closed computation**, `scalar`: a Boolean expression asserted to equal `true`. Lean could in principle
  evaluate it; this package does not;
- **three statements about texts included in the package**, `pole.lo`, `pole.hi`, `pole.top`: the files in
  `data/slices/` decode to a certificate passing rational tests;
- **ten existence statements of finite rational or integer data** passing finite rational tests (the other fields
  of `pole`). Some of their data are transcribed into Lean and appear inside the fields: the 28 patterns of Lemma
  D.6 and the box data ([`D4Packing/StatementData/BridgeBoxes.lean`](D4Packing/StatementData/BridgeBoxes.lean)),
  the terms of the three triangle tests ([lines 1620–1653](D4Packing/StatementDefs.lean#L1620-L1653) of `D4Packing/StatementDefs.lean`) and the identity parameters for
  `t_σ(W) ≤ 49/100` ([`D4Packing/StatementData/Capture.lean`](D4Packing/StatementData/Capture.lean));
- **twenty existence statements of real data**: matrices, polynomials, functions on configurations, together with
  inequalities at every point of real intervals (the fields of `reduction` and `cases`).

In the table, a *marked certificate* for a system (𝒮) of Section 4 means: a function `Υ` of the points and marks
that is a sum of the terms Section 4 allows, a constant `c`, and pair and triple rows `(R_τ, L_τ, D_τ)` with the
row identity, the domains, the row bounds and the bound below `0`. These are the hypotheses of Theorem 4.5 (b),
in the form `D4Packing.MarkedExplicit.MarkedData`. A marked certificate for the system of Lemma 4.2 or of Lemma 6.3
comes with its own mark bounds `ū_r`, any numbers in `[min{1, A_r}, 1]` or `[min{1, (v_r − a_r)/d_r}, 1]`, as
the lemmas allow; the certificate files choose them. The *family* is the name under which the certificate package's
`run_all.sh` runs the program that checks the field.

## `a.scalar`, `a.reduction`

| Field | What it asserts | Paper | Differences from the paper | Family |
|---|---|---|---|---|
| `scalar` | `Dep.ineq25Test 42 = true`: the Bernstein coefficients of the cleared integrand of (2.5), at order `ν = 42` with degrees `(42, 86, 130)` in `(η, ξ, B)`, pass the sign test on a subdivision of `[0, 1]²` in `(ξ, B)` | (2.5), Section A.5 | the order, degrees and subdivision are the certificate package's; the paper prints the inequality and the method | app-signs |
| `reduction.near` | for each of the five rows `(m, R)`, there are radial data (`M₀`, `A_1, …, A_p` positive semidefinite, `b`), a polynomial `H ≥ 0` on `[0, R² − 1]` and `β₀, β₁` with the one-point and pair inequalities of Lemma 3.4 for all `1 ≤ h, k ≤ R`, `−1 ≤ t ≤ (1 + a + d)/(2hk)`, and `c + m·max{β₀, β₁} < 24` | Proposition 3.5 | none | reduction |
| `reduction.mixedA` | for `(|𝒵|, R) = (25, 1.021), (26, 1.070), (27, 1.100)`, there are data passing the one-point, pair and triple tests of the proof of Proposition 3.7 with the choices of part (a) (`μ_h = 1`, `W = n`, `ε = 0`, `β₀ = β₁ = β`) and `c + nβ < 24` | Proposition 3.7 (a) | `F`, `Q` may be any functions (the paper: quadratic polynomials without constant term), so the field asks less | reduction |
| `reduction.mixedB` | for `(|𝒵|, n₀, R) = (28, 19, 1.32), (29, 19, 1.32), (30, 20, 1.32), (31, 20, 1.32), (32, 21, 1.32)`, the same tests with the choices of part (b) (`μ_h = g(h)`, `W = 24`, `ε = 10⁻⁶`), `β₁ ≤ β₀` and `c + n₀β₀ + (n − n₀)β₁ + εn(n − 1) < 24` | Proposition 3.7 (b) | `β₁ ≤ β₀` where the paper has `β₀ > β₁`, so the field asks less | reduction |
| `reduction.thirtyThree` | there are radial data with `M₀, A_i ⪰ 0` and `c < 37.09697`, `𝒦(a, d, t) ≤ 0` for `1 ≤ h, k ≤ 1.3`, `−1 ≤ t ≤ (1 + a + d)/(2hk)`, and for `(μ, α, λ, β) = (1, −0.387246, 0, −0.423031)` and `(41/40, −0.456650, 0.75, −0.443919)`: `B_μ(τ) ≤ α − λτ` for inner and `B_μ(τ) ≤ β` for outer points, `τ ∈ [0, 0.286365]` | Proposition 3.8 (Section B.4) | `p` and the orders of the matrices are any (the paper's certificate: `p = 10`, orders 4 and 3) | reduction |

## `a.pole`

| Field | What it asserts | Paper | Differences from the paper | Family |
|---|---|---|---|---|
| `captureA` | each of the 48 identities of the range `t_σ(W) ≤ 49/100` on cells and the 3 along `ρ = 3/5, 9/20, 3/10` has rational parameters equal to its row of [`D4Packing/StatementData/Capture.lean`](D4Packing/StatementData/Capture.lean) and rational coefficients passing the identity and bound test `CheckAC` | Proposition 5.3, the range `t_σ(W) ≤ 49/100` (Section D.6) | the 48 cells (their bounds on `t` and on the largest `α`) and each row's `γ` are the certificate package's | stab-capture |
| `captureB` | on `[49/100, 1521/2500]`, `[1521/2500, 289/400]` and `[289/400, 3/4]` there are rational data of the range `49/100 ≤ t_σ(W) ≤ 3/4`: nonnegative weights and multipliers with the identity and the weighted row-sum bound | Proposition 5.3, the range `49/100 ≤ t_σ(W) ≤ 3/4` (Section D.6) | none | stab-capture |
| `cover26` | there are lists `R_1, …, R_12` of integer `12 × 12` matrices, `R_1` containing `[2]`, whose steps pass the level test at `E₀ = 13/50` and cap `891/1024`, and every matrix of `R_12` is, after a permutation and sign changes, one of the 28 patterns of [`D4Packing/StatementData/BridgeBoxes.lean`](D4Packing/StatementData/BridgeBoxes.lean#L854) | Lemma D.6, first covering statement | the clause of Lemma D.6 that one pattern is the Gram matrix of 12 roots is not part of the field | stab-c26 |
| `cover18` | the same at `E₀ = 18/100` for the 4 patterns of [`D4Packing/StatementData/BridgeBoxes.lean`](D4Packing/StatementData/BridgeBoxes.lean#L895) | Lemma D.6, second covering statement | the 4 patterns are a separate list, not shown here to be four of the 28 | stab-c26 |
| `tri9` | the grid test of (D.3) for `m = 9` nearly antipodal pairs and `n = 6` unmatched points, with the 13 terms of the triangle multipliers in `D4Packing/StatementDefs.lean` and grid width `1/8000`, passes with bound `1.5991602`: Chebyshev bounds for the second derivatives exist, and every compatible choice of grid cells gives at least `1.5991602` | Section D.2, (D.3); table of Appendix D | the bound is the certificate package's (the paper prints `1.59`, rounded down); (D.3) is used with its first family only and `2 ≤ m ≤ 11`, a narrower test than the paper's | stab-bridge |
| `tri10` | the same for `m = 10`, `n = 4`, 11 terms, bound `1.4082434` | the same | the paper prints `1.40`; as `tri9` | stab-bridge |
| `tri11` | the same for `m = 11`, `n = 2`, 11 terms, bound `1.0769207` | the same | the paper prints `1.07`; as `tri9` | stab-bridge |
| `boxes` | for each of the 132 boxes `Σ ∈ [j/100, (j + 1)/100]`, `ε₁₀ ∈ [k/50, min((k + 1)/50, 13/100)]` (`0 ≤ j < 30`, `0 ≤ k < 7`, `4k ≤ j + 1`), the grid test of item (c) passes with the box's multipliers, gap and cap from `D4Packing/StatementData/BridgeBoxes.lean` and bound `1.1184144` | Section D.5, item (c); Section D.6 | the bound and the box data are the certificate package's (the paper prints `1.11`); the ranges are narrowed from `[0, 13/100]` rather than from those of item (b), and the test is no weaker | stab-cover |
| `lines` | for the row `c = 2458/4096`, `b = 26/100` with the 28 patterns and `X = 0.573281`, and the rows `c = 3564/4096`, `b = n/100`, `n ∈ {7, 10, …, 17}`, with the 4 patterns at `18/100`, every pattern has a rational certificate: a Lagrangian bound (D.5) above `b`, or a half-frame with the line-table inequality at most `X + 10⁻⁶`, or the Gram matrix of a half-frame with `b ≤ X + 10⁻⁶` | Section D.6, line tables | the values `X` and the allowance `10⁻⁶` are the certificate package's | stab-cover |
| `exclusions` | each of the six gaps `13/50` at `Σ̄ = 1/25`, `23/100` at `1/20`, `21/100` at `3/50`, `19/100` at `17/200`, `9/50` at `19/200`, `2/25` at `23/100` (all at `R² = 3/4`) has a cap allowed by Lemma D.2, a rational `t ≤ t₀`, and for each of the 28 patterns a half-frame with that Gram matrix or a Lagrangian bound (D.5) above the gap with defect and far cuts | Section D.6, gaps by exclusion | defect cuts are narrower than the paper's (no index with `L_ij = 0`) | stab-cover |
| `lo`, `hi`, `top` | the texts `data/slices/programme.txt` and `data/slices/lo.txt` (`data/slices/hi.txt`, `data/slices/top.txt`) decode to a level-two certificate with `lo + hi = φ` and `V_CERT ≤ V`, for `(φ, V) = (17/5, 2)`, `(89/10, 25/2)`, `(154/5, 150)`, whose blocks are positive definite and whose weights are allowed | Proposition 5.7 | the texts are the certificate package's | stab-slices |

## `a.cases`

| Field | What it asserts | Paper | Differences from the paper | Family |
|---|---|---|---|---|
| `c2302` | a marked certificate for the system of Lemma 6.3 with 25 points, 23 with window from `2` and 2 from `2.115`, and the steps of Lemma 6.6 | Lemma 6.6 | none in the field; the Lean concludes `Σ G < 24 − 1/62500` (the paper: `< 24`) | ladders-23 |
| `c241` | for each of the first 24 slices of Table 2, a marked certificate for the system (6.2) with that slice's `h, a, b, R` | Lemma 6.7 (a), Table 2 | none | pole-files, pole-hypotheses |
| `c25i` | a marked certificate for the system (6.2) with `(h, a, b, R) = (0.238282, 0.062951, 0.057504, 2.060)` | Proposition 6.10, row (i) | none | points-25 |
| `c2725` | a marked certificate for the pair (27,25) with the caps and slopes of the proof of Proposition 6.1 | Proposition 6.1 | none | marked |
| `c2724` | marked certificates (Lemma 4.2) for the ten windows of Proposition 6.2 | Proposition 6.2 | none | marked |
| `ladder21` | marked certificates for the five systems of the ladder of 21 inner points | Lemma E.1 (a) | none | ladders |
| `ladder22` | the same for the four systems of 22 inner points | Lemma E.1 (b) | none | ladders |
| `c22` | marked certificates for the three systems of Lemma 6.3 with 22 inner points and 3, 4, 5 outer points, with the windows and steps of Section E.4 | Section E.4 | none | marked, ladders-23 |
| `steps23` | for each row of Table 3 (23 inner points), a marked certificate for the system of Lemma 6.3 with windows `[2, 2.11525]`, `[2.115246, R_m]` and steps `d_m`, `d_m/0.56` | Lemma E.1 (c), Table 3 | none | ladders-23 |
| `ordinary` | for each of the 23 ordinary pairs, a marked certificate with the standard windows, caps and slopes | Section 6.1, Table 1 | none | marked |
| `c2824` | the six marked certificates of the pair (28,24) | Section 6.1 | none | marked |
| `c2720` | the two marked certificates (Lemma 6.3) of the pair (27,20) | Section E.3 | none | marked, closing |
| `c2820` | the three marked certificates (Lemma 6.3) of the pair (28,20) | Section E.3, Table 5 | none | ladders-23 |
| `radial` | for the pair (31,21): a certificate of Proposition E.4 with `k_max = 12`, `m = 2`: positive semidefinite matrices, rows nonpositive for all `ξ ∈ [0, 1]` (and pairs `ξ, ξ'`, `x`) on their domains, and right side below `23.9999` | Proposition E.4 | none | radial |
| `level` | for the pair (29,20): a certificate of Proposition E.5 with the weight `Γ`, functions `Ω₀, Ω₁`, rows nonpositive on their domains and the left side of (E.3) below `24` | Proposition E.5 | `Ω₀, Ω₁` may be any functions (the paper: polynomials) | radial |
| `c2624` | the 13 slices of Table 4 (row 1 through Lemma 6.3, rows 2–13 with the counts and a bound on the mark sum) and the last 15 slices of Table 2, each a marked certificate | Section E.2, Table 4, Table 2 | none | products, pole-files, counts |

## Stronger numbers than the paper prints

Some intermediate statements are proved with stronger numbers than the paper prints. Lean derives them from the
fields, whose own numbers are those in the tables above:

- Proposition 3.8: `Σ K₁ < 23.996` (the paper: `< 24`);
- Lemma 3.6: it assumes `Σ K₁ > 24 − 0.0203`, which the paper's hypothesis `Σ K₁ ≥ 24` implies;
- Lemma 6.6: `Σ G < 24 − 1/62500` (the paper: `< 24`);
- Lemma 6.9: the comparison with the margin `0.0324`;
- Proposition 6.10: `Σ K₁ < 24 − 0.0149` (the paper: `< 24`);
- the six bounds on `𝓕` of Appendix D: `2.4181989`, `1.5991602`, `1.4082434`, `1.0769207`, `1.3868673` and
  `1.1184144` (the paper prints them rounded down to two decimals).

## The two classical facts `b`

| Field | What it asserts | Source |
|---|---|---|
| `b.1` | among any 7 points of `S²`, two have cosine at least `0.210` | [SvdW51, §§7–8, 11]: K. Schütte and B. L. van der Waerden, Math. Ann. 123 (1951), 96–124 |
| `b.2` | among any 8 points of `S²`, two have cosine at least `0.2612` | the same |
