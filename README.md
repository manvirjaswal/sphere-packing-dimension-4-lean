# The sphere packing problem in dimension 4: Lean proofs

This package proves in Lean 4 the main results of the paper *The sphere packing problem in dimension 4*
(M. Jaswal, https://doi.org/10.5281/zenodo.25255648), assuming the 34 statements that the certificate
programs check and two values of the Tammes problem. Theorem and equation numbers are the paper's.

Lean does not check the certificates: the 34 statements are hypotheses of the theorems, listed in
[HYPOTHESES.md](HYPOTHESES.md). That a program's acceptance implies its Lean statement is argued
in the paper and is not formalized. Each theorem depends on the axioms `propext`,
`Classical.choice` and `Quot.sound` only.

## What is proved

Six results are in [`D4Packing/Main.lean`](D4Packing/Main.lean), and the integer-box bound is in
[`Solution.lean`](Solution.lean). All seven are in the namespace `D4Packing` and take
`a : Hypotheses.CertificateChecks` (the 34 statements). Each result other than Corollary 1.3
also takes `b : Radial.TammesValues`. The compared declarations are in `D4Packing.Comparison`.

| Paper | Lean | Statement |
|---|---|---|
| Theorem 1.1 | `theorem_1_1` | Every packing of unit balls in ℝ⁴ has upper density at most π²/16, and √2D₄ attains it. |
| Theorem 1.1 | `spherePackingConstant_four` | `SpherePackingConstant 4 = π²/16`, the constant as defined in Sphere-Packing-Lean. |
| Theorem 1.2 | `theorem_1_2` | A periodic packing of unit balls in ℝ⁴ of density π²/16 is a translate of S√2D₄ for a rotation S. |
| Corollary 1.3 | `corollary_1_3` | A nonempty packing of unit balls in ℝ⁴ in which every ball touches exactly 24 others is a translate of S√2D₄ for a rotation S. |
| Theorem 1.4 (weighted kissing theorem) | `theorem_1_4` | If \|y\| ≥ 2 on Y ⊂ ℝ⁴ and distinct points are at distance at least 2, then Σ K₁(\|y\|) ≤ 24; the 24 shortest nonzero vectors of √2D₄ attain the bound; equality holds only when exactly 24 points have norm 2 and no other point has norm less than ζ. |
| Corollary 2.10 | `cor_union` | For finite Y ⊂ ℝ⁴ with mutual distances at least 2, vol ⋃_{p∈Y} B(p, √2) ≥ 8\|Y\| + (379/2400) Σ_p (24 − W_Y(p)), every term nonnegative. |
| Hales, Statement 2.1 (dimension four) | [`integer_box_packing_four`](Solution.lean) | For integers `m ≥ 1` and `n ≥ 0`, a set `S` of integer points in `[0, mn]⁴` with pairwise squared distances at least `4m²` satisfies `8 · #S ≤ (n + 2)⁴`. |

The definitions of packings, density and the sphere packing constant are transcribed from Sphere-Packing-Lean
at commit `9cc76ab` into [`D4Packing/StatementDefs.lean`](D4Packing/StatementDefs.lean). The two libraries
use the same declaration names and must be imported separately.

Not formalized: Corollary 7.1, Theorem 7.2 and Lemmas A.1, A.3, A.4, C.2, D.6, E.3 and F.1 as the paper
states them.
[STATEMENTS.md](STATEMENTS.md) lists every statement of the paper with its Lean name.

## Building

Lean 4.35.0 and Mathlib `56a0055` are pinned in [`lean-toolchain`](lean-toolchain) and
[`lake-manifest.json`](lake-manifest.json). With
[elan](https://lean-lang.org/install/) and git installed:

```sh
lake exe cache get
LEAN_NUM_THREADS=3 lake build
```

`lake build` prints seven expected `sorry` warnings for the statements in `Challenge.lean`.
The package has 788 Lean files, about 158,000 lines. With the Mathlib cache in place the build takes
about 70 minutes and up to 16 GB of memory on a 12-core AMD EPYC 4484PX.
The build uses a 64 MiB thread stack (`-s65536`) and synchronous elaboration (`Elab.async=false`)
for the certificate proofs. [`D4Packing/Statements.lean`](D4Packing/Statements.lean) prints
the main theorems, their hypotheses and their axioms.

## Checking with Comparator and con-leche

The comparison covers Theorems 1.1, 1.2 and 1.4, Corollaries 1.3 and 2.10,
`spherePackingConstant_four`, and the integer-box bound. The last is the
dimension-four analogue of Statement 2.1 of Thomas Hales's *Linchpin Theorems*,
hexagon:2610.00289v1. Its proof follows the construction in the proof of
Proposition 2.2 of that preprint.

Read [`Challenge.lean`](Challenge.lean) (78 lines) and the definitions in
`D4Packing/StatementDefs.lean`, in particular the weights and `E4` ([lines 1480–1550](D4Packing/StatementDefs.lean#L1480-L1550))
and the packings and `D4set` ([lines 4517–4614](D4Packing/StatementDefs.lean#L4517-L4614)).
That file (4,643 lines) also defines `TammesValues` ([line 3708](D4Packing/StatementDefs.lean#L3708)). The remaining definitions
support `CertificateChecks`, with 26,883 lines of data in [`D4Packing/StatementData/`](D4Packing/StatementData).
The definition modules import only Mathlib and the data modules. The slice data module reads the four
shipped files in [`data/slices/`](data/slices) through `include_str`.

```sh
lake comparator --config=comparator.json
con-leche --olean --jobs=4 \
  --search-path="$(lake env printenv LEAN_PATH):$(lean --print-libdir)" --compare Challenge Solution
```

[con-leche](https://github.com/leanprover/con-leche/blob/61dd3abd7ed891256ca75f5033a3653f2f3d0179/README.md)
is a checker separate from Lean's kernel, proved in Lean never to accept a proof of `False`. With
`--compare` it checks both modules and that `Solution` proves the statements of `Challenge`.

Comparator, with Lean's kernel, and con-leche both accept all seven theorems. On the machine above,
Comparator took 2 hours 15 minutes and 7 GB of memory, and con-leche 15 minutes and 9 GB.

## Folders

| Folder of `D4Packing/` | Paper |
|---|---|
| `Basic` | definitions, the weight K₁ and Lemma 2.1 |
| `Flags`, `Cells`, `Voronoi`, `Density` | Section 2 and Appendix A: Theorem 2.4, (1.2), Corollary 2.10, the density bound |
| `Counts`, `Reduction` | Section 3 and Appendix B: Theorem 3.1, Propositions 3.5, 3.7, 3.8, Theorem 1.4 |
| `Engine`, `Positivity`, `Marked`, `Cases` | Sections 4 and 6, Appendices C and E: the marked three-point bounds and Theorem 6.12 |
| `Capture`, `Bridge`, `Rigidity`, `SliceKernel`, `Zonal`, `ContactFrames` | Section 5 and Appendix D: Theorem 5.1, Propositions 5.2, 5.3, 5.5, 5.7 and Lemma 5.8 |
| `Lattice`, `PeriodicEquality`, `ContactPropagation` | Section 7: Theorem 1.2 and Corollary 1.3 |
| `Hypotheses` | the 34 statements and the Tammes values, as Lean structures |

Files of certificate data are written by a program and have long lines.

## Use of AI

The Lean code and its comments were written with the AI models Claude Fable 5.2 (Anthropic) and
GPT-6.3 Astra (OpenAI), directed by the author, who takes full responsibility for the content.

## License

Apache License 2.0 ([`LICENSE`](LICENSE)). The packing definitions in `D4Packing/StatementDefs.lean` and
`D4Packing/Basic/Defs.lean`, and the scaling lemmas in `D4Packing/Basic/Scaling.lean`, are from
Sphere-Packing-Lean (S. Hariharan, G. Ma, B. Mehta and contributors), also under the Apache License 2.0.
Each file names its source files and the commit. `data/slices/programme.txt` and
the zonal tables in `D4Packing/StatementData/Zonal.lean` contain data from two packages under the MIT License. See
[`THIRD_PARTY_LICENSES`](THIRD_PARTY_LICENSES).

The certificate package, with the certificate files and the programs that check them, is the data record
https://doi.org/10.5281/zenodo.25255650; comments in the Lean files call it "the deposit".
