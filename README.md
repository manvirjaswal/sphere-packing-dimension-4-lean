# The sphere packing problem in dimension 4: Lean proofs

This package proves in Lean 4 the main results of the paper *The sphere packing problem in dimension 4*
(M. Jaswal, https://doi.org/10.5281/zenodo.25255648). Theorem and equation numbers are the paper's.

The certificates are not checked in Lean. The theorems take as hypotheses the 34 statements that the programs of
the certificate package verify, listed in [HYPOTHESES.md](HYPOTHESES.md) (that a program's acceptance implies the
Lean statement is argued in the paper, not formalized), and two known values of the Tammes problem. Each theorem
depends on the axioms `propext`, `Classical.choice` and `Quot.sound` only.

## What is proved

The theorems are in [`D4Packing/Main.lean`](D4Packing/Main.lean), in the namespace `D4Packing`. All six take
`a : Hypotheses.CertificateChecks` (the 34 statements); all but Corollary 1.3 also take `b : Radial.TammesValues`.

| Paper | Lean | Statement |
|---|---|---|
| Theorem 1.1 | `theorem_1_1` | Every packing of unit balls in ℝ⁴ has upper density at most π²/16, and √2D₄ attains it. |
| Theorem 1.1 | `spherePackingConstant_four` | `SpherePackingConstant 4 = π²/16`, the constant as defined in Sphere-Packing-Lean. |
| Theorem 1.2 | `theorem_1_2` | A periodic packing of unit balls in ℝ⁴ of density π²/16 is a translate of S√2D₄ for a rotation S. |
| Corollary 1.3 | `corollary_1_3` | A nonempty packing of unit balls in ℝ⁴ in which every ball touches exactly 24 others is a translate of S√2D₄ for a rotation S. |
| Theorem 1.4 (weighted kissing theorem) | `theorem_1_4` | If \|y\| ≥ 2 on Y ⊂ ℝ⁴ and distinct points are at distance at least 2, then Σ K₁(\|y\|) ≤ 24; the 24 shortest nonzero vectors of √2D₄ attain the bound; equality holds only when exactly 24 points have norm 2 and no other point has norm less than ζ. |
| Corollary 2.10 | `cor_union` | For finite Y ⊂ ℝ⁴ with mutual distances at least 2, vol ⋃_{p∈Y} B(p, √2) ≥ 8\|Y\| + (379/2400) Σ_p (24 − W_Y(p)), every term nonnegative. |

Packings, their density and the sphere packing constant are the definitions of Sphere-Packing-Lean, copied
unchanged into [`D4Packing/Basic/Defs.lean`](D4Packing/Basic/Defs.lean).

Not formalized: Corollary 7.1, Theorem 7.2 and Lemmas A.1, A.3, A.4, C.2, D.6, E.3 and F.1 as the paper
states them.
[STATEMENTS.md](STATEMENTS.md) lists every statement of the paper with its Lean name.

## Building

Lean 4.35.0 and Mathlib `56a0055` (pinned in `lean-toolchain` and `lake-manifest.json`). With
[elan](https://lean-lang.org/install/) and git installed:

```sh
lake exe cache get
LEAN_NUM_THREADS=4 lake build
lake env leanchecker --fresh D4Packing.Main
```

`lake build` compiles the package and prints the main theorems with their hypotheses and axioms
([`D4Packing/Statements.lean`](D4Packing/Statements.lean)). With `LEAN_NUM_THREADS=4`, Lake compiles four modules
at a time. One module, `D4Packing/Flags/Scalar/SignTest26.lean`, needs about 29.5 GiB of memory; every other needs
at most 14 GiB. On a Linux machine with 12 cores (24 threads) and 93 GiB, the build took 43 minutes and at most 60 GiB.
A build needs about 14 GB of disk, Mathlib's downloaded cache included.
The last command replays the compiled proofs through Lean's kernel from an empty environment; it took 45 minutes and at
most 32 GiB.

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

## License

Apache License 2.0 (`LICENSE`). `D4Packing/Basic/Defs.lean` and `D4Packing/Basic/Scaling.lean` are copied from
Sphere-Packing-Lean (S. Hariharan, G. Ma and contributors), also under the Apache License 2.0; their headers name
the source files and commit. `data/slices/programme.txt` and
`D4Packing/SliceKernel/Certificates/ZonalData.lean` contain data from two packages under the MIT License; see
[`THIRD_PARTY_LICENSES`](THIRD_PARTY_LICENSES).

The certificate package, with the certificate files and the programs that check them, is the data record
https://doi.org/10.5281/zenodo.25255650; comments in the Lean files call it "the deposit".
