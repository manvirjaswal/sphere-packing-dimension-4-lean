# The statements of the paper in Lean

One row per numbered theorem, lemma, proposition and corollary of the paper, in its order. Names are in the
namespace `D4Packing`. "Proved" means the Lean statement is proved with no hypothesis beyond its mathematical
premises; "from the checks" means it is proved from fields of `a : Hypotheses.CertificateChecks` (named in
[HYPOTHESES.md](HYPOTHESES.md)); "Tammes" means it also uses `b : Radial.TammesValues`.
The zonal identity is proved in Lean (`D4Packing.zonal`, by kernel evaluation in `D4Packing/Zonal/Identity.lean`).
A statement marked "in the form the proof uses" is formalized with the hypotheses and conclusion its use in the
proof needs, which can differ from the printed statement in the ways the row says.

The namespaces of the names below and the folders that hold them:

- `D4Packing`: `D4Packing/`
- `D4Packing.Bridge`: `D4Packing/Bridge/`
- `D4Packing.CapLemma`: `D4Packing/Reduction/Cap/`
- `D4Packing.Capture.Files`: `D4Packing/Capture/`
- `D4Packing.CasePairs`: `D4Packing/Cases/Pairs/`, `D4Packing/Cases/Pairs/LemmaE1c/`
- `D4Packing.Cases`: `D4Packing/Cases/`
- `D4Packing.CellBounds`: `D4Packing/Cells/Flags/`
- `D4Packing.CellBounds.DeletionLaw`: `D4Packing/Flags/DeletionLaw/`
- `D4Packing.Engine`: `D4Packing/Engine/`
- `D4Packing.Hypotheses`: `D4Packing/Hypotheses/`
- `D4Packing.KernelPSD`: `D4Packing/Positivity/Root/`, `D4Packing/Positivity/Zonal/`
- `D4Packing.Marked`: `D4Packing/Marked/`
- `D4Packing.MarkedExplicit`: `D4Packing/Marked/`
- `D4Packing.PackingBounds`: `D4Packing/Basic/`, `D4Packing/ContactFrames/`, `D4Packing/Counts/`,
  `D4Packing/Density/`, `D4Packing/Lattice/`
- `D4Packing.Radial`: `D4Packing/Engine/Radial/`
- `D4Packing.Radial.Closed`: `D4Packing/Engine/Radial/`
- `D4Packing.Reduction`: `D4Packing/Reduction/`
- `D4Packing.Rigidity`: `D4Packing/Rigidity/`
- `D4Packing.Scalar`: `D4Packing/Flags/Scalar/`
- `D4Packing.VolumeBound`: `D4Packing/Flags/Volume/`
- `D4Packing.Voronoi`: `D4Packing/Voronoi/`

| Paper | Lean | Status |
|---|---|---|
| Theorem 1.1 | `theorem_1_1`, `spherePackingConstant_four`; the attainment alone, `PackingBounds.D4_density` | from the checks and Tammes; the attainment is proved |
| Theorem 1.2 | `theorem_1_2` | from the checks and Tammes |
| Corollary 1.3 | `corollary_1_3`; `Hypotheses.contacts` | from the pole checks |
| Theorem 1.4 | `theorem_1_4`, with its parts `count_bound`, `count_attained`, `count_equality`; `PackingBounds.thm_count` from Propositions 3.5, 3.7, 3.8 and Theorem 6.12 | from the checks and Tammes; the attainment is proved |
| Lemma 2.1 | `PackingBounds.lem_K1` | proved |
| Lemma 2.2 | `VolumeBound.lem_sites` | proved |
| Lemma 2.3 | `Voronoi.lem_flag` | proved |
| Theorem 2.4 | `Scalar.thm_flags_of_check` | from `scalar` |
| Lemma 2.6 | `CellBounds.lem_deletion` | proved |
| Lemma 2.7 | `CellBounds.DeletionLaw.lem_law` | proved |
| Proposition 2.8 | `CellBounds.prop_scalar` (the expectation), `VolumeBound.thmFlags_of_ineqs24to27` (the flags, given (2.4)–(2.7)) | proved |
| Proposition 2.9 | `Voronoi.prop_partition` | proved |
| Corollary 2.10 | `cor_union`; `PackingBounds.cor_union` | from `scalar` and Theorem 1.4 |
| Theorem 3.1 | `PackingBounds.thm_table` | from Propositions 3.5 and 3.7 |
| Lemma 3.2 | `CapLemma.lem_cap_proved` | proved |
| Lemma 3.3 | `Reduction.lem_contract_proved` | proved |
| Lemma 3.4 | `Reduction.lem_radialcap_proved` | proved |
| Proposition 3.5 | `Reduction.propNear_of_checks` | from `reduction.near` |
| Lemma 3.6 | `CasePairs.lem_K1floors` | in the form the proof of Theorem 6.12 uses; it assumes `Σ K₁ > 24 − 0.0203`, which the paper's `Σ K₁ ≥ 24` implies |
| Proposition 3.7 | `Reduction.propMixed_of_checks` | from `reduction.mixedA`, `reduction.mixedB` |
| Proposition 3.8 | `Reduction.prop33_of_checks` | from `reduction.mixedA`, `reduction.thirtyThree`; proves `Σ K₁ < 23.996`, stronger than the paper's `< 24` |
| Lemma 4.1 | `KernelPSD.zonalPSD`, `KernelPSD.rootPSD`, `Engine.lem_positivity_a`, `Engine.lem_positivity_a'`, `Engine.lem_positivity_b` | proved |
| Lemma 4.2 | `Marked.lem_chord` | proved, with the mark bounds `ū_r` any numbers in `[min{1, A_r}, 1]` |
| Lemma 4.3 | `Marked.lem_global` | proved |
| Lemma 4.4 | `Engine.lem_root_a`, `Engine.lem_root_b` | proved |
| Theorem 4.5 | `MarkedExplicit.markedData_sound`, `MarkedExplicit.markedData2_sound` | part (b), with Tammes; part (a) is a condition of the certificates |
| Theorem 5.1 | `Capture.Files.thm_near24_rotation_from_checks` (a rotation `Q` and a bijection `σ` with squared error at most `(27ε)²`); `Capture.Files.thm_near24_from_checks` (labeling distance at most `27ε`); `Rigidity.thm_near24_rotation` (the first, with Propositions 5.2 and 5.3 as hypotheses) | the first two from the pole checks and the zonal identity; the third from Propositions 5.2 and 5.3 |
| Theorem 5.1, last sentence (cap 1/2) | `Rigidity.cap_half_rotation` (a rotation `Q` and an order `σ` with `w_i = Q u_{σ(i)}`); `PackingBounds.frame_of_cap_half` (a linear isometry of `ℝ⁴`) | from Propositions 5.2 and 5.3 |
| Proposition 5.2 | `Capture.Files.thm_k5015_from_checks` | from the pole checks and the zonal identity |
| Proposition 5.3 | `Capture.Files.prop_capture_of_data` | from `pole.captureA`, `pole.captureB` |
| Lemma 5.4 | `Rigidity.lem_contact` | proved |
| Proposition 5.5 | `Bridge.thm_bridge` | from Proposition 5.3 and the pole checks |
| Lemma 5.6 | `Bridge.lem_fmax_first`, `Bridge.lem_fmax_second` | proved |
| Proposition 5.7 | `Capture.Files.slices_of_data` | from `pole.lo`, `pole.hi`, `pole.top` and the zonal identity |
| Lemma 5.8 | `Capture.Files.lem_stabpole_from_checks`; `Hypotheses.restrictPole` (the cases' form) | from the pole checks and the zonal identity |
| Lemma 5.9 | `Radial.lem_contraction` | proved |
| Proposition 6.1 | `CasePairs.prop_2725` | in the form the proof of Theorem 6.12 uses |
| Proposition 6.2 | `CasePairs.prop_2724` | in the form the proof of Theorem 6.12 uses |
| Lemma 6.3 | `Cases.lem_steps` | proved, with the mark bounds `ū_r` any numbers in `[min{1, (v_r − a_r)/d_r}, 1]` |
| Lemma 6.4 | `Cases.lem_finite` | proved |
| Lemma 6.5 | `Cases.lem_pole` | proved |
| Lemma 6.6 | `CasePairs.lem_2302` | in the form the proof of Theorem 6.12 uses; proves `Σ G < 24 − 1/62500`, stronger than the paper's `< 24` |
| Lemma 6.7 | `CasePairs.lem_onepole` (parts (a) and (b)); `CasePairs.onepole_b_chain` (part (b) with its second inequality `𝓛(S_*) > 0.065`, which is `CasePairs.lossL_Sstar_gt_065`) | from the slice certificates of Table 2 and Lemma 5.8 |
| Lemma 6.9 | `CasePairs.lem_241` | from the slice certificates of Table 2 and Lemma 5.8; proves the bound with `+ 0.0324`, stronger than the paper's |
| Proposition 6.10 | `CasePairs.prop_25` | in the form the proof of Theorem 6.12 uses; proves `Σ K₁ < 24 − 0.0149`, stronger than the paper's `< 24` |
| Lemma 6.11 | `Cases.lem_removal` | proved |
| Theorem 6.12 | `Hypotheses.thm_cases` | from the checks, Tammes and the zonal identity |
| Corollary 7.1 | none | not formalized (near equality at a center) |
| Theorem 7.2 | none | not formalized (stationary random packings) |
| Lemma A.1 | none | not formalized |
| Lemma A.2 | `Scalar.lemPw` | proved |
| Lemmas A.3, A.4 | none | not formalized |
| Lemma C.1 | `Marked.lem_discount_a`, `Marked.lem_discount_b`; in class form `Radial.lem_discount_a`, `Radial.lem_discount_b` | proved |
| Lemma C.2 | none | not formalized as stated |
| Lemma C.3 | `Engine.lem_poleterms` | proved |
| Lemma C.4 | `Radial.lem_counts_a`, `Radial.lem_counts_b` | from Tammes |
| Lemma C.5 | `Radial.lem_counts_c`, `Radial.lem_counts_d`, `Radial.lem_counts_last_b`, `Radial.lem_counts_last_c` | from Tammes |
| Lemma D.1 | `Bridge.lem_onevar` | proved |
| Lemma D.2 | `Bridge.lem_crosscap`, `Bridge.lem_crosscap_sigma`, `Bridge.lem_crosscap_rank` | proved |
| Lemma D.3 | `Bridge.lem_farerror` | from Proposition 5.3, at cap 318/625 |
| Lemma D.4 | `Rigidity.lem_gramframe`, `Rigidity.lem_gramframe_labeling` | proved |
| Lemma D.5 | `Bridge.lem_halfframe_proved`, `Bridge.lem_halfframe_lim_proved` | proved |
| Lemma D.6 | `Bridge.lemC26_of_checks` | its two covering statements only, from `pole.cover26`, `pole.cover18`; the clause that one pattern is the Gram matrix of 12 roots, and that the 4 patterns at `18/100` are four of the 28, are not formalized |
| Lemma E.1 | `CasePairs.vertex23_all` | the vertex comparisons of part (c) are proved; the rest is certificates |
| Lemma E.2 | `Cases.lem_bent_a`, `Cases.lem_bent_b`, `Cases.lem_bent_c_i`, `Cases.lem_bent_c_ii` | proved |
| Lemma E.3 | none | not formalized as stated |
| Proposition E.4 | `Radial.Closed.thm_radial` | proved |
| Proposition E.5 | `Radial.Closed.prop_level` | proved |
| Lemma F.1 | none | not formalized |

## Where the Lean differs from the paper

- Theorem 1.1: the upper density is the limit superior over balls about the origin, as in the paper's definition
  and in Sphere-Packing-Lean's; the bound is proved from Corollary 2.10 as in the paper's proof.
- Theorem 1.4: the bound also gives that only finitely many terms are nonzero (the sum is a `tsum`), and
  `count_equality` (in `D4Packing/Parts.lean`) proves the converse of the equality clause.
- Corollary 2.10: the set `Y` may be empty.
- Corollary 1.3: the Lean statement does not take the Tammes values `b`.
- Lemma 2.6: `z ≥ 0` is obtained from positive definiteness and the nonpositive off-diagonal of `M` instead of the
  Neumann series; the hypothesis `ℓ ≥ 3` is not used; the last equality is stated as `(ℓ − 2)/N_s = p_ℓ(χ)`, which
  is stronger.
- Theorem 2.4: `F` and `D·h` do not depend on the apex, so the Lean statement has no apex. A set of sites is an
  injective family; the sum over the `(k+1)!` orders is enumerated by choosing the last site at each step.
- (2.4)–(2.7) are stated with the quotients taken where the denominators are nonzero, without the limit readings at
  zero, which the proof does not use. The proofs check other polynomials than Appendix A's: (2.4) is bounded
  pointwise in `z`, in two variables, with `P = 0` above `a = 13/20`; (2.6) and (2.7) use the Lean's own rational
  bounds `qLo`, `qHi` on the exact `q_j` (computed with π to twenty decimals) in place of the paper's `q_j^±`, and in
  (2.6) `g(43)/8` stands where the paper has `ε₁`.
- Proposition 2.9: its last sentence needs at least one site, which the Lean statement assumes.
- Lemma 3.2: the Lean proof bounds the number of points in the cap by 8, by a Delsarte-type bound with the
  polynomial `(t − 1/4)(t + 7/10)²` on the projections to the plane orthogonal to `e`, where the paper bounds it by
  9 through cap areas; the statement is the same.
- Lemma 4.1 is proved through the representations of SU(2) on symmetric tensors, not through the addition formula.
- Theorem 4.5: the form used for explicit certificates gives part (b); the certificates include the identity of
  part (a) and conditions implying the domain bounds.
- Lemma 5.8: the bound `arccos x ≥ π/3 − 1.1565(x − 1/2)` on `[1/2, 0.5045]` is proved from `cos t ≥ 1 − t²/2` and
  `sin t ≥ t − t³/6` instead of the derivative of `arcsin`, and the root `u` with `⟨u, z⟩ ≥ 1/√2` comes from
  `Σ_u ⟨u, z⟩² = 6` and `Σ_u ⟨u, z⟩⁴ = 3` instead of `max{‖z‖_∞, ‖z‖₁/2}`; the statement is the same.
- Proposition 5.5: the proof uses an infimum for the squared error and proves that it is attained.
- Lemma 5.4 is stated for every labeling attaining `d(W)` and without `d ≤ 2`; its norm over the 96 edges is half a
  sum over ordered adjacent pairs.
- Theorem 5.1: the one-variable step is proved as two polynomial inequalities, with `2.536 > √(45/7)`, in place of
  the concavity of `f`; a rotation is a matrix of `O(4)` of determinant `1`, and it comes from the orthogonal matrix
  of `Rigidity.thm_near24_matrix` by the reflection `x₁ ↦ −x₁`, which permutes the roots (`Rigidity.exists_rotation`).
- Lemma C.1 in class form: the matrix `Q` is indexed by a marked label for every class, where the paper has one only
  for the classes with `h_r > 0` (a positive semidefinite `Q` on the paper's labels, extended by zero, is positive
  semidefinite on all labels and gives the same quantities); and `max_s h_s` runs over all classes, which agrees
  with the paper when every class holds a point.
- Lemmas C.4 and C.5: stated for any number `N` of points (the paper's case is `N = 24`), and Lemma C.4 (a) with
  fewer hypotheses.
- Propositions E.4 and E.5: the floors are a labeling of the outer points (outer point `i` has half-norm at least
  `φ_i`) instead of "the `i`-th smallest outer half-norm is at least `φ_i`"; a configuration as in the paper, with its
  outer points labeled by increasing half-norm, satisfies the Lean hypothesis. Proposition E.4 is proved without
  `n₀, n₁ ≥ 1`, and Proposition E.5 for any functions `Ω_0, Ω_1`, where the paper takes polynomials.
- Lemma 6.11 assumes `R ≥ 2` and Lemma E.2 (c)(i) assumes `p₀ ≥ 2`, which the paper leaves implicit; Lean proves
  them at each use.
- In the proof of Theorem 6.12, the pair (27,20) uses another box, with bound 23.79112 where the paper prints
  23.78998, and Section E.4 proves `24 − K⁽³⁾ > 0.2607831` where the paper prints `≥ 0.26078311`; each suffices
  where it is used.
- Proposition 2.8 is stated where the denominators are positive.
- In item (c) of Section D.5, the docstrings of `D4Packing/Bridge/BoxGrid.lean` and `D4Packing/Bridge/BoxDefs.lean`
  write `cost_i` for the paper's `γ_i`, and `[lo_i, hi_i]` for the paper's intervals `I_i` of item (c), with
  `[lo_10, hi_10] ⊆ [l, u]`, not for the ranges `[ε̲_i, ε̄_i]` of item (b). Lean takes for them the intervals given by
  the narrowing rules of `Bridge.Narrow`, which it proves contain `ε_i` (`Bridge.Narrow.sound`) and which need not
  lie in `[ε̲_i, ε̄_i]`.
