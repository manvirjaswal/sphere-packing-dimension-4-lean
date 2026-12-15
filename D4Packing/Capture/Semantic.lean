/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Capture.Decode
import D4Packing.Capture.Certificate
import D4Packing.SliceKernel.Certificates.Assembly

/-!
# The level-two certificate of a pair of files, and its check

The certificate of the proof of Proposition 5.7 (Section D.6) read from a program file and a
certificate file: the kernel blocks `irrep λ₁ λ₂` for `λ ≠ (0, 0)`, the reduced trivial block `D̂`
and the free vector `b = (b_1, …, b_11)` (`Cert.toBlocks`); then the certificate `sliceSem` that the
summation of Proposition 5.7 reads, with `φ = lo + hi`, `V = V_CERT`, `K(∅, ∅) = −48 b_1`, the
`𝓐₂K` assembled from the blocks and the zonal polynomials, the sums of squares on the cells and
domains, and the multipliers. The residual bounds `ε̄_1, …, ε̄_4` are not in the files: the check
`SliceFileCheck` asks for some `ε̄_k` that pass the checks of `SliceCheckSem`, which include
`K(∅, ∅) + 24ε̄_1 + 276ε̄_2 + 2024ε̄_3 + 10626ε̄_4 ≤ V`.
-/

open D4Packing.SlicePolynomials

namespace D4Packing.Capture.Files

/-- The reals as the scalars of the certificate, with the cast from `ℚ`. -/
noncomputable instance : SA ℝ := ⟨fun q => (q : ℝ)⟩

/-- The kernel blocks, the reduced trivial block `D̂` and the vector `b` of a certificate file, each
entry divided by `2^DENOM_EXP`. -/
noncomputable def Cert.toBlocks (c : Cert) : CertBlocks where
  blk l r col := (symEntry (c.block s!"irrep {l.1} {l.2}") r.val col.val : ℝ) * (c.den : ℝ)
  Dh i j := (symEntry (c.block "irrep 0 0") i.val j.val : ℝ) * (c.den : ℝ)
  b t := (c.freeZ s!"b_{t.val + 1}" : ℝ) * (c.den : ℝ)

/-- The index `1, 2, 3, 4` of the cell `[−1, −3/4]`, `[−3/4, −1/4]`, `[−1/4, 1/4]`, `[1/4, a]`
containing `x`. -/
noncomputable def cellOfR (x : ℝ) : Nat :=
  if x ≤ -3/4 then 1 else if x ≤ -1/4 then 2 else if x ≤ 1/4 then 3 else 4

/-- The level-two certificate of the files, with the residual bounds `ε̄_1, …, ε̄_4` as
parameters. -/
noncomputable def sliceSem (p : Prog) (c : Cert) (e1 e2 e3 e4 : ℝ) : SliceCertSem where
  phi := c.lo + c.hi
  V := c.vcert
  K0 := -48 * c.toBlocks.b 0
  A1 := ruleA2_1 c.toBlocks gram1
  S1 := sosFam p c 1 [(0 : ℝ)]
  lam := (c.lamW : ℝ)
  e1 := e1
  e2 := e2
  e3 := e3
  e4 := e4
  A2 x := ruleA2_2 c.toBlocks (gram2 x)
  S2 x := sosPair c (cellOfR x) x
  G x := gIdg c x
  p x := pW x
  A3 x1 x2 x3 := ruleA2_3 c.toBlocks (gram3 x1 x2 x3)
  S3 x1 x2 x3 := sosFam p c 3 [x1, x2, x3]
  H x1 x2 x3 := h3 c x1 x2 x3
  A4 x1 x2 x3 x4 x5 x6 := ruleA2_4 c.toBlocks (gram4 x1 x2 x3 x4 x5 x6)
  S4 x1 x2 x3 x4 x5 x6 := sosFam p c 4 [x1, x2, x3, x4, x5, x6]

/-- The check of one level-two certificate of Proposition 5.7 from the literal text of the
program file `prog` and of the certificate file `cert`: both decode; `lo + hi = φ` and
`V_CERT = V`; every kernel block `irrep λ` (`λ ≠ (0, 0)`) and the reduced trivial block `D̂` are
positive definite; and for some `ε̄_1, …, ε̄_4` the certificate passes the checks of `SliceCheckSem`
(residual bounds on the domains, sums of squares nonnegative, `p̃ ≥ 0`, `λ_Ω ≥ 0`, the bound by
`V`). -/
def SliceFileCheck (prog cert : String) (phi V : ℚ) : Prop :=
  ∃ p c, decodeProg prog = some p ∧ decodeCert cert = some c ∧ c.lo + c.hi = phi ∧ c.vcert = V ∧
    (∀ l ∈ lamS, (c.toBlocks.blk l).PosDef) ∧ c.toBlocks.Dh.PosDef ∧
    ∃ e1 e2 e3 e4 : ℝ, SliceCheckSem (sliceSem p c e1 e2 e3 e4)

/-- Files that pass `SliceFileCheck` give a certificate that passes `SliceCheckSem` and the kernel
step, by `kernelStep_of_deposit`, whose assembly conditions hold by construction and whose positive
definiteness is part of the check. -/
theorem sem_of_file (hZ : ZonalFilesAgree) {prog cert : String} {phi V : ℚ}
    (h : SliceFileCheck prog cert phi V) :
    ∃ C : SliceCertSem, C.phi = phi ∧ C.V = V ∧ SliceCheckSem C ∧ KernelStep C := by
  obtain ⟨p, c, -, -, hphi, hV, hpd, hpdD, e1, e2, e3, e4, hS⟩ := h
  refine ⟨sliceSem p c e1 e2 e3 e4, hphi, hV, hS, ?_⟩
  exact kernelStep_of_deposit _ c.toBlocks hZ
    { K0 := rfl, A1 := rfl, A2 := fun _ => rfl, A3 := fun _ _ _ => rfl,
      A4 := fun _ _ _ _ _ _ => rfl, pd := hpd, pdD := hpdD }

end D4Packing.Capture.Files
