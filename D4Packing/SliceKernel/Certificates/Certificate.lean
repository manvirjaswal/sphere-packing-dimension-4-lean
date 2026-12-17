/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.SliceKernel.ZonalStatement
import D4Packing.SliceKernel.Certificates.Rule
import D4Packing.Capture.Certificate

/-!
# The checks of a level-two certificate

The finite checks on which the level-two step of Proposition 5.7 rests, for the deposit's
certificates (Section D.6, proof of Proposition 5.7): `ZonalFilesAgree`, the zonal identity for the
deposit's zonal polynomials, proved as `D4Packing.Zonal.zonalAgrees`; and `DepositChecks`, the
conditions on one certificate that the deposit's checker establishes: its constant `K(∅,∅)`, its
polynomials `𝒜₂K_k` as the assembly `ruleA2_k` from its blocks, and the positive definiteness of
its blocks.
-/

namespace D4Packing.SlicePolynomials
open D4Packing.SliceKernel D4Packing.Capture

noncomputable section

/-- The zonal identity for the deposit's zonal polynomials: `ZonalAgrees` with `p = pFile`, the
evaluation rule applied to the 490 polynomials of the deposit copied as the literals of
`ZonalData`. For every block and all pairs `(a, b)`, `(a', b')` of orthogonal vectors of `ℝ⁴` the
deposit's polynomial at `σ = (⟨a,a'⟩, ⟨b,a'⟩, ⟨a,b'⟩, ⟨b,b'⟩)`, `ν = (|a|², |b|², |a'|², |b'|²)`
equals the frame kernel `Zfr`. (Proved as `D4Packing.Zonal.zonalAgrees`.) -/
def ZonalFilesAgree : Prop := ZonalAgrees pFile

/-- The conditions on one level-two certificate, on its real blocks: `C` holds the certificate's
constant and polynomials as `D4Packing.Capture.SliceCertSem` has them, `D` its blocks. -/
structure DepositChecks (C : SliceCertSem) (D : CertBlocks) : Prop where
  /-- The constant is `K(∅,∅) = −48 b_1`. -/
  K0 : C.K0 = -48 * D.b 0
  /-- `𝒜₂K₁` is the assembly `ruleA2_1` from the blocks. -/
  A1 : C.A1 = ruleA2_1 D gram1
  /-- `𝒜₂K₂`, as a polynomial in the inner product of two points, is the assembly `ruleA2_2`. -/
  A2 : ∀ x, C.A2 x = ruleA2_2 D (gram2 x)
  /-- `𝒜₂K₃`, in the inner products of three points in the order `(1,2), (1,3), (2,3)`, is the
  assembly `ruleA2_3`. -/
  A3 : ∀ x1 x2 x3, C.A3 x1 x2 x3 = ruleA2_3 D (gram3 x1 x2 x3)
  /-- `𝒜₂K₄`, in the inner products of four points in the order `(1,2), (1,3), …, (3,4)`, is the
  assembly `ruleA2_4`. -/
  A4 : ∀ x1 x2 x3 x4 x5 x6, C.A4 x1 x2 x3 x4 x5 x6 = ruleA2_4 D (gram4 x1 x2 x3 x4 x5 x6)
  /-- Every block of a signature `λ ≠ (0,0)` is positive definite. -/
  pd : ∀ l ∈ lamS, (D.blk l).PosDef
  /-- The reduced trivial block `D̂` is positive definite. -/
  pdD : D.Dh.PosDef

/-- The integers of a level-two certificate, each to be divided by `2^128`: the block of every
signature `l ≠ (0,0)` (rows and columns in the order of the index tuples `tupsRule`; the
certificate gives the upper triangle, read as a symmetric matrix), the reduced trivial block `D̂`
(`10 × 10`) and the free vector `b = (b_1, …, b_11)`. (Only certificates with the denominator
`2^128` are covered; the three certificates of Proposition 5.7 use it.) -/
structure CertFile where
  /-- The integer block of each signature. -/
  blkZ : (l : ℕ × ℕ) → Matrix (Fin (lenL l)) (Fin (lenL l)) ℤ
  /-- The integer reduced trivial block. -/
  DhZ : Matrix (Fin 10) (Fin 10) ℤ
  /-- The integer free vector. -/
  bZ : Fin 11 → ℤ

/-- The real numbers of a certificate: every integer divided by `2^128`. -/
def CertFile.toBlocks (F : CertFile) : CertBlocks where
  blk l := (F.blkZ l).map fun z => (z : ℝ) / 2 ^ 128
  Dh := F.DhZ.map fun z => (z : ℝ) / 2 ^ 128
  b t := (F.bZ t : ℝ) / 2 ^ 128

end

end D4Packing.SlicePolynomials
