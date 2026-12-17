/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Engine.Positivity
import D4Packing.Engine.ThreePointForms
import D4Packing.Engine.PoleTerms
import D4Packing.Marked.TwoClass.Pair3224

/-!
# The system (𝒮) and the terms of a certificate (Section 4.3)

The system (𝒮) of Section 4.3 (`System`, `System.Sol`), its labels, and the kinds of terms of a
certificate as Section 4.3, Remark 4.6 and Appendix C define them: (G) two-point forms, random, mean
or discount (Lemma 4.3, Lemma C.1 (b)); (R) three-point forms (Lemma 4.4 (a), (b)); (N) mark
moments; (L) counts (Lemma C.3); and the rows and means of (4.3). The mark bounds `ū_r` of the paper
are `h r` here. Nothing is proved about the terms in this file.
-/

namespace D4Packing.Marked

open Finset Matrix D4Packing.PackingBounds
open scoped Classical

/-! ## The system (𝒮) -/


variable {C ι : Type} [Fintype C] [Fintype ι]

namespace System


/-- The conditions on the data that the proofs use: `0 ≤ u_i ≤ ū_{r_i}` and `Σ u_i = 1` on `𝒰`. -/
def MarksOK (S : System C ι) : Prop :=
  ∀ u ∈ S.U, (∀ i, 0 ≤ u i ∧ u i ≤ S.h (S.cls i)) ∧ ∑ i, u i = 1

/-- All the conditions that Section 4.3 puts on the data of (𝒮). -/
structure WellFormed (S : System C ι) : Prop where
  /-- Every class has `n_r ≥ 1` points. -/
  nonempty : ∀ r, ∃ i, S.cls i = r
  /-- `ū_r ∈ [0, 1]`. -/
  caps : ∀ r, 0 ≤ S.h r ∧ S.h r ≤ 1
  /-- `0 ≤ u_i ≤ ū_{r_i}` and `Σ u_i = 1` on `𝒰`. -/
  marks : S.MarksOK
  /-- `𝒰` is invariant under permutations within each class. -/
  perm : ∀ u ∈ S.U, ∀ π : Equiv.Perm ι, (∀ i, S.cls (π i) = S.cls i) → (fun i => u (π i)) ∈ S.U
  /-- `β_rs(u, v) = β_sr(v, u)`. -/
  symm : ∀ r s u v, S.β r s u v = S.β s r v u

/-- A solution of (𝒮): unit vectors `x_1, …, x_n` of `ℝ⁴` and `u ∈ 𝒰` with
`x_ij ≤ β_{r_i r_j}(u_i, u_j)` for `i ≠ j`. -/
def Sol (S : System C ι) (x : ι → E4) (u : ι → ℝ) : Prop :=
  (∀ i, ‖x i‖ = 1) ∧ u ∈ S.U ∧
    ∀ i j, i ≠ j → inner ℝ (x i) (x j) ≤ S.β (S.cls i) (S.cls j) (u i) (u j)

/-! ### (G) Two-point forms

`D4Packing.Engine.Zk k x = U_k(x)/(k + 1)` is `Z_k`, the zonal harmonic of `S³` normalized by
`Z_k(1) = 1`.
-/

/-- The condition (C.1): `x_ij ≤ 1 − 2/2.64²` for `i ≠ j`. -/
def S3 (x : ι → E4) : Prop := ∀ i j : ι, i ≠ j → inner ℝ (x i) (x j) ≤ 1 - 2 / 2.64 ^ 2

/-! ### (R) Three-point forms

`D4Packing.Engine.IdxA C D k` is the index set of `F_{α,r,k}`: a first coordinate (for `k = 0` only)
and, for each class `s`, a block for the powers `x⁰, …, x^{D s − k}` (empty if `D s < k`), where
`D s` stands for `D_α[r, s]`; `D4Packing.Engine.IdxB C h D k` has in addition a further block of the
same powers for each class `s` with `ū_s > 0`. `D4Packing.Engine.formB x i F q k e` is the left side
`Ψ_i` of Lemma 4.1 (b); `qA`, `qB` are the vectors `q_j`; `omega` is the weight `ω_α`; and `eA a`,
`eB a` are the vector `e`, with the value `a` on the first coordinate and `0` elsewhere.
-/

/-! ### (N) Mark moments -/


/-! ### (L) Counts -/


/-! ### Terms and certificates -/

/-- The terms of the four kinds (G), (R), (N), (L) of a certificate for (𝒮), with the conditions
that Section 4.3 and Appendix C put on their data. -/
inductive IsTerm (S : System C ι) : ((ι → E4) → (ι → ℝ) → ℝ) → Prop
  /-- (G), the random form of Lemma 4.3: `k ≥ 1` and `Q` positive semidefinite, indexed by the
  labels. -/
  | globalRand (k : ℕ) (hk : 1 ≤ k) (Q : Matrix S.Lab S.Lab ℝ) (hQ : Q.PosSemidef) : IsTerm S
      (S.Grand k Q)
  /-- (G), the mean form of Lemma 4.3. -/
  | globalMean (k : ℕ) (hk : 1 ≤ k) (Q : Matrix S.Lab S.Lab ℝ) (hQ : Q.PosSemidef) : IsTerm S
      (S.Gmean k Q)
  /-- (G), the discount form of Lemma C.1 (b), where (C.1) holds on every solution of (𝒮). -/
  | globalDisc (k : ℕ) (hk : 1 ≤ k) (Q : Matrix S.Lab S.Lab ℝ) (hQ : Q.PosSemidef) (δ : C → ℝ)
      (hδ : S.DiscountOK k δ) (hS3 : ∀ x u, S.Sol x u → S3 x) : IsTerm S (S.Gdisc k Q δ)
  /-- (R), the three-point form of Lemma 4.4 (a): class `r`, `α ∈ {0, 1}` (`α = 1` only if
  `ū_r > 0`), `k ≥ 0`. -/
  | rootA (r : C) (α : Fin 2) (hα : α = 1 → 0 < S.h r) (k : ℕ) (D : C → ℤ)
      (F : Matrix (D4Packing.Engine.IdxA C D k) (D4Packing.Engine.IdxA C D k) ℝ) (hF : F.PosSemidef)
      (a : Fin (if k = 0 then 1 else 0) → ℝ) : IsTerm S (S.RootA r α k D F a)
  /-- (R), the three-point form of Lemma 4.4 (b), with the further blocks for the marked point. -/
  | rootB (r : C) (k : ℕ) (D : C → ℤ)
      (F : Matrix (D4Packing.Engine.IdxB C S.h D k) (D4Packing.Engine.IdxB C S.h D k) ℝ)
          (hF : F.PosSemidef)
      (a : Fin (if k = 0 then 1 else 0) → ℝ) : IsTerm S (S.RootB r k D F a)
  /-- (N), a mark moment: a polynomial of degree at most `2` in the marks that is nonnegative on
  `𝒰`. -/
  | moment (c : ℝ) (b : ι → ℝ) (A : ι → ι → ℝ) (hN : ∀ u ∈ S.U, 0 ≤ poly2 c b A u) :
      IsTerm S (fun _ u => poly2 c b A u)
  /-- (L), a count (Lemma C.3): `Σ_i J(x_{i*}, u_i) ≤ J̄` on every solution of (𝒮), and `c ≥ 0` or
`c` an affine function of `u_*` that is nonnegative on `𝒰` (`D4Packing.Engine.CountCoef`). -/
  | count (pole : ι) (s : C) (Jbar : ℝ) (J : ℝ → ℝ → ℝ) (c : ℝ → ℝ)
      (hJ : ∀ x u, S.Sol x u →
        ∑ i ∈ univ.filter (fun i => S.cls i = s), J (inner ℝ (x i) (x pole)) (u i) ≤ Jbar)
      (hc : D4Packing.Engine.CountCoef S.toSysS pole c) : IsTerm S (S.Count pole s Jbar J c)

/-- A certificate for (𝒮): a function of the directions and marks that is a finite sum of terms of
the four kinds. -/
def IsCertificate (S : System C ι) (Υ : (ι → E4) → (ι → ℝ) → ℝ) : Prop :=
  ∃ ts : List ((ι → E4) → (ι → ℝ) → ℝ), (∀ t ∈ ts, IsTerm S t) ∧ ∀ x u,
      Υ x u = (ts.map fun t => t x u).sum

/-! ### Rows (4.3) -/

end System

namespace System

end System

/-- The statement of Lemma C.1 (b): for `k ≥ 1`, `Q` positive semidefinite, discounts `δ_{r,k}`
within their bounds, unit vectors with (C.1), and marks with `0 ≤ u_i ≤ ū_{r_i}` and `Σ u_i = 1`,
the discount form is nonnegative (proved as `lemDiscountB` in `Discount.lean`). -/
def LemDiscountB : Prop :=
  ∀ (C ι : Type) [Fintype C] [Fintype ι] (S : System C ι) (k : ℕ), 1 ≤ k →
    ∀ (Q : Matrix S.Lab S.Lab ℝ), Q.PosSemidef → ∀ δ : C → ℝ, S.DiscountOK k δ →
      ∀ (x : ι → E4) (u : ι → ℝ),
          (∀ i, ‖x i‖ = 1) → System.S3 x → (∀ i, 0 ≤ u i ∧ u i ≤ S.h (S.cls i)) →
        ∑ i, u i = 1 → 0 ≤ S.Gdisc k Q δ x u

end D4Packing.Marked
