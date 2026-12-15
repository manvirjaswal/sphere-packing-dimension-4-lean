/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib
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

/-- The data of the system (𝒮): the class `r_i` of each point, the mark bounds `ū_r` (`h r`), the
set `𝒰` of mark vectors, and the functions `β_rs`. -/
structure System (C ι : Type) where
  cls : ι → C
  h : C → ℝ
  U : Set (ι → ℝ)
  β : C → C → ℝ → ℝ → ℝ

variable {C ι : Type} [Fintype C] [Fintype ι]

namespace System

/-- The same data as a `D4Packing.Engine.SysS`. -/
def toSysS (S : System C ι) : D4Packing.Engine.SysS ι C := ⟨S.cls, S.h, S.U, S.β⟩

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

/-- The labels: plain `r` (second component `false`) for every class, and marked `r′` (second
component `true`) for the classes with `ū_r > 0` only. -/
def Lab (S : System C ι) : Type := {l : C × Bool // l.2 = true → 0 < S.h l.1}

noncomputable instance (S : System C ι) : Fintype S.Lab :=
  @Fintype.ofFinite _ (Subtype.finite)

/-- The plain label `r`. -/
def plain (S : System C ι) (r : C) : S.Lab := ⟨(r, false), fun hh => absurd hh (by simp)⟩

/-- The marked label `r′` of a class with `ū_r > 0`. -/
def marked (S : System C ι) (r : C) (hr : 0 < S.h r) : S.Lab := ⟨(r, true), fun _ => hr⟩

/-- The label `ℓ^M_i` of Lemma 4.3: `r_i′` if `i = M` and `r_i` otherwise, where `ū_{r_M} > 0`. -/
noncomputable def lab (S : System C ι) (M : ι) (hM : 0 < S.h (S.cls M)) (i : ι) : S.Lab :=
  if i = M then S.marked (S.cls M) hM else S.plain (S.cls i)

/-- The vector `p_i = (1 − u_i) e_{r_i} + u_i e_{r_i′}` of Lemma 4.3 (without the second term when
`ū_{r_i} = 0`, as there is no marked label then). -/
noncomputable def pvec (S : System C ι) (u : ι → ℝ) (i : ι) : S.Lab → ℝ := fun l =>
  if l.1 = (S.cls i, false) then 1 - u i else if l.1 = (S.cls i, true) then u i else 0

/-! ### (G) Two-point forms

`D4Packing.Engine.Zk k x = U_k(x)/(k + 1)` is `Z_k`, the zonal harmonic of `S³` normalized by
`Z_k(1) = 1`.
-/

/-- The random form `G_k^rand = Σ_M u_M Σ_{i,j} Q[ℓ^M_i, ℓ^M_j] Z_k(x_ij)` of Lemma 4.3, `M` running
over the points of classes with `ū_r > 0` and the inner sums over all ordered pairs, `i = j`
included. -/
noncomputable def Grand (S : System C ι) (k : ℕ) (Q : Matrix S.Lab S.Lab ℝ) (x : ι → E4)
    (u : ι → ℝ) : ℝ :=
  ∑ M, if hM : 0 < S.h (S.cls M) then
      u M * ∑ i, ∑ j, Q (S.lab M hM i) (S.lab M hM j) * D4Packing.Engine.Zk k (inner ℝ (x i) (x j))
    else 0

/-- The mean form `G_k^mean = Σ_{i,j} p_iᵗ Q p_j Z_k(x_ij)` of Lemma 4.3. -/
noncomputable def Gmean (S : System C ι) (k : ℕ) (Q : Matrix S.Lab S.Lab ℝ) (x : ι → E4)
    (u : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, (S.pvec u i ⬝ᵥ Q *ᵥ S.pvec u j) * D4Packing.Engine.Zk k (inner ℝ (x i) (x j))

/-- The numbers `γ_1 = 0.93`, `γ_2 = (4 · 0.93² − 1)/3` and `γ_k = 1/(0.3675(k + 1))` for `k ≥ 3` of
Lemma C.1. -/
noncomputable def γ (k : ℕ) : ℝ :=
  if k = 1 then 0.93 else if k = 2 then (4 * 0.93 ^ 2 - 1) / 3 else 1 / (0.3675 * (k + 1))

/-- `max_s ū_s` (`0` if there is no class). -/
noncomputable def hmax (S : System C ι) : ℝ :=
  if hne : (univ : Finset C).Nonempty then univ.sup' hne S.h else 0

/-- `V_k(r, s) = Q[r′, s′] − Q[r′, s] − Q[r, s′] + Q[r, s]` (C.2), for classes with
`ū_r, ū_s > 0`. -/
def V (S : System C ι) (Q : Matrix S.Lab S.Lab ℝ) (r s : C) (hr : 0 < S.h r) (hs : 0 < S.h s) : ℝ :=
  Q (S.marked r hr) (S.marked s hs) - Q (S.marked r hr) (S.plain s) - Q (S.plain r) (S.marked s hs)
    + Q (S.plain r) (S.plain s)

/-- The condition of Lemma C.1 (b) on the discounts:
`0 ≤ δ_{r,k} ≤ (1 − ū_r − max_s ū_s)₊ (1 − γ_k)` for each class with `ū_r > 0`. -/
def DiscountOK (S : System C ι) (k : ℕ) (δ : C → ℝ) : Prop :=
  ∀ r, 0 < S.h r → 0 ≤ δ r ∧ δ r ≤ max 0 (1 - S.h r - S.hmax) * (1 - γ k)

/-- The discount form `G_k^disc = G_k^rand − Σ_i u_i δ_{r_i,k} V_k(r_i, r_i)` of Lemma C.1 (b), the
sum running over the points of classes with `ū_r > 0`. -/
noncomputable def Gdisc (S : System C ι) (k : ℕ) (Q : Matrix S.Lab S.Lab ℝ) (δ : C → ℝ) (x : ι → E4)
    (u : ι → ℝ) : ℝ :=
  S.Grand k Q x u
    - ∑ i, if hi : 0 < S.h (S.cls i) then u i * δ (S.cls i) * S.V Q (S.cls i) (S.cls i) hi hi else 0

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

/-- The three-point form of Lemma 4.4 (a): `Σ_{r_i = r} ω_α(i) Ψ_i`. -/
noncomputable def RootA (S : System C ι) (r : C) (α : Fin 2) (k : ℕ) (D : C → ℤ)
    (F : Matrix (D4Packing.Engine.IdxA C D k) (D4Packing.Engine.IdxA C D k) ℝ)
        (a : Fin (if k = 0 then 1 else 0) → ℝ)
    (x : ι → E4) (u : ι → ℝ) : ℝ :=
  ∑ i ∈ univ.filter (fun i => S.cls i = r),
    D4Packing.Engine.omega S.h r u α i * D4Packing.Engine.formB x i F
        (D4Packing.Engine.qA D k S.cls x i) k (D4Packing.Engine.eA a)

/-- The three-point form of Lemma 4.4 (b): `Σ_{r_i = r} Σ_M u_M Ψ^M_i`, `M` running over the points
of classes with `ū_s > 0`. -/
noncomputable def RootB (S : System C ι) (r : C) (k : ℕ) (D : C → ℤ)
    (F : Matrix (D4Packing.Engine.IdxB C S.h D k) (D4Packing.Engine.IdxB C S.h D k) ℝ)
        (a : Fin (if k = 0 then 1 else 0) → ℝ)
    (x : ι → E4) (u : ι → ℝ) : ℝ :=
  ∑ i ∈ univ.filter (fun i => S.cls i = r), ∑ M ∈ univ.filter (fun M => 0 < S.h (S.cls M)),
    u M * D4Packing.Engine.formB x i F (D4Packing.Engine.qB S.h D k S.cls x i M) k
        (D4Packing.Engine.eB a)

/-! ### (N) Mark moments -/

/-- A polynomial of degree at most `2` in the marks: `c + Σ_i b_i u_i + Σ_{i,j} A_ij u_i u_j`. -/
def poly2 (c : ℝ) (b : ι → ℝ) (A : ι → ι → ℝ) (u : ι → ℝ) : ℝ :=
  c + ∑ i, b i * u i + ∑ i, ∑ j, A i j * u i * u j

/-! ### (L) Counts -/

/-- The count of Lemma C.3, `c(u_*) (J̄ − Σ_i J(x_{i*}, u_i))` with pole `*`, the sum running over
the points `i` of class `s`. -/
noncomputable def Count (S : System C ι) (pole : ι) (s : C) (Jbar : ℝ) (J : ℝ → ℝ → ℝ) (c : ℝ → ℝ)
    (x : ι → E4) (u : ι → ℝ) : ℝ :=
  c (u pole) * (Jbar - ∑ i ∈ univ.filter (fun i => S.cls i = s), J (inner ℝ (x i) (x pole)) (u i))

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

/-- The ordered pairs of distinct points with classes `(r, s)`. -/
noncomputable def pairTuples (S : System C ι) (r s : C) : Finset (ι × ι) :=
  univ.filter fun p => p.1 ≠ p.2 ∧ S.cls p.1 = r ∧ S.cls p.2 = s

/-- The ordered triples of distinct points with classes `(r, s, t)`. -/
noncomputable def tripleTuples (S : System C ι) (r s t : C) : Finset (ι × ι × ι) :=
  univ.filter fun p => p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2 ∧ S.cls p.1 = r ∧ S.cls p.2.1 = s ∧
      S.cls p.2.2 = t

end System

/-- A pair row: its type `(r, s)`, the row `R_τ(x_ij, u_i, u_j)`, the set `𝒟_τ` and the bound
`L_τ`. -/
structure PairRow (C : Type) where
  r : C
  s : C
  R : ℝ → ℝ → ℝ → ℝ
  D : Set (ℝ × ℝ × ℝ)
  L : ℝ

/-- A triple row: its type `(r, s, t)`, the row `R_τ(x_ij, x_il, x_jl, u_i, u_j, u_l)`, the set
`𝒟_τ` and the bound `L_τ`. -/
structure TripleRow (C : Type) where
  r : C
  s : C
  t : C
  R : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ
  D : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))
  L : ℝ

namespace System

/-- `𝔼_τ R_τ` for a pair row: the mean of `R_τ(x_ij, u_i, u_j)` over the pairs of type `τ`. -/
noncomputable def pairMean (S : System C ι) (ρ : PairRow C) (x : ι → E4) (u : ι → ℝ) : ℝ :=
  (∑ p ∈ S.pairTuples ρ.r ρ.s, ρ.R (inner ℝ (x p.1) (x p.2)) (u p.1) (u p.2)) /
      (S.pairTuples ρ.r ρ.s).card

/-- `𝔼_τ R_τ` for a triple row: the mean of `R_τ(x_ij, x_il, x_jl, u_i, u_j, u_l)` over the triples
of type `τ`. -/
noncomputable def tripleMean (S : System C ι) (ρ : TripleRow C) (x : ι → E4) (u : ι → ℝ) : ℝ :=
  (∑ p ∈ S.tripleTuples ρ.r ρ.s ρ.t,
      ρ.R (inner ℝ (x p.1) (x p.2.1)) (inner ℝ (x p.1) (x p.2.2)) (inner ℝ (x p.2.1) (x p.2.2))
        (u p.1) (u p.2.1) (u p.2.2)) / (S.tripleTuples ρ.r ρ.s ρ.t).card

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
