/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib
import D4Packing.Marked.Defs

/-!
# The hypotheses of Theorem 4.5 (b)

The hypotheses of Theorem 4.5 (b) on a certificate `Υ`, as propositions (`MarkedConditions`): `Υ` is
a certificate; `Υ = C + Σ_τ 𝔼_τ R_τ` (4.3) on the solutions of (𝒮); `R_τ ≤ L_τ` on sets `𝒟_τ` that
contain the cosines and marks of every pair or triple of type `τ` of every solution; and
`C + Σ_τ L_τ < 0`.
-/

namespace D4Packing.Marked

open Finset D4Packing.PackingBounds
open scoped Classical

variable {C ι : Type} [Fintype C] [Fintype ι]

/-- The identity (4.3): every type `τ` of the lists occurs, and `Υ = C + Σ_τ 𝔼_τ R_τ` on every
solution of (𝒮) (Theorem 4.5 (b) asks it on all unit vectors and marks of sum `1`; the proof uses it
on the solutions). -/
def RowForm (S : System C ι) (Υ : (ι → E4) → (ι → ℝ) → ℝ) (c : ℝ) (P : List (PairRow C))
    (T : List (TripleRow C)) : Prop :=
  (∀ ρ ∈ P, (S.pairTuples ρ.r ρ.s).Nonempty) ∧ (∀ ρ ∈ T, (S.tripleTuples ρ.r ρ.s ρ.t).Nonempty) ∧
    ∀ x u, S.Sol x u →
      Υ x u = c + (P.map fun ρ => S.pairMean ρ x u).sum + (T.map fun ρ => S.tripleMean ρ x u).sum

/-- Each `𝒟_τ` contains the cosines and marks of every pair or triple of type `τ` of every solution
of (𝒮). -/
def DomainsCover (S : System C ι) (P : List (PairRow C)) (T : List (TripleRow C)) : Prop :=
  (∀ ρ ∈ P, ∀ x u, S.Sol x u → ∀ i j, i ≠ j → S.cls i = ρ.r → S.cls j = ρ.s →
      (inner ℝ (x i) (x j), u i, u j) ∈ ρ.D) ∧
    ∀ ρ ∈ T, ∀ x u, S.Sol x u → ∀ i j l, i ≠ j → i ≠ l → j ≠ l → S.cls i = ρ.r → S.cls j = ρ.s →
      S.cls l = ρ.t →
      ((inner ℝ (x i) (x j), inner ℝ (x i) (x l), inner ℝ (x j) (x l)), (u i, u j, u l)) ∈ ρ.D

/-- `R_τ ≤ L_τ` on `𝒟_τ`, for every row. -/
def RowsBounded (P : List (PairRow C)) (T : List (TripleRow C)) : Prop :=
  (∀ ρ ∈ P, ∀ d ∈ ρ.D, ρ.R d.1 d.2.1 d.2.2 ≤ ρ.L) ∧
    ∀ ρ ∈ T, ∀ d ∈ ρ.D, ρ.R d.1.1 d.1.2.1 d.1.2.2 d.2.1 d.2.2.1 d.2.2.2 ≤ ρ.L

/-- `C + Σ_τ L_τ < 0`. -/
def BoundNegative (c : ℝ) (P : List (PairRow C)) (T : List (TripleRow C)) : Prop :=
  c + (P.map fun ρ => ρ.L).sum + (T.map fun ρ => ρ.L).sum < 0

/-- The hypotheses of Theorem 4.5 (b) on a certificate `Υ`, with the identity (4.3) asked on the
solutions of (𝒮) only: `Υ` is a sum of terms of the kinds (G), (R), (N), (L) (`IsCertificate`),
`Υ = C + Σ_τ 𝔼_τ R_τ`, `R_τ ≤ L_τ` on sets `𝒟_τ` containing the cosines and marks of every pair or
triple of type `τ` of every solution, and `C + Σ_τ L_τ < 0`. -/
def MarkedConditions (S : System C ι) (Υ : (ι → E4) → (ι → ℝ) → ℝ) (c : ℝ) (P : List (PairRow C))
    (T : List (TripleRow C)) : Prop :=
  S.IsCertificate Υ ∧ RowForm S Υ c P T ∧ DomainsCover S P T ∧ RowsBounded P T ∧ BoundNegative c P T

end D4Packing.Marked
