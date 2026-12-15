/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib
import D4Packing.Marked.Final
import D4Packing.Engine.Radial.CountsD

/-!
# Theorem 4.5 (b) with conditions that do not mention the solutions

The hypotheses of Theorem 4.5 (b) on a certificate, stated so that none of them refers to the
solutions of (𝒮) (`MarkedData`): the discount form asks every cap to be at most `1 − 2/2.64²`
(`CapsS3`), so that (C.1) holds; a count takes its function `J` from Lemma C.4 (b) or Lemma C.5 (a),
(b), with the count test (C.4) and the hypotheses of Lemma C.4 read off the caps (`PoleCountOK`);
the identity (4.3) holds on all unit vectors and all marks of sum `1` that vanish on the classes
with `ū_r = 0`; and each set `𝒟_τ` contains the set `𝒟_τ(𝒮)` that the constraints of (𝒮) define.
`MarkedData.toCheck` gives `MarkedConditions`, and `markedData_sound` then applies Theorem 4.5 (b);
the counts take the Tammes values (`TammesValues`) as a hypothesis.
-/

namespace D4Packing.MarkedExplicit

open Finset D4Packing.PackingBounds D4Packing.Marked
open scoped Classical

variable {C ι : Type} [Fintype C] [Fintype ι]

/-! ## Explicit side conditions of the terms -/

/-- (C.1) read off the caps: `β_{r_i r_j}(a, b) ≤ 1 − 2/2.64²` for `i ≠ j` and marks `a`, `b` in
their intervals. -/
def CapsS3 (S : System C ι) : Prop :=
  ∀ i j, i ≠ j → ∀ a b : ℝ, 0 ≤ a → a ≤ S.h (S.cls i) → 0 ≤ b → b ≤ S.h (S.cls j) →
    S.β (S.cls i) (S.cls j) a b ≤ 1 - 2 / 2.64 ^ 2

/-- The hypotheses of Lemma C.4 read off the caps, for the pole `pole` and the class `s`. -/
structure PoleCountOK (S : System C ι) (pole : ι) (s : C) (α0 : ℝ) : Prop where
  /-- The pole is not of class `s`. -/
  ne : S.cls pole ≠ s
  /-- `α₀ > 0`. -/
  pos : 0 < α0
  /-- `β_ss(a, b) ≤ ½ + α₀(a + b)` for marks in `[0, ū_s]`. -/
  cap : ∀ a b : ℝ, 0 ≤ a → a ≤ S.h s → 0 ≤ b → b ≤ S.h s → S.β s s a b ≤ 1 / 2 + α0 * (a + b)
  /-- `β_{s r_*}(a, b) < 1` for `a ∈ [0, ū_s]` and `b ∈ [0, ū_{r_*}]`, so that `x_{i*} < 1`. -/
  below : ∀ a b : ℝ, 0 ≤ a → a ≤ S.h s → 0 ≤ b → b ≤ S.h (S.cls pole) → S.β s (S.cls pole) a b < 1

/-- The function `J(x, u) = [x > q']` of the count of Lemma C.4 (b). -/
noncomputable def Jb (q : ℝ) (x _u : ℝ) : ℝ := if q < x then 1 else 0

/-- The function `J(x, u) = [x > q'](1 − u/v')₊` of the count of Lemma C.5 (a). -/
noncomputable def Jc (q v : ℝ) (x u : ℝ) : ℝ := if q < x then max (1 - u / v) 0 else 0

/-- The function `J(x, u) = (1 − ε/v')₊`, with `ε = (u − min{L₋(x − q'), L₊(x − q')})₊`, of the
count of Lemma C.5 (b). -/
noncomputable def Jd (q v Lm Lp : ℝ) (x u : ℝ) : ℝ :=
  max (1 - max (u - min (Lm * (x - q)) (Lp * (x - q))) 0 / v) 0

/-- The terms of a certificate for (𝒮) with conditions on their data that do not mention the
solutions: (G), (R), (N) as in `System.IsTerm`, except that the discount form asks `CapsS3`, and (L)
a count of Lemma C.3 whose `J` comes from Lemma C.4 (b) or Lemma C.5 (a), (b). -/
inductive IsTermF (S : System C ι) : ((ι → E4) → (ι → ℝ) → ℝ) → Prop
  /-- (G), the random form of Lemma 4.3. -/
  | globalRand (k : ℕ) (hk : 1 ≤ k) (Q : Matrix S.Lab S.Lab ℝ) (hQ : Q.PosSemidef) : IsTermF S
      (S.Grand k Q)
  /-- (G), the mean form of Lemma 4.3. -/
  | globalMean (k : ℕ) (hk : 1 ≤ k) (Q : Matrix S.Lab S.Lab ℝ) (hQ : Q.PosSemidef) : IsTermF S
      (S.Gmean k Q)
  /-- (G), the discount form of Lemma C.1 (b), with (C.1) read off the caps. -/
  | globalDisc (k : ℕ) (hk : 1 ≤ k) (Q : Matrix S.Lab S.Lab ℝ) (hQ : Q.PosSemidef) (δ : C → ℝ)
      (hδ : S.DiscountOK k δ) (hS3 : CapsS3 S) : IsTermF S (S.Gdisc k Q δ)
  /-- (R), the three-point form of Lemma 4.4 (a). -/
  | rootA (r : C) (α : Fin 2) (hα : α = 1 → 0 < S.h r) (k : ℕ) (D : C → ℤ)
      (F : Matrix (D4Packing.Engine.IdxA C D k) (D4Packing.Engine.IdxA C D k) ℝ) (hF : F.PosSemidef)
      (a : Fin (if k = 0 then 1 else 0) → ℝ) : IsTermF S (S.RootA r α k D F a)
  /-- (R), the three-point form of Lemma 4.4 (b). -/
  | rootB (r : C) (k : ℕ) (D : C → ℤ)
      (F : Matrix (D4Packing.Engine.IdxB C S.h D k) (D4Packing.Engine.IdxB C S.h D k) ℝ)
          (hF : F.PosSemidef)
      (a : Fin (if k = 0 then 1 else 0) → ℝ) : IsTermF S (S.RootB r k D F a)
  /-- (N), a mark moment. -/
  | moment (c : ℝ) (b : ι → ℝ) (A : ι → ι → ℝ) (hN : ∀ u ∈ S.U, 0 ≤ System.poly2 c b A u) :
      IsTermF S (fun _ u => System.poly2 c b A u)
  /-- (L) with Lemma C.4 (b): `(q', m', α₀)` passes the count test, `J = [x > q']` and `J̄ = m'`. -/
  | countB (pole : ι) (s : C) (α0 : ℝ) (hP : PoleCountOK S pole s α0) (c : ℝ → ℝ)
      (hc : D4Packing.Engine.CountCoef S.toSysS pole c) (q : ℝ) (m : ℕ)
          (hct : D4Packing.Radial.CountTest q m α0) :
      IsTermF S (S.Count pole s (m : ℝ) (Jb q) c)
  /-- (L) with Lemma C.5 (a): `v' > 0`, `(q', 7, α₀)` and `(q', 6, α₀v')` pass the count test,
`J = [x > q'](1 − u/v')₊` and `J̄ = 6`. -/
  | countC (pole : ι) (s : C) (α0 : ℝ) (hP : PoleCountOK S pole s α0) (c : ℝ → ℝ)
      (hc : D4Packing.Engine.CountCoef S.toSysS pole c) (q v : ℝ) (hv : 0 < v)
          (h7 : D4Packing.Radial.CountTest q 7 α0)
      (h6 : D4Packing.Radial.CountTest q 6 (α0 * v)) : IsTermF S (S.Count pole s 6 (Jc q v) c)
  /-- (L) with Lemma C.5 (b), with `q̲ = q' − v'/L₋` and `C₀ = ½ + α₀`, and `J̄ = 6`. -/
  | countD (pole : ι) (s : C) (α0 : ℝ) (hP : PoleCountOK S pole s α0) (c : ℝ → ℝ)
      (hc : D4Packing.Engine.CountCoef S.toSysS pole c) (q v Lm Lp : ℝ) (hLm : 0 < Lm)
          (hLpm : Lp ≤ Lm) (hLp : 0 ≤ Lp)
      (hv : 0 < v) (hCh : 1 / 2 + α0 < q - v / Lm) (hhq : q - v / Lm < q)
      (h3 : (1 / 2 + α0) * (1 + 2 * (q - v / Lm) ^ 2) < 3 * (q - v / Lm) ^ 2)
      (h4 : q ≤ 2 * Lm * α0 * (1 - q ^ 2))
      (h5 : Lp * α0 * (1 - (q - v / Lm) ^ 2) ^ 2 ≤ (q - v / Lm) * (1 - (1 / 2 + α0)) * (1 - q ^ 2))
      (h7 : D4Packing.Radial.CountTest (q - v / Lm) 7 α0)
          (h6 : D4Packing.Radial.CountTest q 6 (α0 * v)) :
      IsTermF S (S.Count pole s 6 (Jd q v Lm Lp) c)

/-- A certificate for (𝒮) whose terms are those of `IsTermF`. -/
def IsCertificateF (S : System C ι) (Υ : (ι → E4) → (ι → ℝ) → ℝ) : Prop :=
  ∃ ts : List ((ι → E4) → (ι → ℝ) → ℝ), (∀ t ∈ ts, IsTermF S t) ∧ ∀ x u,
      Υ x u = (ts.map fun t => t x u).sum

/-! ## The identity, the domains, the data -/

/-- Marks of sum `1` that vanish on every point of a class with `ū_r = 0`. -/
def MarkShape (S : System C ι) (u : ι → ℝ) : Prop :=
  (∀ i, S.h (S.cls i) = 0 → u i = 0) ∧ ∑ i, u i = 1

/-- The identity (4.3) on the domain of Theorem 4.5: every type of the lists occurs, and
`Υ = C + Σ_τ 𝔼_τ R_τ` for all unit vectors `x_1, …, x_n` of `ℝ⁴` and all marks of `MarkShape`. -/
def RowIdentity (S : System C ι) (Υ : (ι → E4) → (ι → ℝ) → ℝ) (c : ℝ) (P : List (PairRow C))
    (T : List (TripleRow C)) : Prop :=
  (∀ ρ ∈ P, (S.pairTuples ρ.r ρ.s).Nonempty) ∧ (∀ ρ ∈ T, (S.tripleTuples ρ.r ρ.s ρ.t).Nonempty) ∧
    ∀ x u, (∀ i, ‖x i‖ = 1) → MarkShape S u →
      Υ x u = c + (P.map fun ρ => S.pairMean ρ x u).sum + (T.map fun ρ => S.tripleMean ρ x u).sum

/-- The set `𝒟_τ(𝒮)` of a pair type `(r, s)`: the cosine in `[−1, β_rs(a, b)]`, and `(a, b)` the
marks of two distinct points of classes `r`, `s` in some `u ∈ 𝒰`. -/
def pairDom (S : System C ι) (r s : C) : Set (ℝ × ℝ × ℝ) :=
  {d | -1 ≤ d.1 ∧ d.1 ≤ S.β r s d.2.1 d.2.2 ∧
    ∃ u ∈ S.U, ∃ i j, i ≠ j ∧ S.cls i = r ∧ S.cls j = s ∧ u i = d.2.1 ∧ u j = d.2.2}

/-- The set `𝒟_τ(𝒮)` of a triple type `(r, s, t)`: each cosine in `[−1, β]`, the Gram determinant
`1 + 2xyz − x² − y² − z²` nonnegative, and the marks those of three distinct points of classes `r`,
`s`, `t` in some `u ∈ 𝒰`. -/
def tripleDom (S : System C ι) (r s t : C) : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
  {d | (-1 ≤ d.1.1 ∧ d.1.1 ≤ S.β r s d.2.1 d.2.2.1) ∧
      (-1 ≤ d.1.2.1 ∧ d.1.2.1 ≤ S.β r t d.2.1 d.2.2.2) ∧
    (-1 ≤ d.1.2.2 ∧ d.1.2.2 ≤ S.β s t d.2.2.1 d.2.2.2) ∧
    0 ≤ 1 + 2 * d.1.1 * d.1.2.1 * d.1.2.2 - d.1.1 ^ 2 - d.1.2.1 ^ 2 - d.1.2.2 ^ 2 ∧
    ∃ u ∈ S.U, ∃ i j l, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ S.cls i = r ∧ S.cls j = s ∧ S.cls l = t ∧
      u i = d.2.1 ∧ u j = d.2.2.1 ∧ u l = d.2.2.2}

/-- Each row's set `𝒟_τ` contains `𝒟_τ(𝒮)`. -/
def DomainsContain (S : System C ι) (P : List (PairRow C)) (T : List (TripleRow C)) : Prop :=
  (∀ ρ ∈ P, pairDom S ρ.r ρ.s ⊆ ρ.D) ∧ ∀ ρ ∈ T, tripleDom S ρ.r ρ.s ρ.t ⊆ ρ.D

/-- The hypotheses of Theorem 4.5 (b) on a certificate, none of them quantified over the solutions
of (𝒮): `IsCertificateF`, `RowIdentity`, `DomainsContain`, `RowsBounded` and `BoundNegative`. -/
def MarkedData (S : System C ι) (Υ : (ι → E4) → (ι → ℝ) → ℝ) (c : ℝ) (P : List (PairRow C))
    (T : List (TripleRow C)) : Prop :=
  IsCertificateF S Υ ∧ RowIdentity S Υ c P T ∧ DomainsContain S P T ∧ RowsBounded P T ∧
      BoundNegative c P T

/-! ## From the explicit conditions to the engine's -/

/-- `𝒟_τ(𝒮)` contains the cosines and marks of every pair or triple of type `τ` of every solution,
so that `DomainsCover` follows from `DomainsContain`. -/
theorem domainsCover_of_contain (S : System C ι) (P : List (PairRow C)) (T : List (TripleRow C))
    (h : DomainsContain S P T) : DomainsCover S P T := by
  obtain ⟨hP, hT⟩ := h
  constructor
  · intro ρ hρ x u hsol i j hij hr hs
    obtain ⟨hx, hu, hcap⟩ := hsol
    apply hP ρ hρ
    have c1 := hcap i j hij
    rw [hr, hs] at c1
    exact ⟨neg_one_le_inner (hx i) (hx j), c1, u, hu, i, j, hij, hr, hs, rfl, rfl⟩
  · intro ρ hρ x u hsol i j l hij hil hjl hr hs ht
    obtain ⟨hx, hu, hcap⟩ := hsol
    apply hT ρ hρ
    have c1 := hcap i j hij
    have c2 := hcap i l hil
    have c3 := hcap j l hjl
    rw [hr, hs] at c1
    rw [hr, ht] at c2
    rw [hs, ht] at c3
    exact ⟨⟨neg_one_le_inner (hx i) (hx j), c1⟩, ⟨neg_one_le_inner (hx i) (hx l), c2⟩,
      ⟨neg_one_le_inner (hx j) (hx l), c3⟩,
          D4Packing.TwoClass.gram3 (x i) (x j) (x l) (hx i) (hx j) (hx l),
      u, hu, i, j, l, hij, hil, hjl, hr, hs, ht, rfl, rfl, rfl⟩

/-- For a system with `MarksOK`, `𝒟_τ(𝒮)` lies in the sets `𝒟_τ` of Appendix F (`System.pairDomain`,
`System.tripleDomain`: marks in `[0, ū]` of sum at most `1`). -/
theorem pairDom_sub (S : System C ι) (hS : S.MarksOK) (r s : C) :
    pairDom S r s ⊆ S.pairDomain r s := by
  rintro ⟨d, a, b⟩ ⟨h1, h2, u, hu, i, j, hij, hr, hs, rfl, rfl⟩
  obtain ⟨hm, hsum⟩ := hS u hu
  have h2' : u i + u j ≤ 1 := by
    rw [← hsum, ← Finset.sum_pair hij]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => (hm k).1)
  exact ⟨hr ▸ hm i, hs ▸ hm j, h2', h1, h2⟩

theorem tripleDom_sub (S : System C ι) (hS : S.MarksOK) (r s t : C) :
    tripleDom S r s t ⊆ S.tripleDomain r s t := by
  rintro ⟨⟨d1, d2, d3⟩, a, b, e⟩
      ⟨c1, c2, c3, hg, u, hu, i, j, l, hij, hil, hjl, hr, hs, ht, rfl, rfl, rfl⟩
  obtain ⟨hm, hsum⟩ := hS u hu
  have h3 : u i + u j + u l ≤ 1 := by
    have e3 : ∑ k ∈ ({i, j, l} : Finset ι), u k = u i + u j + u l := by
      rw [Finset.sum_insert (by simp [hij, hil]), Finset.sum_pair hjl]; ring
    rw [← hsum, ← e3]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => (hm k).1)
  exact ⟨hr ▸ hm i, hs ▸ hm j, ht ▸ hm l, h3, c1, c2, c3, hg⟩

theorem rowForm_of_identity (S : System C ι) (hS : S.MarksOK) {Υ : (ι → E4) → (ι → ℝ) → ℝ} {c : ℝ}
    {P : List (PairRow C)} {T : List (TripleRow C)}
        (h : RowIdentity S Υ c P T) : RowForm S Υ c P T := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, fun x u hsol => h3 x u hsol.1 ⟨fun i hi => ?_, (hS u hsol.2.1).2⟩⟩
  have := (hS u hsol.2.1).1 i
  rw [hi] at this
  exact le_antisymm this.2 this.1

/-! ### The counts -/

/-- The points of class `s`, numbered. -/
noncomputable def numb (S : System C ι) (s : C) :
    Fin (Fintype.card {i // S.cls i = s}) ≃ {i // S.cls i = s} :=
  (Fintype.equivFin {i // S.cls i = s}).symm

theorem sum_class (S : System C ι) (s : C) (f : ι → ℝ) :
    ∑ i ∈ univ.filter (fun i => S.cls i = s), f i = ∑ k, f (numb S s k) := by
  rw [Finset.sum_subtype (univ.filter (fun i => S.cls i = s)) (p := fun i => S.cls i = s) (by simp)]
  exact (Equiv.sum_comp (numb S s) (fun a => f a)).symm

/-- On a solution, the points of class `s` around the pole meet the hypotheses of Lemma C.4. -/
theorem countHyp_of_sol (S : System C ι) (hS : S.MarksOK) {pole : ι} {s : C} {α0 : ℝ}
    (hP : PoleCountOK S pole s α0) {x : ι → E4} {u : ι → ℝ} (hsol : S.Sol x u) :
    D4Packing.Radial.CountHyp (x pole) (fun k => x (numb S s k)) (fun k => u (numb S s k)) α0 := by
  obtain ⟨hx, hu, hcap⟩ := hsol
  obtain ⟨hm, hsum⟩ := hS u hu
  have hcl : ∀ k, S.cls (numb S s k : ι) = s := fun k => (numb S s k).2
  refine ⟨hx pole, fun k => hx _, fun k => (hm _).1, ?_, ?_, hP.pos, ?_⟩
  · have e := sum_class S s u
    simp only at e ⊢
    rw [← e, ← hsum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun k _ _ => (hm k).1)
  · intro k l hkl
    have hne : (numb S s k : ι) ≠ numb S s l := fun h => hkl ((numb S s).injective (Subtype.ext h))
    have c1 := hcap _ _ hne
    rw [hcl k, hcl l] at c1
    have a1 := hm (numb S s k : ι)
    have a2 := hm (numb S s l : ι)
    rw [hcl k] at a1
    rw [hcl l] at a2
    exact le_trans c1 (hP.cap _ _ a1.1 a1.2 a2.1 a2.2)
  · intro k
    have hne : (numb S s k : ι) ≠ pole := fun h => hP.ne (h ▸ hcl k)
    have c1 := hcap _ _ hne
    rw [hcl k] at c1
    have a1 := hm (numb S s k : ι)
    rw [hcl k] at a1
    exact lt_of_le_of_lt c1 (hP.below _ _ a1.1 a1.2 (hm pole).1 (hm pole).2)

/-- The bound of Lemma C.4 (b) for the points of class `s` around the pole, from the hypotheses of
Lemma C.4. -/
theorem jb_bound (hT : D4Packing.Radial.TammesValues) (S : System C ι) {pole : ι} {s : C} {α0 : ℝ}
    {x : ι → E4}
    {u : ι → ℝ} (H : D4Packing.Radial.CountHyp (x pole) (fun k => x (numb S s k))
        (fun k => u (numb S s k)) α0)
    {q : ℝ} {m : ℕ} (hct : D4Packing.Radial.CountTest q m α0) :
    ∑ i ∈ univ.filter (fun i => S.cls i = s), Jb q (inner ℝ (x i) (x pole)) (u i) ≤ (m : ℝ) := by
  have H' := D4Packing.Radial.lem_counts_b _ _ hT H hct
  rw [sum_class S s]
  simp only [Jb]
  rw [Finset.sum_boole]
  convert H' using 3

/-- The bound of Lemma C.5 (a). -/
theorem jc_bound (hT : D4Packing.Radial.TammesValues) (S : System C ι) {pole : ι} {s : C} {α0 : ℝ}
    {x : ι → E4}
    {u : ι → ℝ} (H : D4Packing.Radial.CountHyp (x pole) (fun k => x (numb S s k))
        (fun k => u (numb S s k)) α0)
    {q v : ℝ} (hv : 0 < v) (h7 : D4Packing.Radial.CountTest q 7 α0)
        (h6 : D4Packing.Radial.CountTest q 6 (α0 * v)) :
    ∑ i ∈ univ.filter (fun i => S.cls i = s), Jc q v (inner ℝ (x i) (x pole)) (u i) ≤ 6 := by
  have H' := D4Packing.Radial.lem_counts_c _ _ hT H hv h7 h6
  rw [sum_class S s]
  simp only [Jc]
  rw [← Finset.sum_filter]
  convert H' using 3

/-- The bound of Lemma C.5 (b). -/
theorem jd_bound (hT : D4Packing.Radial.TammesValues) (S : System C ι) {pole : ι} {s : C} {α0 : ℝ}
    {x : ι → E4}
    {u : ι → ℝ} (H : D4Packing.Radial.CountHyp (x pole) (fun k => x (numb S s k))
        (fun k => u (numb S s k)) α0)
    {q v Lm Lp : ℝ} (hLm : 0 < Lm) (hLpm : Lp ≤ Lm) (hLp : 0 ≤ Lp) (hv : 0 < v)
    (hCh : 1 / 2 + α0 < q - v / Lm) (hhq : q - v / Lm < q)
    (h3 : (1 / 2 + α0) * (1 + 2 * (q - v / Lm) ^ 2) < 3 * (q - v / Lm) ^ 2)
    (h4 : q ≤ 2 * Lm * α0 * (1 - q ^ 2))
    (h5 : Lp * α0 * (1 - (q - v / Lm) ^ 2) ^ 2 ≤ (q - v / Lm) * (1 - (1 / 2 + α0)) * (1 - q ^ 2))
    (h7 : D4Packing.Radial.CountTest (q - v / Lm) 7 α0)
        (h6 : D4Packing.Radial.CountTest q 6 (α0 * v)) :
    ∑ i ∈ univ.filter (fun i => S.cls i = s), Jd q v Lm Lp (inner ℝ (x i) (x pole)) (u i) ≤ 6 := by
  have H' := D4Packing.Radial.lem_counts_d _ _ hT H hLm hLpm hLp hv rfl rfl hCh hhq h3 h4 h5 h7 h6
  rw [sum_class S s]
  exact H'

/-- Each term of `IsTermF` is a term of `System.IsTerm`. -/
theorem IsTermF.toIsTerm (hT : D4Packing.Radial.TammesValues) {S : System C ι} (hS : S.MarksOK)
    {t : (ι → E4) → (ι → ℝ) → ℝ} (ht : IsTermF S t) : S.IsTerm t := by
  cases ht with
  | globalRand k hk Q hQ => exact .globalRand k hk Q hQ
  | globalMean k hk Q hQ => exact .globalMean k hk Q hQ
  | globalDisc k hk Q hQ δ hδ hS3 =>
    refine .globalDisc k hk Q hQ δ hδ (fun x u hsol i j hij => ?_)
    have hm := (hS u hsol.2.1).1
    exact le_trans (hsol.2.2 i j hij) (hS3 i j hij _ _ (hm i).1 (hm i).2 (hm j).1 (hm j).2)
  | rootA r α hα k D F hF a => exact .rootA r α hα k D F hF a
  | rootB r k D F hF a => exact .rootB r k D F hF a
  | moment c b A hN => exact .moment c b A hN
  | countB pole s α0 hP c hc q m hct =>
    exact .count pole s _ _ c (fun x u hsol => jb_bound hT S (countHyp_of_sol S hS hP hsol) hct) hc
  | countC pole s α0 hP c hc q v hv h7 h6 =>
    exact .count pole s _ _ c (fun x u hsol =>
        jc_bound hT S (countHyp_of_sol S hS hP hsol) hv h7 h6) hc
  | countD pole s α0 hP c hc q v Lm Lp hLm hLpm hLp hv hCh hhq h3 h4 h5 h7 h6 =>
    exact .count pole s _ _ c (fun x u hsol =>
        jd_bound hT S (countHyp_of_sol S hS hP hsol) hLm hLpm hLp hv hCh
      hhq h3 h4 h5 h7 h6) hc

theorem coef_nonneg {S : System C ι} {pole : ι} {c : ℝ → ℝ}
    (hc : D4Packing.Engine.CountCoef S.toSysS pole c)
    {u : ι → ℝ} (hu : u ∈ S.U) : 0 ≤ c (u pole) := by
  rcases hc with ⟨c₀, h0, hc⟩ | ⟨a, b, hc, hab⟩
  · rw [hc]; exact h0
  · rw [hc]; exact hab u hu

/-- Each term of `IsTermF` is nonnegative at every configuration that meets its conditions, solution
of (𝒮) or not: unit vectors, `u ∈ 𝒰`, (C.1), and the hypotheses of Lemma C.4 around every pole of
`PoleCountOK`. -/
theorem IsTermF.nonneg_at (hT : D4Packing.Radial.TammesValues) {S : System C ι} (hS : S.MarksOK)
    {x : ι → E4}
    {u : ι → ℝ} (hx : ∀ i, ‖x i‖ = 1) (hu : u ∈ S.U) (h3 : System.S3 x)
    (hc : ∀ pole s α0, PoleCountOK S pole s α0 →
      D4Packing.Radial.CountHyp (x pole) (fun k => x (numb S s k)) (fun k => u (numb S s k)) α0)
    {t : (ι → E4) → (ι → ℝ) → ℝ} (ht : IsTermF S t) : 0 ≤ t x u := by
  obtain ⟨hm, hsum⟩ := hS u hu
  cases ht with
  | globalRand k hk Q hQ => exact (lem_global S k hk Q hQ x hx u (fun i => (hm i).1)).1
  | globalMean k hk Q hQ => exact (lem_global S k hk Q hQ x hx u (fun i => (hm i).1)).2
  | globalDisc k hk Q hQ δ hδ _ => exact lemDiscountB C ι S k hk Q hQ δ hδ x u hx h3 hm hsum
  | rootA r α hα k D F hF a =>
      exact D4Packing.Engine.lem_root_a S.cls S.h u hm x hx r k α hα D F hF a
  | rootB r k D F hF a => exact D4Packing.Engine.lem_root_b S.cls S.h u hm x hx r k D F hF a
  | moment c b A hN => exact hN u hu
  | countB pole s α0 hP c hcc q m hct =>
    exact mul_nonneg (coef_nonneg hcc hu) (sub_nonneg.mpr (jb_bound hT S (hc _ _ _ hP) hct))
  | countC pole s α0 hP c hcc q v hv h7 h6 =>
    exact mul_nonneg (coef_nonneg hcc hu) (sub_nonneg.mpr (jc_bound hT S (hc _ _ _ hP) hv h7 h6))
  | countD pole s α0 hP c hcc q v Lm Lp hLm hLpm hLp hv hCh hhq h3' h4 h5 h7 h6 =>
    exact mul_nonneg (coef_nonneg hcc hu)
        (sub_nonneg.mpr (jd_bound hT S (hc _ _ _ hP) hLm hLpm hLp hv hCh hhq
      h3' h4 h5 h7 h6))

theorem IsCertificateF.nonneg_at (hT : D4Packing.Radial.TammesValues) {S : System C ι}
    (hS : S.MarksOK) {x : ι → E4}
    {u : ι → ℝ} (hx : ∀ i, ‖x i‖ = 1) (hu : u ∈ S.U) (h3 : System.S3 x)
    (hc : ∀ pole s α0, PoleCountOK S pole s α0 →
      D4Packing.Radial.CountHyp (x pole) (fun k => x (numb S s k)) (fun k => u (numb S s k)) α0)
    {Υ : (ι → E4) → (ι → ℝ) → ℝ} (h : IsCertificateF S Υ) : 0 ≤ Υ x u := by
  obtain ⟨ts, hts, hsum⟩ := h
  rw [hsum]
  apply List.sum_nonneg
  intro a ha
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
  exact (hts t ht).nonneg_at hT hS hx hu h3 hc

theorem IsCertificateF.toIsCertificate (hT : D4Packing.Radial.TammesValues) {S : System C ι}
    (hS : S.MarksOK)
    {Υ : (ι → E4) → (ι → ℝ) → ℝ} (h : IsCertificateF S Υ) : S.IsCertificate Υ := by
  obtain ⟨ts, hts, hsum⟩ := h
  exact ⟨ts, fun t ht => (hts t ht).toIsTerm hT hS, hsum⟩

/-- `MarkedData` implies the hypotheses `MarkedConditions` of Theorem 4.5 (b). -/
theorem MarkedData.toCheck (hT : D4Packing.Radial.TammesValues) {S : System C ι} (hS : S.MarksOK)
    {Υ : (ι → E4) → (ι → ℝ) → ℝ} {c : ℝ} {P : List (PairRow C)} {T : List (TripleRow C)}
    (h : MarkedData S Υ c P T) : MarkedConditions S Υ c P T :=
  ⟨h.1.toIsCertificate hT hS, rowForm_of_identity S hS h.2.1, domainsCover_of_contain S P T h.2.2.1,
      h.2.2.2.1,
    h.2.2.2.2⟩

/-- **Theorem 4.5 (b)** with the hypotheses `MarkedData`: a certificate that meets them excludes
(𝒮). -/
theorem markedData_sound (hT : D4Packing.Radial.TammesValues) {S : System C ι} (hS : S.MarksOK)
    {Υ : (ι → E4) → (ι → ℝ) → ℝ} {c : ℝ} {P : List (PairRow C)} {T : List (TripleRow C)}
    (h : MarkedData S Υ c P T) : ¬ ∃ x u, S.Sol x u :=
  marked_exclusion S hS Υ c P T (h.toCheck hT hS)

end D4Packing.MarkedExplicit
