/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib
import D4Packing.Marked.Explicit

/-!
# Counts with a bound on the mark sum (the last assertion of Lemma C.5)

`MarkedData2` is `MarkedData` with two further kinds of count, from the last assertion of Lemma C.5:
the counts of Lemma C.4 (b) and Lemma C.5 (a) when the marks of class `s` have sum at most `S` on
`𝒰`. The slices `2.430 ≤ q ≤ 2.440` and `2.440 ≤ q ≤ 2.445` of Table 4 use them (Section E.2).
`MarkedData.toData2` embeds `MarkedData`, and `MarkedData2.toCheck`, `markedData2_sound` and
`IsCertificateF2.nonneg_at` are the results of `Explicit.lean` for the larger class.
-/

namespace D4Packing.MarkedExplicit

open Finset D4Packing.PackingBounds D4Packing.Marked
open scoped Classical

variable {C ι : Type} [Fintype C] [Fintype ι]

/-- The terms of `IsTermF` and the counts of the last assertion of Lemma C.5 (for the count of Lemma
C.5 (a), only the test with `m' = 7` uses `S`). -/
inductive IsTermF2 (S : System C ι) : ((ι → E4) → (ι → ℝ) → ℝ) → Prop
  /-- A term of `IsTermF`. -/
  | base {t : (ι → E4) → (ι → ℝ) → ℝ} (h : IsTermF S t) : IsTermF2 S t
  /-- (L) with Lemma C.4 (b) and the mark sum `Σ_{r_i = s} u_i ≤ S` on `𝒰`: `(q', m', α₀S)` passes
the count test, `J = [x > q']` and `J̄ = m'`. -/
  | countBS (pole : ι) (s : C) (α0 : ℝ) (hP : PoleCountOK S pole s α0) (c : ℝ → ℝ)
      (hc : D4Packing.Engine.CountCoef S.toSysS pole c) (q : ℝ) (m : ℕ) (Sb : ℝ) (hS0 : 0 < Sb)
          (hS1 : Sb ≤ 1)
      (hsum : ∀ u ∈ S.U, ∑ i ∈ univ.filter (fun i => S.cls i = s), u i ≤ Sb)
      (hct : D4Packing.Radial.CountTest q m (α0 * Sb)) : IsTermF2 S
          (S.Count pole s (m : ℝ) (Jb q) c)
  /-- (L) with Lemma C.5 (a) and the mark sum `Σ_{r_i = s} u_i ≤ S` on `𝒰`: `(q', 7, α₀S)` and
`(q', 6, α₀v')` pass the count test, `J = [x > q'](1 − u/v')₊` and `J̄ = 6`. -/
  | countCS (pole : ι) (s : C) (α0 : ℝ) (hP : PoleCountOK S pole s α0) (c : ℝ → ℝ)
      (hc : D4Packing.Engine.CountCoef S.toSysS pole c) (q v Sb : ℝ) (hS0 : 0 < Sb) (hS1 : Sb ≤ 1)
      (hsum : ∀ u ∈ S.U, ∑ i ∈ univ.filter (fun i => S.cls i = s), u i ≤ Sb)
      (hv : 0 < v) (h7 : D4Packing.Radial.CountTest q 7 (α0 * Sb))
          (h6 : D4Packing.Radial.CountTest q 6 (α0 * v)) :
      IsTermF2 S (S.Count pole s 6 (Jc q v) c)

/-- A certificate for (𝒮) whose terms are those of `IsTermF2`. -/
def IsCertificateF2 (S : System C ι) (Υ : (ι → E4) → (ι → ℝ) → ℝ) : Prop :=
  ∃ ts : List ((ι → E4) → (ι → ℝ) → ℝ), (∀ t ∈ ts, IsTermF2 S t) ∧ ∀ x u,
      Υ x u = (ts.map fun t => t x u).sum

/-- `MarkedData` with the terms of `IsTermF2`. -/
def MarkedData2 (S : System C ι) (Υ : (ι → E4) → (ι → ℝ) → ℝ) (c : ℝ) (P : List (PairRow C))
    (T : List (TripleRow C)) : Prop :=
  IsCertificateF2 S Υ ∧ RowIdentity S Υ c P T ∧ DomainsContain S P T ∧ RowsBounded P T ∧
      BoundNegative c P T

theorem MarkedData.toData2 {S : System C ι} {Υ : (ι → E4) → (ι → ℝ) → ℝ} {c : ℝ}
    {P : List (PairRow C)}
    {T : List (TripleRow C)} (h : MarkedData S Υ c P T) : MarkedData2 S Υ c P T := by
  obtain ⟨⟨ts, hts, hsum⟩, h2⟩ := h
  exact ⟨⟨ts, fun t ht => .base (hts t ht), hsum⟩, h2⟩

/-- The bound of Lemma C.4 (b) under `Σ u_i ≤ S`, from the last assertion of Lemma C.5. -/
theorem jbS_bound (hT : D4Packing.Radial.TammesValues) (S : System C ι) {pole : ι} {s : C} {α0 : ℝ}
    {x : ι → E4}
    {u : ι → ℝ} (H : D4Packing.Radial.CountHyp (x pole) (fun k => x (numb S s k))
        (fun k => u (numb S s k)) α0)
    {Sb : ℝ} (hS0 : 0 < Sb) (hS1 : Sb ≤ 1)
        (huS : ∑ i ∈ univ.filter (fun i => S.cls i = s), u i ≤ Sb)
    {q : ℝ} {m : ℕ} (hct : D4Packing.Radial.CountTest q m (α0 * Sb)) :
    ∑ i ∈ univ.filter (fun i => S.cls i = s), Jb q (inner ℝ (x i) (x pole)) (u i) ≤ (m : ℝ) := by
  have hu' : ∑ k, (fun k => u (numb S s k)) k ≤ Sb := by
    have e := sum_class S s u
    simp only at e ⊢
    rw [← e]; exact huS
  have H' := D4Packing.Radial.lem_counts_last_b _ _ hT H hS0 hS1 hu' hct
  rw [sum_class S s]
  simp only [Jb]
  rw [Finset.sum_boole]
  convert H' using 3

/-- The bound of Lemma C.5 (a) under `Σ u_i ≤ S`, from the last assertion of Lemma C.5. -/
theorem jcS_bound (hT : D4Packing.Radial.TammesValues) (S : System C ι) {pole : ι} {s : C} {α0 : ℝ}
    {x : ι → E4}
    {u : ι → ℝ} (H : D4Packing.Radial.CountHyp (x pole) (fun k => x (numb S s k))
        (fun k => u (numb S s k)) α0)
    {Sb : ℝ} (hS0 : 0 < Sb) (hS1 : Sb ≤ 1)
        (huS : ∑ i ∈ univ.filter (fun i => S.cls i = s), u i ≤ Sb)
    {q v : ℝ} (hv : 0 < v) (h7 : D4Packing.Radial.CountTest q 7 (α0 * Sb))
        (h6 : D4Packing.Radial.CountTest q 6 (α0 * v)) :
    ∑ i ∈ univ.filter (fun i => S.cls i = s), Jc q v (inner ℝ (x i) (x pole)) (u i) ≤ 6 := by
  rw [sum_class S s] at huS ⊢
  simp only [Jc]
  rw [← Finset.sum_filter]
  exact D4Packing.Radial.lem_counts_last_c _ _ hT H hS0 hS1 huS hv h7 h6

theorem IsTermF2.toIsTerm (hT : D4Packing.Radial.TammesValues) {S : System C ι} (hS : S.MarksOK)
    {t : (ι → E4) → (ι → ℝ) → ℝ} (ht : IsTermF2 S t) : S.IsTerm t := by
  cases ht with
  | base h => exact h.toIsTerm hT hS
  | countBS pole s α0 hP c hc q m Sb hS0 hS1 hsum hct =>
    exact .count pole s _ _ c (fun x u hsol =>
      jbS_bound hT S (countHyp_of_sol S hS hP hsol) hS0 hS1 (hsum u hsol.2.1) hct) hc
  | countCS pole s α0 hP c hc q v Sb hS0 hS1 hsum hv h7 h6 =>
    exact .count pole s 6 (Jc q v) c (fun x u hsol =>
      jcS_bound hT S (countHyp_of_sol S hS hP hsol) hS0 hS1 (hsum u hsol.2.1) hv h7 h6) hc

/-- `MarkedData2` implies the hypotheses `MarkedConditions` of Theorem 4.5 (b). -/
theorem MarkedData2.toCheck (hT : D4Packing.Radial.TammesValues) {S : System C ι} (hS : S.MarksOK)
    {Υ : (ι → E4) → (ι → ℝ) → ℝ} {c : ℝ} {P : List (PairRow C)} {T : List (TripleRow C)}
    (h : MarkedData2 S Υ c P T) : MarkedConditions S Υ c P T := by
  obtain ⟨⟨ts, hts, hsum⟩, h2, h3, h4, h5⟩ := h
  exact ⟨⟨ts, fun t ht => (hts t ht).toIsTerm hT hS, hsum⟩, rowForm_of_identity S hS h2,
    domainsCover_of_contain S P T h3, h4, h5⟩

/-- **Theorem 4.5 (b)** with the hypotheses `MarkedData2`: a certificate that meets them excludes
(𝒮). -/
theorem markedData2_sound (hT : D4Packing.Radial.TammesValues) {S : System C ι} (hS : S.MarksOK)
    {Υ : (ι → E4) → (ι → ℝ) → ℝ} {c : ℝ} {P : List (PairRow C)} {T : List (TripleRow C)}
    (h : MarkedData2 S Υ c P T) : ¬ ∃ x u, S.Sol x u :=
  marked_exclusion S hS Υ c P T (h.toCheck hT hS)

/-- Each term of `IsTermF2` is nonnegative at every configuration that meets its conditions,
solution of (𝒮) or not. -/
theorem IsTermF2.nonneg_at (hT : D4Packing.Radial.TammesValues) {S : System C ι} (hS : S.MarksOK)
    {x : ι → E4}
    {u : ι → ℝ} (hx : ∀ i, ‖x i‖ = 1) (hu : u ∈ S.U) (h3 : System.S3 x)
    (hc : ∀ pole s α0, PoleCountOK S pole s α0 →
      D4Packing.Radial.CountHyp (x pole) (fun k => x (numb S s k)) (fun k => u (numb S s k)) α0)
    {t : (ι → E4) → (ι → ℝ) → ℝ} (ht : IsTermF2 S t) : 0 ≤ t x u := by
  cases ht with
  | base h => exact h.nonneg_at hT hS hx hu h3 hc
  | countBS pole s α0 hP c hcc q m Sb hS0 hS1 hsum hct =>
    exact mul_nonneg (coef_nonneg hcc hu)
      (sub_nonneg.mpr (jbS_bound hT S (hc _ _ _ hP) hS0 hS1 (hsum u hu) hct))
  | countCS pole s α0 hP c hcc q v Sb hS0 hS1 hsum hv h7 h6 =>
    exact mul_nonneg (coef_nonneg hcc hu)
      (sub_nonneg.mpr (jcS_bound hT S (hc _ _ _ hP) hS0 hS1 (hsum u hu) hv h7 h6))

theorem IsCertificateF2.nonneg_at (hT : D4Packing.Radial.TammesValues) {S : System C ι}
    (hS : S.MarksOK) {x : ι → E4}
    {u : ι → ℝ} (hx : ∀ i, ‖x i‖ = 1) (hu : u ∈ S.U) (h3 : System.S3 x)
    (hc : ∀ pole s α0, PoleCountOK S pole s α0 →
      D4Packing.Radial.CountHyp (x pole) (fun k => x (numb S s k)) (fun k => u (numb S s k)) α0)
    {Υ : (ι → E4) → (ι → ℝ) → ℝ} (h : IsCertificateF2 S Υ) : 0 ≤ Υ x u := by
  obtain ⟨ts, hts, hsum⟩ := h
  rw [hsum]
  apply List.sum_nonneg
  intro a ha
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
  exact (hts t ht).nonneg_at hT hS hx hu h3 hc

end D4Packing.MarkedExplicit
