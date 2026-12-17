/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Marked.TwoClass.SmallForms
import D4Packing.Marked.Defs
import D4Packing.Marked.Conditions

/-!
# Lemma 4.3 and Theorem 4.5 (b), with Lemma C.1 (b) as a hypothesis

Lemma 4.3 (`lem_global`); every term of a certificate is nonnegative on every solution of (𝒮), by
Lemmas 4.3, 4.4, C.1 (b) and C.3; and Theorem 4.5 (b) (`marked_exclusion_of`), with Lemma C.1 (b) as
the hypothesis `LemDiscountB` (proved in `Discount.lean`, and discharged in `Final.lean`). Also the
sets `𝒟_τ` of Appendix F for the caps of (𝒮) (`System.pairDomain`, `System.tripleDomain`) and the
proof that they contain the cosines and marks of every solution (`domains_cover`).
-/

namespace D4Packing.Marked

open Finset Matrix D4Packing.PackingBounds
open scoped Classical

variable {C ι : Type} [Fintype C] [Fintype ι]

theorem single_form {L : Type} [Fintype L] (Q : Matrix L L ℝ) (a b : L) :
    (Pi.single a (1 : ℝ)) ⬝ᵥ Q *ᵥ (Pi.single b (1 : ℝ)) = Q a b := by
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- **Lemma 4.3.** Let `k ≥ 1` and let `Q` be a positive semidefinite matrix indexed by the labels.
For marks `u_i ≥ 0` put `p_i = (1 − u_i) e_{r_i} + u_i e_{r_i′}`, and for a point `M` of a class
with `ū_r > 0` let `ℓ^M_i` be the label `r_i′` if `i = M` and `r_i` otherwise. Then the random and
the mean form `G_k^rand = Σ_M u_M Σ_{i,j} Q[ℓ^M_i, ℓ^M_j] Z_k(x_ij)` and
`G_k^mean = Σ_{i,j} p_iᵗ Q p_j Z_k(x_ij)` are nonnegative, the inner sums running over all ordered
pairs, `i = j` included. (The forms are `System.Grand` and `System.Gmean`.) -/
theorem lem_global (S : System C ι) (k : ℕ) (hk : 1 ≤ k) (Q : Matrix S.Lab S.Lab ℝ)
    (hQ : Q.PosSemidef) (x : ι → E4) (hx : ∀ i, ‖x i‖ = 1) (u : ι → ℝ) (hu : ∀ i, 0 ≤ u i) :
    0 ≤ S.Grand k Q x u ∧ 0 ≤ S.Gmean k Q x u := by
  constructor
  · unfold System.Grand
    apply Finset.sum_nonneg
    intro M _
    by_cases hM : 0 < S.h (S.cls M)
    · rw [dite_eq_left hM]
      apply mul_nonneg (hu M)
      have := D4Packing.Engine.lem_positivity_a x hx Q hQ
          (fun i => Pi.single (S.lab M hM i) (1 : ℝ)) k hk
      simpa only [single_form] using this
    · rw [dite_eq_right hM]
  · exact D4Packing.Engine.lem_positivity_a x hx Q hQ (S.pvec u) k hk

/-- The step of the proof of Theorem 4.5 (b) that each term of a certificate is nonnegative on every
solution of (𝒮), by Lemmas 4.3, C.1, 4.4 and C.3 and as mark moments are nonnegative on `𝒰`. -/
theorem System.IsTerm.nonneg (hdisc : LemDiscountB) {S : System C ι} (hS : S.MarksOK)
    {t : (ι → E4) → (ι → ℝ) → ℝ} (ht : S.IsTerm t) {x : ι → E4} {u : ι → ℝ} (hsol : S.Sol x u) :
    0 ≤ t x u := by
  have hx := hsol.1
  have hm := hS u hsol.2.1
  cases ht with
  | globalRand k hk Q hQ => exact (lem_global S k hk Q hQ x hx u (fun i => (hm.1 i).1)).1
  | globalMean k hk Q hQ => exact (lem_global S k hk Q hQ x hx u (fun i => (hm.1 i).1)).2
  | globalDisc k hk Q hQ δ hδ hS3 =>
    exact hdisc C ι S k hk Q hQ δ hδ x u hx (hS3 x u hsol) hm.1 hm.2
  | rootA r α hα k D F hF a =>
      exact D4Packing.Engine.lem_root_a S.cls S.h u hm.1 x hx r k α hα D F hF a
  | rootB r k D F hF a => exact D4Packing.Engine.lem_root_b S.cls S.h u hm.1 x hx r k D F hF a
  | moment c b A hN => exact hN u hsol.2.1
  | count pole s Jbar J c hJ hc =>
      exact D4Packing.Engine.lem_poleterms S.toSysS pole s Jbar J hJ c hc x u hsol

/-- A certificate is nonnegative on every solution of (𝒮). -/
theorem System.IsCertificate.nonneg (hdisc : LemDiscountB) {S : System C ι} (hS : S.MarksOK)
    {Υ : (ι → E4) → (ι → ℝ) → ℝ} (hΥ : S.IsCertificate Υ) {x : ι → E4} {u : ι → ℝ}
        (hsol : S.Sol x u) :
    0 ≤ Υ x u := by
  obtain ⟨ts, hts, hsum⟩ := hΥ
  rw [hsum]
  apply List.sum_nonneg
  intro a ha
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
  exact (hts t ht).nonneg hdisc hS hsol

theorem mean_le {α : Type} (s : Finset α) (f : α → ℝ) (L : ℝ) (hs : s.Nonempty)
    (h : ∀ p ∈ s, f p ≤ L) :
    (∑ p ∈ s, f p) / s.card ≤ L := by
  have hc : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  rw [div_le_iff₀ hc]
  have := Finset.sum_le_card_nsmul s f L h
  rw [nsmul_eq_mul] at this
  linarith

/-- Theorem 4.5 (b) with Lemma C.1 (b) as a hypothesis, and with only the conditions on the data of
(𝒮) that its proof uses (`MarksOK`). -/
theorem marked_exclusion_of (hdisc : LemDiscountB) (S : System C ι) (hS : S.MarksOK)
    (Υ : (ι → E4) → (ι → ℝ) → ℝ) (c : ℝ) (P : List (PairRow C)) (T : List (TripleRow C))
    (hcheck : MarkedConditions S Υ c P T) : ¬ ∃ x u, S.Sol x u := by
  rintro ⟨x, u, hsol⟩
  obtain ⟨hΥ, ⟨hoccP, hoccT, hident⟩, ⟨hDP, hDT⟩, ⟨hRP, hRT⟩, hneg⟩ := hcheck
  have h0 := hΥ.nonneg hdisc hS hsol
  rw [hident x u hsol] at h0
  have hP : (P.map fun ρ => S.pairMean ρ x u).sum ≤ (P.map fun ρ => ρ.L).sum := by
    apply List.sum_le_sum
    intro ρ hρ
    apply mean_le _ _ _ (hoccP ρ hρ)
    intro p hp
    obtain ⟨_, hne, hr, hs⟩ := Finset.mem_filter.1 hp
    exact hRP ρ hρ _ (hDP ρ hρ x u hsol p.1 p.2 hne hr hs)
  have hT : (T.map fun ρ => S.tripleMean ρ x u).sum ≤ (T.map fun ρ => ρ.L).sum := by
    apply List.sum_le_sum
    intro ρ hρ
    apply mean_le _ _ _ (hoccT ρ hρ)
    intro p hp
    obtain ⟨_, h12, h13, h23, hr, hs, ht⟩ := Finset.mem_filter.1 hp
    exact hRT ρ hρ _ (hDT ρ hρ x u hsol p.1 p.2.1 p.2.2 h12 h13 h23 hr hs ht)
  unfold BoundNegative at hneg
  linarith

/-! ## The sets `𝒟_τ` of Appendix F -/

/-- The set `𝒟_τ` of Appendix F for a pair of type `(r, s)`: marks in `[0, ū_r] × [0, ū_s]` of sum
at most `1`, and the cosine in `[−1, β_rs(u, v)]`. -/
def System.pairDomain (S : System C ι) (r s : C) : Set (ℝ × ℝ × ℝ) :=
  {d | (0 ≤ d.2.1 ∧ d.2.1 ≤ S.h r) ∧ (0 ≤ d.2.2 ∧ d.2.2 ≤ S.h s) ∧ d.2.1 + d.2.2 ≤ 1 ∧
    -1 ≤ d.1 ∧ d.1 ≤ S.β r s d.2.1 d.2.2}

/-- The set `𝒟_τ` of Appendix F for a triple of type `(r, s, t)`: marks in their intervals `[0, ū]`
of sum at most `1`, each cosine in `[−1, β]`, and the Gram determinant `1 + 2xyz − x² − y² − z²`
nonnegative. -/
def System.tripleDomain (S : System C ι) (r s t : C) : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
  {d | (0 ≤ d.2.1 ∧ d.2.1 ≤ S.h r) ∧ (0 ≤ d.2.2.1 ∧ d.2.2.1 ≤ S.h s) ∧
      (0 ≤ d.2.2.2 ∧ d.2.2.2 ≤ S.h t) ∧
    d.2.1 + d.2.2.1 + d.2.2.2 ≤ 1 ∧
    (-1 ≤ d.1.1 ∧ d.1.1 ≤ S.β r s d.2.1 d.2.2.1) ∧
        (-1 ≤ d.1.2.1 ∧ d.1.2.1 ≤ S.β r t d.2.1 d.2.2.2) ∧
    (-1 ≤ d.1.2.2 ∧ d.1.2.2 ≤ S.β s t d.2.2.1 d.2.2.2) ∧
    0 ≤ 1 + 2 * d.1.1 * d.1.2.1 * d.1.2.2 - d.1.1 ^ 2 - d.1.2.1 ^ 2 - d.1.2.2 ^ 2}

theorem neg_one_le_inner {a b : E4} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) : -1 ≤ inner ℝ a b := by
  have := neg_le_of_abs_le (abs_real_inner_le_norm a b)
  rw [ha, hb] at this
  linarith

omit [Fintype C] in
/-- The sets `𝒟_τ` of Appendix F (for marks without lower bounds) contain the cosines and marks of
every pair or triple of type `τ` of every solution of (𝒮). -/
theorem domains_cover (S : System C ι) (hS : S.MarksOK) (P : List (PairRow C))
    (T : List (TripleRow C))
    (hP : ∀ ρ ∈ P, S.pairDomain ρ.r ρ.s ⊆ ρ.D) (hT : ∀ ρ ∈ T, S.tripleDomain ρ.r ρ.s ρ.t ⊆ ρ.D) :
    DomainsCover S P T := by
  constructor
  · intro ρ hρ x u hsol i j hij hr hs
    obtain ⟨hx, hu, hcap⟩ := hsol
    obtain ⟨hm, hsum⟩ := hS u hu
    apply hP ρ hρ
    have h2 : u i + u j ≤ 1 := by
      rw [← hsum, ← Finset.sum_pair hij]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => (hm k).1)
    refine ⟨hr ▸ hm i, hs ▸ hm j, h2, neg_one_le_inner (hx i) (hx j), ?_⟩
    have := hcap i j hij
    rw [hr, hs] at this
    exact this
  · intro ρ hρ x u hsol i j l hij hil hjl hr hs ht
    obtain ⟨hx, hu, hcap⟩ := hsol
    obtain ⟨hm, hsum⟩ := hS u hu
    apply hT ρ hρ
    have h3 : u i + u j + u l ≤ 1 := by
      have e : ∑ k ∈ ({i, j, l} : Finset ι), u k = u i + u j + u l := by
        rw [Finset.sum_insert (by simp [hij, hil]), Finset.sum_pair hjl]; ring
      rw [← hsum, ← e]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => (hm k).1)
    have c1 := hcap i j hij
    have c2 := hcap i l hil
    have c3 := hcap j l hjl
    rw [hr, hs] at c1
    rw [hr, ht] at c2
    rw [hs, ht] at c3
    exact ⟨hr ▸ hm i, hs ▸ hm j, ht ▸ hm l, h3, ⟨neg_one_le_inner (hx i) (hx j), c1⟩,
      ⟨neg_one_le_inner (hx i) (hx l), c2⟩, ⟨neg_one_le_inner (hx j) (hx l), c3⟩,
      D4Packing.TwoClass.gram3 (x i) (x j) (x l) (hx i) (hx j) (hx l)⟩

end D4Packing.Marked
