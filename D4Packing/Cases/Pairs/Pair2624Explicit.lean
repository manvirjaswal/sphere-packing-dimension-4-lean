/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Cases.Pairs.ExplicitCertificates
import D4Packing.Marked.ExplicitSlices

/-!
# The pair (26,24) with certificates in explicit form

The floors: for a slice of Table 4 the system has the mark set `𝒰_{ℓ₀,ℓ}` (`Ufl`), and the floors
cut the sets `𝒟_τ` of Theorem 4.5 as in Section E.2: each outer mark in a pair or triple is at least
`ℓ₀`; if both outer points are in it, the larger of their marks is at least `ℓ`; if exactly one is,
either its mark is at least `ℓ` and the marks add up to at most `1 − ℓ₀`, or they add up to at most
`1 − ℓ`; if neither is, they add up to at most `1 − ℓ₀ − ℓ` (`pairFloor`, `tripleFloor`,
`domainsContain_floor`). Rows 12 and 13 of Table 4 use the counts of Lemma C.4 (b) and Lemma C.5 (a)
under the bound `Σ_{inner} u_i ≤ 1 − ℓ₀ − ℓ` (`ufl_inner_sum`), through `MarkedData2`;
`thm_cases_doneF2` is `thm_cases_doneF` with `Cert2624F2` in place of `Cert2624F`.
-/

namespace D4Packing.CasePairsData

open D4Packing.PackingBounds Real Finset D4Packing.Cases D4Packing.CasePairs
open scoped Classical


theorem bentSys_marksOK (h : Fin 2 → ℝ) (ℓ0 ℓ : ℝ) (b w γ : Fin 2 → Fin 2 → ℝ) :
    (bentSys h ℓ0 ℓ b w γ).MarksOK := fun _ hu => hu.1

theorem cls26_one_iff (i : Fin 26) : cls26 i = 1 ↔ i = i24 ∨ i = i25 := by
  by_cases hv : i.val < 24
  · rw [cls26_lt hv]
    constructor
    · intro h; exact absurd h (by decide)
    · rintro (rfl | rfl) <;> simp [i24, i25] at hv
  · rw [cls26_ge (by omega)]
    simp only [true_iff]
    have := i.isLt
    rcases (show i.val = 24 ∨ i.val = 25 by omega) with h | h
    · left; exact Fin.ext h
    · right; exact Fin.ext h

theorem zero_ne_one2 : (0 : Fin 2) ≠ 1 := by decide

section floors

variable {h : Fin 2 → ℝ} {ℓ0 ℓ : ℝ} {u : Fin 26 → ℝ}

theorem ufl_sub (hu : u ∈ Ufl h ℓ0 ℓ) (X : Finset (Fin 26)) : ∑ i ∈ X, u i ≤ 1 := by
  rw [← hu.1.2]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => (hu.1.1 k).1)

theorem ufl_floor (hu : u ∈ Ufl h ℓ0 ℓ) {p : Fin 26} (hp : cls26 p = 1) : ℓ0 ≤ u p := by
  rcases (cls26_one_iff p).1 hp with rfl | rfl
  · exact le_trans hu.2.1 (min_le_left _ _)
  · exact le_trans hu.2.1 (min_le_right _ _)

theorem ufl_two (hu : u ∈ Ufl h ℓ0 ℓ) {p q : Fin 26} (hpq : p ≠ q) (hp : cls26 p = 1)
    (hq : cls26 q = 1) :
    ℓ ≤ max (u p) (u q) := by
  rcases (cls26_one_iff p).1 hp with rfl | rfl <;> rcases (cls26_one_iff q).1 hq with rfl | rfl
  · exact absurd rfl hpq
  · exact hu.2.2
  · rw [max_comm]; exact hu.2.2
  · exact absurd rfl hpq

theorem ufl_one (hu : u ∈ Ufl h ℓ0 ℓ) (A : Finset (Fin 26)) {p : Fin 26} (hp : cls26 p = 1)
    (hA : ∀ q ∈ A, q ≠ p → cls26 q = 0) :
    (ℓ ≤ u p ∧ ∑ i ∈ A, u i ≤ 1 - ℓ0) ∨ ∑ i ∈ A, u i ≤ 1 - ℓ := by
  obtain ⟨o, hop, ho⟩ : ∃ o, o ≠ p ∧ cls26 o = 1 := by
    rcases (cls26_one_iff p).1 hp with rfl | rfl
    · exact ⟨i25, by decide, cls26_25⟩
    · exact ⟨i24, by decide, cls26_24⟩
  have hoA : o ∉ A := fun hm => zero_ne_one2 ((hA o hm hop).symm.trans ho)
  have hs : ∑ i ∈ A, u i + u o ≤ 1 := by
    have := ufl_sub hu (insert o A)
    rwa [Finset.sum_insert hoA, add_comm] at this
  have hl0 := ufl_floor hu ho
  have hmx := ufl_two hu (Ne.symm hop) hp ho
  by_cases hl : ℓ ≤ u p
  · left; exact ⟨hl, by linarith⟩
  · right
    have : ℓ ≤ u o := by
      rcases le_max_iff.1 hmx with h' | h'
      · exact absurd h' hl
      · exact h'
    linarith

theorem ufl_none (hu : u ∈ Ufl h ℓ0 ℓ) (A : Finset (Fin 26)) (hA : ∀ q ∈ A, cls26 q = 0) :
    ∑ i ∈ A, u i ≤ 1 - ℓ0 - ℓ := by
  have h24 : i24 ∉ A := fun hm => zero_ne_one2 ((hA _ hm).symm.trans cls26_24)
  have h25 : i25 ∉ A := fun hm => zero_ne_one2 ((hA _ hm).symm.trans cls26_25)
  have hne : i24 ∉ insert i25 A := fun hm =>
    (Finset.mem_insert.1 hm).elim (fun e => absurd e (by decide)) h24
  have hs := ufl_sub hu (insert i24 (insert i25 A))
  rw [Finset.sum_insert hne, Finset.sum_insert h25] at hs
  have hmm : min (u i24) (u i25) + max (u i24) (u i25) = u i24 + u i25 := min_add_max _ _
  linarith [hu.2.1, hu.2.2]

/-- The bound `Σ_{inner} u_i ≤ 1 − ℓ₀ − ℓ` on `𝒰_{ℓ₀,ℓ}`, the bound on the mark sum of the counts of
Table 4. -/
theorem ufl_inner_sum (hu : u ∈ Ufl h ℓ0 ℓ) :
    ∑ i ∈ univ.filter (fun i => cls26 i = 0), u i ≤ 1 - ℓ0 - ℓ :=
  ufl_none hu _ (fun _ hq => (Finset.mem_filter.1 hq).2)

end floors

/-- The conditions of the floors on the marks `(a, b)` of a pair of classes `(r, s)`, class `1`
being outer. -/
def pairFloor (ℓ0 ℓ : ℝ) (r s : Fin 2) (a b : ℝ) : Prop :=
  (r = 1 → ℓ0 ≤ a) ∧ (s = 1 → ℓ0 ≤ b) ∧ (r = 1 → s = 1 → ℓ ≤ max a b) ∧
  (r = 1 → s = 0 → (ℓ ≤ a ∧ a + b ≤ 1 - ℓ0) ∨ a + b ≤ 1 - ℓ) ∧
  (r = 0 → s = 1 → (ℓ ≤ b ∧ a + b ≤ 1 - ℓ0) ∨ a + b ≤ 1 - ℓ) ∧
  (r = 0 → s = 0 → a + b ≤ 1 - ℓ0 - ℓ)

/-- The conditions of the floors on the marks `(a, b, c)` of a triple of classes `(r, s, t)`. -/
def tripleFloor (ℓ0 ℓ : ℝ) (r s t : Fin 2) (a b c : ℝ) : Prop :=
  (r = 1 → ℓ0 ≤ a) ∧ (s = 1 → ℓ0 ≤ b) ∧ (t = 1 → ℓ0 ≤ c) ∧
  (r = 1 → s = 1 → ℓ ≤ max a b) ∧ (r = 1 → t = 1 → ℓ ≤ max a c) ∧ (s = 1 → t = 1 → ℓ ≤ max b c) ∧
  (r = 1 → s = 0 → t = 0 → (ℓ ≤ a ∧ a + b + c ≤ 1 - ℓ0) ∨ a + b + c ≤ 1 - ℓ) ∧
  (r = 0 → s = 1 → t = 0 → (ℓ ≤ b ∧ a + b + c ≤ 1 - ℓ0) ∨ a + b + c ≤ 1 - ℓ) ∧
  (r = 0 → s = 0 → t = 1 → (ℓ ≤ c ∧ a + b + c ≤ 1 - ℓ0) ∨ a + b + c ≤ 1 - ℓ) ∧
  (r = 0 → s = 0 → t = 0 → a + b + c ≤ 1 - ℓ0 - ℓ)

theorem pairDom_floor {h : Fin 2 → ℝ} {ℓ0 ℓ : ℝ} {b w γ : Fin 2 → Fin 2 → ℝ} {r s : Fin 2}
    {d : ℝ × ℝ × ℝ} (hd : d ∈ D4Packing.MarkedExplicit.pairDom (bentSys h ℓ0 ℓ b w γ) r s) :
    pairFloor ℓ0 ℓ r s d.2.1 d.2.2 := by
  obtain ⟨-, -, u, hu, i, j, hij, hr, hs, ha, hb⟩ := hd
  change u ∈ Ufl h ℓ0 ℓ at hu
  change cls26 i = r at hr
  change cls26 j = s at hs
  rw [← ha, ← hb]
  have e2 : ∑ k ∈ ({i, j} : Finset (Fin 26)), u k = u i + u j := Finset.sum_pair hij
  refine ⟨fun h1 => ufl_floor hu (hr.trans h1), fun h1 => ufl_floor hu (hs.trans h1),
    fun h1 h2 => ufl_two hu hij (hr.trans h1) (hs.trans h2), fun h1 h2 => ?_, fun h1 h2 => ?_,
        fun h1 h2 => ?_⟩
  · rw [← e2]
    refine ufl_one hu {i, j} (hr.trans h1) (fun q hq hqi => ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact absurd rfl hqi
    · exact hs.trans h2
  · rw [← e2]
    refine ufl_one hu {i, j} (hs.trans h2) (fun q hq hqj => ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact hr.trans h1
    · exact absurd rfl hqj
  · rw [← e2]
    refine ufl_none hu {i, j} (fun q hq => ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact hr.trans h1
    · exact hs.trans h2

theorem tripleDom_floor {h : Fin 2 → ℝ} {ℓ0 ℓ : ℝ} {b w γ : Fin 2 → Fin 2 → ℝ} {r s t : Fin 2}
    {d : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
        (hd : d ∈ D4Packing.MarkedExplicit.tripleDom (bentSys h ℓ0 ℓ b w γ) r s t) :
    tripleFloor ℓ0 ℓ r s t d.2.1 d.2.2.1 d.2.2.2 := by
  obtain ⟨-, -, -, -, u, hu, i, j, l, hij, hil, hjl, hr, hs, ht, ha, hb, hc⟩ := hd
  change u ∈ Ufl h ℓ0 ℓ at hu
  change cls26 i = r at hr
  change cls26 j = s at hs
  change cls26 l = t at ht
  rw [← ha, ← hb, ← hc]
  have e3 : ∑ k ∈ ({i, j, l} : Finset (Fin 26)), u k = u i + u j + u l := by
    rw [Finset.sum_insert (by simp [hij, hil]), Finset.sum_pair hjl]; ring
  have mem : ∀ q, q ∈ ({i, j, l} : Finset (Fin 26)) → q = i ∨ q = j ∨ q = l := by
    intro q hq; simpa only [Finset.mem_insert, Finset.mem_singleton] using hq
  refine ⟨fun h1 => ufl_floor hu (hr.trans h1), fun h1 => ufl_floor hu (hs.trans h1),
    fun h1 => ufl_floor hu (ht.trans h1), fun h1 h2 => ufl_two hu hij (hr.trans h1) (hs.trans h2),
    fun h1 h2 => ufl_two hu hil (hr.trans h1) (ht.trans h2),
        fun h1 h2 => ufl_two hu hjl (hs.trans h1) (ht.trans h2),
    fun h1 h2 h3 => ?_, fun h1 h2 h3 => ?_, fun h1 h2 h3 => ?_, fun h1 h2 h3 => ?_⟩
  · rw [← e3]
    refine ufl_one hu {i, j, l} (hr.trans h1) (fun q hq hqi => ?_)
    rcases mem q hq with rfl | rfl | rfl
    · exact absurd rfl hqi
    · exact hs.trans h2
    · exact ht.trans h3
  · rw [← e3]
    refine ufl_one hu {i, j, l} (hs.trans h2) (fun q hq hqj => ?_)
    rcases mem q hq with rfl | rfl | rfl
    · exact hr.trans h1
    · exact absurd rfl hqj
    · exact ht.trans h3
  · rw [← e3]
    refine ufl_one hu {i, j, l} (ht.trans h3) (fun q hq hql => ?_)
    rcases mem q hq with rfl | rfl | rfl
    · exact hr.trans h1
    · exact hs.trans h2
    · exact absurd rfl hql
  · rw [← e3]
    refine ufl_none hu {i, j, l} (fun q hq => ?_)
    rcases mem q hq with rfl | rfl | rfl
    · exact hr.trans h1
    · exact hs.trans h2
    · exact ht.trans h3

/-- For the system of a slice, rows whose sets contain the mark sets of Appendix F cut by the floors
(`pairFloor`, `tripleFloor`) meet `DomainsContain`. -/
theorem domainsContain_floor (h : Fin 2 → ℝ) (ℓ0 ℓ : ℝ) (b w γ : Fin 2 → Fin 2 → ℝ)
    (P : List (D4Packing.Marked.PairRow (Fin 2))) (T : List (D4Packing.Marked.TripleRow (Fin 2)))
    (hP : ∀ ρ ∈ P, {d | d ∈ (bentSys h ℓ0 ℓ b w γ).pairDomain ρ.r ρ.s ∧
      pairFloor ℓ0 ℓ ρ.r ρ.s d.2.1 d.2.2} ⊆ ρ.D)
    (hT : ∀ ρ ∈ T, {d | d ∈ (bentSys h ℓ0 ℓ b w γ).tripleDomain ρ.r ρ.s ρ.t ∧
      tripleFloor ℓ0 ℓ ρ.r ρ.s ρ.t d.2.1 d.2.2.1 d.2.2.2} ⊆ ρ.D) :
    D4Packing.MarkedExplicit.DomainsContain (bentSys h ℓ0 ℓ b w γ) P T :=
  ⟨fun ρ hρ _ hd => hP ρ hρ ⟨D4Packing.MarkedExplicit.pairDom_sub _
      (bentSys_marksOK h ℓ0 ℓ b w γ) _ _ hd, pairDom_floor hd⟩,
    fun ρ hρ _ hd => hT ρ hρ ⟨D4Packing.MarkedExplicit.tripleDom_sub _
        (bentSys_marksOK h ℓ0 ℓ b w γ) _ _ _ hd, tripleDom_floor hd⟩⟩

/-! ### The slices with both counts -/


theorem BentCertF2.toCert (hT : D4Packing.Radial.TammesValues) {a v d : Fin 2 → ℝ} {ℓ0 ℓ : ℝ}
    (C : BentCertF2 a v d ℓ0 ℓ) :
    BentCert a v d ℓ0 ℓ := by
  obtain ⟨b, w, γ, h, h1, h2, h3, h4, Υ, c, P, T, hD⟩ := C
  exact ⟨b, w, γ, h, h1, h2, h3, h4, Υ, c, P, T,
    D4Packing.MarkedExplicit.MarkedData2.toCheck (S := bentSys h ℓ0 ℓ b w γ) hT
        (bentSys_marksOK h ℓ0 ℓ b w γ) hD⟩

theorem BentCertF.toF2 {a v d : Fin 2 → ℝ} {ℓ0 ℓ : ℝ} (C : BentCertF a v d ℓ0 ℓ) :
    BentCertF2 a v d ℓ0 ℓ := by
  obtain ⟨b, w, γ, h, h1, h2, h3, h4, Υ, c, P, T, hD⟩ := C
  exact ⟨b, w, γ, h, h1, h2, h3, h4, Υ, c, P, T, D4Packing.MarkedExplicit.MarkedData.toData2 hD⟩


theorem Cert2624F2.toCert (hT : D4Packing.Radial.TammesValues) (C : Cert2624F2) : Cert2624 :=
  ⟨StepCertF.toCert hT C.r1, BentCertF2.toCert hT C.r2, BentCertF2.toCert hT C.r3,
    BentCertF2.toCert hT C.r4, BentCertF2.toCert hT C.r5, BentCertF2.toCert hT C.r6,
    BentCertF2.toCert hT C.r7, BentCertF2.toCert hT C.r8, BentCertF2.toCert hT C.r9,
    BentCertF2.toCert hT C.r10, BentCertF2.toCert hT C.r11, BentCertF2.toCert hT C.r12,
    BentCertF2.toCert hT C.r13, fun e he => PoleCertF.toCert hT (C.pA e he)⟩

/-- Theorem 6.12 as `thm_cases_doneF`, with the slices of Table 4 in the form `BentCertF2`. -/
theorem thm_cases_doneF2 (hT : D4Packing.Radial.TammesValues)
    (hnear : D4Packing.Reduction.NearCheck)
    (hB : D4Packing.Reduction.MixedACheck) (hC : D4Packing.Reduction.MixedBCheck)
        (hstab : LemStabpoleRestricted)
    (C2302 : Cert2302F) (C241 : Cert241F) (C25i : Cert25iF) (C2725 : Cert2725F) (C2724 : Cert2724F)
    (CL21 : CertLadder21F) (CL22 : CertLadder22F) (C22 : Cert22F) (C23 : Cert23F)
    (Cstd : ∀ n N, (n, N) ∈ stdPairs → CertStdF n N)
    (C2824 : Cert2824F) (C2720 : Cert2720F) (C2820 : Cert2820F) (CR : RadCert3121)
        (CLv : LevelCert2920)
    (C2624 : Cert2624F2) : ThmCases :=
  thm_cases_done hnear hB hC hstab (C2302.toCert hT) (C241.toCert hT) (C25i.toCert hT)
      (C2725.toCert hT)
      (C2724.toCert hT)
    (CL21.toCert hT) (CL22.toCert hT) (C22.toCert hT) (C23.toCert hT)
        (fun n N h => (Cstd n N h).toCert hT)
        (C2824.toCert hT)
    (C2720.toCert hT) (C2820.toCert hT) CR CLv (C2624.toCert hT)

end D4Packing.CasePairsData
