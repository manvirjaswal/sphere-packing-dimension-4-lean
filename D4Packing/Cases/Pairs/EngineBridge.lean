/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Cases.Pairs.LemmaE1c.Main
import D4Packing.Marked.Final

/-!
# Lemma 4.2 and Theorem 4.5 for the systems of Section 6

Lemma 4.2 in the form `LemChord` (from `lem_chord` of `Marked/Chord.lean`), and the exclusion of
each system used in Section 6 by a certificate meeting `MarkedConditions`, through Theorem 4.5
(`marked_exclusion`): the systems of Lemma 4.2, of Lemma 6.3 and of (6.2).
-/

namespace D4Packing.CasePairs

open D4Packing.PackingBounds Real Finset D4Packing.Cases

/-! ### Lemma 4.2 -/

theorem kap_eq (y z : ℝ) : D4Packing.TwoClassCount.kap y z = D4Packing.Cases.kap y z := rfl

/-- Lemma 4.2 in the form `LemChord`, from `lem_chord` with the classes that occur as the set of
classes. -/
theorem lemChord : LemChord := by
  intro κ n y cls a v h σ hy2 hsep hwin hwin2 hK hσ hT hh heavy hsum
  classical
  let W : D4Packing.Marked.Windows (Set.range cls) (Fin n) :=
    ⟨fun i => ⟨cls i, i, rfl⟩, fun r => a r.1, fun r => v r.1, fun r => h r.1, σ⟩
  have key : ∀ f : κ → ℝ, ∑ r, (W.n r : ℝ) * f r.1 = ∑ i,
      f (cls i) := fun f => W.sum_n (fun r => f r.1)
  have hTeq : W.T = chordT cls a σ := by
    simp only [D4Packing.Marked.Windows.T]
    rw [key (fun r => K1 (a r))]
    rfl
  have hAeq : ∀ i, W.A (W.cls i) = chordA a v (chordT cls a σ) (cls i) := fun i => by
    simp only [D4Packing.Marked.Windows.A, hTeq]; rfl
  have hdeq : ∀ i, W.d (W.cls i) = chordD a v (chordT cls a σ) (cls i) := fun i => by
    simp only [D4Packing.Marked.Windows.d]; rw [hAeq]; rfl
  have hrange : ∀ r : Set.range cls, ∃ i, W.cls i = r := fun r => by
    obtain ⟨i, hi⟩ := r.2; exact ⟨i, Subtype.ext hi⟩
  obtain ⟨u, hu, hs, hd, hc⟩ := D4Packing.Marked.lem_chord W y
    (fun i j hij => by have := hsep i j hij; rwa [dist_eq_norm] at this)
    (fun r => by
      obtain ⟨i, rfl⟩ := hrange r
      exact ⟨(hwin2 i).1, le_trans (hwin i).1 (hwin i).2, (hwin2 i).2⟩)
    (fun i => hwin i)
    (fun r => by obtain ⟨i, rfl⟩ := hrange r; exact hK i)
    hσ (by rw [hTeq]; exact hT)
    (fun r => by obtain ⟨i, rfl⟩ := hrange r; rw [hAeq]; exact hh i)
    heavy (by rw [key h]; exact hsum)
  refine ⟨u, hu, hs, fun i => ?_, fun i j hij => ?_⟩
  · have := hd i; rw [hdeq] at this; exact this
  · have := hc i j hij
    simp only [D4Packing.Marked.Windows.cap, D4Packing.Marked.Windows.w, kap_eq] at this
    rw [hdeq, hdeq] at this
    exact this

/-! ### Certificates for the systems of Section 6 -/

/-- The system (𝒮) with classes `cls`, mark bounds `ū_r` (`h`), mark set
`{0 ≤ u_i ≤ ū_{r_i}, Σ u_i = 1}` and caps `β`, as a `System`. -/
def sysOf {κ : Type} {n : ℕ} (cls : Fin n → κ) (h : κ → ℝ) (β : κ → κ → ℝ → ℝ → ℝ) :
    D4Packing.Marked.System κ (Fin n) :=
  ⟨cls, h, Ubox cls h, β⟩

/-- A certificate for the system with classes `cls`, mark bounds `h` and caps `β`: data `Υ`, `C` and
rows `(R_τ, L_τ, D_τ)` meeting `MarkedConditions`, the conditions of Theorem 4.5 (b). -/
def MarkedCert {κ : Type} [Fintype κ] {n : ℕ} (cls : Fin n → κ) (h : κ → ℝ)
    (β : κ → κ → ℝ → ℝ → ℝ) : Prop :=
  ∃ (Υ : (Fin n → E4) → (Fin n → ℝ) → ℝ) (c : ℝ) (P : List (D4Packing.Marked.PairRow κ))
      (T : List (D4Packing.Marked.TripleRow κ)),
    D4Packing.Marked.MarkedConditions (sysOf cls h β) Υ c P T

/-- Theorem 4.5 (b) applied: a certificate excludes its system. -/
theorem not_solvable_of_cert {κ : Type} [Fintype κ] {n : ℕ} {cls : Fin n → κ} {h : κ → ℝ}
    {β : κ → κ → ℝ → ℝ → ℝ} (C : MarkedCert cls h β) : ¬ Solvable cls (Ubox cls h) β := by
  obtain ⟨Υ, c, P, T, hC⟩ := C
  intro ⟨x, hx, u, hu, hcap⟩
  exact D4Packing.Marked.marked_exclusion (sysOf cls h β) (fun _ h => h) Υ c P T hC
      ⟨x, u, hx, hu, hcap⟩

/-- A certificate for the system of Lemma 6.3: mark bounds `ū_r = h r` chosen in
`[min{1, (v_r − a_r)/d_r}, 1]`, as Lemma 6.3 allows, and a certificate for the system with them. -/
def StepCert {κ : Type} [Fintype κ] {n : ℕ} (cls : Fin n → κ) (a v d : κ → ℝ) : Prop :=
  ∃ h : κ → ℝ, (∀ r, stepH a v d r ≤ h r ∧ h r ≤ 1) ∧
    MarkedCert cls h (capGen (stepV a v d) (kapA a) (slopeW a (stepV a v d) d))

/-- A certificate at any mark bounds of `StepCert` excludes the system at the least bounds
`min{1, (v_r − a_r)/d_r}`, whose solutions are solutions of the system with larger bounds
(`solvable_mono`). -/
theorem not_step_of_cert {κ : Type} [Fintype κ] {n : ℕ} {cls : Fin n → κ} {a v d : κ → ℝ}
    (C : StepCert cls a v d) : ¬ StepSolvable cls a v d := by
  obtain ⟨h, hh, C⟩ := C
  intro hS
  unfold StepSolvable at hS
  apply not_solvable_of_cert C
  refine solvable_mono ?_ ?_ ?_ hS
  · intro _ _ _
    exact le_rfl
  · intro _ _ _
    exact le_rfl
  · intro i
    exact (hh (cls i)).1

/-- A certificate for the system of Lemma 4.2: mark bounds `ū_r = h r` chosen in `[min{1, A_r}, 1]`,
as Lemma 4.2 allows, and a certificate for the system with them. -/
def ChordCert {κ : Type} [Fintype κ] {n : ℕ} (cls : Fin n → κ) (a v : κ → ℝ) (σ : ℝ) : Prop :=
  ∃ h : κ → ℝ, (∀ r, hmin cls a v σ r ≤ h r ∧ h r ≤ 1) ∧
    MarkedCert cls h (capGen v (kapA a) (slopeW a v (chordD a v (chordT cls a σ))))

/-- A certificate at any mark bounds of `ChordCert` excludes the system at the least bounds
`min{1, A_r}`, whose solutions are solutions of the system with larger bounds (`solvable_mono`). -/
theorem chordCheck_of_cert {κ : Type} [Fintype κ] {n : ℕ} {cls : Fin n → κ} {a v : κ → ℝ} {σ : ℝ}
    (C : ChordCert cls a v σ) : ChordCheck cls a v σ := by
  obtain ⟨h, hh, C⟩ := C
  intro hS
  unfold ChordSolvable at hS
  apply not_solvable_of_cert C
  refine solvable_mono ?_ ?_ ?_ hS
  · intro _ _ _
    exact le_rfl
  · intro _ _ _
    exact le_rfl
  · intro i
    exact (hh (cls i)).1

/-! ### The pole system (6.2) -/

/-- The classes of (6.2): the `N` points form class `0`, the pole `x_*` (index `N`) class `1`. -/
def poleCls (N : ℕ) (i : Fin (N + 1)) : Fin 2 := if i.val < N then 0 else 1

/-- The caps of (6.2): `1/2 + a(u + u')` between two of the `N` points and `R/4 + bu` between a
point and the pole, whose mark is `0`. -/
noncomputable def poleCap (a b R : ℝ) (r s : Fin 2) (u u' : ℝ) : ℝ :=
  if r = 0 ∧ s = 0 then 1 / 2 + a * (u +
      u') else if r = 0 then R / 4 + b * u else if s = 0 then R / 4 + b * u'
  else 1

/-- A certificate for (6.2), with the `N` points as one class and `x_*` as a class of one point with
mark `0` (the paragraph after Lemma 6.5). -/
def PoleCert (N : ℕ) (h a b R : ℝ) : Prop :=
  MarkedCert (poleCls N) (fun r => if r = 0 then h else 0) (poleCap a b R)

theorem not_pole_of_cert {N : ℕ} {h a b R : ℝ} (C : PoleCert N h a b R) :
    ¬ Pole25Sol N h a b R := by
  intro ⟨x, xs, u, hx, hxs, hu, hsum, hpair, hpole⟩
  apply not_solvable_of_cert C
  refine ⟨Fin.lastCases xs (fun i => x i), fun i => ?_, Fin.lastCases 0 (fun i => u i),
      ⟨fun i => ?_, ?_⟩,
    fun i j hij => ?_⟩
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa using hxs
    · simpa using hx i
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · simp [poleCls]
    · have : poleCls N i.castSucc = 0 := by simp [poleCls]
      simp only [Fin.lastCases_castSucc, this, ↓reduceIte]; exact hu i
  · rw [Fin.sum_univ_castSucc]; simp [hsum]
  · induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact absurd rfl hij
      | cast j =>
        have h1 : poleCls N (Fin.last N) = 1 := by simp [poleCls]
        have h0 : poleCls N j.castSucc = 0 := by simp [poleCls]
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc, h1, h0, poleCap]
        simp only [Fin.isValue, one_ne_zero, and_false, ↓reduceIte, false_and, and_true]
        rw [real_inner_comm]; exact hpole j
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        have h1 : poleCls N (Fin.last N) = 1 := by simp [poleCls]
        have h0 : poleCls N i.castSucc = 0 := by simp [poleCls]
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc, h1, h0, poleCap]
        simp only [Fin.isValue, one_ne_zero, and_false, ↓reduceIte, and_true]
        exact hpole i
      | cast j =>
        have hi : poleCls N i.castSucc = 0 := by simp [poleCls]
        have hj : poleCls N j.castSucc = 0 := by simp [poleCls]
        simp only [Fin.lastCases_castSucc, hi, hj, poleCap, and_self, ↓reduceIte]
        exact hpair i j (fun h => hij (by rw [h]))

end D4Packing.CasePairs
