/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Cases.Pairs.EngineBridge
import D4Packing.Engine.Radial.Final
import D4Packing.Reduction.Main

/-!
# The pairs of Theorem 6.12 from their certificates

Each certificate is one meeting `MarkedConditions`, turned into "the system has no solution" by
Theorem 4.5 (`not_solvable_of_cert`); the pairs `(31,21)` and `(29,20)` come from Propositions E.4
and E.5 (`Closed.thm_radial`, `Closed.prop_level`) with their certificates; Lemma 4.2 is
`lem_chord`, and Propositions 3.5 and 3.7 come from the checks of Section 3 (`propNear_of_checks`,
`propMixed_of_checks`); Lemma 5.8 restricted stays a hypothesis.
-/

namespace D4Packing.CasePairs

open D4Packing.PackingBounds Real Finset D4Packing.Cases
open scoped Matrix

/-! ### Marked certificates -/

/-- The certificate of Lemma 6.6. -/
def Cert2302 : Prop := StepCert (cls2 (n := 25) 23) a2302 v2302 d2302

/-- The certificates of the first 24 slices of Table 2 (Lemma 6.7 (a)). -/
def Cert241 : Prop := ∀ e ∈ tab241, PoleCert 24 e.h e.a e.b e.R

/-- The certificate of row (i) of the proof of Proposition 6.10. -/
def Cert25i : Prop := PoleCert 24 0.238282 0.062951 0.057504 2.060

/-- The certificate of Proposition 6.1, for the system with its larger `b`, `ū` and `w`. -/
def Cert2725 : Prop := MarkedCert (cls2 (n := 27) 25) h2725 (capGen vStd b2725 w2725)

/-- The ten certificates of Proposition 6.2. -/
def Cert2724 : Prop :=
  (∀ p ∈ win2724A, ChordCert (cls2 (n := 27) 25) (f2 2 p.1) (f2 p.2 2.572730) 0) ∧
  (∀ p ∈ win2724B, ChordCert cls3 (f3 2 p.1 p.1) (f3 2.11525 p.2 2.572730) 0) ∧
  ChordCert (cls2 (n := 27) 24) (f2 2 2.30) (f2 2.11525 2.572730) 0

/-- The five certificates of the ladder of 21 inner points (Lemma E.1 (a)). -/
def CertLadder21 : Prop :=
  ChordCert (cls2 (n := 21 + 5) 21) aStd (f2 2.112042 2.279325) 0.22314 ∧
  ∀ r ∈ rungs21, ChordCert (cls2 (n := 21 + r.1) 21) aStd (f2 2.11525 r.2.1) r.2.2

/-- The four certificates of the ladder of 22 inner points (Lemma E.1 (b)). -/
def CertLadder22 : Prop :=
  ∀ r ∈ rungs22, ChordCert (cls2 (n := 22 + r.1) 22) aStd (f2 2.11525 r.2.1) r.2.2

/-- The three step certificates of 22 inner points (Section E.4). -/
def Cert22 : Prop :=
  StepCert (cls2 (n := 22 + 3) 22) (f2 2 2.115) (f2 2.11525 2.64) (f2 0.04577 0.05688) ∧
  StepCert (cls2 (n := 22 + 4) 22) (f2 2 2.115) (f2 2.11525 2.42) (f2 0.24358 0.38082) ∧
  StepCert (cls2 (n := 22 + 5) 22) (f2 2 2.115) (f2 2.11525 2.43249) (f2 0.3850791 0.7129518)

/-- For each `m` of Lemma E.1 (c), the step certificate and the vertex comparison. -/
def Cert23 : Prop :=
  ∀ r ∈ rungs23d, StepCert (cls2 (n := 23 + (r.1 + 2)) 23) (f2 2 2.115246) (f2 2.11525 r.2.1)
      (f2 r.2.2.2 (r.2.2.2 / 0.56)) ∧ Vertex23Check r.1 r.2.1 r.2.2.2 r.2.2.1

/-- The certificate of an ordinary pair of Section 6.1. -/
def CertStd (n N : ℕ) : Prop :=
  MarkedCert (cls2 (n := n) N) (hStd N (n - N) 0)
    (capGen vStd (kapA aStd) (slopeW aStd vStd
        (chordD aStd vStd (chordT (cls2 (n := n) N) aStd 0))))

/-- The six certificates of the pair (28,24) (Section 6.1). -/
def Cert2824 : Prop :=
  (∀ p ∈ win2824, ChordCert (cls2 (n := 28) 25) (f2 2 p.1) (f2 p.2 2.572730) 0) ∧
  ChordCert (cls2 (n := 28) 24) (f2 2 2.25) (f2 2.11525 2.572730) 0

/-- The two step certificates of the pair (27,20) (Section E.3). -/
def Cert2720 : Prop :=
  StepCert (cls2 (n := 27) 20) (f2 2 2.115) (f2 2.11525 2.35) (f2 0.25017 0.35753) ∧
  StepCert (cls2 (n := 26) 20) (f2 2 2.115) (f2 2.11525 2.64) (f2 0.0844 0.128)

/-- The three step certificates of the pair (28,20) (Table 5). -/
def Cert2820 : Prop :=
  StepCert (cls2 (n := 28) 20) (f2 2 2.115) (f2 2.11525 2.42) (f2 0.4864564 0.760537) ∧
  StepCert (cls2 (n := 27) 20) (f2 2 2.115) (f2 2.11525 2.34) (f2 0.2913716 0.4113637) ∧
  StepCert (cls2 (n := 26) 20) (f2 2 2.115) (f2 2.11525 2.2912661) (f2 0.1322255 0.1762661)

theorem check2302_of (C : Cert2302) : Check2302 := not_step_of_cert C
theorem check241_of (C : Cert241) : Check241 := fun e he => not_pole_of_cert (C e he)
theorem check25i_of (C : Cert25i) : Check25i := not_pole_of_cert C
theorem check2725_of (C : Cert2725) : Check2725 := not_solvable_of_cert C
theorem check2724_of (C : Cert2724) : Check2724 :=
  ⟨fun p hp => chordCheck_of_cert (C.1 p hp), fun p hp => chordCheck_of_cert (C.2.1 p hp),
    chordCheck_of_cert C.2.2⟩
theorem checkLadder21_of (C : CertLadder21) : CheckLadder21 :=
  ⟨chordCheck_of_cert C.1, fun r hr => chordCheck_of_cert (C.2 r hr)⟩
theorem checkLadder22_of (C : CertLadder22) :
    CheckLadder22 := fun r hr => chordCheck_of_cert (C r hr)
theorem check22_of (C : Cert22) : Check22 :=
  ⟨not_step_of_cert C.1, not_step_of_cert C.2.1, not_step_of_cert C.2.2⟩
theorem check23_of (C : Cert23) : Check23 := fun r hr => ⟨not_step_of_cert (C r hr).1, (C r hr).2⟩
theorem stdCheck_of {n N : ℕ} (C : CertStd n N) : StdCheck n N := not_solvable_of_cert C
theorem check2824_of (C : Cert2824) : Check2824 :=
  ⟨fun p hp => chordCheck_of_cert (C.1 p hp), chordCheck_of_cert C.2⟩
theorem check2720_of (C : Cert2720) : Check2720 := ⟨not_step_of_cert C.1, not_step_of_cert C.2⟩
theorem check2820_of (C : Cert2820) : Check2820 :=
  ⟨not_step_of_cert C.1, not_step_of_cert C.2.1, not_step_of_cert C.2.2⟩

/-! ### The radial pairs through Proposition E.4 and Proposition E.5 -/

/-- The classes of Section E.5: inner half-norms in `[1, 1.057624]`, outer ones in
`[1.057623, 1.286365]`. -/
noncomputable def radC (n0 n1 : ℕ) :
    D4Packing.Radial.RadClasses := ⟨n0, n1, f2 1 1.057623, f2 1.057624 1.286365⟩

/-- The floors `φ_i` of `(31,21)`: `1.110`, `1.160`, `1.200`, `1.235` for the four last ranks,
`1.057623` for the others. -/
noncomputable def φ3121 (i : Fin (radC 21 10).n1) : ℝ :=
  if i.val = 6 then 1.110 else if i.val = 7 then 1.160 else if i.val = 8 then 1.200
  else if i.val = 9 then 1.235 else 1.057623

/-- The floors `φ_i` of `(29,20)`: `1.110`, `1.160` for the two last ranks, `1.057623` for the
others. -/
noncomputable def φ2920 (i : Fin (radC 20 9).n1) : ℝ :=
  if i.val = 7 then 1.110 else if i.val = 8 then 1.160 else 1.057623

/-- A certificate of Proposition E.4 for `(31,21)`: `k_max = 12`, `m = 2`, positive semidefinite
matrices, the rows `R_r` (by rank, with the floors) and `R_rl` nonpositive on their domains, and the
right side below `23.9999`. -/
def RadCert3121 : Prop :=
  ∃ R : D4Packing.Radial.RadCert 2, R.kmax = 12 ∧ R.psd ∧
    (∀ ξ ∈ Set.Icc (0 : ℝ) 1, D4Packing.Radial.rowD (radC 21 10) R K1 0 0 ξ ≤ 0) ∧
    (∀ i : Fin (radC 21 10).n1, ∀ ξ ∈ Set.Icc (0 : ℝ) 1, φ3121 i ≤ (radC 21 10).hOf 1 ξ →
      D4Packing.Radial.rowD (radC 21 10) R K1 1 (i.val + 1) ξ ≤ 0) ∧
    (∀ (r l : Fin 2) (ξ ξ' x : ℝ), ξ ∈ Set.Icc (0 : ℝ) 1 → ξ' ∈ Set.Icc (0 : ℝ) 1 → -1 ≤ x →
      x ≤ D4Packing.Radial.kappaH ((radC 21 10).hOf r ξ) ((radC 21 10).hOf l ξ') →
          D4Packing.Radial.rowP R r l ξ ξ' x ≤ 0) ∧
    D4Packing.Radial.eV 2 ⬝ᵥ (R.M0 *ᵥ D4Packing.Radial.eV 2) + ∑ a : (radC 21 10).Pt,
        R.bstar (D4Packing.Radial.rank a)
      + 2 * (((radC 21 10).n0.choose 2 : ℝ) * R.eps00 +
          (((radC 21 10).n0 : ℝ) * (radC 21 10).n1) * R.eps01
        + ((radC 21 10).n1.choose 2 : ℝ) * R.eps11) < 23.9999

/-- The weight `Γ(s) = P(s − 2) + 10⁻⁶` of Proposition E.5 for `(29,20)`. -/
noncomputable def Γ2920 (s : ℝ) : ℝ := P (s - 2) + 1 / 1000000

/-- A certificate of Proposition E.5 for `(29,20)`: the weight `Γ`, functions `Ω₀`, `Ω₁`, the rows
`R°_r` and `R°_rl` nonpositive on their domains, and the left side of (E.3) below `24`. -/
def LevelCert2920 : Prop :=
  ∃ (m : ℕ) (R : D4Packing.Radial.RadCert m) (Ω : Fin 2 → ℝ → ℝ), R.psd ∧
    (∀ ξ ∈ Set.Icc (0 : ℝ) 1, D4Packing.Radial.rowDo (radC 20 9) R Γ2920 Ω 0 0 ξ ≤ 0) ∧
    (∀ i : Fin (radC 20 9).n1, ∀ ξ ∈ Set.Icc (0 : ℝ) 1, φ2920 i ≤ (radC 20 9).hOf 1 ξ →
      D4Packing.Radial.rowDo (radC 20 9) R Γ2920 Ω 1 (i.val + 1) ξ ≤ 0) ∧
    (∀ (r l : Fin 2) (ξ ξ' x : ℝ), ξ ∈ Set.Icc (0 : ℝ) 1 → ξ' ∈ Set.Icc (0 : ℝ) 1 → -1 ≤ x →
      x ≤ D4Packing.Radial.kappaH ((radC 20 9).hOf r ξ) ((radC 20 9).hOf l ξ') →
      D4Packing.Radial.rowPo (radC 20 9) R Γ2920 Ω r l ξ ξ' x ≤ 0) ∧
    D4Packing.Radial.eV m ⬝ᵥ (R.M0 *ᵥ D4Packing.Radial.eV m) + ((radC 20 9).n0 : ℝ) * R.bstar 0
      + ∑ i ∈ Icc 1 (radC 20 9).n1, R.bstar i
      + 2 * (((radC 20 9).n0.choose 2 : ℝ) * R.eps00 +
          (((radC 20 9).n0 : ℝ) * (radC 20 9).n1) * R.eps01
        + ((radC 20 9).n1.choose 2 : ℝ) * R.eps11) < 24

theorem radC_ok (n0 n1 : ℕ) : (radC n0 n1).ok := fun r => by
  unfold radC f2; dsimp only; split <;> norm_num

/-- A sorted family of `N` inner and `k` outer points as points of `radC N k`, the inner points
first. -/
noncomputable def toPt {N k : ℕ} (y : Fin (N + k) → E4) : (radC N k).Pt → E4 :=
  Sum.elim (fun i : Fin N => y (Fin.castAdd k i)) (fun i : Fin k => y (Fin.natAdd N i))

theorem toPt_sum {N k : ℕ} (y : Fin (N + k) → E4) (f : E4 → ℝ) :
    ∑ a : (radC N k).Pt, f (toPt y a) = ∑ i, f (y i) := by
  rw [Fintype.sum_sum_type, Fin.sum_univ_add]; rfl

/-- A sorted family of `N` inner and `k` outer points is admissible for `radC N k` with floors `φ`
if each floor is below the half-norm of its outer point. -/
theorem admissible_of {N k : ℕ} (y : Fin (N + k) → E4) (hmono : Monotone (fun i => ‖y i‖))
    (hnorm : ∀ i, 2 ≤ ‖y i‖ ∧ ‖y i‖ < ζ) (hsep : Sep 2 y)
    (hN : (univ.filter (fun i => ‖y i‖ ≤ ρ)).card = N) (φ : Fin (radC N k).n1 → ℝ)
    (hφ : ∀ i : Fin k, φ i ≤ ‖y (Fin.natAdd N i)‖ / 2) :
    D4Packing.Radial.Admissible (radC N k) φ (toPt y) := by
  have hρ := ρ_eq
  have h1 := r_w_gt
  have h2 := r_w_lt
  have hζ := ζ_lt
  have hinj : Function.Injective
      (Sum.elim (Fin.castAdd k) (Fin.natAdd N) : Fin N ⊕ Fin k → Fin (N + k)) := by
    intro a b hab
    rcases a with a | a <;> rcases b with b | b <;> simp only [Sum.elim_inl, Sum.elim_inr] at hab
    · rw [Fin.castAdd_injective _ _ hab]
    · have := congrArg Fin.val hab; simp at this; omega
    · have := congrArg Fin.val hab; simp at this; omega
    · rw [Fin.natAdd_injective _ _ hab]
  refine ⟨fun a b hab => ?_, fun a => ?_, fun i => hφ i⟩
  · have e : ∀ c, toPt y c = y (Sum.elim (Fin.castAdd k) (Fin.natAdd N) c) := fun c => by
      rcases c with c | c <;> rfl
    rw [e, e, ← dist_eq_norm]
    exact hsep _ _ (fun h => hab (hinj h))
  · rcases a with i | i
    · have hi := (inner_iff y hmono N hN (Fin.castAdd k i)).2 (Fin.castAdd_lt k i)
      have := (hnorm (Fin.castAdd k i)).1
      show (radC N k).hlo 0 ≤ ‖y (Fin.castAdd k i)‖ / 2 ∧ ‖y (Fin.castAdd k i)‖ / 2 ≤
          (radC N k).hhi 0
      simp only [radC, f2, ↓reduceIte]
      constructor <;> linarith
    · have hi : ¬ ‖y (Fin.natAdd N i)‖ ≤ ρ := fun h => by
        have := (inner_iff y hmono N hN (Fin.natAdd N i)).1 h
        exact absurd this (not_lt.2 (Nat.le_add_right N i.val))
      push Not at hi
      have := (hnorm (Fin.natAdd N i)).2
      show (radC N k).hlo 1 ≤ ‖y (Fin.natAdd N i)‖ / 2 ∧ ‖y (Fin.natAdd N i)‖ / 2 ≤ (radC N k).hhi 1
      simp only [radC, f2, Fin.isValue, one_ne_zero, ↓reduceIte]
      constructor <;> linarith

/-- `RadialCheck3121` from its certificate, through Proposition E.4 (`Closed.thm_radial`). -/
theorem radialCheck_of (C : RadCert3121) : RadialCheck3121 := by
  intro y hmono hnorm hsep hN h28 h29 h30 h31
  obtain ⟨R, -, hR, hD0, hD1, hP, hlt⟩ := C
  have hadm := admissible_of (N := 21) (k := 10) y hmono hnorm hsep hN φ3121 (fun i => by
    have hρ := ρ_gt
    have hout : ¬ ‖y (Fin.natAdd 21 i)‖ ≤ ρ := fun h => by
      have := (inner_iff y hmono 21 hN (Fin.natAdd 21 i)).1 h
      have h' : (Fin.natAdd 21 i).val = 21 + i.val := rfl
      omega
    push Not at hout
    simp only [φ3121]
    split_ifs with h6 h7 h8 h9
    · have e : Fin.natAdd 21 i = ⟨27, by norm_num⟩ := Fin.ext (by simp [h6]); rw [e]; linarith
    · have e : Fin.natAdd 21 i = ⟨28, by norm_num⟩ := Fin.ext (by simp [h7]); rw [e]; linarith
    · have e : Fin.natAdd 21 i = ⟨29, by norm_num⟩ := Fin.ext (by simp [h8]); rw [e]; linarith
    · have e : Fin.natAdd 21 i = ⟨30, by norm_num⟩ := Fin.ext (by simp [h9]); rw [e]; linarith
    · linarith)
  have := D4Packing.Radial.Closed.thm_radial (radC 21 10) (radC_ok 21 10) R hR φ3121 hD0 hD1 hP
      (toPt y) hadm
  rw [toPt_sum (N := 21) (k := 10) y (fun z => K1 ‖z‖)] at this
  linarith

theorem K1_le_Γ2920 {s : ℝ} (h2 : 2 ≤ s) (hs : s ≤ 2.57273) : K1 s ≤ Γ2920 s := by
  unfold Γ2920
  rcases lt_or_ge s ζ with h | h
  · rw [K1_eq_P_of_lt h2 h]; norm_num
  · rw [K1_zero h]
    have hP : P 0.57273 ≤ P (s - 2) :=
      P_strictAntiOn.antitoneOn ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ (by linarith)
    have : -(1 / 1000000 : ℝ) ≤ P 0.57273 := by unfold P; norm_num
    linarith

/-- The pair (29,20) from Proposition 3.5 (through Lemma 3.6) and the certificate of Proposition
E.5. -/
theorem pair_29_20_cert (H : PropNear) (C : LevelCert2920) : PairBound 29 20 := by
  intro y hmono hnorm hsep hN
  by_contra hc
  push Not at hc
  have L := lem_K1floors (y := y) H (by norm_num) (by norm_num) hmono (fun i => (hnorm i).1) hsep
      (by linarith)
  have h28 : 2.220 < ‖y ⟨27, by norm_num⟩‖ :=
    lt_of_le_of_lt (by norm_num [Rf]) (L 28 (by norm_num) (by norm_num))
  have h29 : 2.320 < ‖y ⟨28, by norm_num⟩‖ :=
    lt_of_le_of_lt (by norm_num [Rf]) (L 29 (by norm_num) (by norm_num))
  obtain ⟨m, R, Ω, hR, hD0, hD1, hP, hlev⟩ := C
  have hadm := admissible_of (N := 20) (k := 9) y hmono hnorm hsep hN φ2920 (fun i => by
    have hρ := ρ_gt
    have hout : ¬ ‖y (Fin.natAdd 20 i)‖ ≤ ρ := fun h => by
      have := (inner_iff y hmono 20 hN (Fin.natAdd 20 i)).1 h
      have h' : (Fin.natAdd 20 i).val = 20 + i.val := rfl
      omega
    push Not at hout
    simp only [φ2920]
    split_ifs with h7 h8
    · have e : Fin.natAdd 20 i = ⟨27, by norm_num⟩ := Fin.ext (by simp [h7]); rw [e]; linarith
    · have e : Fin.natAdd 20 i = ⟨28, by norm_num⟩ := Fin.ext (by simp [h8]); rw [e]; linarith
    · linarith)
  have hΓc : ∀ r : Fin 2, ContinuousOn Γ2920
      (Set.Icc (2 * (radC 20 9).hlo r) (2 * (radC 20 9).hhi r)) :=
    fun r => by unfold Γ2920 P; fun_prop
  have hΓK : ∀ r : Fin 2, ∀ s ∈ Set.Icc (2 * (radC 20 9).hlo r) (2 * (radC 20 9).hhi r),
      K1 s ≤ Γ2920 s := by
    intro r s hs
    have hlo : 2 ≤ 2 * (radC 20 9).hlo r := by unfold radC f2; dsimp only; split <;> norm_num
    have hhi : 2 * (radC 20 9).hhi r ≤ 2.57273 := by unfold radC f2; dsimp only; split <;> norm_num
    exact K1_le_Γ2920 (le_trans hlo hs.1) (le_trans hs.2 hhi)
  have htop : ∑ r : Fin 2, ((radC 20 9).n r : ℝ) * Γ2920 (2 * (radC 20 9).hhi r) < 24 := by
    rw [Fin.sum_univ_two]
    simp only [D4Packing.Radial.RadClasses.n, radC, f2, Γ2920, P, Fin.isValue, ↓reduceIte,
        one_ne_zero]
    norm_num
  have := D4Packing.Radial.Closed.prop_level (radC 20 9)
      (radC_ok 20 9) R hR φ2920 Γ2920 hΓc hΓK Ω hD0 hD1 hP htop
    hlev (toPt y) hadm
  rw [toPt_sum (N := 20) (k := 9) y (fun z => K1 ‖z‖)] at this
  linarith

/-! ### The pairs of `restPairs` -/

/-- The 18 pairs of `restPairs`, from their certificates. -/
theorem rest_pairs_closed (hnear : PropNear) (C2302 : Cert2302) (C22 : Cert22) (CL22 : CertLadder22)
    (C23 : Cert23)
    (C2824 : Cert2824) (C2720 : Cert2720) (C2820 : Cert2820) (CR : RadCert3121)
        (CLv : LevelCert2920)
    (P2624 : PairBound 26 24) :
    ∀ n N, (n, N) ∈ restPairs → PairBound n N := by
  have H := lemChord
  have R23 := rungs23_of (check2302_of C2302) (check23_of C23)
  intro n N h
  simp only [restPairs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals first
    | exact pair_22 H (check22_of C22) (checkLadder22_of CL22) _ (by decide) (by norm_num)
    | exact pair_23 (check2302_of C2302) R23 _ (by decide) (by norm_num)
    | exact P2624
    | exact pair_28_24 H (check2824_of C2824)
    | exact pair_27_20 (check2720_of C2720)
    | exact pair_28_20 (check2820_of C2820)
    | exact pair_29_20_cert hnear CLv
    | exact pair_31_21 hnear (radialCheck_of CR)

end D4Packing.CasePairs
