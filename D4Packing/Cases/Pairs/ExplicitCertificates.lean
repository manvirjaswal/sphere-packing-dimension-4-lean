/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib
import D4Packing.Cases.Pairs.AllPairs
import D4Packing.Marked.Explicit

/-!
# The certificates of Section 6 with conditions that do not mention the solutions

The certificate hypotheses of `thm_cases_done` (`AllPairs.lean`) restated with `MarkedData` of
`Marked/Explicit.lean` in place of `MarkedConditions`. Each statement `…F` here has the shape of the
statement of the same name without `F` and implies it, given the Tammes values for the counts;
`thm_cases_doneF` is `thm_cases_done` with these hypotheses.
-/

namespace D4Packing.CasePairsData

open D4Packing.PackingBounds Real Finset D4Packing.Cases D4Packing.CasePairs

/-- A certificate for the system with classes `cls`, mark bounds `ū_r` (`h`) and caps `β`, in
explicit form: data `Υ`, `C` and rows `(R_τ, L_τ, D_τ)` meeting `MarkedData`. -/
def MarkedCertF {κ : Type} [Fintype κ] {n : ℕ} (cls : Fin n → κ) (h : κ → ℝ)
    (β : κ → κ → ℝ → ℝ → ℝ) : Prop :=
  ∃ (Υ : (Fin n → E4) → (Fin n → ℝ) → ℝ) (c : ℝ) (P : List (D4Packing.Marked.PairRow κ))
      (T : List (D4Packing.Marked.TripleRow κ)),
    D4Packing.MarkedExplicit.MarkedData (sysOf cls h β) Υ c P T

theorem MarkedCertF.toCert (hT : D4Packing.Radial.TammesValues) {κ : Type} [Fintype κ] {n : ℕ}
    {cls : Fin n → κ} {h : κ → ℝ}
    {β : κ → κ → ℝ → ℝ → ℝ} (C : MarkedCertF cls h β) : MarkedCert cls h β := by
  obtain ⟨Υ, c, P, T, hD⟩ := C
  exact ⟨Υ, c, P, T, D4Packing.MarkedExplicit.MarkedData.toCheck (S := sysOf cls h β) hT
      (fun _ h => h) hD⟩

/-- A certificate for the system of Lemma 6.3, as `StepCert`, in explicit form: mark bounds `h` in
`[min{1, (v_r − a_r)/d_r}, 1]` and a certificate in explicit form for the system with them. -/
def StepCertF {κ : Type} [Fintype κ] {n : ℕ} (cls : Fin n → κ) (a v d : κ → ℝ) : Prop :=
  ∃ h : κ → ℝ, (∀ r, stepH a v d r ≤ h r ∧ h r ≤ 1) ∧
    MarkedCertF cls h (capGen (stepV a v d) (kapA a) (slopeW a (stepV a v d) d))

theorem StepCertF.toCert (hT : D4Packing.Radial.TammesValues) {κ : Type} [Fintype κ] {n : ℕ}
    {cls : Fin n → κ} {a v d : κ → ℝ}
    (C : StepCertF cls a v d) : StepCert cls a v d := by
  obtain ⟨h, hh, C⟩ := C
  exact ⟨h, hh, MarkedCertF.toCert hT C⟩

/-- A certificate for the system of Lemma 4.2, as `ChordCert`, in explicit form: mark bounds `h` in
`[min{1, A_r}, 1]` and a certificate in explicit form for the system with them. -/
def ChordCertF {κ : Type} [Fintype κ] {n : ℕ} (cls : Fin n → κ) (a v : κ → ℝ) (σ : ℝ) : Prop :=
  ∃ h : κ → ℝ, (∀ r, hmin cls a v σ r ≤ h r ∧ h r ≤ 1) ∧
    MarkedCertF cls h (capGen v (kapA a) (slopeW a v (chordD a v (chordT cls a σ))))

theorem ChordCertF.toCert (hT : D4Packing.Radial.TammesValues) {κ : Type} [Fintype κ] {n : ℕ}
    {cls : Fin n → κ} {a v : κ → ℝ}
    {σ : ℝ} (C : ChordCertF cls a v σ) : ChordCert cls a v σ := by
  obtain ⟨h, hh, C⟩ := C
  exact ⟨h, hh, MarkedCertF.toCert hT C⟩

/-- A certificate for the system (6.2), as `PoleCert`, in explicit form. -/
def PoleCertF (N : ℕ) (h a b R : ℝ) : Prop :=
  MarkedCertF (poleCls N) (fun r => if r = 0 then h else 0) (poleCap a b R)

theorem PoleCertF.toCert (hT : D4Packing.Radial.TammesValues) {N : ℕ} {h a b R : ℝ}
    (C : PoleCertF N h a b R) :
    PoleCert N h a b R := MarkedCertF.toCert hT C

/-- A certificate of a slice of Table 4, as `BentCert`, with `MarkedData` for the system with the
floors. -/
def BentCertF (a v d : Fin 2 → ℝ) (ℓ0 ℓ : ℝ) : Prop :=
  ∃ (b w γ : Fin 2 → Fin 2 → ℝ) (h : Fin 2 → ℝ), BentHyp a v d h b w γ ∧
    (∀ r, min 1 ((v r - a r) / d r) ≤ h r) ∧ ℓ ≤ h 1 ∧ 1 ≤ 24 * h 0 + 2 * h 1 ∧
    ∃ (Υ : (Fin 26 → E4) → (Fin 26 → ℝ) → ℝ) (c : ℝ) (P : List (D4Packing.Marked.PairRow (Fin 2)))
      (T : List (D4Packing.Marked.TripleRow (Fin 2))),
      D4Packing.MarkedExplicit.MarkedData
          (⟨cls26, h, Ufl h ℓ0 ℓ, bentCap h b w γ⟩ : D4Packing.Marked.System (Fin 2) (Fin 26))
          Υ c P T

theorem BentCertF.toCert (hT : D4Packing.Radial.TammesValues) {a v d : Fin 2 → ℝ} {ℓ0 ℓ : ℝ}
    (C : BentCertF a v d ℓ0 ℓ) :
    BentCert a v d ℓ0 ℓ := by
  obtain ⟨b, w, γ, h, h1, h2, h3, h4, Υ, c, P, T, hD⟩ := C
  exact ⟨b, w, γ, h, h1, h2, h3, h4, Υ, c, P, T,
      D4Packing.MarkedExplicit.MarkedData.toCheck (S := ⟨cls26, h, Ufl h ℓ0 ℓ, bentCap h b w γ⟩) hT
      (fun _ hu => hu.1) hD⟩

/-! ### The certificates of `thm_cases_done` in explicit form -/

/-- The certificate of Lemma 6.6, in explicit form. -/
def Cert2302F : Prop := StepCertF (cls2 (n := 25) 23) a2302 v2302 d2302
/-- The certificates of the first 24 slices of Table 2 (Lemma 6.7 (a)), in explicit form. -/
def Cert241F : Prop := ∀ e ∈ tab241, PoleCertF 24 e.h e.a e.b e.R
/-- The certificate of row (i) of the proof of Proposition 6.10, in explicit form. -/
def Cert25iF : Prop := PoleCertF 24 0.238282 0.062951 0.057504 2.060
/-- The certificate of Proposition 6.1, in explicit form. -/
def Cert2725F : Prop := MarkedCertF (cls2 (n := 27) 25) h2725 (capGen vStd b2725 w2725)
/-- The ten certificates of Proposition 6.2, in explicit form. -/
def Cert2724F : Prop :=
  (∀ p ∈ win2724A, ChordCertF (cls2 (n := 27) 25) (f2 2 p.1) (f2 p.2 2.572730) 0) ∧
  (∀ p ∈ win2724B, ChordCertF cls3 (f3 2 p.1 p.1) (f3 2.11525 p.2 2.572730) 0) ∧
  ChordCertF (cls2 (n := 27) 24) (f2 2 2.30) (f2 2.11525 2.572730) 0
/-- The five certificates of the ladder of 21 inner points (Lemma E.1 (a)), in explicit form. -/
def CertLadder21F : Prop :=
  ChordCertF (cls2 (n := 21 + 5) 21) aStd (f2 2.112042 2.279325) 0.22314 ∧
  ∀ r ∈ rungs21, ChordCertF (cls2 (n := 21 + r.1) 21) aStd (f2 2.11525 r.2.1) r.2.2
/-- The four certificates of the ladder of 22 inner points (Lemma E.1 (b)), in explicit form. -/
def CertLadder22F : Prop :=
  ∀ r ∈ rungs22, ChordCertF (cls2 (n := 22 + r.1) 22) aStd (f2 2.11525 r.2.1) r.2.2
/-- The three step certificates of 22 inner points (Section E.4), in explicit form. -/
def Cert22F : Prop :=
  StepCertF (cls2 (n := 22 + 3) 22) (f2 2 2.115) (f2 2.11525 2.64) (f2 0.04577 0.05688) ∧
  StepCertF (cls2 (n := 22 + 4) 22) (f2 2 2.115) (f2 2.11525 2.42) (f2 0.24358 0.38082) ∧
  StepCertF (cls2 (n := 22 + 5) 22) (f2 2 2.115) (f2 2.11525 2.43249) (f2 0.3850791 0.7129518)
/-- For each `m` of Lemma E.1 (c), the step certificate in explicit form and the vertex
comparison. -/
def Cert23F : Prop :=
  ∀ r ∈ rungs23d, StepCertF (cls2 (n := 23 + (r.1 + 2)) 23) (f2 2 2.115246) (f2 2.11525 r.2.1)
      (f2 r.2.2.2 (r.2.2.2 / 0.56)) ∧ Vertex23Check r.1 r.2.1 r.2.2.2 r.2.2.1
/-- The certificate of an ordinary pair of Section 6.1, in explicit form. -/
def CertStdF (n N : ℕ) : Prop :=
  MarkedCertF (cls2 (n := n) N) (hStd N (n - N) 0)
    (capGen vStd (kapA aStd) (slopeW aStd vStd
        (chordD aStd vStd (chordT (cls2 (n := n) N) aStd 0))))
/-- The six certificates of the pair (28,24) (Section 6.1), in explicit form. -/
def Cert2824F : Prop :=
  (∀ p ∈ win2824, ChordCertF (cls2 (n := 28) 25) (f2 2 p.1) (f2 p.2 2.572730) 0) ∧
  ChordCertF (cls2 (n := 28) 24) (f2 2 2.25) (f2 2.11525 2.572730) 0
/-- The two step certificates of the pair (27,20) (Section E.3), in explicit form. -/
def Cert2720F : Prop :=
  StepCertF (cls2 (n := 27) 20) (f2 2 2.115) (f2 2.11525 2.35) (f2 0.25017 0.35753) ∧
  StepCertF (cls2 (n := 26) 20) (f2 2 2.115) (f2 2.11525 2.64) (f2 0.0844 0.128)
/-- The three step certificates of the pair (28,20) (Table 5), in explicit form. -/
def Cert2820F : Prop :=
  StepCertF (cls2 (n := 28) 20) (f2 2 2.115) (f2 2.11525 2.42) (f2 0.4864564 0.760537) ∧
  StepCertF (cls2 (n := 27) 20) (f2 2 2.115) (f2 2.11525 2.34) (f2 0.2913716 0.4113637) ∧
  StepCertF (cls2 (n := 26) 20) (f2 2 2.115) (f2 2.11525 2.2912661) (f2 0.1322255 0.1762661)
/-- The certificates of the last 15 slices of Table 2, in explicit form. -/
def CertAF : Prop := ∀ e ∈ tabA, PoleCertF 24 e.h e.a e.b e.R

/-- The certificates of the pair (26,24), as `Cert2624`, in explicit form. -/
structure Cert2624F : Prop where
  /-- Row 1 of Table 4, through Lemma 6.3. -/
  r1 : StepCertF cls26 aSl (vSl (9/4 : ℝ)) (dSl G 0 (9/4 : ℝ))
  /-- Row 2 of Table 4. -/
  r2 : BentCertF aSl (vSl (91/40 : ℝ)) (dSl G 0 (91/40 : ℝ)) 0 (224081/1000000 : ℝ)
  /-- Row 3 of Table 4. -/
  r3 : BentCertF aSl (vSl (23/10 : ℝ)) (dSl G 0 (23/10 : ℝ)) 0 (258321/1000000 : ℝ)
  /-- Row 4 of Table 4. -/
  r4 : BentCertF aSl (vSl (231/100 : ℝ)) (dSl G 0 (231/100 : ℝ)) 0 (145147/500000 : ℝ)
  /-- Row 5 of Table 4. -/
  r5 : BentCertF aSl (vSl (1159/500 : ℝ)) (dSl G 0 (1159/500 : ℝ)) 0 (18903/62500 : ℝ)
  /-- Row 6 of Table 4. -/
  r6 : BentCertF aSl (vSl (233/100 : ℝ)) (dSl G 0 (233/100 : ℝ)) 0 (311911/1000000 : ℝ)
  /-- Row 7 of Table 4. -/
  r7 : BentCertF aSl (vSl (471/200 : ℝ)) (dSl G 0 (471/200 : ℝ)) 0 (81417/250000 : ℝ)
  /-- Row 8 of Table 4. -/
  r8 : BentCertF aSl (vSl (477/200 : ℝ)) (dSl G 0 (477/200 : ℝ)) 0 (352653/1000000 : ℝ)
  /-- Row 9 of Table 4. -/
  r9 : BentCertF aSl (vSl (12/5 : ℝ)) (dSl G 0 (12/5 : ℝ)) 0 (9551/25000 : ℝ)
  /-- Row 10 of Table 4. -/
  r10 : BentCertF aSl (vSl (121/50 : ℝ)) (dSl Jw 0 (121/50 : ℝ)) 0 (204821/500000 : ℝ)
  /-- Row 11 of Table 4. -/
  r11 : BentCertF aSl (vSl (243/100 : ℝ)) (dSl K0w (1/12500 : ℝ) (243/100 : ℝ)) (247413/1000000 : ℝ)
    (10743/25000 : ℝ)
  /-- Row 12 of Table 4. -/
  r12 : BentCertF aSl (vSl (61/25 : ℝ)) (dSl K1 (1/12500 : ℝ) (61/25 : ℝ)) (371647/1000000 : ℝ)
      (87711/200000 : ℝ)
  /-- Row 13 of Table 4. -/
  r13 : BentCertF aSl (vSl (489/200 : ℝ)) (dSl K1 (1/12500 : ℝ) (489/200 : ℝ)) (97717/250000 : ℝ)
    (111281/250000 : ℝ)
  /-- The last 15 slices of Table 2. -/
  pA : CertAF

section toCert
variable (hT : D4Packing.Radial.TammesValues)
include hT

theorem Cert2302F.toCert (C : Cert2302F) : Cert2302 := StepCertF.toCert hT C
theorem Cert241F.toCert (C : Cert241F) : Cert241 := fun e he => PoleCertF.toCert hT (C e he)
theorem Cert25iF.toCert (C : Cert25iF) : Cert25i := PoleCertF.toCert hT C
theorem Cert2725F.toCert (C : Cert2725F) : Cert2725 := MarkedCertF.toCert hT C
theorem Cert2724F.toCert (C : Cert2724F) : Cert2724 :=
  ⟨fun p hp => ChordCertF.toCert hT (C.1 p hp), fun p hp => ChordCertF.toCert hT (C.2.1 p hp),
      ChordCertF.toCert hT C.2.2⟩
theorem CertLadder21F.toCert (C : CertLadder21F) : CertLadder21 :=
  ⟨ChordCertF.toCert hT C.1, fun r hr => ChordCertF.toCert hT (C.2 r hr)⟩
theorem CertLadder22F.toCert (C : CertLadder22F) :
    CertLadder22 := fun r hr => ChordCertF.toCert hT (C r hr)
theorem Cert22F.toCert (C : Cert22F) : Cert22 :=
  ⟨StepCertF.toCert hT C.1, StepCertF.toCert hT C.2.1, StepCertF.toCert hT C.2.2⟩
theorem Cert23F.toCert (C : Cert23F) : Cert23 := fun r hr =>
    ⟨StepCertF.toCert hT (C r hr).1, (C r hr).2⟩
theorem CertStdF.toCert {n N : ℕ} (C : CertStdF n N) : CertStd n N := MarkedCertF.toCert hT C
theorem Cert2824F.toCert (C : Cert2824F) : Cert2824 :=
  ⟨fun p hp => ChordCertF.toCert hT (C.1 p hp), ChordCertF.toCert hT C.2⟩
theorem Cert2720F.toCert (C : Cert2720F) : Cert2720 :=
    ⟨StepCertF.toCert hT C.1, StepCertF.toCert hT C.2⟩
theorem Cert2820F.toCert (C : Cert2820F) : Cert2820 :=
  ⟨StepCertF.toCert hT C.1, StepCertF.toCert hT C.2.1, StepCertF.toCert hT C.2.2⟩
theorem Cert2624F.toCert (C : Cert2624F) : Cert2624 :=
  ⟨StepCertF.toCert hT C.r1, BentCertF.toCert hT C.r2, BentCertF.toCert hT C.r3,
    BentCertF.toCert hT C.r4, BentCertF.toCert hT C.r5, BentCertF.toCert hT C.r6,
    BentCertF.toCert hT C.r7, BentCertF.toCert hT C.r8, BentCertF.toCert hT C.r9,
    BentCertF.toCert hT C.r10, BentCertF.toCert hT C.r11, BentCertF.toCert hT C.r12,
    BentCertF.toCert hT C.r13, fun e he => PoleCertF.toCert hT (C.pA e he)⟩

end toCert

/-- Theorem 6.12 as `thm_cases_done`, with every certificate in explicit form (`MarkedData`) and the
Tammes values (`TammesValues`, used by the counts of Lemmas C.4 and C.5) as a further hypothesis. -/
theorem thm_cases_doneF (hT : D4Packing.Radial.TammesValues) (hnear : D4Packing.Reduction.NearCheck)
    (hB : D4Packing.Reduction.MixedACheck) (hC : D4Packing.Reduction.MixedBCheck)
        (hstab : LemStabpoleRestricted)
    (C2302 : Cert2302F) (C241 : Cert241F) (C25i : Cert25iF) (C2725 : Cert2725F) (C2724 : Cert2724F)
    (CL21 : CertLadder21F) (CL22 : CertLadder22F) (C22 : Cert22F) (C23 : Cert23F)
    (Cstd : ∀ n N, (n, N) ∈ stdPairs → CertStdF n N)
    (C2824 : Cert2824F) (C2720 : Cert2720F) (C2820 : Cert2820F) (CR : RadCert3121)
        (CLv : LevelCert2920)
    (C2624 : Cert2624F) : ThmCases :=
  thm_cases_done hnear hB hC hstab (C2302.toCert hT) (C241.toCert hT) (C25i.toCert hT)
      (C2725.toCert hT)
      (C2724.toCert hT)
    (CL21.toCert hT) (CL22.toCert hT) (C22.toCert hT) (C23.toCert hT)
        (fun n N h => (Cstd n N h).toCert hT)
        (C2824.toCert hT)
    (C2720.toCert hT) (C2820.toCert hT) CR CLv (C2624.toCert hT)

end D4Packing.CasePairsData
