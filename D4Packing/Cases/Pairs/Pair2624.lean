/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Cases.Pairs.Pair2624Rest

/-!
# The pair (26,24) (Section E.2)

`PairBound 26 24` from the certificates of the thirteen slices of Table 4 and of the 39 slices of
Table 2, and Lemma 5.8 restricted.
-/

namespace D4Packing.CasePairs

open D4Packing.PackingBounds Real Finset D4Packing.Cases

/-- The certificates of the last 15 slices of Table 2 (from `R = 2.398` on), each through Theorem
4.5 with counts of Lemma C.4 and, for `R > 2.420`, of Lemma C.5. -/
def CertA : Prop := ∀ e ∈ tabA, PoleCert 24 e.h e.a e.b e.R

/-- The certificates of the pair (26,24): row 1 of Table 4 through Lemma 6.3 (windows `[2, 2.11525]`
and `[2.115, 2.25]`, steps from `T = 2G(2.115)`), rows 2–13 slice certificates (`BentCert`), and the
certificates of the last 15 slices of Table 2. -/
structure Cert2624 : Prop where
  /-- Row 1 of Table 4, through Lemma 6.3. -/
  r1 : StepCert cls26 aSl (vSl (9/4 : ℝ)) (dSl G 0 (9/4 : ℝ))
  /-- Row 2 of Table 4. -/
  r2 : BentCert aSl (vSl (91/40 : ℝ)) (dSl G 0 (91/40 : ℝ)) 0 (224081/1000000 : ℝ)
  /-- Row 3 of Table 4. -/
  r3 : BentCert aSl (vSl (23/10 : ℝ)) (dSl G 0 (23/10 : ℝ)) 0 (258321/1000000 : ℝ)
  /-- Row 4 of Table 4. -/
  r4 : BentCert aSl (vSl (231/100 : ℝ)) (dSl G 0 (231/100 : ℝ)) 0 (145147/500000 : ℝ)
  /-- Row 5 of Table 4. -/
  r5 : BentCert aSl (vSl (1159/500 : ℝ)) (dSl G 0 (1159/500 : ℝ)) 0 (18903/62500 : ℝ)
  /-- Row 6 of Table 4. -/
  r6 : BentCert aSl (vSl (233/100 : ℝ)) (dSl G 0 (233/100 : ℝ)) 0 (311911/1000000 : ℝ)
  /-- Row 7 of Table 4. -/
  r7 : BentCert aSl (vSl (471/200 : ℝ)) (dSl G 0 (471/200 : ℝ)) 0 (81417/250000 : ℝ)
  /-- Row 8 of Table 4. -/
  r8 : BentCert aSl (vSl (477/200 : ℝ)) (dSl G 0 (477/200 : ℝ)) 0 (352653/1000000 : ℝ)
  /-- Row 9 of Table 4. -/
  r9 : BentCert aSl (vSl (12/5 : ℝ)) (dSl G 0 (12/5 : ℝ)) 0 (9551/25000 : ℝ)
  /-- Row 10 of Table 4. -/
  r10 : BentCert aSl (vSl (121/50 : ℝ)) (dSl Jw 0 (121/50 : ℝ)) 0 (204821/500000 : ℝ)
  /-- Row 11 of Table 4. -/
  r11 : BentCert aSl (vSl (243/100 : ℝ)) (dSl K0w (1/12500 : ℝ) (243/100 : ℝ)) (247413/1000000 : ℝ)
      (10743/25000 : ℝ)
  /-- Row 12 of Table 4. -/
  r12 : BentCert aSl (vSl (61/25 : ℝ)) (dSl K1 (1/12500 : ℝ) (61/25 : ℝ)) (371647/1000000 : ℝ)
      (87711/200000 : ℝ)
  /-- Row 13 of Table 4. -/
  r13 : BentCert aSl (vSl (489/200 : ℝ)) (dSl K1 (1/12500 : ℝ) (489/200 : ℝ)) (97717/250000 : ℝ)
    (111281/250000 : ℝ)
  /-- The last 15 slices of Table 2. -/
  pA : CertA

/-- The pair (26,24) of Section E.2: 24 inner and two outer points have `Σ K₁ < 24`, from Lemma 5.8,
the certificates of (26,24) and those of the first 24 slices of Table 2. -/
theorem pair_26_24 (hstab : LemStabpoleRestricted) (C : Cert2624) (C241 : Check241) :
    PairBound 26 24 := by
  intro y hmono hnorm hsep hN
  obtain ⟨hin, hout0⟩ := windows_of_sorted y hmono 24 hN hnorm
  have hpq : ‖y i24‖ ≤ ‖y i25‖ := hmono (show i24 ≤ i25 from Fin.mk_le_mk.mpr (by norm_num))
  have hp := hout0 i24 (by simp [i24])
  have hq := hout0 i25 (by simp [i25])
  have hout_of : ∀ lo hi : ℝ, lo ≤ ‖y i24‖ → ‖y i25‖ ≤ hi →
      ∀ i : Fin 26, 24 ≤ i.val → lo ≤ ‖y i‖ ∧ ‖y i‖ ≤ hi := by
    intro lo hi h1 h2 i hi'
    have hv := i.isLt
    rcases (show i.val = 24 ∨ i.val = 25 by omega) with h | h
    · obtain rfl : i = i24 := Fin.ext h
      exact ⟨h1, le_trans hpq h2⟩
    · obtain rfl : i = i25 := Fin.ext h
      exact ⟨le_trans h1 hpq, h2⟩
  have hCA : ∀ e ∈ tabA, ¬ Pole25Sol 24 e.h e.a e.b e.R := fun e he => not_pole_of_cert (C.pA e he)
  -- the part outside the slices of Table 4
  have pole : ‖y i24‖ ≤ 2.493552 →
      (∀ u : ℝ, (‖y i24‖ < 2.25 → u ≤ 2.42) → (‖y i24‖ < 2.35 → u ≤ 2.43) →
      (‖y i24‖ < 2.37 → u ≤ 2.44) → u ≤ 2.445 → u ≤ ‖y i25‖) → ∑ i, K1 ‖y i‖ < 24 := by
    intro hp2 hu
    obtain ⟨e, u, hmem, hP, hCl, hℓ, hR, h1, h2, h3, h4⟩ := cover2624 _ hp.1 hp2
    have hno : ¬ Pole25Sol 24 e.h e.a e.b e.R := by
      rcases hmem with h | h
      · exact C241 e h
      · exact hCA e h
    have := pole_core e u hP hCl hno y hsep hin ⟨hℓ, hR⟩
        (max_le (le_trans hℓ hpq) (hu u h1 h2 h3 h4))
    linarith
  rcases le_or_gt ‖y i25‖ (9/4) with c1 | c1
  · have := rowbound1 C.r1 y hsep hin (hout_of _ _ hp.1 c1); linarith
  rcases le_or_gt ‖y i25‖ (91/40) with c2 | c2
  · have := rowbound2 C.r2 y hsep hin (hout_of _ _ hp.1 c2) c1.le; linarith
  rcases le_or_gt ‖y i25‖ (23/10) with c3 | c3
  · have := rowbound3 C.r3 y hsep hin (hout_of _ _ hp.1 c3) c2.le; linarith
  rcases le_or_gt ‖y i25‖ (231/100) with c4 | c4
  · have := rowbound4 C.r4 y hsep hin (hout_of _ _ hp.1 c4) c3.le; linarith
  rcases le_or_gt ‖y i25‖ (1159/500) with c5 | c5
  · have := rowbound5 C.r5 y hsep hin (hout_of _ _ hp.1 c5) c4.le; linarith
  rcases le_or_gt ‖y i25‖ (233/100) with c6 | c6
  · have := rowbound6 C.r6 y hsep hin (hout_of _ _ hp.1 c6) c5.le; linarith
  rcases le_or_gt ‖y i25‖ (471/200) with c7 | c7
  · have := rowbound7 C.r7 y hsep hin (hout_of _ _ hp.1 c7) c6.le; linarith
  rcases le_or_gt ‖y i25‖ (477/200) with c8 | c8
  · have := rowbound8 C.r8 y hsep hin (hout_of _ _ hp.1 c8) c7.le; linarith
  rcases le_or_gt ‖y i25‖ (12/5) with c9 | c9
  · have := rowbound9 C.r9 y hsep hin (hout_of _ _ hp.1 c9) c8.le; linarith
  rcases le_or_gt ‖y i25‖ (121/50) with c10 | c10
  · have := rowbound10 C.r10 y hsep hin (hout_of _ _ hp.1 c10) c9.le; linarith
  rcases le_or_gt ‖y i25‖ (243/100) with c11 | c11
  · rcases le_or_gt (9/4 : ℝ) ‖y i24‖ with d | d
    · have := rowbound11 C.r11 y hsep hin (hout_of _ _ d c11) c10.le; linarith
    · exact pole (by linarith) (fun u h1 _ _ _ => by linarith [h1 (by linarith)])
  rcases le_or_gt ‖y i25‖ (61/25) with c12 | c12
  · rcases le_or_gt (47/20 : ℝ) ‖y i24‖ with d | d
    · have := rowbound12 C.r12 y hsep hin (hout_of _ _ d c12) c11.le; linarith
    · exact pole (by linarith) (fun u _ h2 _ _ => by linarith [h2 (by linarith)])
  rcases le_or_gt ‖y i25‖ (489/200) with c13 | c13
  · rcases le_or_gt (237/100 : ℝ) ‖y i24‖ with d | d
    · have := rowbound13 C.r13 y hsep hin (hout_of _ _ d c13) c12.le; linarith
    · exact pole (by linarith) (fun u _ _ h3 _ => by linarith [h3 (by linarith)])
  rcases le_or_gt ‖y i24‖ 2.493552 with d | d
  · exact pole d (fun u _ _ _ h4 => by linarith)
  · exact far2624 hstab y hsep hin (hout_of _ _ d.le hq.2)

end D4Packing.CasePairs
