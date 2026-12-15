/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Capture.RowConclusions

/-!
# Proposition 5.3 from the conclusions of its certificates

Proposition 5.3 from what its certificates conclude, by the last paragraph of its proof in Section
D.6 (`prop_capture_of_rows`). Then a bound of the sum of the defects of the opposite pairs by
`t_σ(W)` (`sum_defect_le_tsig`), and the statement `PropPartner` from Proposition 5.3 and a class B
certificate with the partner forms (`prop_partner_of_rows`).
-/

open scoped RealInnerProductSpace

namespace D4Packing.Capture

/-- **Proposition 5.3**, from the conclusions of its certificates: `t_σ(W) ≤ 3/4` gives
`t_σ(W) < 49/100`, hence `t_σ(W) < 9/25`, and then `t_σ(W) < 0.0598` along `ρ = 3/5, 9/20, 3/10`. -/
theorem prop_capture_of_rows (H : CaptureConcl) : PropCapture := by
  intro W σ hyp ht
  have b1 := H.b1 W σ hyp; have b2 := H.b2 W σ hyp; have b3 := H.b3 W σ hyp
  have c := H.cells W σ hyp
  have hlt : tsig W σ < 9 / 25 := by
    by_contra h
    push_neg at h
    rcases lt_or_ge (tsig W σ) (49 / 100) with h1 | h1
    · exact c ⟨h, h1.le⟩
    rcases lt_or_ge (tsig W σ) (1521 / 2500) with h2 | h2
    · exact b1 ⟨h1, h2.le⟩
    rcases lt_or_ge (tsig W σ) (289 / 400) with h3 | h3
    · exact b2 ⟨h2, h3.le⟩
    · exact b3 ⟨h3, ht⟩
  have l1 := H.ladder1 W σ hyp (by norm_num; linarith)
  have l2 := H.ladder2 W σ hyp l1
  exact H.ladder3 W σ hyp l2

lemma sum_fin24_pairs (g : Fin 24 → ℝ) : ∑ i, g i = ∑ m : Fin 12, (g (oppA m) + g (oppB m)) := by
  rw [← (finProdFinEquiv : Fin 12 × Fin 2 ≃ Fin 24).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [Fin.sum_univ_two]
  congr 1 <;> congr 1 <;> ext <;> simp [finProdFinEquiv, oppA, oppB] <;> omega

lemma defect_le (W : Fin 24 → E4) (σ : Equiv.Perm (Fin 24)) (Q : O4) (hW : ∀ i, ‖W i‖ = 1)
    (m : Fin 12) :
    pairDefect W σ m ≤ ‖W (σ.symm (oppA m)) - Q (root (oppA m))‖ ^ 2 +
      ‖W (σ.symm (oppB m)) - Q (root (oppB m))‖ ^ 2 := by
  have hu : Q (root (oppB m)) = - Q (root (oppA m)) := by rw [root_oppB, map_neg]
  rw [hu, sub_neg_eq_add]
  set a := W (σ.symm (oppA m))
  set b := W (σ.symm (oppB m))
  set u := Q (root (oppA m))
  have ha : ‖a‖ = 1 := hW _
  have hb : ‖b‖ = 1 := hW _
  have e1 : ‖(a - u) + (b + u)‖ ^ 2 = ‖a - u‖ ^ 2 + 2 * ⟪a - u, b + u⟫ + ‖b + u‖ ^ 2 :=
    norm_add_sq_real _ _
  have e2 : ‖(a - u) - (b + u)‖ ^ 2 = ‖a - u‖ ^ 2 - 2 * ⟪a - u, b + u⟫ + ‖b + u‖ ^ 2 :=
    norm_sub_sq_real _ _
  have e3 : (a - u) + (b + u) = a + b := by abel
  have e4 : ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + 2 * ⟪a, b⟫ + ‖b‖ ^ 2 := norm_add_sq_real _ _
  rw [e3] at e1
  have hnn : 0 ≤ ‖(a - u) - (b + u)‖ ^ 2 := by positivity
  unfold pairDefect
  rw [ha, hb] at e4
  nlinarith

lemma sum_defect_le_errQ (W : Fin 24 → E4) (σ : Equiv.Perm (Fin 24)) (Q : O4)
    (hW : ∀ i, ‖W i‖ = 1) : ∑ m, pairDefect W σ m ≤ errQ W σ Q := by
  unfold errQ
  rw [← σ.symm.sum_comp]
  simp only [Equiv.apply_symm_apply]
  rw [sum_fin24_pairs (fun r => ‖W (σ.symm r) - Q (root r)‖ ^ 2)]
  exact Finset.sum_le_sum (fun m _ => defect_le W σ Q hW m)

lemma sum_defect_le_tsig (W : Fin 24 → E4) (σ : Equiv.Perm (Fin 24)) (hW : ∀ i, ‖W i‖ = 1) :
    ∑ m, pairDefect W σ m ≤ tsig W σ :=
  le_tsig W σ (fun Q => sum_defect_le_errQ W σ Q hW)

/-- `PropPartner`, from Proposition 5.3 and the conclusion of a class B certificate with the partner
forms. -/
theorem prop_partner_of_rows (H53 : PropCapture) (HP : PartnerRowConcl) : PropPartner := by
  intro W σ hyp hε hlo hhi
  by_contra h
  push_neg at h
  have hs := sum_defect_le_tsig W σ hyp.1
  rcases le_or_gt (tsig W σ) (3 / 4) with h1 | h1
  · have := H53 W σ hyp h1
    linarith
  · exact HP W σ hyp hε hlo hhi ⟨h1.le, h⟩

end D4Packing.Capture
