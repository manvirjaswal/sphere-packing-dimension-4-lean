/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Cases.Pairs.Table4
import D4Packing.Cases.Pairs.Table2Rest
import D4Packing.Cases.Pairs.Assembly

/-!
# The pair (26,24) outside the slices of Table 4 (Section E.2)

The part of the plane of the two outer norms `p ≤ q` outside the slices of Table 4: with
`p ≤ 2.493552` through the slices of Lemma 6.7 (a) (`pole_core`), and with `p > 2.493552` through
Lemma 6.7 (b) (`far2624`).
-/

namespace D4Packing.CasePairs

open D4Packing.PackingBounds Real Finset D4Packing.Cases

/-! ### `p ≤ 2.493552` -/

/-- The part outside the slices of Table 4, for one slice `[ℓ, R]` of Table 2 with its parameters of
(6.1) and its certificate: if the slice contains `p` and `q ≥ max{ℓ, u}`, then
`24 − Σ K₁ ≥ jχ(M) + χ(d − jM) − K₁(ℓ) − K₁(max{ℓ, u}) > 0.00008`. -/
theorem pole_core (e : Slice241) (u : ℝ) (hP : PoleHyp e) (hC : Close2624 e u)
    (hno : ¬ Pole25Sol 24 e.h e.a e.b e.R) (y : Fin 26 → E4) (hsep : Sep 2 y)
    (hin : ∀ i : Fin 26, i.val < 24 → 2 ≤ ‖y i‖ ∧ ‖y i‖ ≤ 2.11525)
    (hp : e.ℓ ≤ ‖y i24‖ ∧ ‖y i24‖ ≤ e.R) (hq : max e.ℓ u ≤ ‖y i25‖) :
    ∑ i, K1 ‖y i‖ < 24 - 0.00008 := by
  obtain ⟨hR2, hR264, hd, hh, ha, hb, P1, P2, P3, P4, hj1, hj2, hℓ2, -⟩ := hP
  set yin : Fin 24 → E4 := fun j => y j.castSucc.castSucc with hyin
  have hinj : ∀ a b : Fin 24, a ≠ b → (a.castSucc.castSucc : Fin 26) ≠ b.castSucc.castSucc :=
      fun a b hab h =>
    hab (Fin.castSucc_injective _ (Fin.castSucc_injective _ h))
  have hsepin : ∀ a b, a ≠ b → 2 ≤ dist (yin a) (yin b) := fun a b hab => hsep _ _ (hinj a b hab)
  have hsep' : ∀ a, 2 ≤ dist (yin a) (y i24) := fun a => hsep _ _ (fun h => by
    have := congrArg Fin.val h; simp [i24] at this; omega)
  have hyi : ∀ a, 2 ≤ ‖yin a‖ ∧ ‖yin a‖ ≤ 2.11525 := fun a => hin _ (cc_lt a)
  have hΔ := lem_pole 24 (by norm_num) 2.11525 e.R e.d e.h e.a e.b (by norm_num)
      (by norm_num) hR2 hR264
    hd hh ha hb P1 P2 P3 P4 hno yin (y i24) hsepin hsep' hyi ⟨by linarith [hp.1], hp.2⟩
  have key := core_gen yin hyi e.d _ e.j hj1 hj2 hΔ hC
  rw [sum26]
  have h1 : K1 ‖y i24‖ ≤ K1 e.ℓ := K1_anti hℓ2 hp.1
  have h2 : K1 ‖y i25‖ ≤ K1 (max e.ℓ u) := K1_anti (le_trans hℓ2 (le_max_left _ _)) hq
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at key
  simp only [hyin] at key
  push_cast at key
  linarith

/-! ### `p > 2.493552` -/

/-- The pair (26,24) with both outer norms above `2.493552`: by Lemma 6.7 (b) the 24 inner points
lose more than `𝓛(S_*)`, and the two outer points weigh at most `2K₁(2.493552) < 𝓛(S_*)` (Remark
6.8), so `Σ K₁ < 24`. -/
theorem far2624 (hstab : LemStabpoleRestricted) (y : Fin 26 → E4) (hsep : Sep 2 y)
    (hin : ∀ i : Fin 26, i.val < 24 → 2 ≤ ‖y i‖ ∧ ‖y i‖ ≤ 2.11525)
    (hout : ∀ i : Fin 26, 24 ≤ i.val → 2.493552 ≤ ‖y i‖ ∧ ‖y i‖ ≤ 2.572730) :
    ∑ i, K1 ‖y i‖ < 24 := by
  set yin : Fin 24 → E4 := fun j => y j.castSucc.castSucc with hyin
  have hinj : ∀ a b : Fin 24, a ≠ b → (a.castSucc.castSucc : Fin 26) ≠ b.castSucc.castSucc :=
      fun a b hab h =>
    hab (Fin.castSucc_injective _ (Fin.castSucc_injective _ h))
  have hsepin : ∀ a b, a ≠ b → 2 ≤ dist (yin a) (yin b) := fun a b hab => hsep _ _ (hinj a b hab)
  have hsep' : ∀ a, 2 ≤ dist (yin a) (y i24) := fun a => hsep _ _ (fun h => by
    have := congrArg Fin.val h; simp [i24] at this; omega)
  have hyi : ∀ a, 2 ≤ ‖yin a‖ ∧ ‖yin a‖ ≤ 2.11525 := fun a => hin _ (cc_lt a)
  have h24 := hout i24 (by simp [i24])
  have h25 := hout i25 (by simp [i25])
  have hb := onepole_b hstab yin (y i24) hsepin hsep' hyi ⟨by linarith [h24.1], by linarith [h24.2]⟩
  rw [sum_lossL, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hb
  simp only [hyin] at hb
  push_cast at hb
  have k24 : K1 ‖y i24‖ ≤ K1 2.493552 := K1_anti (by norm_num) h24.1
  have k25 : K1 ‖y i25‖ ≤ K1 2.493552 := K1_anti (by norm_num) h25.1
  rw [sum26]
  linarith [two_K1_2493_lt]

end D4Packing.CasePairs
