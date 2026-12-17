/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Bridge.Count

/-!
# Matched points and partners

The matched points of a `(4,24,318/625)` code, those in a nearly antipodal pair; the partner
`w_{i'}` of a matched point `w_i`; and the indicators of the matched points, of the unmatched
points, and of the matched points outside a given nearly antipodal pair, with their sums `2m`,
`24 − 2m` and `2m − 2`. They sort the pairs into the sets `𝖠, 𝖡, 𝖢, 𝖣` of Section D.2.
-/

namespace D4Packing.Bridge
open Finset
noncomputable section
open Classical

/-- `w_i` lies in a nearly antipodal pair. -/
def Matched (W : Fin 24 → E4) (i : Fin 24) : Prop := ∃ j, Strong W i j

/-- The other point of the nearly antipodal pair of `w_i` (`i` itself if `w_i` is in no nearly
antipodal pair). -/
def partner (W : Fin 24 → E4) (i : Fin 24) : Fin 24 :=
    if h : Matched W i then Classical.choose h else i

theorem strong_partner {W : Fin 24 → E4} {i : Fin 24} (h : Matched W i) :
    Strong W i (partner W i) := by
  unfold partner
  rw [dite_eq_left h]
  exact Classical.choose_spec h

theorem partner_unmatched {W : Fin 24 → E4} {i : Fin 24} (h : ¬ Matched W i) : partner W i = i := by
  unfold partner
  rw [dite_eq_right h]

theorem partner_eq {W : Fin 24 → E4} (hW : IsCode (318 / 625) W) {i j : Fin 24} (h : Strong W i j) :
    partner W i = j :=
  strong_unique hW (strong_partner ⟨j, h⟩) h

theorem matched_partner {W : Fin 24 → E4} {i : Fin 24} (h : Matched W i) :
    Matched W (partner W i) :=
  ⟨i, (strong_partner h).symm⟩

theorem partner_partner {W : Fin 24 → E4} (hW : IsCode (318 / 625) W) (i : Fin 24) :
    partner W (partner W i) = i := by
  by_cases h : Matched W i
  · exact partner_eq hW (strong_partner h).symm
  · rw [partner_unmatched h, partner_unmatched h]

theorem matched_partner_iff {W : Fin 24 → E4} (i : Fin 24) :
    Matched W (partner W i) ↔ Matched W i := by
  constructor
  · intro h
    by_contra hn
    rw [partner_unmatched hn] at h
    exact hn h
  · exact matched_partner

theorem partner_ne {W : Fin 24 → E4} (hW : IsCode (318 / 625) W) {i : Fin 24} (h : Matched W i) :
    partner W i ≠ i := fun e => (strong_partner h).ne hW.unit e.symm

theorem strong_iff {W : Fin 24 → E4} (hW : IsCode (318 / 625) W) (i j : Fin 24) :
    Strong W i j ↔ Matched W i ∧ j = partner W i :=
  ⟨fun h => ⟨⟨j, h⟩, (partner_eq hW h).symm⟩, fun ⟨h, e⟩ => e ▸ strong_partner h⟩

/-- The partner map as a permutation. -/
def partnerPerm (W : Fin 24 → E4) (hW : IsCode (318 / 625) W) : Equiv.Perm (Fin 24) :=
  Function.Involutive.toPerm (partner W) (partner_partner hW)

theorem partnerPerm_apply (W : Fin 24 → E4) (hW : IsCode (318 / 625) W) (i : Fin 24) :
    partnerPerm W hW i = partner W i := rfl

theorem card_matched {W : Fin 24 → E4} (hW : IsCode (318 / 625) W) :
    (Finset.univ.filter (Matched W)).card = 2 * mStrong W := by
  have himg : Finset.univ.filter (Matched W)
      = (strongPairs W ×ˢ (Finset.univ : Finset Bool)).image endpt := by
    ext i
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨_, j, hj⟩
      rcases lt_or_gt_of_ne (hj.ne hW.unit) with h | h
      · exact ⟨((i, j), false),
          Finset.mem_product.mpr ⟨mem_strongPairs.mpr ⟨h, hj⟩, Finset.mem_univ _⟩, rfl⟩
      · exact ⟨((j, i), true),
          Finset.mem_product.mpr ⟨mem_strongPairs.mpr ⟨h, hj.symm⟩, Finset.mem_univ _⟩, rfl⟩
    · rintro ⟨⟨p, b⟩, hp, rfl⟩
      have hp' := mem_strongPairs.mp (Finset.mem_product.mp hp).1
      cases b
      · exact ⟨Finset.mem_univ _, p.2, hp'.2⟩
      · exact ⟨Finset.mem_univ _, p.1, hp'.2.symm⟩
  rw [himg, Finset.card_image_of_injOn (endpt_injOn hW), Finset.card_product, ← mStrong_eq]
  simp
  ring

/-- The indicator of the matched points. -/
def iM (W : Fin 24 → E4) (j : Fin 24) : ℝ := if Matched W j then 1 else 0

/-- The indicator of the unmatched points. -/
def iU (W : Fin 24 → E4) (j : Fin 24) : ℝ := 1 - iM W j

/-- The indicator of `j = i`. -/
def iE (i j : Fin 24) : ℝ := if j = i then 1 else 0

/-- For a matched `i`: the indicator of the matched points outside the nearly antipodal pair of `i`.
-/
def iB (W : Fin 24 → E4) (i j : Fin 24) : ℝ := iM W j - iE i j - iE (partner W i) j

theorem iM_pos {W : Fin 24 → E4} {j : Fin 24} (h : Matched W j) : iM W j = 1 := ite_eq_left h
theorem iM_neg {W : Fin 24 → E4} {j : Fin 24} (h : ¬ Matched W j) : iM W j = 0 := ite_eq_right h
theorem iU_pos {W : Fin 24 → E4} {j : Fin 24} (h : ¬ Matched W j) : iU W j = 1 := by
  unfold iU; rw [iM_neg h]; ring
theorem iU_neg {W : Fin 24 → E4} {j : Fin 24} (h : Matched W j) : iU W j = 0 := by
  unfold iU; rw [iM_pos h]; ring

theorem sum_iM {W : Fin 24 → E4} (hW : IsCode (318 / 625) W) :
    ∑ j, iM W j = 2 * (mStrong W : ℝ) := by
  unfold iM
  rw [Finset.sum_boole, card_matched hW]
  push_cast
  ring

theorem sum_iE (i : Fin 24) : ∑ j, iE i j = 1 := by
  unfold iE
  simp

theorem sum_iU {W : Fin 24 → E4} (hW : IsCode (318 / 625) W) :
    ∑ j, iU W j = 24 - 2 * (mStrong W : ℝ) := by
  unfold iU
  rw [Finset.sum_sub_distrib, sum_iM hW]
  simp

theorem sum_iB {W : Fin 24 → E4} (hW : IsCode (318 / 625) W) (i : Fin 24) :
    ∑ j, iB W i j = 2 * (mStrong W : ℝ) - 2 := by
  unfold iB
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, sum_iM hW, sum_iE, sum_iE]
  ring

theorem iM_partner {W : Fin 24 → E4} (i : Fin 24) : iM W (partner W i) = iM W i := by
  unfold iM
  by_cases h : Matched W i
  · rw [ite_eq_left h, ite_eq_left (matched_partner h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ((matched_partner_iff i).mp h'))]

theorem iB_partner {W : Fin 24 → E4} (hW : IsCode (318 / 625) W) (i j : Fin 24) :
    iB W (partner W i) j = iB W i j := by
  unfold iB
  rw [partner_partner hW]
  ring

theorem iB_eq {W : Fin 24 → E4} (hW : IsCode (318 / 625) W) {i : Fin 24}
    (hi : Matched W i) (j : Fin 24) :
    iB W i j = if Matched W j ∧ j ≠ i ∧ j ≠ partner W i then 1 else 0 := by
  unfold iB iE
  by_cases h1 : j = i
  · subst h1
    have hne : j ≠ partner W j := fun e => partner_ne hW hi e.symm
    rw [iM_pos hi]
    simp [hne]
  · by_cases h2 : j = partner W i
    · subst h2
      rw [iM_pos (matched_partner hi)]
      simp [h1]
    · by_cases h3 : Matched W j
      · rw [iM_pos h3]; simp [h1, h2, h3]
      · rw [iM_neg h3]; simp [h1, h2, h3]

end

end D4Packing.Bridge
