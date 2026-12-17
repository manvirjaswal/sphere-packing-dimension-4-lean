/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Bridge.CoverBlock
import D4Packing.Bridge.CoverChain

/-!
# Lemma D.6 from the certificate of its search

The proof of Lemma D.6 (Section D.6) from the finite statement `CoverCheck` (`cover_sound`): by
induction on `k`, the first `k` vectors, in the order of `chain`, have a rounding which is, after a
permutation and sign changes, a matrix of level `k` of the certificate, since every other extension
is discarded by a bound that their line energy does not exceed.
-/

namespace D4Packing.Bridge
open Finset
noncomputable section

/-! ### Letters, cells and signs -/

theorem inCell_neg {l x : ℝ} (h : InCell l x) : InCell (-l) (-x) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  · exact Or.inr (Or.inr ⟨by rw [h1]; norm_num, by linarith⟩)
  · exact Or.inr (Or.inl ⟨by rw [h1]; norm_num, by linarith, by linarith⟩)
  · exact Or.inl ⟨by rw [h1], by linarith⟩

theorem inCell_sign (t : ℤ) (ht : t = 1 ∨ t = -1) {l : ℤ} {x : ℝ} (h : InCell ((l : ℝ) / 2) x) :
    InCell (((t * l : ℤ) : ℝ) / 2) ((t : ℝ) * x) := by
  rcases ht with rfl | rfl
  · have e1 : (((1 * l : ℤ) : ℝ)) / 2 = (l : ℝ) / 2 := by push_cast; ring
    have e2 : (((1 : ℤ) : ℝ)) * x = x := by push_cast; ring
    rw [e1, e2]
    exact h
  · have e1 : (((-1 * l : ℤ) : ℝ)) / 2 = -((l : ℝ) / 2) := by push_cast; ring
    have e2 : (((-1 : ℤ) : ℝ)) * x = -x := by push_cast; ring
    rw [e1, e2]
    exact inCell_neg h

/-- The letter (twice the rounding) of `x`: `1` if `x > ¼`, `−1` if `x < −¼`, else `0`. -/
def letter (x : ℝ) : ℤ := if 1 / 4 < x then 1 else if x < -(1 / 4) then -1 else 0

theorem inCell_letter (x : ℝ) : InCell ((letter x : ℝ) / 2) x := by
  unfold letter
  split_ifs with h1 h2
  · exact Or.inr (Or.inr ⟨by norm_num, h1.le⟩)
  · exact Or.inl ⟨by norm_num, h2.le⟩
  · exact Or.inr (Or.inl ⟨by norm_num, not_lt.mp h2, not_lt.mp h1⟩)

theorem letter_cases (x : ℝ) : letter x = -1 ∨ letter x = 0 ∨ letter x = 1 := by
  unfold letter
  split_ifs
  · exact Or.inr (Or.inr rfl)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)

/-! ### The added row and its sign -/

/-- The letters of the added vector against the first `k`, before its sign is chosen. -/
def row0 (k : ℕ) (x : Fin 12 → ℝ) : Fin 12 → ℤ := fun i => if i.val < k then letter (x i) else 0

theorem row0_lt (k : ℕ) (x : Fin 12 → ℝ) (i : Fin 12) (hi : i.val < k) :
    row0 k x i = letter (x i) := by
  unfold row0
  rw [ite_eq_left hi]

theorem row0_zero (k : ℕ) (x : Fin 12 → ℝ) (i : Fin 12) (hi : k ≤ i.val) : row0 k x i = 0 := by
  unfold row0
  rw [ite_eq_right (not_lt.mpr hi)]

theorem row0_cases (k : ℕ) (x : Fin 12 → ℝ) (i : Fin 12) :
    row0 k x i = -1 ∨ row0 k x i = 0 ∨ row0 k x i = 1 := by
  rcases Nat.lt_or_ge i.val k with h | h
  · rw [row0_lt k x i h]
    exact letter_cases _
  · rw [row0_zero k x i h]
    exact Or.inr (Or.inl rfl)

theorem first_nonzero (r0 : Fin 12 → ℤ) (h : ∃ i, r0 i ≠ 0) :
    ∃ i0, r0 i0 ≠ 0 ∧ ∀ j, r0 j ≠ 0 → i0 ≤ j := by
  have hne : (Finset.univ.filter fun i => r0 i ≠ 0).Nonempty := by
    obtain ⟨i, hi⟩ := h
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  refine ⟨(Finset.univ.filter fun i => r0 i ≠ 0).min' hne, ?_, fun j hj => ?_⟩
  · exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
  · exact Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)

/-- The sign `σ` of the added vector can be chosen so that its row of letters is one that the search
adds (`RowOK`). -/
theorem row_exists (k : ℕ)
    (x : Fin 12 → ℝ) : ∃ (σ : ℤ) (r : Fin 12 → ℤ), (σ = 1 ∨ σ = -1) ∧ RowOK k r
    ∧ ∀ i : Fin 12, i.val < k → r i = σ * letter (x i) := by
  have hlet := row0_cases k x
  by_cases h : ∃ i, row0 k x i ≠ 0
  · obtain ⟨i0, h0, hmin⟩ := first_nonzero _ h
    have hσ : row0 k x i0 = 1 ∨ row0 k x i0 = -1 := by
      rcases hlet i0 with h1 | h1 | h1
      · exact Or.inr h1
      · exact absurd h1 h0
      · exact Or.inl h1
    have hsq : row0 k x i0 * row0 k x i0 = 1 := by
      rcases hσ with h1 | h1 <;> rw [h1] <;> norm_num
    refine ⟨row0 k x i0, fun i => row0 k x i0 * row0 k x i, hσ,
      ⟨fun i => ?_, fun i hi => ?_, fun i hi => ?_⟩, fun i hi => ?_⟩
    · show row0 k x i0 * row0 k x i = -1 ∨ row0 k x i0 * row0 k x i = 0 ∨
        row0 k x i0 * row0 k x i = 1
      rcases hσ with h1 | h1 <;> rcases hlet i with h2 | h2 | h2 <;> rw [h1, h2] <;> norm_num
    · show row0 k x i0 * row0 k x i = 0
      rw [row0_zero k x i hi, mul_zero]
    · have hi' : row0 k x i0 * row0 k x i = -1 := hi
      have hne : row0 k x i ≠ 0 := fun h0' => by
        rw [h0', mul_zero] at hi'
        norm_num at hi'
      have hle := hmin i hne
      have hne2 : i0 ≠ i := fun he => by
        rw [← he, hsq] at hi'
        norm_num at hi'
      refine ⟨i0, lt_of_le_of_ne hle hne2, ?_⟩
      show row0 k x i0 * row0 k x i0 ≠ 0
      rw [hsq]
      norm_num
    · show row0 k x i0 * row0 k x i = row0 k x i0 * letter (x i)
      rw [row0_lt k x i hi]
  · have h' : ∀ i, row0 k x i = 0 := fun i => by
      by_contra hc
      exact h ⟨i, hc⟩
    refine ⟨1,
      fun i => row0 k x i, Or.inl rfl, ⟨hlet, fun i hi => row0_zero k x i hi, fun i hi => ?_⟩,
      fun i hi => ?_⟩
    · have hi' : row0 k x i = -1 := hi
      rw [h' i] at hi'
      norm_num at hi'
    · show row0 k x i = 1 * letter (x i)
      rw [row0_lt k x i hi, one_mul]

/-! ### The entries of an extension, and the index maps -/

theorem extZ_lt_lt (P : M12) (kk : Fin 12) (r : Fin 12 → ℤ) {i j : Fin 12} (hi : i.val < kk.val)
    (hj : j.val < kk.val) : extZ P kk r i j = P i j := by
  simp only [extZ, Matrix.of_apply]
  rw [ite_eq_left ⟨hi, hj⟩]

theorem extZ_lt_eq (P : M12) (kk : Fin 12) (r : Fin 12 → ℤ) {i : Fin 12} (hi : i.val < kk.val) :
    extZ P kk r i kk = r i := by
  simp only [extZ, Matrix.of_apply]
  rw [ite_eq_right (fun h => lt_irrefl _ h.2), ite_eq_left ⟨hi, trivial⟩]

theorem extZ_eq_lt (P : M12) (kk : Fin 12) (r : Fin 12 → ℤ) {j : Fin 12} (hj : j.val < kk.val) :
    extZ P kk r kk j = r j := by
  simp only [extZ, Matrix.of_apply]
  rw [ite_eq_right (fun h => lt_irrefl _ h.1), ite_eq_right (fun h => lt_irrefl _ h.1), ite_eq_left ⟨trivial, hj⟩]

theorem extZ_eq_eq (P : M12) (kk : Fin 12) (r : Fin 12 → ℤ) : extZ P kk r kk kk = 2 := by
  simp only [extZ, Matrix.of_apply]
  rw [ite_eq_right (fun h => lt_irrefl _ h.1), ite_eq_right (fun h => lt_irrefl _ h.1),
    ite_eq_right (fun h => lt_irrefl _ h.2),
    ite_eq_left trivial]

theorem pre_val (m : ℕ) (kk : Fin 12) (a : Fin (m + 2)) :
    (pre m kk a).val = if a.val ≤ m then a.val % 12 else kk.val := by
  unfold pre
  split_ifs <;> rfl

theorem pre_inj {m : ℕ} {kk : Fin 12} (hm : m < kk.val) : Function.Injective (pre m kk) := by
  intro a b h
  have h1 := congrArg Fin.val h
  rw [pre_val, pre_val] at h1
  have ha := a.isLt
  have hb := b.isLt
  have hkk := kk.isLt
  apply Fin.ext
  split_ifs at h1 <;> omega

theorem pre_lt {m : ℕ} {kk : Fin 12} (hm : m < kk.val) (a : Fin (m + 2)) :
    (pre m kk a).val < kk.val + 1 := by
  rw [pre_val]
  have hkk := kk.isLt
  split_ifs <;> omega

theorem lev_val (n : ℕ) (a : Fin n) : (lev n a).val = a.val % 12 := rfl

theorem lev_inj {n : ℕ} (hn : n ≤ 12) : Function.Injective (lev n) := by
  intro a b h
  have h1 := congrArg Fin.val h
  rw [lev_val, lev_val] at h1
  have ha := a.isLt
  have hb := b.isLt
  apply Fin.ext
  omega

theorem lev_lt {n : ℕ} (hn : n ≤ 12) (a : Fin n) : (lev n a).val < n := by
  rw [lev_val]
  have ha := a.isLt
  omega

theorem perm_lt {k : ℕ} {π : Equiv.Perm (Fin 12)}
    (hπ : ∀ i : Fin 12, k ≤ i.val → π i = i) (i : Fin 12)
    (hi : i.val < k) : (π i).val < k := by
  by_contra hcon
  have h1 : π (π i) = π i := hπ (π i) (not_lt.mp hcon)
  have h2 : π i = i := π.injective h1
  rw [h2] at hcon
  exact hcon hi

/-! ### The rounding of the first `k` vectors -/

/-- The inner products of the vectors `s_i w_π(i)`, `i < k`, lie in the cells of the letters of `C`.
-/
def Cells (C : M12) (k : ℕ) (w : Fin 12 → E4) (π : Equiv.Perm (Fin 12)) (s : Fin 12 → ℝ) : Prop :=
  ∀ i j : Fin 12, i.val < k → j.val < k → i ≠ j →
    InCell ((C i j : ℝ) / 2) (s i * s j * inner ℝ (w (π i)) (w (π j)))

/-- The vectors `s_{e(a)} w_{π(e(a))}` of a block. -/
def subU (w : Fin 12 → E4) (π : Equiv.Perm (Fin 12)) (s : Fin 12 → ℝ) {n : ℕ}
    (e : Fin n → Fin 12) : Fin n → E4 :=
  fun a => s (e a) • w (π (e a))

theorem abs_pm {t : ℝ} (h : t = 1 ∨ t = -1) : |t| = 1 := by
  rcases h with h | h <;> rw [h] <;> norm_num

theorem subU_norm {w : Fin 12 → E4} (hw : ∀ i, ‖w i‖ = 1) (π : Equiv.Perm (Fin 12)) {s : Fin 12 → ℝ}
    (hs : ∀ i, s i = 1 ∨ s i = -1) {n : ℕ} (e : Fin n → Fin 12) (a : Fin n) :
    ‖subU w π s e a‖ = 1 := by
  show ‖s (e a) • w (π (e a))‖ = 1
  rw [norm_smul, hw, mul_one, Real.norm_eq_abs]
  exact abs_pm (hs (e a))

theorem subU_inner (w : Fin 12 → E4) (π : Equiv.Perm (Fin 12)) (s : Fin 12 → ℝ) {n : ℕ}
    (e : Fin n → Fin 12)
    (a b : Fin n) :
    inner ℝ (subU w π s e a) (subU w π s e b) =
        s (e a) * s (e b) * inner ℝ (w (π (e a))) (w (π (e b))) := by
  show inner ℝ (s (e a) • w (π (e a))) (s (e b) • w (π (e b))) = _
  rw [real_inner_smul_left, real_inner_smul_right]
  ring

theorem subU_en (w : Fin 12 → E4) {k : ℕ} {π : Equiv.Perm (Fin 12)}
    (hπ : ∀ i : Fin 12, k ≤ i.val → π i = i)
    {s : Fin 12 → ℝ} (hs : ∀ i, s i = 1 ∨ s i = -1) {n : ℕ} (e : Fin n → Fin 12)
    (he : Function.Injective e)
    (hek : ∀ a, (e a).val < k) : En (subU w π s e) ≤ EnS w (lt12 k) :=
  en_le_enS w (lt12 k) (fun a => π (e a)) (fun _ _ h => he (π.injective h))
    (fun a => mem_lt12.mpr (perm_lt hπ _ (hek a))) (fun a => s (e a)) (fun a => hs (e a))

/-- A block with `2𝒟 > 8b` by an eigenvalue enclosure is impossible when the first `k` vectors have
line energy at most `b`. -/
theorem block_phi_false {w : Fin 12 → E4} (hw : ∀ i, ‖w i‖ = 1) (C : M12) (k : ℕ)
    (π : Equiv.Perm (Fin 12))
    (s : Fin 12 → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1) (hπ : ∀ i : Fin 12, k ≤ i.val → π i = i)
    (hc : Cells C k w π s) (b : ℚ) (hE : EnS w (lt12 k) ≤ 2 * (b : ℝ)) {n : ℕ} (e : Fin n → Fin 12)
    (he : Function.Injective e) (hek : ∀ a, (e a).val < k)
    (hd : ∀ i : Fin 12, i.val < k → C i i = 2)
    (h : RawPhiGt (blockZ C e) (8 * b)) : False := by
  have h1 := phi_dead (subU w π s e) (fun a => subU_norm hw π hs e a) (blockZ C e)
    (fun a => hd _ (hek a))
    (fun a b hab => by
      rw [subU_inner]
      exact hc (e a) (e b) (hek a) (hek b) (fun h => hab (he h))) b h
  have h2 := subU_en w hπ hs e he hek
  linarith

/-- A matrix with a Lagrangian bound `> b` is impossible when the first `k` vectors have line energy
at most `b`. -/
theorem block_lag_false {w : Fin 12 → E4} (hw : ∀ i, ‖w i‖ = 1)
    (hcap : ∀ i j, i ≠ j → |inner ℝ (w i) (w j)| ≤ 891 / 1024) (C : M12) (k : ℕ)
    (π : Equiv.Perm (Fin 12))
    (s : Fin 12 → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1) (hπ : ∀ i : Fin 12, k ≤ i.val → π i = i)
    (hc : Cells C k w π s) (b : ℚ) (hE : EnS w (lt12 k) ≤ 2 * (b : ℝ)) {n : ℕ} (e : Fin n → Fin 12)
    (he : Function.Injective e) (hek : ∀ a, (e a).val < k) (hv : Valid k C)
    (h : LagGt (blockZ C e) b) : False := by
  have h1 := lag_dead (subU w π s e) (fun a => subU_norm hw π hs e a) (blockZ C e)
    (fun a => hv.2.1 _ (hek a))
    (fun a b hab => hv.2.2 (e a) (e b) (hek a) (hek b) (fun h => hab (he h)))
    (fun a b hab => by
      rw [subU_inner]
      exact hc (e a) (e b) (hek a) (hek b) (fun h => hab (he h)))
    (fun a b hab => by
      rw [subU_inner, abs_mul, abs_mul, abs_pm (hs (e a)), abs_pm (hs (e b)), one_mul, one_mul]
      exact hcap _ _ (fun h => hab (he (π.injective h)))) b h
  have h2 := subU_en w hπ hs e he hek
  linarith

/-- Adding the vector `w_k` with sign `σ`: the inner products lie in the cells of the extended
matrix. -/
theorem cells_ext (w : Fin 12 → E4) (P : M12) (k : ℕ) (hk : k < 12) (π : Equiv.Perm (Fin 12))
    (s : Fin 12 → ℝ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (hπ : ∀ i : Fin 12, k ≤ i.val → π i = i)
    (hc : Cells P k w π s) (σ : ℤ)
    (hσ : σ = 1 ∨ σ = -1) (r : Fin 12 → ℤ)
    (hr : ∀ i : Fin 12, i.val < k → r i = σ * letter (s i * inner ℝ (w (π i)) (w ⟨k, hk⟩))) :
    ∃ s' : Fin 12 → ℝ, (∀ i, s' i = 1 ∨ s' i = -1) ∧ Cells (extZ P ⟨k, hk⟩ r) (k + 1) w π s' := by
  have hσR : (σ : ℝ) = 1 ∨ (σ : ℝ) = -1 := by
    rcases hσ with h | h <;> rw [h] <;> norm_num
  refine ⟨fun i => if i = ⟨k, hk⟩ then (σ : ℝ) else s i, fun i => ?_, fun i j hi hj hij => ?_⟩
  · show (if i = ⟨k, hk⟩ then (σ : ℝ) else s i) = 1 ∨ (if i = ⟨k, hk⟩ then (σ : ℝ) else s i) = -1
    by_cases h : i = ⟨k, hk⟩
    · rw [ite_eq_left h]
      exact hσR
    · rw [ite_eq_right h]
      exact hs i
  · show InCell ((extZ P ⟨k, hk⟩ r i j : ℝ) / 2)
      ((if i = ⟨k, hk⟩ then (σ : ℝ) else s i) * (if j = ⟨k, hk⟩ then (σ : ℝ) else s j)
        * inner ℝ (w (π i)) (w (π j)))
    have hkk : π ⟨k, hk⟩ = ⟨k, hk⟩ := hπ _ le_rfl
    rcases Nat.lt_or_ge i.val k with hik | hik
    · have hi' : i ≠ ⟨k, hk⟩ := fun h => by
        rw [h] at hik
        exact lt_irrefl _ hik
      rcases Nat.lt_or_ge j.val k with hjk | hjk
      · have hj' : j ≠ ⟨k, hk⟩ := fun h => by
          rw [h] at hjk
          exact lt_irrefl _ hjk
        rw [extZ_lt_lt P ⟨k, hk⟩ r hik hjk, ite_eq_right hi', ite_eq_right hj']
        exact hc i j hik hjk hij
      · have hj' : j = ⟨k, hk⟩ := Fin.ext (show j.val = k by omega)
        rw [hj', extZ_lt_eq P ⟨k, hk⟩ r hik, hr i hik, ite_eq_right hi', ite_eq_left rfl, hkk]
        have e : s i * (σ : ℝ) * inner ℝ (w (π i)) (w ⟨k, hk⟩)
            = (σ : ℝ) * (s i * inner ℝ (w (π i)) (w ⟨k, hk⟩)) := by ring
        rw [e]
        exact inCell_sign σ hσ (inCell_letter _)
    · have hi' : i = ⟨k, hk⟩ := Fin.ext (show i.val = k by omega)
      have hjk : j.val < k := by
        by_contra hcon
        exact hij (hi'.trans (Fin.ext (show k = j.val by omega)))
      have hj' : j ≠ ⟨k, hk⟩ := fun h => by
        rw [h] at hjk
        exact lt_irrefl _ hjk
      rw [hi', extZ_eq_lt P ⟨k, hk⟩ r hjk, hr j hjk, ite_eq_left rfl, ite_eq_right hj', hkk]
      have ec : inner ℝ (w ⟨k, hk⟩) (w (π j)) = inner ℝ (w (π j)) (w ⟨k, hk⟩) := real_inner_comm _ _
      have e : (σ : ℝ) * s j * inner ℝ (w ⟨k, hk⟩) (w (π j))
          = (σ : ℝ) * (s j * inner ℝ (w (π j)) (w ⟨k, hk⟩)) := by
        rw [ec]
        ring
      rw [e]
      exact inCell_sign σ hσ (inCell_letter _)

/-- A permutation and sign changes of the matrix carry the rounding along. -/
theorem cells_perm (w : Fin 12 → E4) (C U : M12) (k : ℕ) (π : Equiv.Perm (Fin 12)) (s : Fin 12 → ℝ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (hπ : ∀ i : Fin 12, k ≤ i.val → π i = i) (hc : Cells C k w π s)
    (h : SignedPerm k C U) :
    ∃ (π2 : Equiv.Perm (Fin 12)) (s2 : Fin 12 → ℝ), (∀ i, s2 i = 1 ∨ s2 i = -1)
      ∧ (∀ i : Fin 12, k ≤ i.val → π2 i = i) ∧ Cells U k w π2 s2 := by
  obtain ⟨p, d, hp, hd, hU⟩ := h
  refine ⟨p.trans π,
      fun i => (d i : ℝ) * s (p i), fun i => ?_, fun i hi => ?_, fun i j hi hj hij => ?_⟩
  · show (d i : ℝ) * s (p i) = 1 ∨ (d i : ℝ) * s (p i) = -1
    rcases hd i with h | h <;> rcases hs (p i) with h' | h' <;> rw [h, h'] <;> norm_num
  · show π (p i) = i
    rw [hp i hi, hπ i hi]
  · show InCell ((U i j : ℝ) / 2)
      ((d i : ℝ) * s (p i) * ((d j : ℝ) * s (p j)) * inner ℝ (w (π (p i))) (w (π (p j))))
    have h1 := hc (p i) (p j) (perm_lt hp i hi) (perm_lt hp j hj) (fun h => hij (p.injective h))
    have hdd : d i * d j = 1 ∨ d i * d j = -1 := by
      rcases hd i with h | h <;> rcases hd j with h' | h' <;> rw [h, h'] <;> norm_num
    have h2 := inCell_sign (d i * d j) hdd h1
    have e : (d i : ℝ) * s (p i) * ((d j : ℝ) * s (p j)) * inner ℝ (w (π (p i))) (w (π (p j)))
        = ((d i * d j : ℤ) : ℝ) * (s (p i) * s (p j) * inner ℝ (w (π (p i))) (w (π (p j)))) := by
      push_cast
      ring
    rw [hU i j hi hj, e]
    exact h2

/-! ### The induction -/

/-- The first `k` vectors have, after a permutation and sign changes, the rounding of a matrix of
level `k`. -/
def Inv (R : ℕ → List M12) (w : Fin 12 → E4) (k : ℕ) : Prop :=
  ∃ P, P ∈ R k ∧ Valid k P ∧ ∃ (π : Equiv.Perm (Fin 12)) (s : Fin 12 → ℝ), (∀ i, s i = 1 ∨ s i = -1)
    ∧ (∀ i : Fin 12, k ≤ i.val → π i = i) ∧ Cells P k w π s

theorem inv_step (E0 : ℚ) (R : ℕ → List M12) (hStep : StepOK E0 R) (w : Fin 12 → E4)
    (hw : ∀ i, ‖w i‖ = 1)
    (hcap : ∀ i j, i ≠ j → |inner ℝ (w i) (w j)| ≤ 891 / 1024)
    (hE : ∀ j, 1 ≤ j → j ≤ 12 → EnS w (lt12 j) ≤ 2 * ((beta E0 j : ℚ) : ℝ))
    (k : ℕ) (hk1 : 1 ≤ k) (hk : k < 12) (h : Inv R w k) : Inv R w (k + 1) := by
  obtain ⟨P, hP, hPv, π, s, hs, hπ, hc⟩ := h
  obtain ⟨σ, r, hσ, hrow, hr⟩ := row_exists k (fun i => s i * inner ℝ (w (π i)) (w ⟨k, hk⟩))
  obtain ⟨s', hs', hc'⟩ := cells_ext w P k hk π s hs hπ hc σ hσ r hr
  have hπ' : ∀ i : Fin 12, k + 1 ≤ i.val → π i = i := fun i hi => hπ i (by omega)
  have hCd : ∀ i : Fin 12, i.val < k + 1 → extZ P ⟨k, hk⟩ r i i = 2 := by
    intro i hi
    rcases Nat.lt_or_ge i.val k with hik | hik
    · rw [extZ_lt_lt P ⟨k, hk⟩ r hik hik]
      exact hPv.2.1 i hik
    · have hi' : i = ⟨k, hk⟩ := Fin.ext (show i.val = k by omega)
      rw [hi']
      exact extZ_eq_eq P ⟨k, hk⟩ r
  have hEk := hE (k + 1) (by omega) (by omega)
  rcases hStep k hk1 hk P hP r hrow with ⟨m, hm, hphi⟩ | ⟨U, hSP, hUv, hor⟩
  · exact (block_phi_false hw _ (k + 1) π s' hs' hπ' hc' _ hEk (pre m ⟨k, hk⟩) (pre_inj hm)
      (fun a => pre_lt hm a) hCd hphi).elim
  · obtain ⟨π2, s2, hs2, hπ2, hc2⟩ := cells_perm w _ U (k + 1) π s' hs' hπ' hc' hSP
    rcases hor with hmem | hlag
    · exact ⟨U, hmem, hUv, π2, s2, hs2, hπ2, hc2⟩
    · exact (block_lag_false hw hcap U (k + 1) π2 s2 hs2 hπ2 hc2 _ hEk (lev (k + 1))
        (lev_inj (by omega))
        (fun a => lev_lt (by omega) a) hUv hlag).elim

theorem inv_all (E0 : ℚ) (R : ℕ → List M12) (h1 : ∃ P, P ∈ R 1 ∧ Valid 1 P) (hStep : StepOK E0 R)
    (w : Fin 12 → E4) (hw : ∀ i, ‖w i‖ = 1)
    (hcap : ∀ i j, i ≠ j → |inner ℝ (w i) (w j)| ≤ 891 / 1024)
    (hE : ∀ j, 1 ≤ j → j ≤ 12 → EnS w (lt12 j) ≤ 2 * ((beta E0 j : ℚ) : ℝ)) :
    ∀ d, d ≤ 11 → Inv R w (d + 1)
  | 0, _ => by
      obtain ⟨P, hP, hPv⟩ := h1
      exact ⟨P, hP, hPv, 1, fun _ => 1, fun _ => Or.inl rfl, fun _ _ => rfl,
        fun i j hi hj hij => absurd (Fin.ext (by omega)) hij⟩
  | d + 1, hd => inv_step E0 R hStep w hw hcap hE (d + 1) (by omega) (by omega)
      (inv_all E0 R h1 hStep w hw hcap hE d (by omega))

theorem sg_decide {t : ℝ} (ht : t = 1 ∨ t = -1) : sg (decide (t < 0)) = t := by
  rcases ht with h | h <;> rw [h] <;> simp [sg]

/-- Twice the line energy of 12 vectors is twice the sum `Σ_{i<j} dist(|⟨v_i, v_j⟩|, {0, ½})²` of
Lemma D.6. -/
theorem enS_univ (v : Fin 12 → E4) :
    EnS v Finset.univ = 2 * ∑ i, ∑ j, if i < j then dist2abs (inner ℝ (v i) (v j)) else 0 := by
  unfold EnS
  rw [sum_sum_eq_two_lt (fun i j => gE v i j) (gE_symm v)]
  have e1 : ∑ i, gE v i i = 0 := Finset.sum_eq_zero fun i _ => gE_self v i
  have e2 : ∑ i : Fin 12, ∑ j : Fin 12, (if i < j then gE v i j else 0)
      = ∑ i : Fin 12, ∑ j : Fin 12, if i < j then dist2abs (inner ℝ (v i) (v j)) else 0 :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      by_cases hij : i < j
      · rw [ite_eq_left hij, ite_eq_left hij, dist2abs_eq]
        unfold gE
        rw [ite_eq_left (ne_of_lt hij)]
      · rw [ite_eq_right hij, ite_eq_right hij]
  rw [e1, e2, add_zero]

/-- Lemma D.6 from the certificate of its search: if `CoverCheck Ls E0` holds, then every 12 unit
vectors of `ℝ⁴` with `|⟨v_i, v_j⟩| ≤ 3564/4096` for `i ≠ j` and
`Σ_{i<j} dist(|⟨v_i, v_j⟩|, {0, ½})² ≤ E0` have a rounding equal, after a permutation and sign
changes, to one of the matrices `Ls c / 2`. -/
theorem cover_sound {ι : Type} (Ls : ι → Fin 12 → Fin 12 → ℤ) (E0 : ℚ) (h : CoverCheck Ls E0) :
    RoundCover (fun c => Matrix.of fun i j => (Ls c i j : ℝ) / 2) ((E0 : ℚ) : ℝ) := by
  obtain ⟨R, h1, hStep, hFin⟩ := h
  intro v hv hcapv hsum
  have hEn : EnS v Finset.univ ≤ 2 * ((E0 : ℚ) : ℝ) := by
    rw [enS_univ]
    linarith
  obtain ⟨π0, hch⟩ := chain v
  have hw : ∀ i, ‖(v ∘ π0) i‖ = 1 := fun i => hv (π0 i)
  have hcap : ∀ i j, i ≠ j → |inner ℝ ((v ∘ π0) i) ((v ∘ π0) j)| ≤ 891 / 1024 := fun i j hij => by
    have := hcapv (π0 i) (π0 j) (fun h => hij (π0.injective h))
    norm_num at this ⊢
    exact this
  have hE : ∀ j, 1 ≤ j → j ≤ 12 → EnS (v ∘ π0) (lt12 j) ≤ 2 * ((beta E0 j : ℚ) : ℝ) := by
    intro j hj1 hj12
    have h1' := hch j hj1 hj12
    have hj : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    have h2 : (j : ℝ) * ((j : ℝ) - 1) * EnS v Finset.univ ≤
        (j : ℝ) * ((j : ℝ) - 1) * (2 * ((E0 : ℚ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hEn (mul_nonneg (by linarith) (by linarith))
    unfold beta
    push_cast
    linarith
  obtain ⟨P, hP, -, π, s, hs, -, hc⟩ := inv_all E0 R h1 hStep (v ∘ π0) hw hcap hE 11 le_rfl
  obtain ⟨c, p, d, hd, hF⟩ := hFin P hP
  have hsgn : ∀ i, (d i : ℝ) * s (p i) = 1 ∨ (d i : ℝ) * s (p i) = -1 := fun i => by
    rcases hd i with h | h <;> rcases hs (p i) with h' | h' <;> rw [h, h'] <;> norm_num
  refine ⟨c, p.trans (π.trans π0), fun i => decide ((d i : ℝ) * s (p i) < 0), fun i j hij => ?_⟩
  show InCell ((Ls c i j : ℝ) / 2)
    (sg (decide ((d i : ℝ) * s (p i) < 0)) * sg (decide ((d j : ℝ) * s (p j) < 0))
      * inner ℝ (v (π0 (π (p i)))) (v (π0 (π (p j)))))
  rw [sg_decide (hsgn i), sg_decide (hsgn j)]
  have h1' := hc (p i) (p j) (p i).isLt (p j).isLt (fun h => hij (p.injective h))
  have hdd : d i * d j = 1 ∨ d i * d j = -1 := by
    rcases hd i with h | h <;> rcases hd j with h' | h' <;> rw [h, h'] <;> norm_num
  have h2 := inCell_sign (d i * d j) hdd h1'
  have hdi : d i * d i = 1 := by rcases hd i with h | h <;> rw [h] <;> norm_num
  have hdj : d j * d j = 1 := by rcases hd j with h | h <;> rw [h] <;> norm_num
  have eL : d i * d j * P (p i) (p j) = Ls c i j := by
    rw [← hF i j]
    linear_combination (Ls c i j * (d j * d j)) * hdi + Ls c i j * hdj
  have e : (d i : ℝ) * s (p i) * ((d j : ℝ) * s (p j)) * inner ℝ (v (π0 (π (p i))))
      (v (π0 (π (p j))))
      = ((d i * d j : ℤ) : ℝ) *
          (s (p i) * s (p j) * inner ℝ ((v ∘ π0) (π (p i))) ((v ∘ π0) (π (p j)))) := by
    push_cast
    simp only [Function.comp_apply]
    ring
  rw [eL] at h2
  rw [e]
  exact h2

end

end D4Packing.Bridge
