/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.Ineq26Poly
import D4Packing.Flags.Scalar.Moments

/-!
# Values of the polynomials of (2.6)

The real values of `Uc`, `G2`, `Gt` and of the substitution `homAux`, and the identity
`Σ_{n≤42} qHi n (𝔼 zⁿ − 𝔼 zⁿ|_{s=0}) = s Gt(T₅, s)` with `s = T₄ − 1/2`.
-/

namespace D4Packing.Scalar

open D4Packing.CellBounds Finset D4Packing.PackingBounds

theorem pv_range'_map {α : Type} (ev : α → ℝ) (f : ℕ → α) (x : ℝ) : ∀ (k s : ℕ),
    pv ev ((List.range' s k).map f) x = ∑ i ∈ range k, ev (f (s + i)) * x ^ i
  | 0, s => by simp [pv]
  | k + 1, s => by
    rw [List.range'_succ, List.map_cons, pv, pv_range'_map ev f x k (s + 1), sum_range_succ',
        mul_sum]
    simp only [pow_succ, pow_zero, add_zero, mul_one]
    rw [add_comm]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [show s + 1 + i = s + (i + 1) by ring]
    ring

theorem pv_range_map {α : Type} (ev : α → ℝ) (f : ℕ → α) (x : ℝ) (k : ℕ) :
    pv ev ((List.range k).map f) x = ∑ i ∈ range k, ev (f i) * x ^ i := by
  rw [List.range_eq_range', pv_range'_map]; simp

theorem evq_Uc (c : ℕ) (s : ℝ) :
    evq (Uc c) s = ∑ b ∈ range (43 - c), (Wt b c : ℝ) * (s - 1 / 6) ^ b := by
  unfold Uc
  rw [evq_comp]
  have e : evq [-1 / 6, 1] s = s - 1 / 6 := by simp [evq, pv]; ring
  rw [e]
  unfold evq
  rw [pv_range_map]

theorem ev2q_hornG (A : P2) (x y : ℝ) : ∀ L : List P2,
    ev2q (hornG A L) x y = pv (fun P => ev2q P x y) L (ev2q A x y)
  | [] => rfl
  | P :: L => by rw [hornG, ev2q_add, ev2q_mul, ev2q_hornG A x y L, pv]

theorem ev2q_G2 (T s : ℝ) : ev2q G2 T s =
    ∑ c ∈ range 43, (∑ b ∈ range (43 - c),
        (Wt b c : ℝ) * (s - 1 / 6) ^ b) * (T - 1 / 2 - s) ^ c := by
  unfold G2
  rw [ev2q_hornG, pv_range_map]
  have e : ev2q gamP T s = T - 1 / 2 - s := by simp [ev2q, gamP, evq, pv]; ring
  rw [e]
  apply sum_congr rfl
  intro c _
  rw [ev2q_liftY, evq_Uc]

/-- `Σ_{n ≤ N} Σ_{c ≤ n} Σ_{b ≤ n−c} = Σ_{c ≤ N} Σ_{b ≤ N−c} Σ_{n ≤ N, n ≥ b+c}`. -/
theorem swap3 (N : ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    ∑ n ∈ range (N + 1), ∑ c ∈ range (n + 1), ∑ b ∈ range (n - c + 1), f n c b =
      ∑ c ∈ range (N + 1), ∑ b ∈ range (N - c + 1), ∑ n ∈ range (N + 1),
        if b + c ≤ n then f n c b else 0 := by
  have step : ∀ n ∈ range (N + 1), ∑ c ∈ range (n + 1), ∑ b ∈ range (n - c + 1), f n c b =
      ∑ c ∈ range (N + 1), ∑ b ∈ range (N - c + 1), if b + c ≤ n then f n c b else 0 := by
    intro n hn
    have hnN : n ≤ N := by simp at hn; omega
    have f2 : (range (N + 1)).filter (· ≤ n) = range (n + 1) := by
      ext c; simp; omega
    rw [← f2, sum_filter]
    apply sum_congr rfl
    intro c hc
    split_ifs with hcn
    · have f1 : (range (N - c + 1)).filter (fun b => b + c ≤ n) = range (n - c + 1) := by
        ext b; simp; omega
      rw [← sum_filter, f1]
    · symm; apply sum_eq_zero; intro b _; rw [ite_eq_right (by omega)]
  rw [sum_congr rfl step, sum_comm]
  apply sum_congr rfl
  intro c _
  rw [sum_comm]

theorem Wt_cast (b c : ℕ) : (Wt b c : ℝ) = ∑ n ∈ range 43, if b + c ≤ n then
    (qHi n : ℝ) * (n.choose c : ℝ) * ((n - c).choose b :
        ℝ) * (2 / 3) ^ (n - c - b) * momR b c else 0 := by
  unfold Wt
  rw [accS_cast]
  apply sum_congr rfl
  intro n _
  split_ifs
  · push_cast; rw [momQ_cast]
  · simp

/-- `Σ_{n ≤ 42} qHi n 𝔼 zⁿ` regrouped by the powers of `β` and `γ`, as in `G2`. -/
theorem sum_qHi_EzR (β γ : ℝ) :
    ∑ n ∈ range 43, (qHi n : ℝ) * EzR n (2 / 3) β γ =
      ∑ c ∈ range 43, (∑ b ∈ range (43 - c), (Wt b c : ℝ) * β ^ b) * γ ^ c := by
  unfold EzR
  simp_rw [mul_sum]
  rw [swap3 42]
  apply sum_congr rfl
  intro c hc
  have hc42 : 42 - c + 1 = 43 - c := by simp at hc; omega
  rw [hc42, sum_mul]
  apply sum_congr rfl
  intro b _
  rw [Wt_cast, sum_mul, sum_mul]
  apply sum_congr rfl
  intro n _
  split_ifs <;> ring

theorem pv_take {α : Type} (ev : α → ℝ) (x : ℝ) : ∀ (k : ℕ) (l : List α), (∀ a ∈ l.drop k,
    ev a = 0) →
    pv ev (l.take k) x = pv ev l x
  | _, [], _ => by simp
  | 0, a :: l, h => by
    simp only [List.take_zero, pv, List.drop_zero] at h ⊢
    have ha := h a (by simp)
    have : pv ev l x = 0 := by
      have hl : ∀ b ∈ l, ev b = 0 := fun b hb => h b (by simp [hb])
      clear h ha
      induction l with
      | nil => rfl
      | cons b l ih =>
        simp only [pv]
        rw [hl b (by simp), ih (fun c hc => hl c (by simp [hc]))]; ring
    rw [ha, this]; ring
  | k + 1, a :: l, h => by
    simp only [List.take_succ_cons, pv, List.drop_succ_cons] at h ⊢
    rw [pv_take ev x k l h]

theorem evq_allzero : ∀ r : List ℚ, r.all (· == 0) = true → ∀ y : ℝ, evq r y = 0
  | [], _, _ => rfl
  | a :: r, h, y => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    rw [evq_cons, evq_allzero r h.2 y, h.1]; simp

theorem ev2q_Gt (hG : GtRest = true) (T s : ℝ) : ev2q Gt T s = ev2q GtFull T s := by
  unfold Gt ev2q
  apply pv_take
  intro r hr
  unfold GtRest at hG
  exact evq_allzero r (List.all_eq_true.mp hG r hr) s

/-- `Σ_{n≤42} qHi n (𝔼 z_sⁿ − 𝔼 z_0ⁿ) = s Gt(T₅, s)` for
`z_s = 2/3 + (s − 1/6)u² + (T₅ − 1/2 − s)v²`: the factor `s = T₄ − 1/2` of the difference in
(2.6). -/
theorem sum_diff_eq (hG : GtRest = true) (T s : ℝ) :
    ∑ n ∈ range 43, (qHi n : ℝ) * (EzR n (2 / 3) (s - 1 / 6) (T - 1 / 2 - s) - EzR n (2 / 3)
        (-1 / 6) (T - 1 / 2)) =
      s * ev2q Gt T s := by
  have h1 := sum_qHi_EzR (s - 1 / 6) (T - 1 / 2 - s)
  have h0 := sum_qHi_EzR (0 - 1 / 6) (T - 1 / 2 - 0)
  have g1 := ev2q_G2 T s
  have g0 := ev2q_G2 T 0
  have z1 : (0 : ℝ) - 1 / 6 = -1 / 6 := by norm_num
  have z2 : T - 1 / 2 - 0 = T - 1 / 2 := by ring
  rw [z1, z2] at h0 g0
  have ht := ev2q_tailY G2 T s
  rw [ev2q_Gt hG]
  unfold GtFull
  simp_rw [mul_sub]
  rw [sum_sub_distrib, h1, h0, ← ht, g1, g0]

/-! ## Homogenization -/

theorem ev2q_homAux (k : ℕ) {ξ η W : ℝ} (hW : W = 4 + ξ) (hW0 : 0 < W) : ∀ (b : ℕ) (P :
    P2), b + P.length ≤ k + 1 →
    ev2q (homAux k b P) ξ η = W ^ k * (2 * ξ * η / W) ^ b * pv (fun r =>
        evq r (ξ / 2 - 1 / 2)) P (2 * ξ * η / W)
  | _, [], _ => by simp [homAux, ev2q, pv]
  | b, r :: P, h => by
    simp only [List.length_cons] at h
    rw [homAux, ev2q_add, ev2q_mul, ev2q_liftX, ev2q_liftY, evq_mul, evq_mul, evq_comp, evq_pow,
        evq_pow, evq_pow,
      ev2q_homAux k hW hW0 (b + 1) P (by omega), pv]
    have e1 : evq [-1 / 2, 1 / 2] ξ = ξ / 2 - 1 / 2 := by simp [evq, pv]; ring
    have e2 : evq [0, 2] ξ = 2 * ξ := by simp [evq, pv]; ring
    have e3 : evq [4, 1] ξ = W := by simp [evq, pv]; rw [hW]
    have e4 : evq [0, 1] η = η := by simp [evq, pv]
    rw [e1, e2, e3, e4]
    have hkb : W ^ (k - b) * W ^ b = W ^ k := by rw [← pow_add]; congr 1; omega
    have hWb : W ^ b ≠ 0 := pow_ne_zero _ hW0.ne'
    have : W ^ (k - b) = W ^ k / W ^ b := by field_simp; exact hkb
    rw [← hkb]
    generalize pv (fun r => evq r (ξ / 2 - 1 / 2)) P (2 * ξ * η / W) = Q
    generalize evq r (ξ / 2 - 1 / 2) = R
    have hWt : W * (2 * ξ * η / W) = 2 * ξ * η := by field_simp
    set t := 2 * ξ * η / W
    have key : (2 * ξ) ^ b * η ^ b = W ^ b * t ^ b := by rw [← mul_pow, ← mul_pow, hWt]
    linear_combination (W ^ (k - b) * R) * key

end D4Packing.Scalar
