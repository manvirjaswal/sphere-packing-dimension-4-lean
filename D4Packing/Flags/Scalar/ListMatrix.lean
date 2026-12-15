/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.BernsteinBasis

/-!
# List matrices and the unnormalized Bernstein basis

The entries of the list matrices of the test of (2.5) (`coef`, `transpose`, `flatten`), and the
values of coefficient lists, rows and tensors in the unnormalized Bernstein basis
`tⁱ(1−t)ⁿ⁻ⁱ`: a row is a flattened `(n+1) × (r+1)` matrix of coefficients in `(ξ, B)`, a tensor a
list of rows indexed by the power of `η`. Used to show that the coefficients computed by `convert`
represent the cleared polynomial of (2.5), and that the integral test of Appendix A.5 is sound.
-/

namespace D4Packing.Scalar.Dep

open Finset

theorem coef_map_range (f : ℕ → ℤ) {n k : ℕ} (hk :
    k < n) : coef ((List.range n).map f) k = f k := by
  unfold coef
  rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, List.getElem_range]

theorem getD_map_range (f : ℕ → List ℤ) {n k : ℕ} (hk :
    k < n) : ((List.range n).map f).getD k [] = f k := by
  rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, List.getElem_range]

theorem coef_col (M : Mat) (j i : ℕ) : coef (M.map fun r => coef r j) i = coef (M.getD i []) j := by
  unfold coef
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD (l := M)]
  cases M[i]? <;> simp

theorem transpose_getD (M : Mat) {n j : ℕ} (hj : j < n) :
    (transpose M n).getD j [] = M.map fun r => coef r j := by
  unfold transpose; exact getD_map_range _ hj

theorem getD_map_lt (M : Mat) (f : List ℤ → List ℤ) {i : ℕ} (hi : i < M.length) :
    (M.map f).getD i [] = f (M.getD i []) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getD_eq_getElem _ _ hi]

theorem coef_flatten (c : ℕ) {l : ℕ} (hl : l < c) : ∀ (L : Mat), (∀ r ∈ L, r.length = c) → ∀ k : ℕ,
    coef L.flatten (k * c + l) = coef (L.getD k []) l
  | [], _, k => by simp [coef]
  | r :: L, h, 0 => by
    have hr : r.length = c := h r (by simp)
    simp only [List.flatten_cons, List.getD_cons_zero, zero_mul, zero_add, coef]
    rw [List.getD_append _ _ _ _ (by omega)]
  | r :: L, h, k + 1 => by
    have hr : r.length = c := h r (by simp)
    have ih := coef_flatten c hl L (fun r' h' => h r' (by simp [h'])) k
    simp only [List.flatten_cons, List.getD_cons_succ]
    rw [← ih]
    unfold coef
    rw [List.getD_append_right _ _ _ _ (by rw [hr]; nlinarith), hr]
    congr 1
    rw [Nat.succ_mul]; omega

/-! ## The unnormalized Bernstein basis -/

/-- The unnormalized Bernstein basis polynomial `tⁱ(1−t)ⁿ⁻ⁱ`. -/
noncomputable def bb (n i : ℕ) (t : ℝ) : ℝ := t ^ i * (1 - t) ^ (n - i)

theorem bb_nonneg (n i : ℕ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ bb n i t :=
  mul_nonneg (pow_nonneg h0 _) (pow_nonneg (by linarith) _)

/-- The value of a coefficient list in the basis `tⁱ(1−t)ⁿ⁻ⁱ`. -/
noncomputable def bv (n : ℕ) (v : List ℤ) (t : ℝ) : ℝ := ∑ i ∈ range (n + 1), (coef v i :
    ℝ) * bb n i t

/-- `change n` as a change of basis with no condition on the length: only the coefficients up to
`n` enter. -/
theorem bv_change (n : ℕ) (v : List ℤ) (t : ℝ) :
    bv n (change n v) t = ∑ j ∈ range (n + 1), (coef v j : ℝ) * t ^ j := by
  set w : List ℤ := (List.range (n + 1)).map (coef v) with hw
  have hc : ∀ j, j ≤ n → coef w j = coef v j := fun j hj => coef_map_range _ (by omega)
  have h := change_eval n w (by simp [hw]) t
  rw [evZ_map_range] at h
  rw [← h]
  unfold bv bb
  apply sum_congr rfl
  intro i hi
  simp only [mem_range] at hi
  rw [coef_change n v i (by omega), coef_change n w i (by omega)]
  have : ∑ j ∈ range (i + 1), ((n - j).choose (i - j) : ℤ) * coef w j =
      ∑ j ∈ range (i + 1), ((n - j).choose (i - j) : ℤ) * coef v j := by
    apply sum_congr rfl; intro j hj
    simp only [mem_range] at hj
    rw [hc j (by omega)]
  rw [this]; ring

theorem evZ_trunc (n : ℕ) (v : List ℤ) (h : (v.drop (n + 1)).all (· == 0) = true) (t : ℝ) :
    evZ v t = ∑ j ∈ range (n + 1), (coef v j : ℝ) * t ^ j := by
  rw [evZ_eq_sum]
  have h0 : ∀ j, n < j → coef v j = 0 := by
    intro j hj
    rw [List.all_eq_true] at h
    unfold coef
    rcases lt_or_ge j v.length with hl | hl
    · rw [List.getD_eq_getElem _ _ hl]
      have hm : v[j] ∈ v.drop (n + 1) := by
        rw [List.mem_iff_getElem]
        refine ⟨j - (n + 1), by rw [List.length_drop]; omega, ?_⟩
        rw [List.getElem_drop]; congr 1; omega
      simpa using h _ hm
    · exact List.getD_eq_default _ _ hl
  have key : ∀ m, n + 1 ≤ m → ∑ j ∈ range m, (coef v j :
      ℝ) * t ^ j = ∑ j ∈ range (n + 1), (coef v j : ℝ) * t ^ j := by
    intro m hm
    symm
    apply sum_subset (by intro k hk; simp only [mem_range] at hk ⊢; omega)
    intro k _ hk
    simp only [mem_range, not_lt] at hk
    rw [h0 k (by omega)]; simp
  rcases le_total (n + 1) v.length with hl | hl
  · exact key _ hl
  · apply sum_subset (by intro k hk; simp only [mem_range] at hk ⊢; omega)
    intro k _ hk
    simp only [mem_range, not_lt] at hk
    have : coef v k = 0 := by unfold coef; exact List.getD_eq_default _ _ hk
    rw [this]; simp

/-! ## The value of a row (a flattened `(n+1) × (r+1)` matrix) and of a tensor -/

/-- The value `Σ_k Σ_l row[k(r+1)+l] ξᵏ(1−ξ)ⁿ⁻ᵏ Bˡ(1−B)ʳ⁻ˡ` of a row at `(ξ, B) = (s, t)`. -/
noncomputable def rv (n r : ℕ) (row : List ℤ) (s t : ℝ) : ℝ :=
  ∑ k ∈ range (n + 1), ∑ l ∈ range (r + 1), (coef row (k * (r + 1) + l) : ℝ) * bb n k s * bb r l t

/-- The value at `(η, ξ, B) = (e, s, t)` of a tensor whose row `i` holds the coefficients of
`ηⁱ(1−η)ᴺ⁻ⁱ`. -/
noncomputable def tv (N n r : ℕ) (U : Mat) (e s t : ℝ) : ℝ :=
  ∑ i ∈ range (N + 1), bb N i e * rv n r (U.getD i []) s t

end D4Packing.Scalar.Dep
