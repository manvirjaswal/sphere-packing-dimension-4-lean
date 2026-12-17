/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import D4Packing.Flags.Scalar.ListMatrix

/-!
# The integral test of Appendix A.5 for one coefficient polynomial

For one pair of Bernstein indices in `ξ` and `B`, the coefficient is a polynomial
`g(η) = Σᵢ mᵢ ηⁱ(1−η)ⁿ⁻ⁱ`. If `bound m θ` is nonnegative, then `∫₀¹ g(η(ω)) dω ≥ 0` for every
continuous `η` with `0 ≤ η(ω) ≤ 1 − θω²` (`col_bound`). As in Appendix A.5: with the running minima
`b_j = min_{i ≤ j} i!(n−i)! mᵢ`, `n! g ≥ g_* = Σ_j b_j C(n,j) ηʲ(1−η)ⁿ⁻ʲ`, which is nonincreasing,
so `g_*(η(ω)) ≥ g_*(1 − θω²)`, and `bound m θ` is a positive multiple of `∫₀¹ g_*(1 − θω²) dω`.
-/

namespace D4Packing.Scalar.Dep

open Finset intervalIntegral

/-! ## Bernstein sums with nonincreasing coefficients are nonincreasing -/

/-- The Bernstein sum `Σᵢ C(n,i) zᵢ tⁱ(1−t)ⁿ⁻ⁱ` (`BN_eq`), defined by de Casteljau's recursion. -/
noncomputable def BN : ℕ → (ℕ → ℝ) → ℝ → ℝ
  | 0, z, _ => z 0
  | n + 1, z, t => (1 - t) * BN n z t + t * BN n (fun i => z (i + 1)) t

theorem BN_eq (t : ℝ) : ∀ (n : ℕ) (z : ℕ → ℝ), BN n z t = ∑ i ∈ range (n + 1), (n.choose i :
    ℝ) * z i * bb n i t
  | 0, z => by simp [BN, bb]
  | n + 1, z => by
    rw [BN, BN_eq t n z, BN_eq t n fun i => z (i + 1)]
    have e1 : (1 - t) * ∑ i ∈ range (n + 1), (n.choose i : ℝ) * z i * bb n i t =
        ∑ i ∈ range (n + 1), (n.choose (i + 1) : ℝ) * z (i + 1) * (t ^ (i + 1) * (1 - t) ^
            (n - i)) +
          z 0 * (1 - t) ^ (n + 1) := by
      have : (1 - t) * ∑ i ∈ range (n + 1), (n.choose i : ℝ) * z i * bb n i t =
          ∑ i ∈ range (n + 1 + 1), (n.choose i : ℝ) * z i * (t ^ i * (1 - t) ^ (n + 1 - i)) := by
        rw [sum_range_succ _ (n + 1), Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), mul_sum]
        simp only [Nat.cast_zero, zero_mul, add_zero]
        apply sum_congr rfl; intro i hi
        simp only [mem_range] at hi
        rw [show n + 1 - i = (n - i) + 1 by omega, pow_succ]; unfold bb; ring
      rw [this, sum_range_succ']
      simp
    rw [e1, sum_range_succ' (fun i => ((n + 1).choose i : ℝ) * z i * bb (n + 1) i t), mul_sum,
        add_right_comm,
      ← sum_add_distrib]
    congr 1
    · apply sum_congr rfl; intro i _
      rw [Nat.choose_succ_succ]; unfold bb
      rw [show n + 1 - (i + 1) = n - i by omega]; push_cast; ring
    · simp [bb]

theorem BN_mono {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : ∀ (n : ℕ) {z z' : ℕ → ℝ}, (∀ i,
    i ≤ n → z i ≤ z' i) →
    BN n z t ≤ BN n z' t := by
  intro n z z' h
  rw [BN_eq, BN_eq]
  apply sum_le_sum; intro i hi
  simp only [mem_range] at hi
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (h i (by omega)) (by positivity)) (bb_nonneg n i h0 h1)

theorem BN_anti {s t : ℝ} (h0 : 0 ≤ s) (hst : s ≤ t) (h1 : t ≤ 1) : ∀ (n : ℕ) {z : ℕ → ℝ}, (∀ i,
    z (i + 1) ≤ z i) →
    BN n z t ≤ BN n z s
  | 0, z, _ => le_rfl
  | n + 1, z, h => by
    simp only [BN]
    have a1 := BN_anti h0 hst h1 n h
    have a2 := BN_anti h0 hst h1 n (z := fun i => z (i + 1)) (fun i => h (i + 1))
    have a3 := BN_mono h0 (hst.trans h1) n (z := fun i => z (i + 1)) (z' := z) (fun i _ => h i)
    nlinarith [mul_le_mul_of_nonneg_left a1 (by linarith : (0:ℝ) ≤ 1 - t),
      mul_le_mul_of_nonneg_left a2 (by linarith : (0:ℝ) ≤ t),
          mul_le_mul_of_nonneg_left a3 (sub_nonneg.mpr hst)]

/-! ## `bound` -/

/-- The running minima `b_k = min_{i ≤ k} i!(n−i)! mᵢ` of Appendix A.5. -/
def zm (m : List ℤ) (n : ℕ) : ℕ → ℤ
  | 0 => min (coef m 0 * (n.factorial : ℤ)) (coef m 0 * (Nat.factorial 0 : ℤ) *
      ((n - 0).factorial : ℤ))
  | k + 1 => min (zm m n k) (coef m (k + 1) * ((k + 1).factorial : ℤ) *
      ((n - (k + 1)).factorial : ℤ))

theorem zm_le (m : List ℤ) (n : ℕ) : ∀ i, zm m n i ≤ coef m i * (i.factorial :
    ℤ) * ((n - i).factorial : ℤ)
  | 0 => min_le_right _ _
  | _ + 1 => min_le_right _ _

theorem zm_anti (m : List ℤ) (n i : ℕ) : zm m n (i + 1) ≤ zm m n i := min_le_left _ _

theorem zip_range (v :
    List ℤ) : (List.range v.length).zip v = (List.range v.length).map fun j => (j, coef v j) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h2
    simp only [List.getElem_zip, List.getElem_range, List.getElem_map, coef]
    rw [List.getD_eq_getElem _ _ h2]

theorem bound_eq (m : List ℤ) (n : ℕ) (hm : m.length = n + 1) (θ : ℚ) :
    bound m θ = ∑ j ∈ range (n + 1), zm m n j * coef (weight n θ) j := by
  have hzr := zip_range m
  rw [hm] at hzr
  unfold bound
  simp only [hm, hzr, Nat.add_sub_cancel, List.foldl_map]
  have key : ∀ k, (List.range (k + 1)).foldl (fun (acc : ℤ × ℤ) (j : ℕ) =>
      (min acc.1 (coef m j * (Nat.factorial j : ℤ) * (Nat.factorial (n - j) : ℤ)),
        acc.2 + min acc.1 (coef m j * (Nat.factorial j : ℤ) * (Nat.factorial (n - j) : ℤ)) * coef
            (weight n θ) j))
      (coef m 0 * (Nat.factorial n : ℤ), 0) = (zm m n k, ∑ j ∈ range (k + 1),
          zm m n j * coef (weight n θ) j) := by
    intro k
    induction k with
    | zero => simp [zm]
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, ih, sum_range_succ _ (k + 1)]
      simp only [List.foldl_cons, List.foldl_nil, zm]
  rw [key n]

/-! ## `weight` -/

theorem dvd_dl (n : ℕ) : 0 < (List.range n).foldl (fun a k => Nat.lcm a (2 * k + 1)) 1 ∧
    ∀ k < n, (2 * k + 1) ∣ (List.range n).foldl (fun a k => Nat.lcm a (2 * k + 1)) 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    refine ⟨Nat.lcm_pos ih.1 (by omega), fun k hk => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | h
    · exact (ih.2 k h).trans (Nat.dvd_lcm_left _ _)
    · subst h; exact Nat.dvd_lcm_right _ _

theorem int_basis (n j : ℕ) (θ : ℝ) :
    ∫ ω in (0 : ℝ)..1, bb n j (1 - θ * ω ^ 2) =
      ∑ i ∈ range (j + 1), (-1) ^ i * (j.choose i : ℝ) * θ ^ (n - j + i) * (1 /
          (2 * ((n - j + i : ℕ) : ℝ) + 1)) := by
  have e : ∀ ω : ℝ, bb n j (1 - θ * ω ^ 2) =
      ∑ i ∈ range (j + 1), (-1) ^ i * (j.choose i :
          ℝ) * θ ^ (n - j + i) * ω ^ (2 * (n - j + i)) := by
    intro ω
    unfold bb
    rw [show (1 : ℝ) - θ * ω ^ 2 = -(θ * ω ^ 2) + 1 by ring, add_pow, sum_mul]
    apply sum_congr rfl; intro i _
    rw [one_pow, mul_one,
        show 1 - (-(θ * ω ^ 2) + 1) = θ * ω ^ 2
        by ring, neg_pow, pow_add θ, pow_mul, pow_add (ω ^ 2)]
    rw [mul_pow, mul_pow]; ring
  simp_rw [e]
  rw [intervalIntegral.integral_finsetSum]
  · apply sum_congr rfl; intro i _
    rw [intervalIntegral.integral_const_mul, integral_pow]
    congr 1
    push_cast; simp
  · intro i _; apply Continuous.intervalIntegrable; fun_prop

/-- `weight(n, θ)_j = qⁿ d C(n,j) ∫₀¹ (1−θω²)^j (θω²)^(n−j) dω`, where `θ = p/q` in lowest terms
and `d = lcm(1, 3, …, 2n+1)`. -/
theorem weight_eq (n : ℕ) (θ : ℚ) : ∃ M : ℝ, 0 < M ∧ ∀ j ≤ n,
    (coef (weight n θ) j : ℝ) = M * ((n.choose j : ℝ) * ∫ ω in (0 : ℝ)..1,
        bb n j (1 - (θ : ℝ) * ω ^ 2)) := by
  obtain ⟨hd0, hd⟩ := dvd_dl (n + 1)
  set d := (List.range (n + 1)).foldl (fun a k => Nat.lcm a (2 * k + 1)) 1 with hdd
  have hq : (0 : ℝ) < (θ.den : ℝ) := by exact_mod_cast θ.den_pos
  refine ⟨(θ.den : ℝ) ^ n * d, by positivity, fun j hj => ?_⟩
  have hθ : (θ : ℝ) = (θ.num : ℝ) / (θ.den : ℝ) := by exact_mod_cast (Rat.num_div_den θ).symm
  rw [int_basis n j]
  unfold weight
  simp only
  rw [← hdd, coef_map_range _ (by omega), lsum_range, bin_choose]
  push_cast
  rw [mul_left_comm, mul_sum ((range (j + 1))) _ ((θ.den : ℝ) ^ n * d)]
  congr 1
  apply sum_congr rfl; intro i hi
  simp only [mem_range] at hi
  have hk := hd (n - j + i) (by omega)
  have hc : (((d / (2 * (n - j + i) + 1) : ℕ)) : ℝ) = (d : ℝ) * (1 /
      (2 * ((n - j + i : ℕ) : ℝ) + 1)) := by
    rw [Nat.cast_div hk (by positivity)]; push_cast; ring
  have hc' : ((((d : ℤ) / (2 * ((n - j + i : ℕ) : ℤ) + 1) : ℤ)) : ℝ) = (d : ℝ) * (1 /
      (2 * ((n - j + i : ℕ) : ℝ) + 1)) := by
    rw [← hc]; norm_cast
  have hp : (θ.den : ℝ) ^ n * (θ : ℝ) ^ (n - j + i) = (θ.num : ℝ) ^ (n - j + i) * (θ.den :
      ℝ) ^ (j - i) := by
    rw [hθ, div_pow, show n = (n - j + i) + (j - i) by omega, pow_add]
    rw [show (n - j + i) + (j - i) - j + i = n - j + i by omega]
    field_simp
  rw [bin_choose]
  push_cast at hc' ⊢
  rw [hc']
  linear_combination (-((-1 : ℝ) ^ i * (j.choose i : ℝ) *
      ((d : ℝ) * (1 / (2 * (((n - j : ℕ) : ℝ) + (i : ℝ)) + 1))))) * hp

/-! ## One column -/

theorem bv_cont (n : ℕ) (m : List ℤ) {η : ℝ → ℝ} (h :
    Continuous η) : Continuous fun ω => bv n m (η ω) := by
  unfold bv bb; fun_prop

theorem col_nonneg (n : ℕ) (m : List ℤ) (h : m.all
    (0 ≤ ·) = true) {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1) :
    0 ≤ bv n m e := by
  unfold bv
  apply sum_nonneg; intro i _
  apply mul_nonneg _ (bb_nonneg n i h0 h1)
  rw [List.all_eq_true] at h
  unfold coef
  rcases lt_or_ge i m.length with hi | hi
  · rw [List.getD_eq_getElem _ _ hi]
    have := h _ (List.getElem_mem hi)
    simp only [decide_eq_true_eq] at this
    exact_mod_cast this
  · rw [List.getD_eq_default _ _ hi]; simp

/-- The integral test of Appendix A.5 for one coefficient polynomial `g(η) = Σᵢ mᵢ ηⁱ(1−η)ⁿ⁻ⁱ`:
if `bound m θ ≥ 0`, then `∫₀¹ g(η(ω)) dω ≥ 0` for every continuous `η` with
`0 ≤ η(ω) ≤ 1 − θω²`. -/
theorem col_bound (n : ℕ) (m : List ℤ) (hm : m.length = n + 1) (θ : ℚ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hb : 0 ≤ bound m θ) {η : ℝ → ℝ} (hc : Continuous η)
    (hη : ∀ ω, 0 ≤ ω → ω ≤ 1 → 0 ≤ η ω ∧ η ω ≤ 1 - (θ : ℝ) * ω ^ 2) :
    0 ≤ ∫ ω in (0 : ℝ)..1, bv n m (η ω) := by
  have hθ0' : (0 : ℝ) ≤ θ := by exact_mod_cast hθ0
  have hθ1' : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ1
  obtain ⟨M, hM, hw⟩ := weight_eq n θ
  set z : ℕ → ℝ := fun i => (zm m n i : ℝ) with hz
  have hza : ∀ i, z (i + 1) ≤ z i := fun i => by simp only [hz]; exact_mod_cast zm_anti m n i
  -- `g_*(1 − θω²) ≤ g_*(η(ω)) ≤ n! g(η(ω))`, as `g_*` is nonincreasing
  have hpt : ∀ ω ∈ Set.Icc (0 : ℝ) 1, BN n z (1 - (θ : ℝ) * ω ^ 2) ≤ (n.factorial :
      ℝ) * bv n m (η ω) := by
    intro ω hω
    obtain ⟨h0, h1⟩ := hη ω hω.1 hω.2
    have hw2 : 0 ≤ (θ : ℝ) * ω ^ 2 := by positivity
    refine (BN_anti h0 h1 (by linarith) n hza).trans ?_
    rw [BN_eq]; unfold bv
    rw [mul_sum]
    apply sum_le_sum; intro i hi
    simp only [mem_range] at hi
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (bb_nonneg n i h0 (by linarith))
    have hle : z i ≤ (coef m i : ℝ) * (i.factorial : ℝ) * ((n - i).factorial : ℝ) := by
      simp only [hz]; exact_mod_cast zm_le m n i
    have hf : (n.choose i : ℝ) * (i.factorial : ℝ) * ((n - i).factorial : ℝ) = (n.factorial :
        ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : i ≤ n)
    calc (n.choose i : ℝ) * z i ≤ (n.choose i : ℝ) * ((coef m i : ℝ) * (i.factorial : ℝ) *
        ((n - i).factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = _ := by rw [← hf]; ring
  have hBc : Continuous fun ω : ℝ => BN n z (1 - (θ : ℝ) * ω ^ 2) := by
    simp_rw [BN_eq]; unfold bb; fun_prop
  have hint := intervalIntegral.integral_mono_on (μ :=
      MeasureTheory.volume) zero_le_one (hBc.intervalIntegrable 0 1)
    (((bv_cont n m hc).const_mul (n.factorial : ℝ)).intervalIntegrable 0 1) hpt
  rw [intervalIntegral.integral_const_mul] at hint
  -- `bound m θ = M ∫₀¹ g_*(1 − θω²) dω` with `M > 0`
  have hl : (bound m θ : ℝ) = M * ∫ ω in (0 : ℝ)..1, BN n z (1 - (θ : ℝ) * ω ^ 2) := by
    rw [bound_eq m n hm θ]
    simp_rw [BN_eq]
    rw [intervalIntegral.integral_finsetSum, mul_sum]
    · push_cast
      apply sum_congr rfl; intro j hj
      simp only [mem_range] at hj
      rw [hw j (by omega), intervalIntegral.integral_const_mul]
      simp only [hz]; ring
    · intro i _; apply Continuous.intervalIntegrable; unfold bb; fun_prop
  have hb' : (0 : ℝ) ≤ bound m θ := by exact_mod_cast hb
  rw [hl] at hb'
  have h1 := nonneg_of_mul_nonneg_right hb' hM
  exact nonneg_of_mul_nonneg_right (h1.trans hint) (by positivity)

end D4Packing.Scalar.Dep
