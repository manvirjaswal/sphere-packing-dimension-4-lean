/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs

/-!
# Averaging over the orders: the three levels of Proposition 2.8

The functions `L_ℓ`, `p_ℓ`, `C` and `H` of Section 2.4, the region `0 ≤ a ≤ b ≤ c ≤ d ≤ 1`,
`a < 1`, and the steps of the proof of Proposition 2.8 for an arbitrary function `F(a, b, c, d)`
satisfying (2.4)–(2.7) (`ScalarIneqs`) and an arbitrary law of deletion satisfying the second
inequality of (2.3): the average over the edge, over the triangle, and the last step, with the
boundary case of an edge. The law of Lemma 2.7 and the inequalities of Lemma 2.6 for the
geometric deletion enter in `Orders`.
-/

namespace D4Packing.CellBounds

open Finset

/-- `L_ℓ(χ) = 2(1 − χ)/(ℓ − (ℓ − 2)χ)`, so that `L_ℓ(χ) = 2 − s` for a face with `ℓ` sites. -/
noncomputable def Lm (m : ℕ) (x : ℝ) : ℝ := 2 * (1 - x) / (m - (m - 2) * x)
/-- `p_ℓ(χ) = (ℓ − 2) L_ℓ(χ)/2`. -/
noncomputable def pm (m : ℕ) (x : ℝ) : ℝ := (m - 2) * Lm m x / 2

/-- `𝓑_g(t) = 10⁻⁶ Σᵢ C(n, i) gᵢ tⁱ (1 − t)ⁿ⁻ⁱ` for an integer vector `g = (g₀, …, gₙ)`. -/
noncomputable def bern (p : List ℤ) (t : ℝ) : ℝ :=
  (1 / 1000000 : ℝ) * ∑ i ∈ range p.length,
    ((p.length - 1).choose i : ℝ) * (p.getD i 0 : ℝ) * t ^ i * (1 - t) ^ (p.length - 1 - i)

/-- The vector `p = (100, 42530, 64312, 66830, 80605, 80605, 80605, 80605)` of `C` (Section 2.4). -/
def pC : List ℤ := [100, 42530, 64312, 66830, 80605, 80605, 80605, 80605]
/-- The vector `r = (22742, 7101, 25039, 7344, 16058, 11245, 6953)` of `H` (Section 2.4). -/
def rH : List ℤ := [22742, 7101, 25039, 7344, 16058, 11245, 6953]

/-- `C(b) = 𝓑_p(3/2 · L₃(b))`. -/
noncomputable def Cfun (b : ℝ) : ℝ := bern pC (3 / 2 * Lm 3 b)
/-- `H(d) = 𝓑_r(5/2 · L₅(d))`. -/
noncomputable def Hfun (d : ℝ) : ℝ := bern rH (5 / 2 * Lm 5 d)

/-- The region `0 ≤ a ≤ b ≤ c ≤ d ≤ 1`, `a < 1`, of Proposition 2.8. -/
def Region (a b c d : ℝ) : Prop := 0 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ d ≤ 1 ∧ a < 1

/-- The inequalities (2.4)–(2.7) for a function `F(a, b, c, d)` on the region, each quotient taken
where its denominator is positive. (Proposition 2.8 also reads the quotients at zero as limits; its
proof does not use those readings.) -/
structure ScalarIneqs (F : ℝ → ℝ → ℝ → ℝ → ℝ) : Prop where
  /-- (2.4): `ℛ = (F(a, b, c, d) − F(0, b, c, d))/a ≥ 0`. -/
  ineq24 : ∀ a b c d, Region a b c d → 0 < a → 0 ≤ (F a b c d - F 0 b c d) / a
  /-- (2.5): `p₃(b)(1 + b − a)ℛ + (F(0, b, c, d) − F(0, 0, c, d))/b ≥ C(b)`. -/
  ineq25 : ∀ a b c d, Region a b c d → 0 < a → 0 < b →
    Cfun b ≤ pm 3 b * (1 + b - a) * ((F a b c d - F 0 b c d) / a) + (F 0 b c d - F 0 0 c d) / b
  /-- (2.6): `(F(0, 0, c, d) − F(0, 0, 0, d))/c + C(c) p₄(c) ≥ H(d)/(1 + d − c)`. -/
  ineq26 : ∀ a b c d, Region a b c d → 0 < c →
    Hfun d / (1 + d - c) ≤ (F 0 0 c d - F 0 0 0 d) / c + Cfun c * pm 4 c
  /-- (2.7): `F(0, 0, 0, d) + d H(d) p₅(d) ≥ 0`. -/
  ineq27 : ∀ a b c d, Region a b c d → 0 ≤ F 0 0 0 d + d * Hfun d * pm 5 d

/-- The facts about `C`, `H` and `p_ℓ` that the proof of Proposition 2.8 uses (proved as
`auxFacts`). -/
structure AuxFacts : Prop where
  /-- `C > 0` on `[0, 1]`. -/
  C_pos : ∀ b, 0 ≤ b → b ≤ 1 → 0 < Cfun b
  /-- `C` is nonincreasing on `[0, 1]`. -/
  C_anti : ∀ b c, 0 ≤ b → b ≤ c → c ≤ 1 → Cfun c ≤ Cfun b
  /-- `H ≥ 0` on `[0, 1]`. -/
  H_nonneg : ∀ d, 0 ≤ d → d ≤ 1 → 0 ≤ Hfun d
  /-- `p₃(b) > 0` for `0 ≤ b < 1`. -/
  p3_pos : ∀ b, 0 ≤ b → b < 1 → 0 < pm 3 b
  /-- `p_ℓ ≥ 0` on `[0, 1]` for `ℓ = 3, 4, 5`. -/
  p_nonneg : ∀ m : ℕ, 3 ≤ m → m ≤ 5 → ∀ x, 0 ≤ x → x ≤ 1 → 0 ≤ pm m x

variable {F : ℝ → ℝ → ℝ → ℝ → ℝ}

section Levels

variable {ι : Type*} (s : Finset ι) (π : ι → ℝ)

/-- The average over the edge in the proof of Proposition 2.8: if the law `π` on the edges `i` of a
triangle of value `b` satisfies the second inequality of (2.3) for `ℓ = 3`, then
`𝔼[F | b, c, d] ≥ F(0, 0, c, d) + b C(b)`. -/
theorem level_edge (hF : ScalarIneqs F) (hA : AuxFacts) {b c d : ℝ} (a : ι → ℝ)
    (hπ0 : ∀ i ∈ s, 0 ≤ π i) (hπ1 : ∑ i ∈ s, π i = 1)
    (hreg : ∀ i ∈ s, Region (a i) b c d)
    (hdel : pm 3 b * b ≤ ∑ i ∈ s, π i * (a i / (1 + b - a i))) :
    F 0 0 c d + b * Cfun b ≤ ∑ i ∈ s, π i * F (a i) b c d := by
  obtain ⟨i0, hi0⟩ : s.Nonempty := by
    by_contra h; rw [not_nonempty_iff_eq_empty] at h; rw [h, sum_empty] at hπ1; norm_num at hπ1
  have hr0 := hreg i0 hi0
  have hb0 : 0 ≤ b := hr0.1.trans hr0.2.1
  have hb1 : b ≤ 1 := hr0.2.2.1.trans (hr0.2.2.2.1.trans hr0.2.2.2.2.1)
  -- `F(a, b, c, d) ≥ F(0, b, c, d)` on every edge, by (2.4)
  have hmono : ∀ i ∈ s, F 0 b c d ≤ F (a i) b c d := by
    intro i hi
    rcases eq_or_lt_of_le (hreg i hi).1 with h | h
    · rw [← h]
    · have := hF.ineq24 (a i) b c d (hreg i hi) h
      rw [le_div_iff₀ h] at this; linarith
  rcases eq_or_lt_of_le hb0 with hb | hb
  · -- `b = 0`: then `a = 0` on every edge, and the bound is an identity
    subst hb
    have : ∀ i ∈ s, a i = 0 := fun i hi => le_antisymm (hreg i hi).2.1 (hreg i hi).1
    rw [sum_congr rfl (fun i hi => by rw [this i hi]), ← sum_mul, hπ1]; simp
  set J := (F 0 b c d - F 0 0 c d) / b with hJ
  have hFJ : F 0 b c d = F 0 0 c d + b * J := by rw [hJ]; field_simp; ring
  by_cases hJC : Cfun b ≤ J
  · calc F 0 0 c d + b * Cfun b ≤ F 0 b c d := by rw [hFJ]; nlinarith
      _ = ∑ i ∈ s, π i * F 0 b c d := by rw [← sum_mul, hπ1, one_mul]
      _ ≤ ∑ i ∈ s, π i * F (a i) b c d :=
          sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hmono i hi) (hπ0 i hi)
  push Not at hJC
  rcases eq_or_lt_of_le hb1 with hb1' | hb1'
  · -- `b = 1`, where `p₃(1) = 0`: (2.5) gives `𝒥 ≥ C(1)`
    exfalso
    subst hb1'
    have hp : pm 3 1 = 0 := by unfold pm Lm; norm_num
    rcases eq_or_lt_of_le (hreg i0 hi0).1 with h | h
    · -- the edge has `a = 0`: since `𝒥` does not depend on `a`, use (2.5) at `a = 1/2`
      have hreg' : Region (1 / 2) 1 c d := ⟨by norm_num, by norm_num, (hreg i0 hi0).2.2.1,
        (hreg i0 hi0).2.2.2.1, (hreg i0 hi0).2.2.2.2.1, by norm_num⟩
      have := hF.ineq25 (1 / 2) 1 c d hreg' (by norm_num) one_pos
      rw [hp] at this; simp only [zero_mul] at this
      linarith
    · have := hF.ineq25 (a i0) 1 c d (hreg i0 hi0) h one_pos
      rw [hp] at this; simp only [zero_mul] at this
      linarith
  -- `0 < b < 1` and `𝒥 < C(b)`
  have hp3 := hA.p3_pos b hb0 hb1'
  have key : ∀ i ∈ s, F 0 b c d + (Cfun b - J) / pm 3 b * (a i / (1 + b - a i)) ≤ F (a
      i) b c d := by
    intro i hi
    have hr := hreg i hi
    have hden : 0 < 1 + b - a i := by linarith [hr.2.1]
    rcases eq_or_lt_of_le hr.1 with h | h
    · rw [← h]; simp
    · have h5 := hF.ineq25 (a i) b c d hr h hb
      set R := (F (a i) b c d - F 0 b c d) / a i with hR
      have hFR : F (a i) b c d = F 0 b c d + a i * R := by rw [hR]; field_simp; ring
      rw [← hJ] at h5
      -- by (2.5), `ℛ ≥ (C(b) − 𝒥)/(p₃(b)(1 + b − a))`
      have hRlow : (Cfun b - J) / (pm 3 b * (1 + b - a i)) ≤ R := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      rw [hFR]
      have : (Cfun b - J) / pm 3 b * (a i / (1 + b - a i)) = a i * ((Cfun b - J) /
          (pm 3 b * (1 + b - a i))) := by
        field_simp
      rw [this]
      nlinarith [mul_le_mul_of_nonneg_left hRlow h.le]
  calc F 0 0 c d + b * Cfun b = F 0 b c d + (Cfun b - J) / pm 3 b * (pm 3 b * b) := by
        rw [hFJ]; field_simp; ring
    _ ≤ F 0 b c d + (Cfun b - J) / pm 3 b * ∑ i ∈ s, π i * (a i / (1 + b - a i)) := by
        have : 0 ≤ (Cfun b - J) / pm 3 b := div_nonneg (by linarith) hp3.le
        nlinarith [mul_le_mul_of_nonneg_left hdel this]
    _ = ∑ i ∈ s, π i * (F 0 b c d + (Cfun b - J) / pm 3 b * (a i / (1 + b - a i))) := by
        rw [mul_sum, sum_congr rfl (fun i _ => by ring : ∀ i ∈ s,
          π i * (F 0 b c d + (Cfun b - J) / pm 3 b * (a i / (1 + b - a i))) =
          π i * F 0 b c d + (Cfun b - J) / pm 3 b * (π i * (a i / (1 + b - a i)))), sum_add_distrib,
          ← sum_mul, hπ1, one_mul]
    _ ≤ ∑ i ∈ s, π i * F (a i) b c d :=
        sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (key i hi) (hπ0 i hi)

/-- The average over the triangle in the proof of Proposition 2.8: from the bound of the average
over the edge on each triangle, the inequality (2.3) for `ℓ = 4` and (2.6),
`𝔼[F | c, d] ≥ F(0, 0, 0, d) + c H(d)/(1 + d − c)`. -/
theorem level_tri (hF : ScalarIneqs F) (hA : AuxFacts) {c d : ℝ} (b : ι → ℝ) (Eb : ι → ℝ)
    (hπ0 : ∀ i ∈ s, 0 ≤ π i) (hπ1 : ∑ i ∈ s, π i = 1)
    (hb : ∀ i ∈ s, 0 ≤ b i ∧ b i ≤ c) (hcd : c ≤ d) (hd1 : d ≤ 1)
    (hE : ∀ i ∈ s, F 0 0 c d + b i * Cfun (b i) ≤ Eb i)
    (hdel : pm 4 c * c ≤ ∑ i ∈ s, π i * b i)
    (hc0 : 0 ≤ c) (hreg : ∃ a b', Region a b' c d) :
    F 0 0 0 d + c * Hfun d / (1 + d - c) ≤ ∑ i ∈ s, π i * Eb i := by
  have hc1 : c ≤ 1 := hcd.trans hd1
  have hCc := hA.C_pos c hc0 hc1
  have step1 : F 0 0 c d + Cfun c * (pm 4 c * c) ≤ ∑ i ∈ s, π i * Eb i := by
    calc F 0 0 c d + Cfun c * (pm 4 c * c) ≤ F 0 0 c d + Cfun c * ∑ i ∈ s, π i * b i := by
          nlinarith [mul_le_mul_of_nonneg_left hdel hCc.le]
      _ = ∑ i ∈ s, π i * (F 0 0 c d + b i * Cfun c) := by
          rw [mul_sum, sum_congr rfl (fun i _ => by ring : ∀ i ∈ s,
            π i * (F 0 0 c d + b i * Cfun c) = π i * F 0 0 c d + Cfun c * (π i * b i)),
            sum_add_distrib, ← sum_mul, hπ1, one_mul]
      _ ≤ ∑ i ∈ s, π i * Eb i := by
          apply sum_le_sum; intro i hi
          apply mul_le_mul_of_nonneg_left _ (hπ0 i hi)
          have := hA.C_anti (b i) c (hb i hi).1 (hb i hi).2 hc1
          nlinarith [hE i hi, (hb i hi).1]
  rcases eq_or_lt_of_le hc0 with h | h
  · subst h; simp only [zero_mul, mul_zero, zero_div, add_zero] at step1 ⊢; linarith
  · obtain ⟨a, b', hr⟩ := hreg
    have h6 := hF.ineq26 a b' c d hr h
    have hden : 0 < 1 + d - c := by linarith
    have : F 0 0 0 d + c * Hfun d / (1 + d - c) ≤ F 0 0 c d + Cfun c * (pm 4 c * c) := by
      have h6' : c * (Hfun d / (1 + d - c)) ≤ c * ((F 0 0 c d - F 0 0 0 d) / c + Cfun c * pm 4 c) :=
        mul_le_mul_of_nonneg_left h6 h.le
      have e1 : c * ((F 0 0 c d - F 0 0 0 d) / c + Cfun c * pm 4 c) =
          F 0 0 c d - F 0 0 0 d + Cfun c * (pm 4 c * c) := by field_simp
      have e2 : c * Hfun d / (1 + d - c) = c * (Hfun d / (1 + d - c)) := by ring
      linarith
    linarith

/-- The last step of the proof of Proposition 2.8: from the bound of the average over the triangle
on each face with four sites, the second inequality of (2.3) for `ℓ = 5` and (2.7), `𝔼F ≥ 0`. -/
theorem level_top (hF : ScalarIneqs F) (hA : AuxFacts) {d : ℝ} (c : ι → ℝ) (Ec : ι → ℝ)
    (hπ0 : ∀ i ∈ s, 0 ≤ π i) (hπ1 : ∑ i ∈ s, π i = 1)
    (_hc : ∀ i ∈ s, 0 ≤ c i ∧ c i ≤ d) (hd1 : d ≤ 1) (hd0 : 0 ≤ d)
    (hE : ∀ i ∈ s, F 0 0 0 d + c i * Hfun d / (1 + d - c i) ≤ Ec i)
    (hdel : pm 5 d * d ≤ ∑ i ∈ s, π i * (c i / (1 + d - c i))) :
    0 ≤ ∑ i ∈ s, π i * Ec i := by
  have hH := hA.H_nonneg d hd0 hd1
  have h7 := hF.ineq27 0 0 0 d ⟨le_rfl, le_rfl, le_rfl, hd0, hd1, by norm_num⟩
  calc (0 : ℝ) ≤ F 0 0 0 d + Hfun d * (pm 5 d * d) := by nlinarith
    _ ≤ F 0 0 0 d + Hfun d * ∑ i ∈ s, π i * (c i / (1 + d - c i)) := by
        nlinarith [mul_le_mul_of_nonneg_left hdel hH]
    _ = ∑ i ∈ s, π i * (F 0 0 0 d + c i * Hfun d / (1 + d - c i)) := by
        rw [mul_sum, sum_congr rfl (fun i _ => by ring : ∀ i ∈ s,
          π i * (F 0 0 0 d + c i * Hfun d / (1 + d - c i)) =
          π i * F 0 0 0 d + Hfun d * (π i *
              (c i / (1 + d - c i)))), sum_add_distrib, ← sum_mul, hπ1,
          one_mul]
    _ ≤ ∑ i ∈ s, π i * Ec i := sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hE i hi) (hπ0 i hi)

end Levels

/-- The boundary case of Proposition 2.8 where `S` is an edge (`b = c = d = 1`):
`F(a, 1, 1, 1) ≥ 0`. -/
theorem case_edge (hF : ScalarIneqs F) (hA : AuxFacts) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    0 ≤ F a 1 1 1 := by
  have hr : Region a 1 1 1 := ⟨ha0, ha1.le, le_rfl, le_rfl, le_rfl, ha1⟩
  have h := level_edge (b := 1) (c := 1) (d := 1) ({()} : Finset Unit) (fun _ => 1) hF hA (fun _ =>
      a) (by simp) (by simp)
    (by simp [hr]) (by simp only [pm, Lm,
        sum_singleton]; norm_num; exact div_nonneg ha0 (by linarith))
  have h6 := hF.ineq26 0 0 1 1 ⟨le_rfl, le_rfl, zero_le_one, le_rfl, le_rfl, by norm_num⟩ one_pos
  have h7 := hF.ineq27 0 0 0 1 ⟨le_rfl, le_rfl, le_rfl, zero_le_one, le_rfl, by norm_num⟩
  have hp4 : pm 4 1 = 0 := by unfold pm Lm; norm_num
  have hp5 : pm 5 1 = 0 := by unfold pm Lm; norm_num
  have hH := hA.H_nonneg 1 zero_le_one le_rfl
  have hC := hA.C_pos 1 zero_le_one le_rfl
  simp only [hp4, hp5, mul_zero, add_zero, div_one] at h6 h7
  simp at h
  linarith

end D4Packing.CellBounds
