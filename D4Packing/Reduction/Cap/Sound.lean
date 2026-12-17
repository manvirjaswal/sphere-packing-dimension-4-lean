/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib.Data.List.GetD
import Mathlib.Data.List.TakeWhile
import D4Packing.StatementDefs
import D4Packing.Reduction.Cap.Calc
import D4Packing.Reduction.Cap.Grid

/-!
# Soundness of the branch and bound of the proof of Lemma 3.2

If `check m t lo hi = true`, then every decreasing real point `χ` (the `ϖ` of the proof) of the
box `[lo, hi]` that satisfies `v · χ < U(v)` and `40 v · χ − Γ(v) ≤ 20E²` for every vector `v` of
length at most `m` has `Σ_i P(χ_i) ≤ 61T/10` (`check_sound`). Here `PR` is `P` on the reals.
-/

namespace D4Packing.CapLemma

open Finset

noncomputable section

/-- `P` on the reals: `P(x) = T g_M(x/E)`. -/
def PR (x : ℝ) : ℝ := (Tg : ℝ) * gM (x / Bg)

theorem Bg_real : (Bg : ℝ) = 2 ^ 20 := by rw [Bg]; norm_num
theorem Tg_real : (Tg : ℝ) = 500 * 2 ^ 180 := by rw [Tg]; norm_num
theorem Kg_real : (Kg : ℝ) = 80 * 500 * 2 ^ 140 := by rw [Kg]; norm_num
theorem Lg_real : (Lg : ℝ) = 636485 := by rw [Lg]; norm_num

theorem Pz_cast (z : ℤ) : (Pz z : ℝ) = PR z := by
  simp only [Pz, PR, gM]; push_cast; rw [Bg_real, Tg_real]; field_simp

theorem dPz_cast (z : ℤ) : (dPz z : ℝ) = (Tg : ℝ) / Bg * gM1 (z / Bg) := by
  simp only [dPz, gM1]; push_cast; rw [Bg_real, Tg_real]; field_simp

theorem scaled_mem {x : ℝ} (h1 : (Lg : ℝ) ≤ x) (h2 : x ≤ Bg) : x / Bg ∈ J := by
  rw [Lg_real] at h1; rw [Bg_real] at h2 ⊢
  constructor
  · rw [le_div_iff₀ (by norm_num)]; linarith
  · rw [div_le_one (by norm_num)]; exact h2

theorem PR_mono {x y : ℝ} (hx : (Lg : ℝ) ≤ x) (hxy : x ≤ y) (hy : y ≤ Bg) : PR x ≤ PR y := by
  unfold PR
  have hT : (0 : ℝ) ≤ Tg := by rw [Tg_real]; positivity
  apply mul_le_mul_of_nonneg_left _ hT
  have h1 := scaled_mem hx (by linarith)
  have h2 := scaled_mem (by linarith) hy
  have hB : (0 : ℝ) < Bg := by rw [Bg_real]; positivity
  exact gM_mono h1.1 (div_le_div_of_nonneg_right hxy hB.le) h2.2

theorem PR_taylor {x y : ℝ} (hx1 : (Lg : ℝ) ≤ x) (hx2 : x ≤ Bg) (hy1 : (Lg : ℝ) ≤ y)
    (hy2 : y ≤ Bg) :
    PR y ≤ PR x + ((Tg : ℝ) / Bg * gM1 (x / Bg)) * (y - x) + (Kg : ℝ) * (y - x) ^ 2 := by
  have h := gM_taylor (scaled_mem hx1 hx2) (scaled_mem hy1 hy2)
  have hT : (0 : ℝ) ≤ Tg := by rw [Tg_real]; positivity
  have := mul_le_mul_of_nonneg_left h hT
  unfold PR
  calc (Tg : ℝ) * gM (y / Bg) ≤ Tg * (gM (x / Bg) + gM1 (x / Bg) * (y / Bg - x / Bg)
      + 80 * (y / Bg - x / Bg) ^ 2) := this
    _ = Tg * gM (x / Bg) + (Tg / Bg * gM1 (x / Bg)) * (y - x) + Kg * (y - x) ^ 2 := by
      rw [Kg_real, Tg_real, Bg_real]; field_simp

/-- `v · χ` over the length of `v`, for real `χ`. -/
def dotR (v : List ℕ) (χ : ℕ → ℝ) : ℝ := ∑ i ∈ range v.length, (vget v i : ℝ) * χ i

/-- The integer forms of (B.1), `v · χ < U(v)` and `40 v · χ − Γ(v) ≤ 20E²`, for every vector `v`
of length at most `m`. -/
def Feas (m : ℕ) (χ : ℕ → ℝ) : Prop :=
  ∀ w : List ℕ, w.length ≤ m → dotR w χ < Uv w ∧ 40 * dotR w χ - gram w ≤ 20 * (Bg : ℝ) ^ 2

/-- `χ` lies in the box `[lo, hi]` in its first `m` coordinates. -/
def InBox (m : ℕ) (lo hi : ℕ → ℤ) (χ : ℕ → ℝ) : Prop := ∀ i < m, (lo i : ℝ) ≤ χ i ∧ χ i ≤ hi i

theorem trim_length (v : List ℕ) : (trim v).length ≤ v.length := by
  unfold trim
  rw [List.length_reverse]
  calc (List.dropWhile _ v.reverse).length ≤ v.reverse.length := List.length_dropWhile_le _ _
    _ = v.length := List.length_reverse

theorem vget_zero {v : List ℕ} {i : ℕ} (h : v.length ≤ i) :
    vget v i = 0 := List.getD_eq_default v 0 h

theorem dotR_ext {w : List ℕ} {m : ℕ} (hw : w.length ≤ m) (χ : ℕ → ℝ) :
    dotR w χ = ∑ i ∈ range m, (vget w i : ℝ) * χ i := by
  unfold dotR
  apply Finset.sum_subset (Finset.range_subset_range.mpr hw)
  intro i _ hi
  rw [Finset.mem_range, not_lt] at hi
  simp [vget_zero hi]

theorem dot_mono {w : List ℕ} {m : ℕ} (hw : w.length ≤ m) {lo hi : ℕ → ℤ} {χ : ℕ → ℝ}
    (hB : InBox m lo hi χ) : (dotZ w lo : ℝ) ≤ dotR w χ := by
  unfold dotZ dotR; push_cast
  apply Finset.sum_le_sum
  intro i hi'
  have hi'' : i < m := lt_of_lt_of_le (Finset.mem_range.mp hi') hw
  exact mul_le_mul_of_nonneg_left (hB i hi'').1 (by positivity)

/-- A leaf whose test passes bounds `Σ_i P(χ_i)` by `61T/10` on its box: test (V) by the
monotonicity of `P`, test (X) by the constraints, and test (D) by the quadratic bound. -/
theorem leaf_sound (m : ℕ) (lo hi : ℕ → ℤ) (t : CapTree) (hleaf : leafOK m lo hi t = true)
    (hlo : ∀ i < m, Lg ≤ lo i) (hhi : ∀ i < m, hi i ≤ Bg) (χ : ℕ → ℝ) (hF : Feas m χ)
    (hB : InBox m lo hi χ) : ∑ i ∈ range m, PR (χ i) ≤ 61 / 10 * Tg := by
  have hne : ∀ i < m, lo i ≤ hi i := fun i hi' => by
    have := le_trans (hB i hi').1 (hB i hi').2; exact_mod_cast this
  have hχ : ∀ i < m, (Lg : ℝ) ≤ χ i ∧ χ i ≤ Bg := fun i hi' => by
    have h1 : (Lg : ℝ) ≤ lo i := by exact_mod_cast hlo i hi'
    have h2 : (hi i : ℝ) ≤ Bg := by exact_mod_cast hhi i hi'
    exact ⟨le_trans h1 (hB i hi').1, le_trans (hB i hi').2 h2⟩
  cases t with
  | top =>
    simp only [leafOK, decide_eq_true_eq] at hleaf
    have hcast : (10 : ℝ) * ∑ i ∈ range m, (Pz (hi i) : ℝ) ≤ 61 * Tg := by exact_mod_cast hleaf
    have hle : ∑ i ∈ range m, PR (χ i) ≤ ∑ i ∈ range m, (Pz (hi i) : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi'
      have hi'' := Finset.mem_range.mp hi'
      rw [Pz_cast]
      exact PR_mono (hχ i hi'').1 (hB i hi'').2 (by exact_mod_cast hhi i hi'')
    linarith
  | norm v =>
    simp only [leafOK, decide_eq_true_eq] at hleaf
    obtain ⟨-, hlen, -, hU⟩ := hleaf
    have hl : (trim v).length ≤ m := le_trans (trim_length v) hlen
    have h1 := (hF (trim v) hl).1
    have h2 := dot_mono hl hB
    have h3 : (Uv (trim v) : ℝ) ≤ dotZ (trim v) lo := by exact_mod_cast hU
    linarith
  | square v =>
    simp only [leafOK, decide_eq_true_eq] at hleaf
    obtain ⟨-, hlen, -, hS⟩ := hleaf
    have hl : (trim v).length ≤ m := le_trans (trim_length v) hlen
    have h1 := (hF (trim v) hl).2
    have h2 := dot_mono hl hB
    have h3 : 20 * (Bg : ℝ) ^ 2 < 40 * (dotZ
        (trim v) lo : ℝ) - gram (trim v) := by exact_mod_cast hS
    linarith
  | split _ _ _ _ => simp [leafOK] at hleaf
  | taylor v c =>
    simp only [leafOK, decide_eq_true_eq] at hleaf
    obtain ⟨-, hlen, -, hT⟩ := hleaf
    set w := trim v with hwdef
    have hl : w.length ≤ m := le_trans (trim_length v) hlen
    set p := mid lo hi with hpdef
    have hp : ∀ i < m, lo i ≤ p i ∧ p i ≤ hi i := by
      intro i hi'; have := hne i hi'; simp only [hpdef, mid]; omega
    set s : ℕ → ℤ := fun i => dPz (p i) - c * vget w i with hsdef
    -- the bound of test (D) on each coordinate, from the quadratic bound
    have hcoord : ∀ i ∈ range m, PR (χ i) ≤
        ((Pz (p i) + Kg * (max (hi i - p i) (p i - lo i)) ^ 2 : ℤ) : ℝ) +
        ((max (s i * (hi i - p i)) (s i * (lo i - p i)) : ℤ) : ℝ) +
        (c : ℝ) * ((vget w i : ℝ) * (χ i - p i)) := by
      intro i hi'
      have hi'' := Finset.mem_range.mp hi'
      obtain ⟨hp1, hp2⟩ := hp i hi''
      have hpr1 : (Lg : ℝ) ≤ p i := by exact_mod_cast le_trans (hlo i hi'') hp1
      have hpr2 : (p i : ℝ) ≤ Bg := by exact_mod_cast le_trans hp2 (hhi i hi'')
      have htay := PR_taylor hpr1 hpr2 (hχ i hi'').1 (hχ i hi'').2
      rw [← Pz_cast, ← dPz_cast] at htay
      have hlo' : (lo i : ℝ) ≤ χ i := (hB i hi'').1
      have hhi' : χ i ≤ hi i := (hB i hi'').2
      have hK : (0 : ℝ) ≤ Kg := by rw [Kg_real]; positivity
      have hW : (χ i - p i) ^ 2 ≤ (max ((hi i : ℝ) - p i) ((p i : ℝ) - lo i)) ^ 2 := by
        have a1 : χ i - p i ≤ max ((hi i : ℝ) - p i) ((p i : ℝ) -
            lo i) := le_trans (by linarith) (le_max_left _ _)
        have a2 : -(max ((hi i : ℝ) - p i) ((p i : ℝ) - lo i)) ≤ χ i - p i := by
          have := le_max_right ((hi i : ℝ) - p i) ((p i : ℝ) - lo i); linarith
        nlinarith [a1, a2]
      have hlin : (s i : ℝ) * (χ i - p i) ≤ max ((s i : ℝ) * (hi i - p i)) ((s i : ℝ) *
          (lo i - p i)) := by
        rcases le_total 0 (s i : ℝ) with hs | hs
        · exact le_trans (mul_le_mul_of_nonneg_left (by linarith) hs) (le_max_left _ _)
        · exact le_trans (mul_le_mul_of_nonpos_left (by linarith) hs) (le_max_right _ _)
      have hsi : (s i : ℝ) = (dPz (p i) : ℝ) - (c : ℝ) * (vget w i : ℝ) := by simp [hsdef]
      push_cast
      rw [hsi]
      rw [hsi] at hlin
      have e : (dPz (p i) : ℝ) * (χ i - p i) =
          ((dPz (p i) : ℝ) - (c : ℝ) * (vget w i : ℝ)) * (χ i - p i) + (c : ℝ) * ((vget w i : ℝ) *
              (χ i - p i)) := by
        ring
      linarith [mul_le_mul_of_nonneg_left hW hK]
    have hsum := Finset.sum_le_sum hcoord
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    -- adding `c(U(v) − v · χ) ≥ 0`
    have hfe := (hF w hl).1
    rw [dotR_ext hl] at hfe
    have hlinsum : ∑ i ∈ range m, (vget w i : ℝ) * (χ i - p i) =
        ∑ i ∈ range m, (vget w i : ℝ) * χ i - ∑ i ∈ range m, (vget w i : ℝ) * p i := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun i _ => by ring)
    have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    have hmult : (c : ℝ) * ∑ i ∈ range m, (vget w i : ℝ) * (χ i - p i) ≤
        (c : ℝ) * ((Uv w : ℝ) - ∑ i ∈ range m, (vget w i : ℝ) * p i) := by
      rw [hlinsum]; exact mul_le_mul_of_nonneg_left (by linarith) hc
    have hTB : (taylorBound m lo hi w c : ℝ) =
        ∑ i ∈ range m, ((Pz (p i) + Kg * (max (hi i - p i) (p i - lo i)) ^ 2 : ℤ) : ℝ) +
        (c : ℝ) * ((Uv w : ℝ) - ∑ i ∈ range m, (vget w i : ℝ) * p i) +
        ∑ i ∈ range m, ((max (s i * (hi i - p i)) (s i * (lo i - p i)) : ℤ) : ℝ) := by
      simp only [taylorBound, hsdef, hpdef]; push_cast; ring
    have hT' : 10 * (taylorBound m lo hi w c : ℝ) ≤ 61 * Tg := by exact_mod_cast hT
    linarith

/-- The branch and bound is sound: a split puts every decreasing point of the box in a child, and
every leaf passes its test. -/
theorem check_sound (m : ℕ) (t : CapTree) : ∀ (lo hi : ℕ → ℤ), check m t lo hi = true →
    (∀ i < m, Lg ≤ lo i) → (∀ i < m, hi i ≤ Bg) → ∀ χ : ℕ → ℝ, Feas m χ →
    (∀ i j, i ≤ j → j < m → χ j ≤ χ i) → InBox m lo hi χ →
    ∑ i ∈ range m, PR (χ i) ≤ 61 / 10 * Tg := by
  induction t with
  | split k z l r ihl ihr =>
    intro lo hi h hlo hhi χ hF hdec hB
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hk, hl⟩, hr⟩ := h
    rcases le_total (χ k) (z : ℝ) with hz | hz
    · apply ihl lo (lowerHi k z hi) hl hlo _ χ hF hdec _
      · intro i hi'; simp only [lowerHi]; split_ifs
        · exact le_trans (min_le_left _ _) (hhi i hi')
        · exact hhi i hi'
      · intro i hi'; refine ⟨(hB i hi').1, ?_⟩
        simp only [lowerHi]; split_ifs with hki
        · push_cast; exact le_min (hB i hi').2 (le_trans (hdec k i hki hi') hz)
        · exact (hB i hi').2
    · apply ihr (upperLo k z lo) hi hr _ hhi χ hF hdec _
      · intro i hi'; simp only [upperLo]; split_ifs
        · exact le_trans (hlo i hi') (le_max_left _ _)
        · exact hlo i hi'
      · intro i hi'; refine ⟨?_, (hB i hi').2⟩
        simp only [upperLo]; split_ifs with hik
        · push_cast; exact max_le (hB i hi').1 (le_trans hz (hdec i k hik hk))
        · exact (hB i hi').1
  | top =>
    intro lo hi h hlo hhi χ hF _ hB
    simp only [check, Bool.or_eq_true] at h
    rcases h with h | h
    · simp only [boxEmpty, List.any_eq_true, List.mem_range, decide_eq_true_eq] at h
      obtain ⟨i, hi', hlt⟩ := h
      have := le_trans (hB i hi').1 (hB i hi').2
      have : (hi i : ℝ) < lo i := by exact_mod_cast hlt
      linarith
    · exact leaf_sound m lo hi _ h hlo hhi χ hF hB
  | norm v =>
    intro lo hi h hlo hhi χ hF _ hB
    simp only [check, Bool.or_eq_true] at h
    rcases h with h | h
    · simp only [boxEmpty, List.any_eq_true, List.mem_range, decide_eq_true_eq] at h
      obtain ⟨i, hi', hlt⟩ := h
      have := le_trans (hB i hi').1 (hB i hi').2
      have : (hi i : ℝ) < lo i := by exact_mod_cast hlt
      linarith
    · exact leaf_sound m lo hi _ h hlo hhi χ hF hB
  | square v =>
    intro lo hi h hlo hhi χ hF _ hB
    simp only [check, Bool.or_eq_true] at h
    rcases h with h | h
    · simp only [boxEmpty, List.any_eq_true, List.mem_range, decide_eq_true_eq] at h
      obtain ⟨i, hi', hlt⟩ := h
      have := le_trans (hB i hi').1 (hB i hi').2
      have : (hi i : ℝ) < lo i := by exact_mod_cast hlt
      linarith
    · exact leaf_sound m lo hi _ h hlo hhi χ hF hB
  | taylor v c =>
    intro lo hi h hlo hhi χ hF _ hB
    simp only [check, Bool.or_eq_true] at h
    rcases h with h | h
    · simp only [boxEmpty, List.any_eq_true, List.mem_range, decide_eq_true_eq] at h
      obtain ⟨i, hi', hlt⟩ := h
      have := le_trans (hB i hi').1 (hB i hi').2
      have : (hi i : ℝ) < lo i := by exact_mod_cast hlt
      linarith
    · exact leaf_sound m lo hi _ h hlo hhi χ hF hB

end

end D4Packing.CapLemma
