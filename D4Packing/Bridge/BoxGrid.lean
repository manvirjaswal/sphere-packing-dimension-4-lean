/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Bridge.BoxDefs
import D4Packing.Bridge.LemmaD2

/-!
# Item (c) of Section D.5: the bound of a box

For a `(4,24,318/625)` code with a perfect matching, its defects numbered in increasing order, in
the box `Σ ∈ [s0, s1]`, `ε_10 ∈ [l, u]` and with `E ≥ e`: if the grid test `BoxGridCheck` of the
box holds with the bound `T`, then `𝓕 ≥ T`.
-/

namespace D4Packing.Bridge
open Polynomial Finset
noncomputable section
open Classical

theorem Pairing.eps_eq {W : Fin 24 → E4} (P : Pairing W) (k : Fin 12) (a : Bool) :
    1 + inner ℝ (W (P.e (k, a))) (W (P.e (k, !a))) = 1 + P.p k := by
  cases a
  · rfl
  · show 1 + inner ℝ (W (P.e (k, true))) (W (P.e (k, false))) = 1 + P.p k
    rw [real_inner_comm]; rfl

/-- The cap test of `BoxGridCheck`: `κ_a(x) ≤ c` follows from `c − a(1 − x) ≥ 0` and
`(1 − a²) x (2 − x) ≤ (c − a(1 − x))²`. -/
theorem kappaA_le_of_sq {x c : ℝ} (h1 : 0 ≤ c - 318 / 625 * (1 - x))
    (h2 : (1 - (318 / 625 : ℝ) ^ 2) * x * (2 - x) ≤ (c - 318 / 625 * (1 - x)) ^ 2) :
    kappaA x ≤ c := by
  unfold kappaA
  have : Real.sqrt ((1 - (318 / 625 : ℝ) ^ 2) * x * (2 - x)) ≤ c - 318 / 625 * (1 - x) :=
    Real.sqrt_le_iff.mpr ⟨h1, h2⟩
  linarith

/-- **Section D.5, item (c).** `𝓕 ≥ C₀ + min Σ_i cost_i(g_i)`, the minimum over nondecreasing
integer sequences with that range of sums. (For a `(4,24,318/625)` code with a perfect matching
numbered by `P` in the order of the defects, in the box `Σ ∈ [s0, s1]`, `ε_10 ∈ [l, u]`, with
`E ≥ e`; the right side is bounded below by the grid test, and `BoxGridCheck` gives `𝓕 ≥ T`.) -/
theorem box_grid_sound {W : Fin 24 → E4} (hW : IsCode (318 / 625) W) (P : Pairing W)
    (hmono : Monotone fun k => P.p k) (m : BoxMult) {s0 s1 l u e cap T : ℚ}
    (hz : ∀ k, 1 ≤ k → k ≤ m.K → 0 ≤ m.z k) (hwE : 0 ≤ m.wE) (hwlo : 0 ≤ m.wlo) (hwhi : 0 ≤ m.whi)
    (hord : ∀ l, 0 ≤ m.ord l) (hcap1 : cap ≤ 87 / 100)
    (hE : (e : ℝ) ≤ Emean W) (hS0 : (s0 : ℝ) ≤ SigmaW W) (hS1 : SigmaW W ≤ (s1 : ℝ))
    (hl : (l : ℝ) ≤ 1 + P.p 10) (hu : 1 + P.p 10 ≤ (u : ℝ))
    (h : BoxGridCheck m s0 s1 l u e cap T) : (T : ℝ) ≤ Fen W := by
  obtain ⟨MA, M1, M2, M3, hA, hB1, hB2, hB3, lo, hi, hN, hcapc, hall⟩ := h
  have hD : (0 : ℤ) < 16000 := by norm_num
  have h16 : ((16000 : ℤ) : ℝ) = 16000 := by norm_num
  set ε : Fin 12 → ℝ := fun k => 1 + P.p k with hε
  have hpm1 : ∀ k, -1 ≤ P.p k := fun k => neg_one_le_inner (hW.unit _) (hW.unit _)
  have hε0 : ∀ k, 0 ≤ ε k := fun k => by have := hpm1 k; simp only [hε]; linarith
  have hε1 : ∀ k, ε k < 13 / 100 := fun k => by have := P.p_lt k; simp only [hε]; linarith
  have hεm : Monotone ε := fun k l hkl => by
    have : P.p k ≤ P.p l := hmono hkl
    simp only [hε]; linarith
  have hsum : SigmaW W = ∑ k, ε k := sigma_eq_sum hW P
  have hr := hN.sound ε hεm (fun k => ⟨hε0 k, (hε1 k).le⟩) hl hu (by rw [← hsum]; exact hS0)
    (by rw [← hsum]; exact hS1)
  have hhi := hN.hi_le
  -- Lemma D.2: every cross inner product is at least `−κ_a(hi_10) ≥ −κ̄`
  have hκ : ∀ k l : Fin 12, k ≠ l → ∀ a b : Bool,
      -(cap : ℝ) ≤ inner ℝ (W (P.e (k, a))) (W (P.e (l, b))) := by
    intro k l hkl a b
    have hns : ¬ inner ℝ (W (P.e (k, a))) (W (P.e (l, b))) < -(87 / 100 : ℝ) :=
        P.not_strong hW hkl a b
    rcases hcapc with hc | ⟨hc1, hc2⟩
    · have hc' : (87 / 100 : ℝ) ≤ (cap : ℝ) := by
        have := (Rat.cast_le (K := ℝ)).mpr hc
        push_cast at this
        exact this
      linarith [not_lt.mp hns]
    · have h1 : P.e (k, !a) ≠ P.e (l, b) := fun e0 => hkl (congrArg Prod.fst (P.e.injective e0))
      have h2 : P.e (l, !b) ≠ P.e (k, a) :=
          fun e0 => hkl (congrArg Prod.fst (P.e.injective e0)).symm
      have h12 := (lem_crosscap W hW (P.strong' k a) (P.strong' l b) h1 h2).1
      rw [P.eps_eq k a, P.eps_eq l b] at h12
      have hmin : min (1 + P.p k) (1 + P.p l) ≤ ε 10 := by
        by_cases hk : k ≤ 10
        · exact (min_le_left _ _).trans (hεm hk)
        · have hl' : l ≤ 10 := by
            rw [Fin.le_def] at hk ⊢
            have h10 : ((10 : Fin 12) : ℕ) = 10 := rfl
            have hk1 := k.isLt
            have hl1 := l.isLt
            have hne : (k : ℕ) ≠ (l : ℕ) := fun e0 => hkl (Fin.ext e0)
            omega
          exact (min_le_right _ _).trans (hεm hl')
      have hmin0 : 0 ≤ min (1 + P.p k) (1 + P.p l) := le_min (hε0 k) (hε0 l)
      have hhi10 : ε 10 ≤ (hi 10 : ℝ) := (hr 10).2
      have hhiR : ((hi 10 : ℚ) : ℝ) ≤ 13 / 100 := by
        have := (Rat.cast_le (K := ℝ)).mpr (hhi 10)
        push_cast at this
        exact this
      have hk1 := kappaA_mono hmin0 (hmin.trans hhi10) (by linarith)
      have hk2 : kappaA (hi 10 : ℝ) ≤ (cap : ℝ) := by
        apply kappaA_le_of_sq
        · have := (Rat.cast_le (K := ℝ)).mpr hc1
          push_cast at this
          linarith
        · have := (Rat.cast_le (K := ℝ)).mpr hc2
          push_cast at this
          linarith
      linarith
  -- the grid bound for `r_𝖡` on the cells of the cross inner products
  set left : ℤ := -⌈cap * 16000⌉ with hleft
  have hleft1 : (left : ℝ) / ((16000 : ℤ) : ℝ) ≤ -(cap : ℝ) := by
    have h1 : cap * 16000 ≤ ((⌈cap * 16000⌉ : ℤ) : ℚ) := Int.le_ceil _
    have h2 : (cap : ℝ) * 16000 ≤ ((⌈cap * 16000⌉ : ℤ) : ℝ) := by exact_mod_cast h1
    rw [hleft, h16, div_le_iff₀ (by norm_num)]
    push_cast
    linarith
  have hleft2 : -16000 ≤ left := by
    have : ⌈cap * 16000⌉ ≤ 16000 := Int.ceil_le.mpr (by push_cast; linarith)
    omega
  have cdiv : ∀ (X : ℤ) (x : ℝ), (X : ℝ) ≤ x * 16000 → (X : ℝ) / ((16000 : ℤ) : ℝ) ≤ x := by
    intro X x h; rw [h16, div_le_iff₀ (by norm_num)]; exact h
  have cdiv' :
      ∀ (X : ℤ) (x : ℝ), x * 16000 ≤ (X : ℝ) + 1 → x ≤ ((X : ℝ) + 1) / ((16000 : ℤ) : ℝ) := by
    intro X x h; rw [h16, le_div_iff₀ (by norm_num)]; exact h
  set rBf : ℝ → ℝ := fun x =>
    hfun x - ∑ k ∈ Finset.Icc 1 m.K, (m.z k : ℝ) * Zk k x - (m.wE : ℝ) / 4 * dist3sq x with hrBf
  have hbt : ∀ (X : ℤ) (x : ℝ), -16000 ≤ X → X + 1 ≤ 16000 → (X : ℝ) ≤ x * 16000 →
      x * 16000 ≤ (X : ℝ) + 1 →
      (btLow m M1 M2 M3 X : ℝ) / 10 ^ 9 ≤ rBf x := by
    intro X x g1 g2 ha hb
    unfold btLow
    split_ifs
    · exact (cellLow_le hB1 hD g1 g2 (cdiv X x ha) (cdiv' X x hb)).trans (polyB_le m hwE
        (Or.inl rfl) x)
    · exact (cellLow_le hB2 hD g1 g2 (cdiv X x ha) (cdiv' X x hb)).trans
        (polyB_le m hwE (Or.inr (Or.inl rfl)) x)
    · exact (cellLow_le hB3 hD g1 g2 (cdiv X x ha) (cdiv' X x hb)).trans
        (polyB_le m hwE (Or.inr (Or.inr rfl)) x)
  -- the cells `j_i` of the defects
  set jc : Fin 12 → ℤ := fun k => ⌊ε k * 16000⌋ with hjc
  have hj1 : ∀ k, (jc k : ℝ) ≤ ε k * 16000 := fun k => Int.floor_le _
  have hj2 : ∀ k, ε k * 16000 < (jc k : ℝ) + 1 := fun k => Int.lt_floor_add_one _
  have hj0 : ∀ k, 0 ≤ jc k := fun k => Int.floor_nonneg.mpr (mul_nonneg (hε0 k) (by norm_num))
  have hj3 : ∀ k, jc k < 2080 := fun k => Int.floor_lt.mpr (by have := hε1 k; push_cast; linarith)
  have hpp1 : ∀ k, ((jc k - 16000 : ℤ) : ℝ) ≤ P.p k * 16000 := fun k => by
    have : (jc k : ℝ) ≤ (1 + P.p k) * 16000 := hj1 k
    push_cast; linarith
  have hpp2 : ∀ k, P.p k * 16000 ≤ ((jc k - 16000 : ℤ) : ℝ) + 1 := fun k => by
    have : (1 + P.p k) * 16000 < (jc k : ℝ) + 1 := hj2 k
    push_cast; linarith
  -- the enclosure of `y`: a triangle at pair `k` lies in compatible cells
  have hfeas : ∀ (k : Fin 12) (x y : ℝ), -(cap : ℝ) ≤ x → x ≤ 318 / 625 → -(cap : ℝ) ≤ y →
      y ≤ 318 / 625 →
      (y - P.p k * x) ^ 2 ≤ (1 - P.p k ^ 2) * (1 - x ^ 2) →
      ∃ X Y : ℤ, (left ≤ X ∧ X < 8141 ∧ left ≤ Y ∧ Y < 8141 ∧ Compat 16000 (jc k - 16000) X Y)
        ∧ ((btLow m M1 M2 M3 X + btLow m M1 M2 M3 Y : ℤ) : ℝ) / 10 ^ 9 ≤ rBf x + rBf y := by
    intro k x y hx1 hx2 hy1 hy2 hG
    have hcx : ∀ t : ℝ, -(cap : ℝ) ≤ t → t ≤ 318 / 625 →
        ∃ X : ℤ, left ≤ X ∧ X < 8141 ∧ (X : ℝ) ≤ t * 16000 ∧ t * 16000 < (X : ℝ) + 1 := by
      intro t h1 h2
      have h3 : t < ((8141 : ℤ) : ℝ) / ((16000 : ℤ) : ℝ) := by
        rw [h16, lt_div_iff₀ (by norm_num)]; push_cast; linarith
      have := cell_x (pd := left) (ad := 8141) hD (x := t) (hleft1.trans h1) h3
      rw [h16] at this
      exact this
    obtain ⟨X, hX1, hX2, hX3, hX4⟩ := hcx x hx1 hx2
    obtain ⟨Y, hY1, hY2, hY3, hY4⟩ := hcx y hy1 hy2
    have hP0 : -((16000 : ℤ) : ℝ) ≤ P.p k * 16000 := by rw [h16]; linarith [hpm1 k]
    have sc : (y * 16000 * ((16000 : ℤ) : ℝ) - P.p k * 16000 * (x * 16000)) ^ 2
        ≤ ((((16000 : ℤ) : ℝ)) ^ 2 - (P.p k * 16000) ^ 2) *
            ((((16000 : ℤ) : ℝ)) ^ 2 - (x * 16000) ^ 2) := by
      rw [h16]
      have e1 : (y * 16000 * 16000 - P.p k * 16000 * (x * 16000)) ^ 2
          = (16000 : ℝ) ^ 4 * (y - P.p k * x) ^ 2 := by ring
      have e2 : ((16000 : ℝ) ^ 2 - (P.p k * 16000) ^ 2) * ((16000 : ℝ) ^ 2 - (x * 16000) ^ 2)
          = (16000 : ℝ) ^ 4 * ((1 - P.p k ^ 2) * (1 - x ^ 2)) := by ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_left hG (by positivity)
    have hj3k := hj3 k
    have c1 : Compat 16000 (jc k - 16000) X Y :=
      compat_sound hD (by omega) (by omega) (by omega) hP0 (hpp1 k) (hpp2 k) hX3 hX4.le hY3 hY4 sc
    refine ⟨X, Y, ⟨hX1, hX2, hY1, hY2, c1⟩, ?_⟩
    have b1 := hbt X x (by omega) (by omega) hX3 hX4.le
    have b2 := hbt Y y (by omega) (by omega) hY3 hY4.le
    push_cast
    rw [add_div]
    linarith
  -- `Θ_𝖡(p_k)` is at least the least value over compatible cells
  have hmin : ∀ k : Fin 12, ∃ X Y : ℤ,
      (left ≤ X ∧ X < 8141 ∧ left ≤ Y ∧ Y < 8141 ∧ Compat 16000 (jc k - 16000) X Y)
      ∧ ∀ X' Y' : ℤ,
        (left ≤ X' ∧ X' < 8141 ∧ left ≤ Y' ∧ Y' < 8141 ∧ Compat 16000 (jc k - 16000) X' Y') →
        btLow m M1 M2 M3 X + btLow m M1 M2 M3 Y ≤ btLow m M1 M2 M3 X' + btLow m M1 M2 M3 Y' := by
    intro k
    set S : Finset (ℤ × ℤ) := ((Finset.Ico left 8141) ×ˢ (Finset.Ico left 8141)).filter
      (fun t => Compat 16000 (jc k - 16000) t.1 t.2) with hS
    have hmemS : ∀ X Y : ℤ,
        (left ≤ X ∧ X < 8141 ∧ left ≤ Y ∧ Y < 8141 ∧ Compat 16000 (jc k - 16000) X Y) →
        (X, Y) ∈ S := by
      rintro X Y ⟨a1, a2, a3, a4, a5⟩
      rw [hS, Finset.mem_filter]
      refine ⟨?_, a5⟩
      simp only [Finset.mem_product, Finset.mem_Ico]
      exact ⟨⟨a1, a2⟩, a3, a4⟩
    have hne : S.Nonempty := by
      have hex : ∃ l' : Fin 12, k ≠ l' := by
        by_cases h0 : k = 0
        · exact ⟨1, by rw [h0]; decide⟩
        · exact ⟨0, h0⟩
      obtain ⟨l', hl'⟩ := hex
      have hne' : ∀ a, P.e (k, a) ≠ P.e (l', false) := fun a e0 =>
        hl' (congrArg Prod.fst (P.e.injective e0))
      have hg :=
          tri_gram (hW.unit (P.e (k, false))) (hW.unit (P.e (k, true))) (hW.unit (P.e (l', false)))
      obtain ⟨X, Y, hc, -⟩ := hfeas k _ _ (hκ k l' hl' false false) (hW.cap _ _ (hne' false))
        (hκ k l' hl' true false) (hW.cap _ _ (hne' true)) hg
      exact ⟨(X, Y), hmemS X Y hc⟩
    obtain ⟨t0, ht0, htmin⟩ := Finset.exists_min_image S
      (fun t => btLow m M1 M2 M3 t.1 + btLow m M1 M2 M3 t.2) hne
    rw [hS, Finset.mem_filter] at ht0
    obtain ⟨hmem, c0⟩ := ht0
    simp only [Finset.mem_product, Finset.mem_Ico] at hmem
    refine ⟨t0.1, t0.2, ⟨hmem.1.1, hmem.1.2, hmem.2.1, hmem.2.2, c0⟩, ?_⟩
    intro X' Y' hc
    exact htmin (X', Y') (hmemS X' Y' hc)
  choose Xk Yk hXY hXYmin using hmin
  set θ : Fin 12 → ℝ := fun k =>
    ((btLow m M1 M2 M3 (Xk k) + btLow m M1 M2 M3 (Yk k) : ℤ) : ℝ) / 10 ^ 9 with hθdef
  have hθ : ∀ k : Fin 12, ∀ x y : ℝ, -(cap : ℝ) ≤ x → x ≤ 318 / 625 → -(cap : ℝ) ≤ y →
      y ≤ 318 / 625 →
      (y - P.p k * x) ^ 2 ≤ (1 - P.p k ^ 2) * (1 - x ^ 2) → θ k ≤ rBf x + rBf y := by
    intro k x y hx1 hx2 hy1 hy2 hG
    obtain ⟨X, Y, hc, hb⟩ := hfeas k x y hx1 hx2 hy1 hy2 hG
    have h1 := hXYmin k X Y hc
    have h2 : ((btLow m M1 M2 M3 (Xk k) + btLow m M1 M2 M3 (Yk k) : ℤ) : ℝ)
        ≤ ((btLow m M1 M2 M3 X + btLow m M1 M2 M3 Y : ℤ) : ℝ) := by exact_mod_cast h1
    have h3 := div_le_div_of_nonneg_right h2 (by norm_num : (0 : ℝ) ≤ 10 ^ 9)
    exact h3.trans hb
  -- the first inequality of item (b)
  have hB := itemB_bound hW P hmono m.K (fun k => (m.z k : ℝ))
    (fun k h1 h2 => by exact_mod_cast hz k h1 h2)
    (m.wE : ℝ) (m.wlo : ℝ) (m.whi : ℝ) (e : ℝ) (s0 : ℝ) (s1 : ℝ) (cap : ℝ)
    (by exact_mod_cast hwE) (by exact_mod_cast hwlo) (by exact_mod_cast hwhi) hE hS0 hS1
    (fun i => ((ordO m.ord i : ℚ) : ℝ))
    (fun ε' hε' => by
      simp only [ordO_cast]
      exact ordO_sum_nonpos _ (fun l => by exact_mod_cast hord l) ε' hε')
    hκ θ hθ
  -- the cells lie in the narrowed ranges, and the bins `g_i` satisfy the bounds on `Σ g_i`
  have hc1 : ∀ i, 0 ≤ jc i ∧ jc i < 2080 ∧ ⌊lo i * 16000⌋ ≤ jc i ∧ jc i ≤ ⌊hi i * 16000⌋ := by
    intro i
    refine ⟨hj0 i, hj3 i, ?_, ?_⟩
    · apply Int.le_floor.mpr
      have h1 : ((⌊lo i * 16000⌋ : ℤ) : ℚ) ≤ lo i * 16000 := Int.floor_le _
      have h2 : ((⌊lo i * 16000⌋ : ℤ) : ℝ) ≤ (lo i : ℝ) * 16000 := by exact_mod_cast h1
      have := (hr i).1
      linarith
    · apply Int.le_floor.mpr
      have h1 : (jc i : ℝ) ≤ (hi i : ℝ) * 16000 := by
        have := (hr i).2
        have := hj1 i
        linarith
      exact_mod_cast h1
  have hbin1 : ∀ i, ε i * 2000 - 1 < ((jc i / 8 : ℤ) : ℝ) := by
    intro i
    have h1 : jc i + 1 ≤ (jc i / 8 + 1) * 8 := by omega
    have h2 : ((jc i + 1 : ℤ) : ℝ) ≤ (((jc i / 8 + 1) * 8 : ℤ) : ℝ) := by exact_mod_cast h1
    push_cast at h2
    have := hj2 i
    linarith
  have hbin2 : ∀ i, ((jc i / 8 : ℤ) : ℝ) ≤ ε i * 2000 := by
    intro i
    have h1 : (jc i / 8) * 8 ≤ jc i := by omega
    have h2 : (((jc i / 8) * 8 : ℤ) : ℝ) ≤ ((jc i : ℤ) : ℝ) := by exact_mod_cast h1
    push_cast at h2
    have := hj1 i
    linarith
  have hc3 : ⌊s0 * 2000⌋ - 12 ≤ ∑ i, jc i / 8 := by
    have h1 : ((⌊s0 * 2000⌋ : ℤ) : ℝ) ≤ (s0 : ℝ) * 2000 := by
      have : ((⌊s0 * 2000⌋ : ℤ) : ℚ) ≤ s0 * 2000 := Int.floor_le _
      exact_mod_cast this
    have h2 : ∑ i, (ε i * 2000 - 1) < ∑ i, ((jc i / 8 : ℤ) : ℝ) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hbin1 i)
    have e : ∑ i : Fin 12, (ε i * 2000 - 1) = (∑ i, ε i) * 2000 - 12 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
      simp
    rw [e] at h2
    have h3 : ((⌊s0 * 2000⌋ - 12 : ℤ) : ℝ) < ((∑ i, jc i / 8 : ℤ) : ℝ) := by
      push_cast
      have := hS0
      rw [hsum] at this
      linarith
    exact (Int.cast_lt.mp h3).le
  have hc4 : ∑ i, jc i / 8 ≤ ⌊s1 * 2000⌋ := by
    apply Int.le_floor.mpr
    have h2 : ∑ i, ((jc i / 8 : ℤ) : ℝ) ≤ ∑ i, ε i * 2000 := Finset.sum_le_sum fun i _ => hbin2 i
    rw [← Finset.sum_mul] at h2
    have h3 : ((∑ i, jc i / 8 : ℤ) : ℝ) ≤ (s1 : ℝ) * 2000 := by
      push_cast
      have := hS1
      rw [hsum] at this
      linarith
    exact_mod_cast h3
  have hq := hall jc Xk Yk hc1
    (fun i i' hii => Int.ediv_le_ediv (by norm_num)
      (Int.floor_mono (mul_le_mul_of_nonneg_right (hεm hii) (by norm_num))))
    hc3 hc4 (fun i => hXY i)
  have hqr : (T : ℝ) ≤ -12 * ∑ k ∈ Finset.Icc 1 m.K, (m.z k : ℝ) + (m.wE : ℝ) * e + (m.wlo : ℝ) * s0
        - (m.whi : ℝ) * s1
      + (∑ i : Fin 12, ((cellLow (polyA m) MA 16000 (jc i - 16000) : ℝ)
          + 2 * (11 - ((i : ℕ) : ℝ)) *
              ((btLow m M1 M2 M3 (Xk i) : ℝ) + (btLow m M1 M2 M3 (Yk i) : ℝ))
          + (ordFloor (ordO m.ord i) (jc i) : ℝ))) / 10 ^ 9 := by exact_mod_cast hq
  have hterm : ∀ i : Fin 12, ((cellLow (polyA m) MA 16000 (jc i - 16000) : ℝ)
        + 2 * (11 - ((i : ℕ) : ℝ)) * ((btLow m M1 M2 M3 (Xk i) : ℝ) + (btLow m M1 M2 M3 (Yk i) : ℝ))
        + (ordFloor (ordO m.ord i) (jc i) : ℝ)) / 10 ^ 9
      ≤ (hfun (P.p i) - ∑ j ∈ Finset.Icc 1 m.K, (m.z j : ℝ) * Zk j (P.p i)
          + ((m.whi : ℝ) - (m.wlo : ℝ)) * (1 + P.p i))
        + ((ordO m.ord i : ℚ) : ℝ) * (1 + P.p i) + 2 * (11 - ((i : ℕ) : ℝ)) * θ i := by
    intro i
    have hj0i := hj0 i
    have hj3i := hj3 i
    have t1 := cellLow_le hA hD (by omega : -16000 ≤ jc i - 16000)
      (by omega : jc i - 16000 + 1 ≤ 16000)
      (cdiv _ _ (hpp1 i)) (cdiv' _ _ (hpp2 i))
    rw [polyA_eval] at t1
    have t2 :
        (ordFloor (ordO m.ord i) (jc i) : ℝ) / 10 ^ 9 ≤ ((ordO m.ord i : ℚ) : ℝ) * (1 + P.p i) :=
      ordFloor_le (ordO m.ord i) (jc i) (hj1 i) (hj2 i).le
    have t3 : θ i = ((btLow m M1 M2 M3 (Xk i) : ℝ) + (btLow m M1 M2 M3 (Yk i) : ℝ)) / 10 ^ 9 := by
      simp only [hθdef]; push_cast; ring
    rw [t3]
    have e : ((cellLow (polyA m) MA 16000 (jc i - 16000) : ℝ)
        + 2 * (11 - ((i : ℕ) : ℝ)) * ((btLow m M1 M2 M3 (Xk i) : ℝ) + (btLow m M1 M2 M3 (Yk i) : ℝ))
        + (ordFloor (ordO m.ord i) (jc i) : ℝ)) / 10 ^ 9
        = (cellLow (polyA m) MA 16000 (jc i - 16000) : ℝ) / 10 ^ 9
          + 2 * (11 - ((i : ℕ) : ℝ))
            * (((btLow m M1 M2 M3 (Xk i) : ℝ) + (btLow m M1 M2 M3 (Yk i) : ℝ)) / 10 ^ 9)
          + (ordFloor (ordO m.ord i) (jc i) : ℝ) / 10 ^ 9 := by ring
    rw [e]
    linarith
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 12))) => hterm i)
  refine hqr.trans (le_trans ?_ hB)
  rw [Finset.sum_div]
  linarith

end

end D4Packing.Bridge
