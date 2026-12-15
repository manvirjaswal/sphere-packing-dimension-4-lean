/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib

/-!
# The weight `K₁` and Lemma 2.1

Washburn's weight `G(s) = ((2.64 − s)₊/0.64)²`, the weight `K₁` of (1.1), the polynomial `P` of
Lemma 2.1, its root `δ₀` and the cutoff `ζ = 2 + δ₀`, and Lemma 2.1: `K₁(s) = max{0, P(s − 2)}` on
`[2, 2.64]`, the signs of `P'` and `P''`, the root, and parts (a)–(c).
-/

namespace D4Packing.PackingBounds

open Real Set

/-- Washburn's weight `G(s) = ((2.64 - s)₊/0.64)²`. -/
noncomputable def G (s : ℝ) : ℝ := (max (2.64 - s) 0 / 0.64) ^ 2

/-- The weight `K₁` of (1.1), with `δ = s - 2`; the decimals are exact. -/
noncomputable def K1 (s : ℝ) : ℝ :=
  max 0 (G s * (1 - 0.53 * (s - 2) - 0.157 * (s - 2) ^ 2)
    - (s - 2) * (0.0054 + 0.013 * G s ^ 3 + 0.13 * ((s - 2) - 0.34) ^ 2))

/-- The polynomial `P` of Lemma 2.1, copied from the paper. -/
noncomputable def P (x : ℝ) : ℝ :=
  1 - 922107 / 250000 * x + 664149 / 160000 * x ^ 2 - 72161 / 51200 * x ^ 3 + 4985 / 8192 * x ^ 4
    - 609375 / 524288 * x ^ 5 + 3046875 / 4194304 * x ^ 6 - 25390625 / 134217728 * x ^ 7

/-- The derivative `P'` of `P`. -/
noncomputable def P1 (x : ℝ) : ℝ :=
  -922107 / 250000 + 664149 / 80000 * x - 216483 / 51200 * x ^ 2 + 4985 / 2048 * x ^ 3
    - 3046875 / 524288 * x ^ 4 + 9140625 / 2097152 * x ^ 5 - 177734375 / 134217728 * x ^ 6

/-- The second derivative `P''` of `P`. -/
noncomputable def P2 (x : ℝ) : ℝ :=
  664149 / 80000 - 216483 / 25600 * x + 14955 / 2048 * x ^ 2 - 3046875 / 131072 * x ^ 3
    + 45703125 / 2097152 * x ^ 4 - 533203125 / 67108864 * x ^ 5

theorem hasDerivAt_P (x : ℝ) : HasDerivAt P (P1 x) x := by
  unfold P P1
  have := ((((((((hasDerivAt_const x (1:ℝ)).sub
    ((hasDerivAt_id x).const_mul (922107 / 250000 : ℝ))).add
    ((hasDerivAt_pow 2 x).const_mul (664149 / 160000 : ℝ))).sub
    ((hasDerivAt_pow 3 x).const_mul (72161 / 51200 : ℝ))).add
    ((hasDerivAt_pow 4 x).const_mul (4985 / 8192 : ℝ))).sub
    ((hasDerivAt_pow 5 x).const_mul (609375 / 524288 : ℝ))).add
    ((hasDerivAt_pow 6 x).const_mul (3046875 / 4194304 : ℝ))).sub
    ((hasDerivAt_pow 7 x).const_mul (25390625 / 134217728 : ℝ)))
  convert this using 1
  · ext y; simp
  · simp; ring

theorem hasDerivAt_P1 (x : ℝ) : HasDerivAt P1 (P2 x) x := by
  unfold P1 P2
  have := (((((((hasDerivAt_const x (-922107 / 250000:ℝ)).add
    ((hasDerivAt_id x).const_mul (664149 / 80000 : ℝ))).sub
    ((hasDerivAt_pow 2 x).const_mul (216483 / 51200 : ℝ))).add
    ((hasDerivAt_pow 3 x).const_mul (4985 / 2048 : ℝ))).sub
    ((hasDerivAt_pow 4 x).const_mul (3046875 / 524288 : ℝ))).add
    ((hasDerivAt_pow 5 x).const_mul (9140625 / 2097152 : ℝ))).sub
    ((hasDerivAt_pow 6 x).const_mul (177734375 / 134217728 : ℝ)))
  convert this using 1
  · ext y; simp
  · simp; ring

/-- `P' < 0` on `[0, 0.64]`: the Bernstein coefficients of degree 6 are all negative. -/
theorem P1_neg (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 0.64) : P1 x < 0 := by
  obtain ⟨t, rfl, t0, t1⟩ : ∃ t : ℝ, x = 16 / 25 * t ∧ 0 ≤ t ∧ t ≤ 1 :=
    ⟨x * 25 / 16, by ring, by positivity, by norm_num at h1; linarith⟩
  have u0 : 0 ≤ 1 - t := by linarith
  have key : P1 (16 / 25 * t) = (-922107/250000 : ℝ) * ((1-t)^6)
      + (-525543/31250 : ℝ) * (t * (1-t)^5)
      + (-7623081/250000 : ℝ) * (t^2 * (1-t)^4) + (-420719/15625 : ℝ) * (t^3 * (1-t)^3)
      + (-2911611/250000 : ℝ) * (t^4 * (1-t)^2) + (-128739/62500 : ℝ) * (t^5 * (1-t))
      + (-3351/50000 : ℝ) * t^6 := by
    unfold P1; ring
  have hs : (1-t)^6 + 6 * (t * (1-t)^5) + 15 * (t^2 * (1-t)^4) + 20 * (t^3 * (1-t)^3)
      + 15 * (t^4 * (1-t)^2) + 6 * (t^5 * (1-t)) + t^6 = 1 := by ring
  rw [key]
  have e0 : 0 ≤ (1-t)^6 := by positivity
  have e1 : 0 ≤ t * (1-t)^5 := by positivity
  have e2 : 0 ≤ t^2 * (1-t)^4 := by positivity
  have e3 : 0 ≤ t^3 * (1-t)^3 := by positivity
  have e4 : 0 ≤ t^4 * (1-t)^2 := by positivity
  have e5 : 0 ≤ t^5 * (1-t) := by positivity
  have e6 : 0 ≤ t^6 := by positivity
  linarith

/-- `P'' > 0` on `[0, 0.64]`: the Bernstein coefficients of degree 5 are all positive. -/
theorem P2_pos (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 0.64) : 0 < P2 x := by
  obtain ⟨t, rfl, t0, t1⟩ : ∃ t : ℝ, x = 16 / 25 * t ∧ 0 ≤ t ∧ t ≤ 1 :=
    ⟨x * 25 / 16, by ring, by positivity, by norm_num at h1; linarith⟩
  have u0 : 0 ≤ 1 - t := by linarith
  have key : P2 (16 / 25 * t) = (664149/80000 : ℝ) * ((1-t)^5) + (2887779/80000 : ℝ) * (t * (1-t)^4)
      + (2574453/40000 : ℝ) * (t^2 * (1-t)^3) + (2137017/40000 : ℝ) * (t^3 * (1-t)^2)
      + (1624221/80000 : ℝ) * (t^4 * (1-t)) + (207213/80000 : ℝ) * t^5 := by
    unfold P2; ring
  have hs : (1-t)^5 + 5 * (t * (1-t)^4) + 10 * (t^2 * (1-t)^3) + 10 * (t^3 * (1-t)^2)
      + 5 * (t^4 * (1-t)) + t^5 = 1 := by ring
  rw [key]
  have e0 : 0 ≤ (1-t)^5 := by positivity
  have e1 : 0 ≤ t * (1-t)^4 := by positivity
  have e2 : 0 ≤ t^2 * (1-t)^3 := by positivity
  have e3 : 0 ≤ t^3 * (1-t)^2 := by positivity
  have e4 : 0 ≤ t^4 * (1-t) := by positivity
  have e5 : 0 ≤ t^5 := by positivity
  linarith

theorem P_strictAntiOn : StrictAntiOn P (Icc 0 0.64) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc 0 0.64)
  · exact fun x _ => (hasDerivAt_P x).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_P x).deriv]
    exact P1_neg x hx.1.le hx.2.le

theorem P_convexOn : StrictConvexOn ℝ (Icc 0 0.64) P := by
  apply strictConvexOn_of_deriv2_pos (convex_Icc 0 0.64)
  · exact (fun x _ => (hasDerivAt_P x).continuousAt.continuousWithinAt)
  · intro x hx
    rw [interior_Icc] at hx
    have h1 : deriv P = P1 := funext fun y => (hasDerivAt_P y).deriv
    show 0 < deriv (deriv P) x
    rw [h1, (hasDerivAt_P1 x).deriv]
    exact P2_pos x hx.1.le hx.2.le

theorem P_at_lo : 0 < P 0.572729 := by unfold P; norm_num
theorem P_at_hi : P 0.57273 < 0 := by unfold P; norm_num
theorem P_zero : P 0 = 1 := by unfold P; norm_num

/-- `P` has exactly one root in `[0, 0.64]`. -/
theorem P_root_exists : ∃ δ ∈ Ioo (0.572729 : ℝ) 0.57273, P δ = 0 := by
  have hc : ContinuousOn P (Icc 0.572729 0.57273) :=
    fun x _ => (hasDerivAt_P x).continuousAt.continuousWithinAt
  obtain ⟨δ, hδ, h⟩ := intermediate_value_Ioo' (by norm_num) hc ⟨P_at_hi, P_at_lo⟩
  exact ⟨δ, hδ, h⟩

/-- The root `δ₀` of `P` in `(0.572729, 0.57273)`. -/
noncomputable def δ0 : ℝ := Classical.choose P_root_exists

/-- The cutoff `ζ = 2 + δ₀`: `K₁` is positive on `[2, ζ)` and zero beyond. -/
noncomputable def ζ : ℝ := 2 + δ0

theorem δ0_mem : δ0 ∈ Ioo (0.572729 : ℝ) 0.57273 := (Classical.choose_spec P_root_exists).1
theorem P_δ0 : P δ0 = 0 := (Classical.choose_spec P_root_exists).2

theorem P_root_unique : ∀ δ ∈ Icc (0 : ℝ) 0.64, P δ = 0 → δ = δ0 := by
  intro δ hδ h
  have h0 : δ0 ∈ Icc (0:ℝ) 0.64 := ⟨by linarith [δ0_mem.1], by linarith [δ0_mem.2]⟩
  exact P_strictAntiOn.injOn hδ h0 (h.trans P_δ0.symm)

theorem K1_eq_P {s : ℝ} (h2 : 2 ≤ s) (h3 : s ≤ 2.64) : K1 s = max 0 (P (s - 2)) := by
  unfold K1 G P
  rw [max_eq_left (by linarith : (0:ℝ) ≤ 2.64 - s)]
  congr 1
  ring

theorem K1_eq_zero_of_ge {s : ℝ} (h : 2.64 ≤ s) : K1 s = 0 := by
  unfold K1 G
  rw [max_eq_right (by linarith : 2.64 - s ≤ 0)]
  apply max_eq_left
  have : 0 < s - 2 := by linarith
  have : 0 ≤ ((s - 2) - 0.34) ^ 2 := sq_nonneg _
  norm_num
  nlinarith

theorem G_nonneg (s : ℝ) : 0 ≤ G s := sq_nonneg _

theorem G_le_one {s : ℝ} (h : 2 ≤ s) : G s ≤ 1 := by
  unfold G
  have h1 : 0 ≤ max (2.64 - s) 0 / 0.64 := by positivity
  have h2 : max (2.64 - s) 0 / 0.64 ≤ 1 := by
    rw [div_le_one (by norm_num)]; exact max_le (by linarith) (by norm_num)
  nlinarith

theorem K1_nonneg (s : ℝ) : 0 ≤ K1 s := le_max_left _ _

theorem K1_le_G {s : ℝ} (h : 2 ≤ s) : K1 s ≤ G s := by
  unfold K1
  apply max_le (G_nonneg s)
  have hG := G_nonneg s
  have hd : 0 ≤ s - 2 := by linarith
  have h3 : 0 ≤ G s ^ 3 := pow_nonneg hG 3
  have h4 : 0 ≤ ((s - 2) - 0.34) ^ 2 := sq_nonneg _
  have h5 : 0 ≤ (s - 2) * (0.0054 + 0.013 * G s ^ 3 + 0.13 * ((s - 2) - 0.34) ^ 2) := by positivity
  have h6 : G s * (1 - 0.53 * (s - 2) - 0.157 * (s - 2) ^ 2) ≤ G s := by
    have : 0 ≤ G s * (0.53 * (s - 2) + 0.157 * (s - 2) ^ 2) := by positivity
    nlinarith
  linarith

theorem K1_lt_G {s : ℝ} (h : 2 < s) (h' : s < 2.64) : K1 s < G s := by
  have hG : 0 < G s := by
    unfold G; rw [max_eq_left (by linarith)]; positivity
  unfold K1
  apply max_lt hG
  have hd : 0 < s - 2 := by linarith
  have h3 : 0 ≤ G s ^ 3 := pow_nonneg hG.le 3
  have h4 : 0 ≤ ((s - 2) - 0.34) ^ 2 := sq_nonneg _
  have h5 : 0 < (s - 2) * (0.0054 + 0.013 * G s ^ 3 + 0.13 * ((s - 2) - 0.34) ^ 2) := by positivity
  have : 0 ≤ G s * (0.53 * (s - 2) + 0.157 * (s - 2) ^ 2) := by positivity
  nlinarith

theorem K1_two : K1 2 = 1 := by
  rw [K1_eq_P le_rfl (by norm_num)]; simp [P_zero]

theorem ζ_bounds : 2.572729 < ζ ∧ ζ < 2.57273 := by
  have := δ0_mem; unfold ζ; constructor <;> linarith [this.1, this.2]

theorem K1_pos {s : ℝ} (h2 : 2 ≤ s) (hs : s < ζ) : 0 < K1 s := by
  have hb := ζ_bounds
  rw [K1_eq_P h2 (by linarith)]
  apply lt_max_of_lt_right
  have h0 : δ0 ∈ Icc (0:ℝ) 0.64 := ⟨by linarith [δ0_mem.1], by linarith [δ0_mem.2]⟩
  have : P δ0 < P (s - 2) :=
    P_strictAntiOn ⟨by linarith, by linarith⟩ h0 (by unfold ζ at hs; linarith)
  rw [P_δ0] at this; exact this

theorem K1_zero {s : ℝ} (hs : ζ ≤ s) : K1 s = 0 := by
  have hb := ζ_bounds
  rcases le_or_gt 2.64 s with h | h
  · exact K1_eq_zero_of_ge h
  · rw [K1_eq_P (by linarith) h.le]
    apply max_eq_left
    have h0 : δ0 ∈ Icc (0:ℝ) 0.64 := ⟨by linarith [δ0_mem.1], by linarith [δ0_mem.2]⟩
    rw [← P_δ0]
    exact P_strictAntiOn.antitoneOn h0 ⟨by linarith, by linarith⟩ (by unfold ζ at hs; linarith)

theorem K1_eq_P_of_lt {s : ℝ} (h2 : 2 ≤ s) (hs : s < ζ) : K1 s = P (s - 2) := by
  have hb := ζ_bounds
  have hpos := K1_pos h2 hs
  rw [K1_eq_P h2 (by linarith)] at hpos ⊢
  rcases lt_max_iff.mp hpos with h | h
  · exact absurd h (lt_irrefl 0)
  · exact max_eq_right h.le

theorem K1_strictAntiOn : StrictAntiOn K1 (Ico 2 ζ) := by
  have hb := ζ_bounds
  intro x hx y hy hxy
  rw [K1_eq_P_of_lt hx.1 hx.2, K1_eq_P_of_lt hy.1 hy.2]
  exact P_strictAntiOn ⟨by linarith [hx.1], by linarith [hx.2]⟩
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
    (by linarith)

theorem K1_antitoneOn : AntitoneOn K1 (Ici 2) := by
  intro x hx y hy hxy
  rcases lt_or_ge y ζ with hy' | hy'
  · rcases eq_or_lt_of_le hxy with h | h
    · rw [h]
    · exact (K1_strictAntiOn ⟨hx, lt_of_lt_of_le' hy' hxy⟩ ⟨hy, hy'⟩ h).le
  · rw [K1_zero hy']; exact K1_nonneg x

/-- `K₁` is convex on `[2, 2.64]`, as the maximum of `0` and the convex `P(s - 2)`. -/
theorem K1_convexOn_small : ConvexOn ℝ (Icc 2 2.64) K1 := by
  have hP : ConvexOn ℝ (Icc 2 2.64) (fun s => P (s - 2)) := by
    have := P_convexOn.convexOn
    have e : Icc (2:ℝ) 2.64 = (fun s => s - 2) ⁻¹' Icc 0 0.64 := by
      ext s; simp only [mem_Icc, mem_preimage]
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    rw [e]
    exact this.comp_affineMap (AffineMap.const ℝ ℝ (-2 : ℝ) +ᵥ AffineMap.id ℝ ℝ) |>.subset
      (by intro s hs; simpa [sub_eq_add_neg, add_comm] using hs) (by
        rw [← e]; exact convex_Icc 2 2.64) |> fun h => by
        refine ⟨by rw [← e]; exact convex_Icc 2 2.64, fun x hx y hy a b ha hb hab => ?_⟩
        have := h.2 hx hy ha hb hab
        simpa [sub_eq_add_neg, add_comm, smul_add, add_smul, hab] using this
  have hK : ∀ s ∈ Icc (2:ℝ) 2.64, K1 s = max 0 (P (s - 2)) := fun s hs => K1_eq_P hs.1 hs.2
  refine ConvexOn.congr ((convexOn_const 0 (convex_Icc 2 2.64)).sup hP) ?_
  intro s hs; exact (hK s hs).symm

/-- Lemma 2.1 (b): `K₁` is convex on `[2, ∞)`. -/
theorem K1_convexOn : ConvexOn ℝ (Ici 2) K1 := by
  have hb := ζ_bounds
  refine ⟨convex_Ici 2, ?_⟩
  -- reduce to x ≤ z and the point y between them
  have main : ∀ x ∈ Ici (2:ℝ), ∀ z ∈ Ici (2:ℝ), x ≤ z → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      K1 (a • x + b • z) ≤ a • K1 x + b • K1 z := by
    intro x hx z hz hxz a b ha hb' hab
    simp only [smul_eq_mul] at *
    set y := a * x + b * z with hy
    have hxy : x ≤ y := by
      rw [hy, show a = 1 - b by linarith]; nlinarith [mul_nonneg hb' (sub_nonneg.2 hxz)]
    have hyz : y ≤ z := by
      rw [hy, show b = 1 - a by linarith]; nlinarith [mul_nonneg ha (sub_nonneg.2 hxz)]
    rcases le_or_gt ζ y with h | h
    · rw [K1_zero h]; have := K1_nonneg x; have := K1_nonneg z; positivity
    · rcases le_or_gt z 2.64 with hz' | hz'
      · exact K1_convexOn_small.2 ⟨hx, by linarith⟩ ⟨hz, hz'⟩ ha hb' hab
      · -- z beyond 2.64: compare with the chord from x to ζ, where K₁ vanishes
        have hxζ : x < ζ := lt_of_le_of_lt hxy h
        set a' := (ζ - y) / (ζ - x) with ha'
        set b' := (y - x) / (ζ - x) with hb''
        have hpos : 0 < ζ - x := by linarith
        have ha'0 : 0 ≤ a' := div_nonneg (by linarith) hpos.le
        have hb'0 : 0 ≤ b' := div_nonneg (by linarith) hpos.le
        have hab' : a' + b' = 1 := by rw [ha', hb'', ← add_div]; field_simp; ring
        have hyc : a' * x + b' * ζ = y := by rw [ha', hb'']; field_simp; ring
        have hc := K1_convexOn_small.2 (x := x) (y := ζ) ⟨hx, by linarith⟩
          ⟨by linarith, by linarith⟩
          ha'0 hb'0 hab'
        simp only [smul_eq_mul] at hc
        rw [hyc, K1_zero le_rfl, mul_zero, add_zero] at hc
        rw [K1_zero (by linarith : ζ ≤ z), mul_zero, add_zero]
        have hK := K1_nonneg x
        -- a' ≤ a since z > ζ
        have : a' ≤ a := by
          have hza : a = (z - y) / (z - x) := by
            rw [eq_div_iff (by linarith)]; rw [hy]; nlinarith
          rw [ha', hza, div_le_div_iff₀ hpos (by linarith)]
          nlinarith
        calc K1 y ≤ a' * K1 x := hc
          _ ≤ a * K1 x := mul_le_mul_of_nonneg_right this hK
  intro x hx z hz a b ha hb hab
  rcases le_total x z with h | h
  · exact main x hx z hz h a b ha hb hab
  · have := main z hz x hx h b a hb ha (by linarith)
    rwa [add_comm (b • z), add_comm (b • K1 z)] at this

/-- Lemma 2.1, collected: the polynomial form, the signs of `P'` and `P''`, the unique root and its
bounds, and parts (a)–(c). -/
theorem lem_K1 :
    (∀ s, 2 ≤ s → s ≤ 2.64 → K1 s = max 0 (P (s - 2))) ∧ (∀ s, 2.64 ≤ s → K1 s = 0) ∧
    (∀ x ∈ Icc (0:ℝ) 0.64, deriv P x < 0 ∧ 0 < deriv (deriv P) x) ∧
    (∃! x, x ∈ Icc (0:ℝ) 0.64 ∧ P x = 0) ∧ 0.572729 < δ0 ∧ δ0 < 0.57273 ∧ P δ0 = 0 ∧
    -- (a)
    (K1 2 = 1 ∧ (∀ s ∈ Ico 2 ζ, 0 < K1 s) ∧ StrictAntiOn K1 (Ico 2 ζ) ∧ ∀ s, ζ ≤ s → K1 s = 0) ∧
    -- (b)
    ConvexOn ℝ (Ici 2) K1 ∧
    -- (c)
    (∀ s, 2 ≤ s → 0 ≤ K1 s ∧ K1 s ≤ G s ∧ G s ≤ 1) ∧ (∀ s ∈ Ioo (2:ℝ) 2.64, K1 s < G s) := by
  have hdP : deriv P = P1 := funext fun y => (hasDerivAt_P y).deriv
  have hdP1 : deriv P1 = P2 := funext fun y => (hasDerivAt_P1 y).deriv
  refine ⟨fun s h1 h2 => K1_eq_P h1 h2, fun s h => K1_eq_zero_of_ge h, ?_, ?_, δ0_mem.1, δ0_mem.2,
    P_δ0, ⟨K1_two, fun s hs => K1_pos hs.1 hs.2, K1_strictAntiOn, fun s h => K1_zero h⟩,
    K1_convexOn, fun s h => ⟨K1_nonneg s, K1_le_G h, G_le_one h⟩, fun s hs => K1_lt_G hs.1 hs.2⟩
  · intro x hx; rw [hdP, hdP1]; exact ⟨P1_neg x hx.1 hx.2, P2_pos x hx.1 hx.2⟩
  · refine ⟨δ0, ⟨⟨by linarith [δ0_mem.1], by linarith [δ0_mem.2]⟩, P_δ0⟩, ?_⟩
    rintro y ⟨hy, hy0⟩; exact P_root_unique y hy hy0

end D4Packing.PackingBounds
