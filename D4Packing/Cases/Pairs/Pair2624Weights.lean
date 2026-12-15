/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Cases.Pairs.Vertex

/-!
# The weights of the slices of (26,24) (Section E.2)

The weights `J(s) = G(s)(1 − 0.45δ)` and `K₀(s) = G(s)(1 − 0.53δ − 0.157δ²)`, `δ = s − 2`, of
Section E.2: `G`, `J` and `K₀` are convex and nonincreasing on `[2, 2.64]`, and `K₁ ≤ K₀ ≤ J ≤ G`
there.
-/

namespace D4Packing.CasePairs

open D4Packing.PackingBounds Real Finset D4Packing.Cases

/-- The weight `J(s) = G(s)(1 − 0.45δ)`, `δ = s − 2`. -/
noncomputable def Jw (s : ℝ) : ℝ := G s * (1 - 0.45 * (s - 2))
/-- The weight `K₀(s) = G(s)(1 − 0.53δ − 0.157δ²)`, `δ = s − 2`. -/
noncomputable def K0w (s : ℝ) : ℝ := G s * (1 - 0.53 * (s - 2) - 0.157 * (s - 2) ^ 2)

/-! ### Polynomial forms in `x = s - 2` -/

/-- `J(2 + x)` as a polynomial in `x` on `x ≤ 0.64`. -/
noncomputable def jp (x : ℝ) : ℝ := (0.4096 - 1.46432 * x + 1.576 * x ^ 2 - 0.45 * x ^ 3) / 0.4096
/-- The derivative of `jp`. -/
noncomputable def jp1 (x : ℝ) : ℝ := (-1.46432 + 3.152 * x - 1.35 * x ^ 2) / 0.4096
/-- The second derivative of `jp`. -/
noncomputable def jp2 (x : ℝ) : ℝ := (3.152 - 2.7 * x) / 0.4096
/-- `K₀(2 + x)` as a polynomial in `x` on `x ≤ 0.64`. -/
noncomputable def kp (x : ℝ) : ℝ :=
  (0.4096 - 1.497088 * x + 1.6140928 * x ^ 2 - 0.32904 * x ^ 3 - 0.157 * x ^ 4) / 0.4096
/-- The derivative of `kp`. -/
noncomputable def kp1 (x : ℝ) : ℝ :=
    (-1.497088 + 3.2281856 * x - 0.98712 * x ^ 2 - 0.628 * x ^ 3) / 0.4096
/-- The second derivative of `kp`. -/
noncomputable def kp2 (x : ℝ) : ℝ := (3.2281856 - 1.97424 * x - 1.884 * x ^ 2) / 0.4096

theorem Jw_eq {s : ℝ} (hs : s ≤ 2.64) : Jw s = jp (s - 2) := by
  unfold Jw jp; rw [G_eq hs]; ring
theorem K0w_eq {s : ℝ} (hs : s ≤ 2.64) : K0w s = kp (s - 2) := by
  unfold K0w kp; rw [G_eq hs]; ring

theorem hasDerivAt_jp (x : ℝ) : HasDerivAt jp (jp1 x) x := by
  unfold jp jp1
  have := ((((hasDerivAt_const x (0.4096:ℝ)).sub ((hasDerivAt_id x).const_mul (1.46432 : ℝ))).add
    ((hasDerivAt_pow 2 x).const_mul (1.576 : ℝ))).sub
        ((hasDerivAt_pow 3 x).const_mul (0.45 : ℝ))).div_const 0.4096
  convert this using 1
  · ext y; simp
  · simp; ring
theorem hasDerivAt_jp1 (x : ℝ) : HasDerivAt jp1 (jp2 x) x := by
  unfold jp1 jp2
  have := (((hasDerivAt_const x (-1.46432:ℝ)).add ((hasDerivAt_id x).const_mul (3.152 : ℝ))).sub
    ((hasDerivAt_pow 2 x).const_mul (1.35 : ℝ))).div_const 0.4096
  convert this using 1
  · ext y; simp
  · simp; ring
theorem hasDerivAt_kp (x : ℝ) : HasDerivAt kp (kp1 x) x := by
  unfold kp kp1
  have := (((((hasDerivAt_const x (0.4096:ℝ)).sub ((hasDerivAt_id x).const_mul (1.497088 : ℝ))).add
    ((hasDerivAt_pow 2 x).const_mul (1.6140928 : ℝ))).sub
        ((hasDerivAt_pow 3 x).const_mul (0.32904 : ℝ))).sub
    ((hasDerivAt_pow 4 x).const_mul (0.157 : ℝ))).div_const 0.4096
  convert this using 1
  · ext y; simp
  · simp; ring
theorem hasDerivAt_kp1 (x : ℝ) : HasDerivAt kp1 (kp2 x) x := by
  unfold kp1 kp2
  have := ((((hasDerivAt_const x (-1.497088:ℝ)).add
      ((hasDerivAt_id x).const_mul (3.2281856 : ℝ))).sub
    ((hasDerivAt_pow 2 x).const_mul (0.98712 : ℝ))).sub
        ((hasDerivAt_pow 3 x).const_mul (0.628 : ℝ))).div_const 0.4096
  convert this using 1
  · ext y; simp
  · simp; ring

/-- A polynomial-in-`(s - 2)` function with second derivative `≥ 0` on `[0, 0.64]` is convex on
`[2, 2.64]`. -/
theorem convex_shift {f f1 f2 : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f1 x) x)
    (hf1 : ∀ x, HasDerivAt f1 (f2 x) x)
    (h2 : ∀ x, 0 ≤ x → x ≤ 0.64 → 0 ≤ f2 x) : ConvexOn ℝ (Set.Icc 2 2.64) (fun s => f (s - 2)) := by
  have hF : ∀ s, HasDerivAt (fun s => f (s - 2)) (f1 (s - 2)) s := fun s =>
      (hf (s - 2)).comp_sub_const s 2
  have hF1 : ∀ s, HasDerivAt (fun s => f1 (s - 2)) (f2 (s - 2)) s := fun s =>
      (hf1 (s - 2)).comp_sub_const s 2
  have hd : deriv (fun s => f (s - 2)) = fun s => f1 (s - 2) := funext fun s => (hF s).deriv
  apply convexOn_of_deriv2_nonneg (convex_Icc 2 2.64)
  · exact fun s _ => (hF s).continuousAt.continuousWithinAt
  · exact fun s _ => (hF s).differentiableAt.differentiableWithinAt
  · rw [hd]; exact fun s _ => (hF1 s).differentiableAt.differentiableWithinAt
  · intro s hs
    rw [interior_Icc] at hs
    show 0 ≤ deriv (deriv (fun s => f (s - 2))) s
    rw [hd, (hF1 s).deriv]
    exact h2 _ (by linarith [hs.1]) (by linarith [hs.2])

theorem jp2_nonneg (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 0.64) : 0 ≤ jp2 x := by
  unfold jp2; apply div_nonneg _ (by norm_num); linarith
theorem kp2_nonneg (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 0.64) : 0 ≤ kp2 x := by
  unfold kp2; apply div_nonneg _ (by norm_num); nlinarith

theorem Jw_convexOn : ConvexOn ℝ (Set.Icc 2 2.64) Jw :=
  (convex_shift hasDerivAt_jp hasDerivAt_jp1 jp2_nonneg).congr (fun s hs => (Jw_eq hs.2).symm)
theorem K0w_convexOn : ConvexOn ℝ (Set.Icc 2 2.64) K0w :=
  (convex_shift hasDerivAt_kp hasDerivAt_kp1 kp2_nonneg).congr (fun s hs => (K0w_eq hs.2).symm)

/-! ### Monotonicity, continuity, comparisons -/

theorem anti_mul {f g : ℝ → ℝ} (hf0 : ∀ s ∈ Set.Icc (2:ℝ) 2.64, 0 ≤ f s)
    (hg0 : ∀ s ∈ Set.Icc (2:ℝ) 2.64, 0 ≤ g s)
    (hf : AntitoneOn f (Set.Icc 2 2.64)) (hg : AntitoneOn g (Set.Icc 2 2.64)) :
    AntitoneOn (fun s => f s * g s) (Set.Icc 2 2.64) := fun x hx y hy hxy =>
  mul_le_mul (hf hx hy hxy) (hg hx hy hxy) (hg0 y hy) (hf0 x hx)

theorem Jw_antitoneOn : AntitoneOn Jw (Set.Icc 2 2.64) :=
  anti_mul (fun s _ => G_nonneg s) (fun s hs => by linarith [hs.2]) (G_antitone.antitoneOn _)
    (fun x hx y hy hxy => by linarith)
theorem K0w_antitoneOn : AntitoneOn K0w (Set.Icc 2 2.64) :=
  anti_mul (fun s _ => G_nonneg s) (fun s hs => by nlinarith [hs.1, hs.2]) (G_antitone.antitoneOn _)
    (fun x hx y hy hxy => by nlinarith [hx.1, hy.1])

theorem Jw_continuous : Continuous Jw := by have := G_continuous; unfold Jw; fun_prop

theorem G_two' : G 2 = 1 := by rw [G_eq (by norm_num)]; norm_num
theorem K0w_two : K0w 2 = 1 := by unfold K0w; rw [G_two']; norm_num

theorem K1_le_K0w {s : ℝ} (h2 : 2 ≤ s) (h3 : s ≤ 2.64) : K1 s ≤ K0w s := by
  have hG := G_nonneg s
  have hK0 : 0 ≤ K0w s := mul_nonneg hG (by nlinarith)
  unfold K1
  refine max_le hK0 ?_
  unfold K0w
  have : 0 ≤ (s - 2) * (0.0054 + 0.013 * G s ^ 3 + 0.13 * ((s - 2) - 0.34) ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  linarith
theorem K0w_le_Jw {s : ℝ} (h2 : 2 ≤ s) : K0w s ≤ Jw s := by
  unfold K0w Jw
  have hG := G_nonneg s
  have : 1 - 0.53 * (s - 2) - 0.157 * (s - 2) ^ 2 ≤ 1 - 0.45 * (s - 2) := by nlinarith
  exact mul_le_mul_of_nonneg_left this hG
theorem K1_le_Jw {s : ℝ} (h2 : 2 ≤ s) (h3 : s ≤ 2.64) :
    K1 s ≤ Jw s := (K1_le_K0w h2 h3).trans (K0w_le_Jw h2)

theorem K1_convexOn_Icc : ConvexOn ℝ (Set.Icc 2 2.64) K1 :=
  K1_convexOn.subset (fun s hs => hs.1) (convex_Icc _ _)
theorem K1_antitoneOn_Icc : AntitoneOn K1 (Set.Icc 2 2.64) :=
  K1_antitoneOn.mono (fun s hs => hs.1)

end D4Packing.CasePairs
