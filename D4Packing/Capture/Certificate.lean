/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Capture.Statements
import D4Packing.Capture.PairSumProduct

/-!
# Proposition 5.7 from the checks of a certificate and the kernel step

The summation of the proof of Proposition 5.7 (Section D.6). A level-two certificate gives, on the
sets of `k = 1, 2, 3, 4` points of a code (with the inner products as variables, in the order
`(1,2), (1,3), …, (k−1,k)`), the polynomials `𝓐₂K_k` of its kernel, sums of squares `SOS_k`, the
columns `G = Σ_j idg_j T_j(y_a(·))` and `h₃ = Σ_t id4_t g_t` of its multiples of polynomials `e_q`
with `Σ_S e_q(S) = 0`, the column `Ω` with multiplier `λ_Ω` and `p̃(t) = T₅((2t + 1 − β)/(1 + β))²`,
and constants `K(∅, ∅)`, `ε̄_1, …, ε̄_4` and `V_CERT`. The residuals `r_k` are defined by the
identities, with `𝓗_i = 𝓗(x_i)`:

    0 = 𝓐₂K₁ + SOS₁ + r₁
    −(φ𝓗(x) − 𝓗(x)²) = 𝓐₂K₂ + SOS₂ − 22 G(x) + λ_Ω (24 + 2x) p̃(x) + r₂
    2[𝓗₁𝓗₂ + 𝓗₁𝓗₃ + 𝓗₂𝓗₃] = 𝓐₂K₃ + SOS₃ + Σ_e G(x_e) − 21 h₃(x₁, x₂, x₃)
        + 2λ_Ω Σ_{e≠f} x_e p̃(x_f) + r₃
    2[𝓗₁𝓗₆ + 𝓗₂𝓗₅ + 𝓗₃𝓗₄] = 𝓐₂K₄ + SOS₄ + h₃(x₁, x₂, x₄) + h₃(x₁, x₃, x₅) + h₃(x₂, x₃, x₆)
        + h₃(x₄, x₅, x₆) + 2λ_Ω Σ_{opposite (e, f)} x_e p̃(x_f) + r₄

Here the polynomials of the certificate enter as real functions, and its checks as statements
(`SliceCheckSem`): the residual bounds `|r_k| ≤ ε̄_k` on the domains, `SOS_k ≥ 0` on the
configurations, `p̃ ≥ 0`, `λ_Ω ≥ 0` and
`K(∅, ∅) + 24ε̄_1 + 276ε̄_2 + 2024ε̄_3 + 10626ε̄_4 ≤ V_CERT`. The kernel step
`K(∅, ∅) + Σ_S 𝓐₂K(S) ≥ 0`, over the subsets of one to four points of a `(4,24,a)` code, is
the positivity of the kernel (`KernelStep`). What is proved here is the summation: the columns `G`
and `h₃` cancel (each pair lies in 22 triples, each triple in 21 quadruples), the left sides add up
to `−(φ𝓕 − 𝓕²)`, and the column `Ω` adds up to `|Σ_i w_i|² Σ_{i<j} p̃(x_ij) ≥ 0`.
-/

open scoped RealInnerProductSpace
open Finset D4Packing.Capture.Comb

namespace D4Packing.Capture

/-- The cap `a = 1003/2000` of Proposition 5.7. -/
noncomputable def capA : ℝ := 1003 / 2000

/-- A level-two certificate of Proposition 5.7, its polynomials as real functions. -/
structure SliceCertSem where
  /-- The slope `φ`. -/
  phi : ℚ
  /-- The bound `V_CERT`. -/
  V : ℚ
  /-- The constant `K(∅, ∅)` of the kernel. -/
  K0 : ℝ
  /-- `𝓐₂K` on a singleton. -/
  A1 : ℝ
  /-- The sum of squares on a singleton. -/
  S1 : ℝ
  /-- The multiplier `λ_Ω` of the column `Ω`. -/
  lam : ℝ
  /-- The residual bound `ε̄_1`. -/
  e1 : ℝ
  /-- The residual bound `ε̄_2`. -/
  e2 : ℝ
  /-- The residual bound `ε̄_3`. -/
  e3 : ℝ
  /-- The residual bound `ε̄_4`. -/
  e4 : ℝ
  /-- `𝓐₂K` on a pair, as a function of its inner product. -/
  A2 : ℝ → ℝ
  /-- The sum of squares on a pair. -/
  S2 : ℝ → ℝ
  /-- The column `G` on a pair. -/
  G : ℝ → ℝ
  /-- The polynomial `p̃`. -/
  p : ℝ → ℝ
  /-- `𝓐₂K` on a triple, as a function of its three inner products. -/
  A3 : ℝ → ℝ → ℝ → ℝ
  /-- The sum of squares on a triple. -/
  S3 : ℝ → ℝ → ℝ → ℝ
  /-- The column `h₃` on a triple. -/
  H : ℝ → ℝ → ℝ → ℝ
  /-- `𝓐₂K` on a quadruple, as a function of its six inner products. -/
  A4 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ
  /-- The sum of squares on a quadruple. -/
  S4 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ

namespace SliceCertSem

variable (C : SliceCertSem)

/-- `r₁`, defined by `0 = 𝓐₂K₁ + SOS₁ + r₁`. -/
noncomputable def r1 : ℝ := -(C.A1 + C.S1)

/-- `r₂`, defined by the identity on pairs. -/
noncomputable def r2 (x : ℝ) : ℝ :=
  -((C.phi : ℝ) * hpoly x - hpoly x ^ 2) -
    (C.A2 x + C.S2 x - 22 * C.G x + C.lam * ((24 + 2 * x) * C.p x))

/-- `r₃`, defined by the identity on triples. -/
noncomputable def r3 (x1 x2 x3 : ℝ) : ℝ :=
  2 * (hpoly x1 * hpoly x2 + hpoly x1 * hpoly x3 + hpoly x2 * hpoly x3) -
    (C.A3 x1 x2 x3 + C.S3 x1 x2 x3 + (C.G x1 + C.G x2 + C.G x3) - 21 * C.H x1 x2 x3 +
      2 * C.lam *
          (x1 * C.p x2 + x1 * C.p x3 + x2 * C.p x1 + x2 * C.p x3 + x3 * C.p x1 + x3 * C.p x2))

/-- `r₄`, defined by the identity on quadruples. -/
noncomputable def r4 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  2 * (hpoly x1 * hpoly x6 + hpoly x2 * hpoly x5 + hpoly x3 * hpoly x4) -
    (C.A4 x1 x2 x3 x4 x5 x6 + C.S4 x1 x2 x3 x4 x5 x6 +
      (C.H x1 x2 x4 + C.H x1 x3 x5 + C.H x2 x3 x6 + C.H x4 x5 x6) +
      2 * C.lam *
          (x1 * C.p x6 + x6 * C.p x1 + x2 * C.p x5 + x5 * C.p x2 + x3 * C.p x4 + x4 * C.p x3))

end SliceCertSem

/-- The checks of a level-two certificate of Proposition 5.7, as statements. -/
structure SliceCheckSem (C : SliceCertSem) : Prop where
  /-- The residual bound on a singleton. -/
  r1_le : |C.r1| ≤ C.e1
  /-- The residual bound on pairs, for `x ∈ [−1, a]`. -/
  r2_le : ∀ x, -1 ≤ x → x ≤ capA → |C.r2 x| ≤ C.e2
  /-- The residual bound on triples, for inner products in `[−1, 1]`. -/
  r3_le : ∀ x1 x2 x3, |x1| ≤ 1 → |x2| ≤ 1 → |x3| ≤ 1 → |C.r3 x1 x2 x3| ≤ C.e3
  /-- The residual bound on quadruples, for inner products in `[−1, 1]`. -/
  r4_le : ∀ x1 x2 x3 x4 x5 x6, |x1| ≤ 1 → |x2| ≤ 1 → |x3| ≤ 1 → |x4| ≤ 1 → |x5| ≤ 1 → |x6| ≤ 1 →
    |C.r4 x1 x2 x3 x4 x5 x6| ≤ C.e4
  /-- The sum of squares on a singleton is nonnegative. -/
  S1_nn : 0 ≤ C.S1
  /-- The sum of squares on pairs is nonnegative on `[−1, a]`. -/
  S2_nn : ∀ x, -1 ≤ x → x ≤ capA → 0 ≤ C.S2 x
  /-- The sum of squares on triples is nonnegative on triples of unit vectors at cap `a`. -/
  S3_nn : ∀ w1 w2 w3 : E4, ‖w1‖ = 1 → ‖w2‖ = 1 → ‖w3‖ = 1 →
    ⟪w1, w2⟫ ≤ capA → ⟪w1, w3⟫ ≤ capA → ⟪w2, w3⟫ ≤ capA →
    0 ≤ C.S3 ⟪w1, w2⟫ ⟪w1, w3⟫ ⟪w2, w3⟫
  /-- The sum of squares on quadruples is nonnegative on quadruples of unit vectors at cap `a`. -/
  S4_nn : ∀ w1 w2 w3 w4 : E4, ‖w1‖ = 1 → ‖w2‖ = 1 → ‖w3‖ = 1 → ‖w4‖ = 1 →
    ⟪w1, w2⟫ ≤ capA → ⟪w1, w3⟫ ≤ capA → ⟪w1, w4⟫ ≤ capA →
    ⟪w2, w3⟫ ≤ capA → ⟪w2, w4⟫ ≤ capA → ⟪w3, w4⟫ ≤ capA →
    0 ≤ C.S4 ⟪w1, w2⟫ ⟪w1, w3⟫ ⟪w1, w4⟫ ⟪w2, w3⟫ ⟪w2, w4⟫ ⟪w3, w4⟫
  /-- `p̃ ≥ 0`. -/
  p_nn : ∀ x, 0 ≤ C.p x
  /-- `λ_Ω ≥ 0`. -/
  lam_nn : 0 ≤ C.lam
  /-- `K(∅, ∅) + 24ε̄_1 + 276ε̄_2 + 2024ε̄_3 + 10626ε̄_4 ≤ V_CERT`. -/
  V_ge : C.K0 + 24 * C.e1 + 276 * C.e2 + 2024 * C.e3 + 10626 * C.e4 ≤ (C.V : ℝ)

/-- The kernel step of the proof of Proposition 5.7 (the positivity of a kernel of level two,
[dLLdMK24, §4], with the term added to the trivial block vanishing on codes of exactly 24 points):
every `(4,24,a)` code has `K(∅, ∅) + Σ_{1 ≤ |S| ≤ 4} 𝓐₂K(S) ≥ 0`, each subset taken once in
increasing order. -/
def KernelStep (C : SliceCertSem) : Prop :=
  ∀ W : Fin 24 → E4, IsCode capA W →
    0 ≤ C.K0 + 24 * C.A1 + s2 (fun i j => C.A2 ⟪W i, W j⟫) +
      s3 (fun i j k => C.A3 ⟪W i, W j⟫ ⟪W i, W k⟫ ⟪W j, W k⟫) +
      s4 (fun i j k l => C.A4 ⟪W i, W j⟫ ⟪W i, W k⟫ ⟪W i, W l⟫ ⟪W j, W k⟫ ⟪W j, W l⟫ ⟪W k, W l⟫)

/-! ### Sums of constants and of all inner products -/

lemma s2_const (c : ℝ) : s2 (fun _ _ : Fin 24 => c) = 276 * c := by
  have hsym : ∀ x : Fin 24 → Fin 24 → ℝ, (∀ a b, x a b = x b a) →
      ∑ a, ∑ b, x a b = ∑ a, x a a + 2 * s2 x := by
    intro x hx
    have pw : ∀ a b : Fin 24, x a b = (if a < b then x a b else 0) + (if b = a then x a b else 0) +
        (if b < a then x a b else 0) := by
      intro a b
      rcases lt_trichotomy a b with h | h | h
      · simp [h, h.ne', not_lt.mpr h.le]
      · subst h; simp
      · simp [h, h.ne, not_lt.mpr h.le]
    have e3 : (∑ a, ∑ b, if b < a then x a b else (0 : ℝ)) = s2 x := by
      rw [Finset.sum_comm]; unfold s2
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [hx]
    calc ∑ a, ∑ b, x a b = ∑ a, ∑ b, ((if a < b then x a b else 0) + (if b = a then x a b else 0) +
          (if b < a then x a b else 0)) := by simp only [← pw]
      _ = s2 x + ∑ a, x a a + s2 x := by
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, e3]; rfl
      _ = _ := by ring
  have h1 := hsym (fun _ _ => (1 : ℝ)) (fun _ _ => rfl)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
  have h2 : s2 (fun _ _ : Fin 24 => c) = c * s2 (fun _ _ : Fin 24 => (1 : ℝ)) := by
    rw [← s2_smul]; simp
  have h3 : s2 (fun _ _ : Fin 24 => (1 : ℝ)) = 276 := by norm_num at h1; linarith
  rw [h2, h3]; ring

lemma s3_const (c : ℝ) : s3 (fun _ _ _ : Fin 24 => c) = 2024 * c := by
  have h := s3_pairs (n := 24) (fun _ _ => c)
  rw [s2_const] at h
  have h3 : s3 (fun _ _ _ : Fin 24 => c + c + c) = 3 * s3 (fun _ _ _ : Fin 24 => c) := by
    rw [← s3_smul]; congr; funext; ring
  rw [h3] at h; norm_num at h; linarith

lemma s4_const (c : ℝ) : s4 (fun _ _ _ _ : Fin 24 => c) = 10626 * c := by
  have h := s4_triples (n := 24) (fun _ _ _ => c)
  rw [s3_const] at h
  have h4 : s4 (fun _ _ _ _ : Fin 24 => c + c + c + c) = 4 * s4 (fun _ _ _ _ : Fin 24 => c) := by
    rw [← s4_smul]; congr; funext; ring
  rw [h4] at h; norm_num at h; linarith

/-- `Σ_{a,b} ⟨w_a, w_b⟩ = 24 + 2 Σ_{a<b} ⟨w_a, w_b⟩` for unit vectors. -/
lemma sum_all_inner (W : Fin 24 → E4) (hW : ∀ i, ‖W i‖ = 1) :
    ‖∑ i, W i‖ ^ 2 = 24 + 2 * s2 (fun i j => ⟪W i, W j⟫) := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp only [inner_sum]
  have pw : ∀ a b : Fin 24, ⟪W a, W b⟫ = (if a < b then ⟪W a, W b⟫ else 0) +
      (if b = a then ⟪W a, W b⟫ else 0) + (if b < a then ⟪W a, W b⟫ else 0) := by
    intro a b
    rcases lt_trichotomy a b with h | h | h
    · simp [h, h.ne', not_lt.mpr h.le]
    · subst h; simp
    · simp [h, h.ne, not_lt.mpr h.le]
  have e3 : (∑ a, ∑ b, if b < a then ⟪W a, W b⟫ else (0 : ℝ)) = s2 (fun i j => ⟪W i, W j⟫) := by
    rw [Finset.sum_comm]; unfold s2
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [real_inner_comm]
  have e2 : ∀ a : Fin 24, ⟪W a, W a⟫ = 1 := by
    intro a; rw [real_inner_self_eq_norm_sq, hW a]; norm_num
  calc ∑ a, ∑ b, ⟪W a, W b⟫ = ∑ a, ∑ b, ((if a < b then ⟪W a, W b⟫ else 0) +
        (if b = a then ⟪W a, W b⟫ else 0) + (if b < a then ⟪W a, W b⟫ else 0)) := by
          simp only [← pw]
    _ = s2 (fun i j => ⟪W i, W j⟫) + ∑ a : Fin 24, ⟪W a, W a⟫ + s2 (fun i j => ⟪W i, W j⟫) := by
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, e3]; rfl
    _ = _ := by simp only [e2, Finset.sum_const, Finset.card_univ, Fintype.card_fin]; norm_num; ring

/-! ### The summation -/

set_option maxHeartbeats 1000000 in
/-- One inequality of Proposition 5.7 from one certificate: its checks and the kernel step give
`φ𝓕 − 𝓕² ≤ V_CERT` for every `(4,24,1003/2000)` code. -/
theorem slice_of_check (C : SliceCertSem) (hC : SliceCheckSem C) (hK : KernelStep C) :
    SliceStmt ⟨C.phi, C.V⟩ := by
  intro W hW
  have hW' : IsCode capA W := by unfold capA; exact hW
  set x : Fin 24 → Fin 24 → ℝ := fun i j => ⟪W i, W j⟫ with hx
  -- the inner products lie in the domains of the residual bounds
  have habs : ∀ i j, |x i j| ≤ 1 := by
    intro i j
    have := abs_real_inner_le_norm (W i) (W j)
    rw [hW.1 i, hW.1 j, mul_one] at this; exact this
  have hcap : ∀ i j, i ≠ j → x i j ≤ capA := fun i j h => by unfold capA; exact hW.2 i j h
  have hlow : ∀ i j, -1 ≤ x i j := fun i j => (abs_le.mp (habs i j)).1
  -- 𝓕 and 𝓕²
  set hh : Fin 24 → Fin 24 → ℝ := fun i j => hpoly (x i j) with hhh
  have hF : Fen W = s2 hh := rfl
  have hF2 := s2_mul_s2 hh hh
  -- the Ω column
  set pp : Fin 24 → Fin 24 → ℝ := fun i j => C.p (x i j) with hpp
  have hO := s2_mul_s2 pp x
  have hall := sum_all_inner W hW.1
  have hp_nn : 0 ≤ s2 pp := by
    have := s2_mono (u := fun _ _ : Fin 24 => (0 : ℝ)) (v := pp) (fun a b _ => hC.p_nn _)
    rw [s2_const] at this; linarith
  have hOmega : 0 ≤ ‖∑ i, W i‖ ^ 2 * s2 pp := mul_nonneg (by positivity) hp_nn
  -- the columns `G` and `h₃` cancel
  have hG := s3_pairs (n := 24) (fun i j => C.G (x i j))
  have hH := s4_triples (n := 24) (fun i j k => C.H (x i j) (x i k) (x j k))
  norm_num at hG hH
  -- the kernel step
  have hk : 0 ≤ C.K0 + 24 * C.A1 + s2 (fun i j => C.A2 (x i j)) +
      s3 (fun i j k => C.A3 (x i j) (x i k) (x j k)) +
      s4 (fun i j k l => C.A4 (x i j) (x i k) (x i l) (x j k) (x j l) (x k l)) := hK W hW'
  -- the identities, summed over the subsets
  have row2 : s2 (fun i j => -((C.phi : ℝ) * hh i j - hh i j ^ 2)) =
      s2 (fun i j => C.A2 (x i j)) +
        s2 (fun i j => C.S2 (x i j)) - 22 * s2 (fun i j => C.G (x i j)) +
        C.lam * (24 * s2 pp + 2 * s2 (fun i j => pp i j * x i j)) +
            s2 (fun i j => C.r2 (x i j)) := by
    have e : s2 (fun i j => -((C.phi : ℝ) * hh i j - hh i j ^ 2)) =
        s2 (fun i j => C.A2 (x i j) + C.S2 (x i j) + (-22) * C.G (x i j) +
          C.lam * (24 * pp i j + 2 * (pp i j * x i j)) + C.r2 (x i j)) := by
      apply s2_congr; intro i j _; simp only [SliceCertSem.r2, hhh, hpp]; ring
    rw [e, s2_add, s2_add, s2_add, s2_add, s2_smul, s2_smul, s2_add, s2_smul, s2_smul]; ring
  have row3 : s3 (fun i j k => 2 * (hh i j * hh i k + hh i j * hh j k + hh i k * hh j k)) =
      s3 (fun i j k => C.A3 (x i j) (x i k) (x j k)) +
        s3 (fun i j k => C.S3 (x i j) (x i k) (x j k)) +
        s3 (fun i j k => C.G (x i j) + C.G (x i k) + C.G (x j k)) -
        21 * s3 (fun i j k => C.H (x i j) (x i k) (x j k)) +
        C.lam *
          (2 * s3 (fun i j k => pp i j * x i k + pp i k * x i j + pp i j * x j k + pp j k * x i j
          + pp i k * x j k + pp j k * x i k)) +
        s3 (fun i j k => C.r3 (x i j) (x i k) (x j k)) := by
    have e : s3 (fun i j k => 2 * (hh i j * hh i k + hh i j * hh j k + hh i k * hh j k)) =
        s3 (fun i j k => C.A3 (x i j) (x i k) (x j k) + C.S3 (x i j) (x i k) (x j k) +
          (C.G (x i j) + C.G (x i k) + C.G (x j k)) + (-21) * C.H (x i j) (x i k) (x j k) +
          C.lam * (2 * (pp i j * x i k + pp i k * x i j + pp i j * x j k + pp j k * x i j
            + pp i k * x j k + pp j k * x i k)) + C.r3 (x i j) (x i k) (x j k)) := by
      apply s3_congr; intro i j k _ _; simp only [SliceCertSem.r3, hhh, hpp]; ring
    rw [e, s3_add, s3_add, s3_add, s3_add, s3_add, s3_smul, s3_smul, s3_smul]; ring
  have row4 : s4 (fun i j k l => 2 * (hh i j * hh k l + hh i k * hh j l + hh i l * hh j k)) =
      s4 (fun i j k l => C.A4 (x i j) (x i k) (x i l) (x j k) (x j l) (x k l)) +
        s4 (fun i j k l => C.S4 (x i j) (x i k) (x i l) (x j k) (x j l) (x k l)) +
        s4 (fun i j k l => C.H (x i j) (x i k) (x j k) + C.H (x i j) (x i l) (x j l) +
          C.H (x i k) (x i l) (x k l) + C.H (x j k) (x j l) (x k l)) +
        C.lam *
          (2 * s4 (fun i j k l => pp i j * x k l + pp k l * x i j + pp i k * x j l + pp j l * x i k
          + pp i l * x j k + pp j k * x i l)) +
        s4 (fun i j k l => C.r4 (x i j) (x i k) (x i l) (x j k) (x j l) (x k l)) := by
    have e : s4 (fun i j k l => 2 * (hh i j * hh k l + hh i k * hh j l + hh i l * hh j k)) =
        s4 (fun i j k l => C.A4 (x i j) (x i k) (x i l) (x j k) (x j l) (x k l) +
          C.S4 (x i j) (x i k) (x i l) (x j k) (x j l) (x k l) +
          (C.H (x i j) (x i k) (x j k) + C.H (x i j) (x i l) (x j l) +
            C.H (x i k) (x i l) (x k l) + C.H (x j k) (x j l) (x k l)) +
          C.lam * (2 * (pp i j * x k l + pp k l * x i j + pp i k * x j l + pp j l * x i k
            + pp i l * x j k + pp j k * x i l)) +
          C.r4 (x i j) (x i k) (x i l) (x j k) (x j l) (x k l)) := by
      apply s4_congr; intro i j k l _ _ _; simp only [SliceCertSem.r4, hhh, hpp]; ring
    rw [e, s4_add, s4_add, s4_add, s4_add, s4_smul, s4_smul]
  -- the left sides add up to −(φ𝓕 − 𝓕²)
  have lhs2 : s2 (fun i j => -((C.phi : ℝ) * hh i j - hh i j ^ 2)) =
      -((C.phi : ℝ) * s2 hh) + s2 (fun a b => hh a b * hh a b) := by
    have e : s2 (fun i j => -((C.phi : ℝ) * hh i j - hh i j ^ 2)) =
        s2 (fun i j => (-(C.phi : ℝ)) * hh i j + hh i j * hh i j) := by
      apply s2_congr; intro i j _; ring
    rw [e, s2_add, s2_smul]; ring
  have lhs3 : s3 (fun i j k => 2 * (hh i j * hh i k + hh i j * hh j k + hh i k * hh j k)) =
      s3 (fun i j k => hh i j * hh i k + hh i k * hh i j + hh i j * hh j k + hh j k * hh i j
        + hh i k * hh j k + hh j k * hh i k) := by
    apply s3_congr; intro i j k _ _; ring
  have lhs4 : s4 (fun i j k l => 2 * (hh i j * hh k l + hh i k * hh j l + hh i l * hh j k)) =
      s4 (fun i j k l => hh i j * hh k l + hh k l * hh i j + hh i k * hh j l + hh j l * hh i k
        + hh i l * hh j k + hh j k * hh i l) := by
    apply s4_congr; intro i j k l _ _ _; ring
  -- the Ω column adds up to |Σ w|² Σ p̃ ≥ 0
  have omega3 : s3 (fun i j k => pp i j * x i k + pp i k * x i j + pp i j * x j k + pp j k * x i j
      + pp i k * x j k + pp j k * x i k) =
      s3 (fun i j k => pp i j * x i k + pp i k * x i j + pp i j * x j k + pp j k * x i j
      + pp i k * x j k + pp j k * x i k) := rfl
  -- the signs of the sums of squares and of the column `Ω`
  have hS2 : 0 ≤ s2 (fun i j => C.S2 (x i j)) := by
    have := s2_mono (u := fun _ _ : Fin 24 => (0 : ℝ)) (v := fun i j => C.S2 (x i j))
      (fun a b hab => hC.S2_nn _ (hlow a b) (hcap a b hab.ne))
    rw [s2_const] at this; linarith
  have hS3 : 0 ≤ s3 (fun i j k => C.S3 (x i j) (x i k) (x j k)) := by
    have := s3_mono (f := fun _ _ _ : Fin 24 => (0 : ℝ))
      (g := fun i j k => C.S3 (x i j) (x i k) (x j k))
      (fun a b c hab hbc => hC.S3_nn _ _ _ (hW.1 a) (hW.1 b) (hW.1 c) (hcap a b hab.ne)
        (hcap a c (hab.trans hbc).ne) (hcap b c hbc.ne))
    rw [s3_const] at this; linarith
  have hS4 : 0 ≤ s4 (fun i j k l => C.S4 (x i j) (x i k) (x i l) (x j k) (x j l) (x k l)) := by
    have := s4_mono (f := fun _ _ _ _ : Fin 24 => (0 : ℝ))
      (g := fun i j k l => C.S4 (x i j) (x i k) (x i l) (x j k) (x j l) (x k l))
      (fun a b c d hab hbc hcd => hC.S4_nn _ _ _ _ (hW.1 a) (hW.1 b) (hW.1 c) (hW.1 d)
        (hcap a b hab.ne) (hcap a c (hab.trans hbc).ne) (hcap a d ((hab.trans hbc).trans hcd).ne)
        (hcap b c hbc.ne) (hcap b d (hbc.trans hcd).ne) (hcap c d hcd.ne))
    rw [s4_const] at this; linarith
  have hr2 : -(276 * C.e2) ≤ s2 (fun i j => C.r2 (x i j)) := by
    have := s2_mono (u := fun _ _ : Fin 24 => -C.e2) (v := fun i j => C.r2 (x i j))
      (fun a b hab => (abs_le.mp (hC.r2_le _ (hlow a b) (hcap a b hab.ne))).1)
    rw [s2_const] at this; linarith
  have hr3 : -(2024 * C.e3) ≤ s3 (fun i j k => C.r3 (x i j) (x i k) (x j k)) := by
    have := s3_mono (f := fun _ _ _ : Fin 24 => -C.e3)
      (g := fun i j k => C.r3 (x i j) (x i k) (x j k))
      (fun a b c _ _ => (abs_le.mp (hC.r3_le _ _ _ (habs a b) (habs a c) (habs b c))).1)
    rw [s3_const] at this; linarith
  have hr4 : -(10626 * C.e4) ≤
      s4 (fun i j k l => C.r4 (x i j) (x i k) (x i l) (x j k) (x j l) (x k l)) := by
    have := s4_mono (f := fun _ _ _ _ : Fin 24 => -C.e4)
      (g := fun i j k l => C.r4 (x i j) (x i k) (x i l) (x j k) (x j l) (x k l))
      (fun a b c d _ _ _ => (abs_le.mp (hC.r4_le _ _ _ _ _ _ (habs a b) (habs a c) (habs a d)
        (habs b c) (habs b d) (habs c d))).1)
    rw [s4_const] at this; linarith
  have hr1 : -C.e1 ≤ C.r1 := (abs_le.mp hC.r1_le).1
  have hS1 := hC.S1_nn
  have hlam := hC.lam_nn
  have hV := hC.V_ge
  -- |Σw|² Σp̃ = 24 Σp̃ + 2(Σ p̃x + s3 + s4)
  have hOm : ‖∑ i, W i‖ ^ 2 * s2 pp = 24 * s2 pp + 2 * (s2 (fun i j => pp i j * x i j) +
      s3 (fun i j k => pp i j * x i k + pp i k * x i j + pp i j * x j k + pp j k * x i j
        + pp i k * x j k + pp j k * x i k) +
      s4 (fun i j k l => pp i j * x k l + pp k l * x i j + pp i k * x j l + pp j l * x i k
        + pp i l * x j k + pp j k * x i l)) := by
    rw [hall, ← hO]; ring
  have hlamO : 0 ≤ C.lam * (‖∑ i, W i‖ ^ 2 * s2 pp) := mul_nonneg hlam hOmega
  rw [hOm] at hlamO
  show (C.phi : ℝ) * Fen W - Fen W ^ 2 ≤ C.V
  rw [hF, sq, hF2]
  -- r₁ in the singletons: 24·(A₁ + S₁ + r₁) = 0
  have h1 : C.A1 + C.S1 + C.r1 = 0 := by unfold SliceCertSem.r1; ring
  rw [lhs3] at row3
  rw [lhs4] at row4
  -- the sum gives `φ𝓕 − 𝓕² ≤ V_CERT`
  have hlin : C.lam * (24 * s2 pp + 2 * s2 (fun i j => pp i j * x i j)) +
      C.lam *
          (2 * s3 (fun i j k => pp i j * x i k + pp i k * x i j + pp i j * x j k + pp j k * x i j
          + pp i k * x j k + pp j k * x i k)) +
      C.lam *
          (2 * s4 (fun i j k l => pp i j * x k l + pp k l * x i j + pp i k * x j l + pp j l * x i k
          + pp i l * x j k + pp j k * x i l)) =
      C.lam * (24 * s2 pp + 2 * (s2 (fun i j => pp i j * x i j) +
        s3 (fun i j k => pp i j * x i k + pp i k * x i j + pp i j * x j k + pp j k * x i j
          + pp i k * x j k + pp j k * x i k) +
        s4 (fun i j k l => pp i j * x k l + pp k l * x i j + pp i k * x j l + pp j l * x i k
          + pp i l * x j k + pp j k * x i l))) := by ring
  have hphi : (C.phi : ℝ) * s2 hh = (C.phi : ℝ) * s2 hh := rfl
  linarith [row2, row3, row4, lhs2, hG, hH, hk, hS2, hS3, hS4, hr2, hr3, hr4, hr1, hS1, hV,
      hlamO, h1, hlin]


/-- Proposition 5.7 with the exact values `V_CERT`, from three certificates with the slopes and
values of `sliceLo`, `sliceHi`, `sliceTop`, each with its checks and its kernel step. -/
theorem prop_slices_vcert_of_checks (Clo Chi Ctop : SliceCertSem)
    (plo : Clo.phi = 17 / 5) (vlo : Clo.V = Vlo) (phi : Chi.phi = 89 / 10) (vhi : Chi.V = Vhi)
    (ptop : Ctop.phi = 154 / 5) (vtop : Ctop.V = Vtop)
    (clo : SliceCheckSem Clo) (chi : SliceCheckSem Chi) (ctop : SliceCheckSem Ctop)
    (klo : KernelStep Clo) (khi : KernelStep Chi) (ktop : KernelStep Ctop) : PropSlicesVcert := by
  refine ⟨?_, ?_, ?_⟩
  · have h := slice_of_check Clo clo klo; rw [plo, vlo] at h; exact h
  · have h := slice_of_check Chi chi khi; rw [phi, vhi] at h; exact h
  · have h := slice_of_check Ctop ctop ktop; rw [ptop, vtop] at h; exact h

end D4Packing.Capture
