/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Bridge.PairSum

/-!
# Item (a) of Section D.5: one interval

For a `(4,24,318/625)` code with a perfect matching (`m = 12`), `E ≥ e` and `Σ ∈ [Σ₀, Σ₁]`: with
nonnegative multipliers `z_k`, `w_E`, `w_lo`, `w_hi` on `Σ_{i<j} Z_k ≥ −12`, `E − e ≥ 0`,
`Σ − Σ₀ ≥ 0` and `Σ₁ − Σ ≥ 0`, `𝓕 ≥ C₀ + 12 min r_𝖠 + 264 min r_𝖡`, where
`C₀ = −12 Σ_k z_k + w_E e + w_lo Σ₀ − w_hi Σ₁`.
-/

namespace D4Packing.Bridge
open Finset
noncomputable section

/-- **Section D.5, item (a).** `𝓕 ≥ C₀ + 12 min_{[−1, −c_*]} r_𝖠 + 264 min_{[−κ̄, a]} r_𝖡`. (For a
`(4,24,318/625)` code with `m = 12`, `E ≥ e` and `Σ₀ ≤ Σ ≤ Σ₁`, every cross inner product at least
`−κ̄`, and `μ_𝖠 ≤ r_𝖠`, `μ_𝖡 ≤ r_𝖡` in place of the minima, with
`r_𝖠(p) = 𝓗(p) − Σ_k z_k Z_k(p) + (w_hi − w_lo)(1 + p)`,
`r_𝖡(x) = 𝓗(x) − Σ_k z_k Z_k(x) − (w_E/4) dist(x, {−½, 0, ½})²` and
`C₀ = −12 Σ_k z_k + w_E e + w_lo Σ₀ − w_hi Σ₁` as in Section D.5.) -/
theorem itemA_bound {W : Fin 24 → E4} (hW : IsCode (318 / 625) W) (hm : mStrong W = 12) (K : ℕ)
    (z : ℕ → ℝ) (hz : ∀ k, 1 ≤ k → k ≤ K → 0 ≤ z k) (wE wlo whi e S0 S1 μA μB κ : ℝ)
    (hwE : 0 ≤ wE) (hwlo : 0 ≤ wlo) (hwhi : 0 ≤ whi)
    (hE : e ≤ Emean W) (hS0 : S0 ≤ SigmaW W) (hS1 : SigmaW W ≤ S1)
    (hκ : ∀ i j, i ≠ j → ¬ Strong W i j → -κ ≤ inner ℝ (W i) (W j))
    (hA : ∀ p : ℝ, -1 ≤ p → p ≤ -(87 / 100 : ℝ) →
      μA ≤ hfun p - ∑ k ∈ Finset.Icc 1 K, z k * Zk k p + (whi - wlo) * (1 + p))
    (hB : ∀ x : ℝ, -κ ≤ x → x ≤ 318 / 625 →
      μB ≤ hfun x - ∑ k ∈ Finset.Icc 1 K, z k * Zk k x - wE / 4 * dist3sq x) :
    -12 * ∑ k ∈ Finset.Icc 1 K,
        z k + wE * e + wlo * S0 - whi * S1 + 12 * μA + 264 * μB ≤ Fen W := by
  set ind : ℝ → ℝ := fun t => if t < -(87 / 100 : ℝ) then 1 else 0 with hind
  set sig : ℝ → ℝ := fun t => if t < -(87 / 100 : ℝ) then 1 + t else 0 with hsig
  set crs : ℝ → ℝ := fun t => if t < -(87 / 100 : ℝ) then 0 else dist3sq t with hcrs
  set zs : ℝ → ℝ := fun t => ∑ k ∈ Finset.Icc 1 K, z k * Zk k t with hzs
  have hmono : pairSum (fun t => μB + (μA - μB) * ind t) W
      ≤ pairSum (fun t => hfun t - zs t - ((wlo - whi) * sig t + wE * (1 / 4 * crs t))) W := by
    unfold pairSum
    refine psum_mono fun i j hij => ?_
    have hx1 := neg_one_le_inner (hW.unit i) (hW.unit j)
    have hx2 := hW.cap i j hij.ne
    by_cases hs : inner ℝ (W i) (W j) < -(87 / 100 : ℝ)
    · have := hA _ hx1 hs.le
      simp only [hind, hsig, hcrs, hzs, hs, ↓reduceIte]
      linarith
    · have := hB _ (hκ i j hij.ne hs) hx2
      simp only [hind, hsig, hcrs, hzs, hs, ↓reduceIte]
      linarith
  have e1 : pairSum (fun t => μB + (μA - μB) * ind t) W = 276 * μB + (μA - μB) * 12 := by
    rw [pairSum_add (fun _ => μB) (fun t => (μA - μB) * ind t), pairSum_const,
      pairSum_const_mul (μA - μB) ind, hind, pairSum_ind, hm]
    norm_num
  have e2 : pairSum (fun t => hfun t - zs t - ((wlo - whi) * sig t + wE * (1 / 4 * crs t))) W
      = Fen W - ∑ k ∈ Finset.Icc 1 K, z k * pairSum (Zk k) W
        - ((wlo - whi) * SigmaW W + wE * Emean W) := by
    rw [pairSum_sub (fun t => hfun t - zs t) (fun t => (wlo - whi) * sig t + wE * (1 / 4 * crs t)),
      pairSum_sub hfun zs,
      pairSum_add (fun t => (wlo - whi) * sig t) (fun t => wE * (1 / 4 * crs t)),
      pairSum_const_mul (wlo - whi) sig, pairSum_const_mul wE (fun t => 1 / 4 * crs t),
      pairSum_const_mul (1 / 4) crs, hzs, pairSum_zsum]
    rfl
  rw [e1, e2] at hmono
  have h3 := zsum_ge K z hz W hW.unit
  have h4 := mul_le_mul_of_nonneg_left hE hwE
  have h5 := mul_le_mul_of_nonneg_left hS0 hwlo
  have h6 := mul_le_mul_of_nonneg_left hS1 hwhi
  linarith

end

end D4Packing.Bridge
