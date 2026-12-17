/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Reduction.Basic
import D4Packing.Reduction.Checks

/-!
# Lemma 3.3

The proof of Appendix B: keep the points with a positive term, write `e = −ω`, `t_i = ⟨e, x_i⟩` and
`τ_i = h_i − 1`, and move each `x_i` along its meridian about `e` to the point with polar cosine
`γ_i = t_i − D(τ_i) ≥ r₀`. The moved vectors have pairwise inner products at most `1/2`, by the
inequalities for one point and for two points (`one_point`, `pair_ineq`), and Lemma 3.2 with this
`e` gives the claim (`lem_contract`). The hypothesis `ContractBernsteinCheck` is the Bernstein
bound used for one point.
-/

namespace D4Packing.Reduction

open Real Finset D4Packing.PackingBounds

/-! ## Real inequalities -/

theorem D_nonneg {τ : ℝ} (h : 0 ≤ τ) : 0 ≤ D τ := by unfold D; positivity

theorem D_ge {τ : ℝ} (_h : 0 ≤ τ) : 11 * τ / 10 ≤ D τ := by unfold D; nlinarith [sq_nonneg τ]

theorem le_of_sq_le_sq' {a b : ℝ} (ha : 0 ≤ a) (h : b ^ 2 ≤ a ^ 2) : b ≤ a := by
  by_contra hc
  push Not at hc
  nlinarith [mul_pos (sub_pos.mpr hc) (by linarith : 0 < b + a)]

/-- The step `q_i ≤ 1` of the proof of Lemma 3.3, for `q = √((1 − t²)/(1 − γ²))` and
`0 ≤ γ ≤ t`. -/
theorem q_le_one {γ t q : ℝ} (hγ0 : 0 ≤ γ) (hγt : γ ≤ t) (hγ1 : γ < 1) (_hq0 : 0 ≤ q)
    (hq : q ^ 2 * (1 - γ ^ 2) = 1 - t ^ 2) : q ≤ 1 := by
  have h1g : 0 < 1 - γ ^ 2 := by nlinarith
  have ht : γ ^ 2 ≤ t ^ 2 := by nlinarith
  refine le_of_sq_le_sq' zero_le_one ?_
  have : q ^ 2 * (1 - γ ^ 2) ≤ 1 ^ 2 * (1 - γ ^ 2) := by rw [hq]; linarith
  exact le_of_mul_le_mul_right this h1g

/-- Separation gives `⟨x_i, x_j⟩ ≤ κ_ij ≤ (1 + τ_i + τ_j)/2`, `τ = h − 1`, as in the proof of
Lemma 3.3. -/
theorem sep_half {h k c : ℝ} (hh : 1 ≤ h) (hk : 1 ≤ k) (hs : 2 * h * k * c ≤ h ^ 2 + k ^ 2 - 1) :
    c ≤ (h + k - 1) / 2 := by
  have h1 : h ^ 2 + k ^ 2 - 1 ≤ h * k * (h + k - 1) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hk),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hk))
          (by linarith : (0 : ℝ) ≤ h + k - 1)]
  have h2 : h * k * (2 * c) ≤ h * k * (h + k - 1) := by linarith
  have h3 := le_of_mul_le_mul_left h2 (by positivity : (0 : ℝ) < h * k)
  linarith

/-- The inequality for one point in the proof of Lemma 3.3: `(1 − 2γr₀)q ≥ 1 + τ − 2tr₀` when
`γr₀ < 1/2`, with `t = γ + D(τ)`. -/
theorem one_point (hbern : ContractBernsteinCheck) {τ γ q : ℝ} (hτ0 : 0 ≤ τ) (hγ : r0 ≤ γ)
    (hγ1 : γ < 1)
    (hq0 : 0 ≤ q) (hq : q ^ 2 * (1 - γ ^ 2) = 1 - (γ + D τ) ^ 2) (hγr : γ * r0 < 1 / 2) :
    1 + τ - 2 * (γ + D τ) * r0 ≤ (1 - 2 * γ * r0) * q := by
  have hL : 0 ≤ (1 - 2 * γ * r0) * q := mul_nonneg (by linarith) hq0
  by_cases hneg : 1 + τ - 2 * (γ + D τ) * r0 ≤ 0
  · linarith
  push Not at hneg
  have hr0 : r0 = 607 / 1000 := rfl
  have hD : D τ = 11 * τ / 10 + 19 * τ ^ 2 / 5 := rfl
  have hr0pos : (0 : ℝ) < r0 := by rw [hr0]; norm_num
  have hτ : τ ≤ 0.206 := by
    by_contra hc
    push Not at hc
    rw [hD, hr0] at hneg
    rw [hr0] at hγ
    nlinarith [mul_self_nonneg (τ - 0.206)]
  set W := (1 + τ) / (2 * r0) - D τ - r0 with hW
  have hlt : γ - r0 < W := by
    have h1 : γ + D τ < (1 + τ) / (2 * r0) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith
    rw [hW]
    linarith
  have hWpos : 0 < W := by linarith
  have hb := hbern τ ((γ - r0) / W) hτ0 hτ (div_nonneg (by linarith) hWpos.le)
    ((div_le_one hWpos).mpr hlt.le)
  have hγ' : r0 + (γ - r0) / W * W = γ := by
    rw [div_mul_cancel₀ _ hWpos.ne']
    ring
  rw [hγ'] at hb
  have h1g : 0 < 1 - γ ^ 2 := by nlinarith
  have hsq : (1 + τ - 2 * (γ + D τ) * r0) ^ 2 ≤ ((1 - 2 * γ * r0) * q) ^ 2 := by
    have h2 : (1 + τ - 2 * (γ + D τ) * r0) ^ 2 * (1 - γ ^ 2)
        ≤ ((1 - 2 * γ * r0) * q) ^ 2 * (1 - γ ^ 2) := by
      have e : ((1 - 2 * γ * r0) * q) ^ 2 * (1 - γ ^ 2)
          = (1 - 2 * γ * r0) ^ 2 * (1 - (γ + D τ) ^ 2) := by
        rw [← hq]
        ring
      rw [e]
      unfold contractPoly at hb
      linarith
    exact le_of_mul_le_mul_right h2 h1g
  exact le_of_sq_le_sq' hL hsq

/-- The inequality for two points in the proof of Lemma 3.3:
`t_it_j + q_iq_j(1/2 − γ_iγ_j) ≥ (1 + τ_i + τ_j)/2`, with `t = γ + D(τ)`. -/
theorem pair_ineq (hbern : ContractBernsteinCheck) {τi τj γi γj qi qj : ℝ} (hτi : 0 ≤ τi)
    (hτj : 0 ≤ τj)
    (hγi : r0 ≤ γi) (hγj : r0 ≤ γj) (hγi1 : γi < 1) (hγj1 : γj < 1) (hqi0 : 0 ≤ qi) (hqj0 : 0 ≤ qj)
    (hqi : qi ^ 2 * (1 - γi ^ 2) = 1 - (γi + D τi) ^ 2)
    (hqj : qj ^ 2 * (1 - γj ^ 2) = 1 - (γj + D τj) ^ 2) :
    (1 + τi + τj) / 2 ≤ (γi + D τi) * (γj + D τj) + qi * qj * (1 / 2 - γi * γj) := by
  have hr0 : r0 = 607 / 1000 := rfl
  have hr0pos : (0 : ℝ) < r0 := by rw [hr0]; norm_num
  have hDi := D_nonneg hτi
  have hDj := D_nonneg hτj
  have hDi' := D_ge hτi
  have hDj' := D_ge hτj
  have hγi0 : 0 ≤ γi := by linarith
  have hγj0 : 0 ≤ γj := by linarith
  have hqi1 : qi ≤ 1 := q_le_one hγi0 (by linarith) hγi1 hqi0 hqi
  have hqj1 : qj ≤ 1 := q_le_one hγj0 (by linarith) hγj1 hqj0 hqj
  by_cases hprod : γi * γj < 1 / 2
  · have hir : γi * r0 < 1 / 2 := by nlinarith [mul_le_mul_of_nonneg_left hγj hγi0]
    have hjr : γj * r0 < 1 / 2 := by nlinarith [mul_le_mul_of_nonneg_left hγi hγj0]
    have OPi := one_point hbern hτi hγi hγi1 hqi0 hqi hir
    have OPj := one_point hbern hτj hγj hγj1 hqj0 hqj hjr
    have hi2 : 0 ≤ (γi + D τi) - γi * qi := by nlinarith [mul_nonneg hγi0 (sub_nonneg.mpr hqi1)]
    have hj2 : 0 ≤ (γj + D τj) - γj * qj := by nlinarith [mul_nonneg hγj0 (sub_nonneg.mpr hqj1)]
    have OPi' : 1 + τi - 2 * (γi + D τi) * γj ≤ (1 - 2 * γi * γj) * qi := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hγj) hi2]
    have OPj' : 1 + τj - 2 * (γj + D τj) * γi ≤ (1 - 2 * γi * γj) * qj := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hγi) hj2]
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hqi1) (sub_nonneg.mpr hqj1))
      (by linarith : (0 : ℝ) ≤ 1 - 2 * (γi * γj)), mul_nonneg hDi hDj]
  · push Not at hprod
    have hqq : qi * qj ≤ 1 := by nlinarith [mul_nonneg hqi0 (sub_nonneg.mpr hqj1)]
    rw [hr0] at hγi hγj
    nlinarith [mul_nonneg (sub_nonneg.mpr hqq) (sub_nonneg.mpr hprod), mul_nonneg hDi hDj,
      mul_nonneg (sub_nonneg.mpr hγj) hDi, mul_nonneg (sub_nonneg.mpr hγi) hDj]

/-! ## Vectors -/

theorem inner4 (x y : E4) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 := by
  simp [PiLp.inner_apply, Fin.sum_univ_four]
  ring

/-- A vector orthogonal to `e` of the same norm. -/
def perp (e : E4) : E4 := WithLp.toLp 2 ![-e 1, e 0, -e 3, e 2]

theorem inner_perp (e : E4) : inner ℝ e (perp e) = (0 : ℝ) := by
  rw [inner4]
  simp [perp]
  ring

theorem inner_perp_self (e : E4) : inner ℝ (perp e) (perp e) = (inner ℝ e e : ℝ) := by
  rw [inner4, inner4]
  simp [perp]
  ring

/-- The product of two vectors moved along their meridians about `e`. -/
theorem inner_moved (e a b : E4) (he : inner ℝ e e = (1 : ℝ)) (γa γb sa sb : ℝ) :
    inner ℝ (γa • e + sa • (a - inner ℝ e a • e)) (γb • e + sb • (b - inner ℝ e b • e))
      = γa * γb + sa * sb * (inner ℝ a b - inner ℝ e a * inner ℝ e b) := by
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    inner_sub_left, inner_sub_right, he, real_inner_comm e a]
  ring

theorem inner_pole_moved (e a : E4) (he : inner ℝ e e = (1 : ℝ)) (γa sa : ℝ) :
    inner ℝ e (γa • e + sa • (a - inner ℝ e a • e)) = γa := by
  simp only [inner_add_right, real_inner_smul_right, inner_sub_right, he]
  ring

theorem Gc_eq (τ c : ℝ) :
    Gc τ c = if r0 ≤ -c - D τ then max (gM (-c - D τ)) 0 / 6.1 else 0 := by
  unfold Gc gM
  rw [show -(-c - D τ) = c + D τ by ring]

/-- **Lemma 3.3.** Let `z_i = h_i x_i` be points with unit vectors `x_i`, norms `h_i = |z_i|` in
`[1, 1.32]` and mutual distances at least `1`, and let `ω` be a unit vector. Then
`Σ_i 𝒢_c(h_i − 1, ⟨ω, x_i⟩) ≤ 1`. (Proved from Lemma 3.2 and the Bernstein bound of its proof,
taken as hypotheses.) -/
theorem lem_contract (hcap : CapHyp) (hbern : ContractBernsteinCheck) : ContractStmt := by
  intro ι _ h x cfg ω hω
  classical
  have hr0 : r0 = 607 / 1000 := rfl
  have hr0pos : (0 : ℝ) < r0 := by rw [hr0]; norm_num
  set e : E4 := -ω with he
  have hen : ‖e‖ = 1 := by rw [he, norm_neg, hω]
  have hee : inner ℝ e e = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hen]; norm_num
  set t : ι → ℝ := fun i => inner ℝ e (x i) with ht
  set γ : ι → ℝ := fun i => t i - D (h i - 1) with hγ
  have hG : ∀ i, Gc (h i - 1) (inner ℝ ω
      (x i)) = if r0 ≤ γ i then max (gM (γ i)) 0 / 6.1 else 0 := by
    intro i
    have e1 : -inner ℝ ω (x i) - D (h i - 1) = γ i := by
      simp only [hγ, ht, he, inner_neg_left]
    rw [Gc_eq, e1]
  simp only [hG]
  rw [← Finset.sum_filter,
    Finset.sum_subtype (univ.filter fun i => r0 ≤ γ i) (p := fun i => r0 ≤ γ i) (by simp),
    ← Finset.sum_div, div_le_one (by norm_num)]
  -- the sum runs over the kept points, those with `γ_i ≥ r₀`; `τ_i ≥ 0` and `t_i ≤ 1`
  have hτ : ∀ i, 0 ≤ h i - 1 := fun i => by linarith [cfg.lo i]
  have ht1 : ∀ i, t i ≤ 1 := by
    intro i
    have := real_inner_le_norm e (x i)
    rw [hen, cfg.unit i] at this
    simpa [ht] using this
  have htγ : ∀ i, t i = γ i + D (h i - 1) := fun i => by simp only [hγ]; ring
  by_cases hone : ∃ k : {i // r0 ≤ γ i}, t k = 1
  · -- a kept point at `e` is the only kept point
    obtain ⟨k0, hk0⟩ := hone
    have hxe : e = x k0 := (inner_eq_one_iff_of_norm_eq_one hen (cfg.unit k0)).mp hk0
    have hτ0 : h k0 - 1 < 0.21 := by
      have h1 : D (h k0 - 1) ≤ 1 - r0 := by
        have := k0.2
        have h2 := htγ k0
        linarith
      have h3 : D (h k0 - 1) = 11 * (h k0 - 1) / 10 + 19 * (h k0 - 1) ^ 2 / 5 := rfl
      rw [h3] at h1
      by_contra hc
      push Not at hc
      nlinarith [mul_self_nonneg (h k0 - 1 - 0.21)]
    have hall : ∀ k : {i // r0 ≤ γ i}, k = k0 := by
      intro k
      by_contra hne
      have hne' : (k0 : ι) ≠ (k : ι) := fun hh => hne (Subtype.ext hh.symm)
      have hs := sep_half (cfg.lo k0) (cfg.lo k) (cfg.sep k0 k hne')
      rw [← hxe] at hs
      have h4 : t k = inner ℝ e (x k) := rfl
      have h5 := htγ k
      have h6 := D_ge (hτ k)
      have h7 := k.2
      have h8 := hτ k
      linarith
    rw [Fintype.sum_eq_single k0 (fun k hk => absurd (hall k) hk)]
    have hγ0 : r0 ≤ γ k0 := k0.2
    have hγ1 : γ k0 ≤ 1 := by
      have := htγ k0
      have := D_nonneg (hτ k0)
      linarith [ht1 k0]
    have hpp : inner ℝ (perp e) (perp e) = (1 : ℝ) := by rw [inner_perp_self, hee]
    have hpe : inner ℝ (perp e) e = (0 : ℝ) := by rw [real_inner_comm, inner_perp]
    have hsq : 0 ≤ 1 - γ k0 ^ 2 := by nlinarith
    set y : E4 := γ k0 • e + √(1 - γ k0 ^ 2) • perp e with hy
    have hye : inner ℝ e y = γ k0 := by
      simp only [hy, inner_add_right, real_inner_smul_right, hee, inner_perp]
      ring
    have hyy : ‖y‖ = 1 := by
      rw [norm_eq_sqrt_real_inner]
      have : inner ℝ y y = (1 : ℝ) := by
        simp only [hy, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
          hee, inner_perp, hpp, hpe]
        nlinarith [Real.sq_sqrt hsq]
      rw [this, Real.sqrt_one]
    have hc := cap_gen hcap (fun _ : Unit => y) e (fun _ => hyy) hen (fun k l hkl => absurd rfl hkl)
      (fun _ => by rw [hye]; linarith)
    simpa [hye] using hc
  · -- otherwise move each kept point along its meridian about `e` to polar cosine `γ_i`
    push Not at hone
    have htlt : ∀ k : {i // r0 ≤ γ i}, t k < 1 := fun k => lt_of_le_of_ne (ht1 k) (hone k)
    have hγlt : ∀ k : {i // r0 ≤ γ i}, γ k < 1 := by
      intro k
      have := htγ k
      have := D_nonneg (hτ k)
      linarith [htlt k]
    have h1g : ∀ k : {i // r0 ≤ γ i}, 0 < 1 - γ k ^ 2 := by
      intro k
      have := k.2
      nlinarith [hγlt k]
    have h1t : ∀ k : {i // r0 ≤ γ i}, 0 < 1 - t k ^ 2 := by
      intro k
      have h1 := k.2
      have h2 := htγ k
      have h3 := D_nonneg (hτ k)
      nlinarith [htlt k]
    set q : {i // r0 ≤ γ i} → ℝ := fun k => √((1 - t k ^ 2) / (1 - γ k ^ 2)) with hq
    have hqpos : ∀ k, 0 < q k := fun k => Real.sqrt_pos.mpr (div_pos (h1t k) (h1g k))
    have hqsq : ∀ k, q k ^ 2 * (1 - γ k ^ 2) = 1 - (γ k + D (h k - 1)) ^ 2 := by
      intro k
      simp only [hq]
      rw [Real.sq_sqrt (div_pos (h1t k) (h1g k)).le, div_mul_cancel₀ _ (h1g k).ne', htγ k]
    set y : {i // r0 ≤ γ i} → E4 :=
      fun k => γ k • e + (q k)⁻¹ • (x k - inner ℝ e (x k) • e) with hy
    have hye : ∀ k, inner ℝ e (y k) = γ k := fun k => inner_pole_moved e (x k) hee _ _
    have hyy : ∀ k l, inner ℝ (y k) (y l)
        = γ k * γ l + (q k)⁻¹ * (q l)⁻¹ * (inner ℝ (x k) (x l) - t k * t l) :=
      fun k l => inner_moved e (x k) (x l) hee _ _ _ _
    have hynorm : ∀ k, ‖y k‖ = 1 := by
      intro k
      rw [norm_eq_sqrt_real_inner, hyy k k, real_inner_self_eq_norm_sq, cfg.unit k]
      have h1 := hqsq k
      rw [← htγ k] at h1
      have h2 : (q k)⁻¹ * (q k)⁻¹ * (1 ^ 2 - t k * t k) = 1 - γ k ^ 2 := by
        have hq0 := (hqpos k).ne'
        field_simp
        linarith
      rw [h2]
      have : γ k * γ k + (1 - γ k ^ 2) = 1 := by ring
      rw [this, Real.sqrt_one]
    have hpair : ∀ k l, k ≠ l → inner ℝ (y k) (y l) ≤ 1 / 2 := by
      intro k l hkl
      have hne : (k : ι) ≠ (l : ι) := fun hh => hkl (Subtype.ext hh)
      have hs := sep_half (cfg.lo k) (cfg.lo l) (cfg.sep k l hne)
      have hp := pair_ineq hbern (hτ k) (hτ l) k.2 l.2 (hγlt k) (hγlt l) (hqpos k).le (hqpos l).le
        (hqsq k) (hqsq l)
      rw [← htγ k, ← htγ l] at hp
      have hc' : inner ℝ (x k) (x l) - t k * t l ≤ q k * q l * (1 / 2 - γ k * γ l) := by linarith
      have h3 := mul_le_mul_of_nonneg_left hc'
        (mul_nonneg (inv_nonneg.mpr (hqpos k).le) (inv_nonneg.mpr (hqpos l).le))
      have h4 : (q k)⁻¹ * (q l)⁻¹ * (q k * q l * (1 / 2 - γ k * γ l)) = 1 / 2 - γ k * γ l := by
        have hq0 := (hqpos k).ne'
        have hq1 := (hqpos l).ne'
        field_simp
      rw [hyy k l]
      linarith
    have hc := cap_gen hcap y e hynorm hen hpair (fun k => by rw [hye k]; linarith [k.2])
    simpa [hye] using hc

end D4Packing.Reduction
