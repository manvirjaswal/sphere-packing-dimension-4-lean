/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib
import D4Packing.Engine.Radial.Tammes
import D4Packing.Engine.Radial.Contraction
import D4Packing.Counts.Defs

/-!
# Lemma C.4 and Lemma C.5 (a): counts of points near a pole

The count test (C.4) (`CountTest`), the inequalities (C.3) (`eq_rm`), the projection from the pole
to `S²` (`project`, with the cosines `Π(x̄; η, η')`, `PiF`), and Lemma C.4 (a), (b) and Lemma C.5
(a) with its last assertion. The Tammes values for 7 and 8 points (`TammesValues`, `Tammes.lean`)
are a hypothesis. The number `λ` of (C.4) is `Acoef` here, and the 24 points of the lemmas are any
number `N` of points.
-/

namespace D4Packing.Radial
open Real Finset D4Packing.PackingBounds

/-- `ℝ³`, whose unit sphere is the `S²` of the counts. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-! ## The count test -/

/-- The values `θ₆ = 0.210` and `θ₇ = 0.2612` of Section C.3. -/
noncomputable def thetaC (m : ℕ) : ℝ := if m = 6 then 0.210 else 0.2612
/-- The numbers `r̃₆ = 0.4335` and `r̃₇ = 0.417` of Section C.3. -/
noncomputable def rtC (m : ℕ) : ℝ := if m = 6 then 0.4335 else 0.417
/-- The number `λ = (½ − q'²)/(1 − q'²)` of the count test. -/
noncomputable def Acoef (q : ℝ) : ℝ := (1 / 2 - q ^ 2) / (1 - q ^ 2)
/-- The number `B = α'/(1 − q'²)` of the count test. -/
noncomputable def Bcoef (q α : ℝ) : ℝ := α / (1 - q ^ 2)

/-- `(q', m', α')` passes the count test (C.4): `½ + α' < q' < 1`, `0 < λ < θ_{m'}`, `λ + B < 1` and
`(θ_{m'} − λ)² (1 − (λ + B)²) > r̃_{m'}² B² (1 − λ²)`. (With `m' ∈ {6, 7}` and `q', α' > 0`, which
the paper assumes in the text before (C.4).) -/
def CountTest (q : ℝ) (m : ℕ) (α : ℝ) : Prop :=
  (m = 6 ∨ m = 7) ∧ 0 < q ∧ 0 < α ∧ 1 / 2 + α < q ∧ q < 1 ∧ 0 < Acoef q ∧ Acoef q < thetaC m ∧
    Acoef q + Bcoef q α < 1 ∧
    rtC m ^ 2 * Bcoef q α ^ 2 * (1 - Acoef q ^ 2) <
        (thetaC m - Acoef q) ^ 2 * (1 - (Acoef q + Bcoef q α) ^ 2)

/-- (C.3): `cos(r̃_{m'} π) < θ_{m'}` for `m' = 6, 7`, through `(22/7)(½ − r̃_{m'})`. -/
theorem eq_rm {m : ℕ} (hm : m = 6 ∨ m = 7) : cos (rtC m * π) < thetaC m := by
  have hpi : π < 22 / 7 := by have := Real.pi_lt_d4; linarith
  have key : ∀ r θ : ℝ, 0 < r → r < 1 / 2 → 22 / 7 * (1 / 2 - r) < θ → cos (r * π) < θ := by
    intro r θ h0 h1 h2
    have e : cos (r * π) = sin ((1 / 2 - r) * π) := by
      rw [← Real.sin_pi_div_two_sub]; congr 1; ring
    rw [e]
    have hx : 0 < (1 / 2 - r) * π := mul_pos (by linarith) pi_pos
    have := Real.sin_lt hx
    have : (1 / 2 - r) * π < (1 / 2 - r) * (22 / 7) := mul_lt_mul_of_pos_left hpi (by linarith)
    linarith
  rcases hm with rfl | rfl
  · exact key _ _ (by norm_num [rtC]) (by norm_num [rtC]) (by norm_num [rtC, thetaC])
  · exact key _ _ (by norm_num [rtC]) (by norm_num [rtC]) (by norm_num [rtC, thetaC])

theorem arccos_theta_lt {m : ℕ} (hm : m = 6 ∨ m = 7) : arccos (thetaC m) < rtC m * π := by
  have h := eq_rm hm
  have hr0 : 0 ≤ rtC m := by rcases hm with rfl | rfl <;> norm_num [rtC]
  have hr1 : rtC m ≤ 1 := by rcases hm with rfl | rfl <;> norm_num [rtC]
  have hθ : thetaC m ≤ 1 := by rcases hm with rfl | rfl <;> norm_num [thetaC]
  have hθ' : -1 ≤ thetaC m := by rcases hm with rfl | rfl <;> norm_num [thetaC]
  have := Real.strictAntiOn_arccos ⟨neg_one_le_cos _, cos_le_one _⟩ ⟨hθ', hθ⟩ h
  rwa [arccos_cos (by positivity) (by nlinarith [pi_pos])] at this

/-! ## Slopes of arccos -/

theorem arccos_mvt {a t : ℝ} (ha : -1 < a) (hat : a < t) (ht : t < 1) :
    ∃ ξ, a < ξ ∧ ξ < t ∧ arccos a - arccos t = (t - a) / sqrt (1 - ξ ^ 2) := by
  obtain ⟨ξ, hξ, hd⟩ := exists_hasDerivAt_eq_slope arccos (fun x => -(1 / sqrt (1 - x ^ 2))) hat
    Real.continuous_arccos.continuousOn
    (fun x hx => Real.hasDerivAt_arccos (by linarith [hx.1]) (by linarith [hx.2]))
  refine ⟨ξ, hξ.1, hξ.2, ?_⟩
  have hta : t - a ≠ 0 := by linarith
  rw [eq_div_iff hta] at hd
  linear_combination hd

/-- `arccos a − arccos t ≤ (t − a)/√(1 − M²)` for `0 ≤ a ≤ t ≤ M < 1`. -/
theorem arccos_sub_le {a t M : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (htM : t ≤ M) (hM : M < 1) :
    arccos a - arccos t ≤ (t - a) / sqrt (1 - M ^ 2) := by
  rcases eq_or_lt_of_le hat with rfl | hlt
  · simp
  obtain ⟨ξ, h1, h2, he⟩ := arccos_mvt (by linarith) hlt (by linarith)
  rw [he]
  apply div_le_div_of_nonneg_left (by linarith) (Real.sqrt_pos.mpr (by nlinarith))
  apply Real.sqrt_le_sqrt; nlinarith

/-- `arccos a − arccos t ≥ (t − a)/√(1 − a²)` for `0 ≤ a < t < 1`. -/
theorem arccos_sub_ge {a t : ℝ} (ha : 0 ≤ a) (hat : a < t) (ht : t < 1) :
    (t - a) / sqrt (1 - a ^ 2) ≤ arccos a - arccos t := by
  obtain ⟨ξ, h1, h2, he⟩ := arccos_mvt (by linarith) hat ht
  rw [he]
  apply div_le_div_of_nonneg_left (by linarith) (Real.sqrt_pos.mpr (by nlinarith))
  apply Real.sqrt_le_sqrt; nlinarith

/-! ## The core: from points of `S²` with small cosines to a contradiction with the Tammes values -/

theorem pair_le_sum {n : ℕ} (u : Fin n → ℝ) (hu : ∀ a, 0 ≤ u a) {a b : Fin n} (hab : a ≠ b) :
    u a + u b ≤ ∑ c, u c := by
  rw [← Finset.sum_pair hab]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun c _ _ => hu c)

/-- The proof of Lemma C.4 (a) from (C.5) on: `m' + 1` unit vectors of `S²` with cosines at most
`λ + B(u'_a + u'_b)`, where `u' ≥ 0` and `Σ u' ≤ 1`, contradict the Tammes values when the
inequalities of the count test hold (`λ` is `A` here). -/
theorem core_count (hT : TammesValues) {m : ℕ} (hm : m = 6 ∨ m = 7) (w : Fin (m + 1) → R3)
    (hw : ∀ a, ‖w a‖ = 1) (A B : ℝ) (u : Fin (m + 1) → ℝ) (hu0 : ∀ a, 0 ≤ u a) (hsum : ∑ a, u a ≤ 1)
    (hcos : ∀ a b, a ≠ b → inner ℝ (w a) (w b) ≤ A + B * (u a + u b))
    (hA0 : 0 < A) (hAθ : A < thetaC m) (hAB : A + B < 1) (hB : 0 < B)
    (htest : rtC m ^ 2 * B ^ 2 * (1 - A ^ 2) < (thetaC m - A) ^ 2 * (1 - (A + B) ^ 2)) : False := by
  set θ := thetaC m with hθdef
  set r := rtC m with hrdef
  have hθ1 : θ < 1 := by rcases hm with rfl | rfl <;> norm_num [hθdef, thetaC]
  have hr0 : 0 ≤ r := by rcases hm with rfl | rfl <;> norm_num [hrdef, rtC]
  have hs1 : 0 < sqrt (1 - (A + B) ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  set H := B / sqrt (1 - (A + B) ^ 2) with hH
  have hH0 : 0 < H := div_pos hB hs1
  set z : Fin (m + 1) → ℝ := fun a => H * u a with hz
  have hz0 : ∀ a, 0 ≤ z a := fun a => mul_nonneg hH0.le (hu0 a)
  have huab : ∀ a b, a ≠ b → u a + u b ≤ 1 := fun a b hab => le_trans (pair_le_sum u hu0 hab) hsum
  have hinj : Function.Injective w := by
    intro a b hab
    by_contra hne
    have h1 := hcos a b hne
    rw [hab, inner_self_one (hw b)] at h1
    have := huab a b hne
    nlinarith
  obtain ⟨w', hw'1, hw'2, -⟩ := contraction (m + 1) w hw hinj z hz0
  -- (C.5): `l_ab ≥ arccos λ − z_a − z_b`
  have hl : ∀ a b, a ≠ b → arccos A - z a - z b ≤ ell (w a) (w b) := by
    intro a b hab
    set t := A + B * (u a + u b)
    have ht0 : A ≤ t := by have := add_nonneg (hu0 a) (hu0 b); nlinarith
    have htM : t ≤ A + B := by have := huab a b hab; nlinarith
    have h1 := arccos_sub_le hA0.le ht0 htM hAB
    have h2 : arccos t ≤ ell (w a) (w b) := Real.arccos_le_arccos (hcos a b hab)
    have h3 : (t - A) / sqrt (1 - (A + B) ^ 2) = z a + z b := by
      simp only [hz, hH, t]; field_simp; ring
    linarith
  have hZ : ∑ a, z a ≤ H := by
    rw [← Finset.mul_sum]; nlinarith
  -- `arccos λ > (1 + H/π) arccos θ_{m'}`
  have hkey : arccos θ * (1 + H / π) < arccos A := by
    have g1 := arccos_sub_ge hA0.le hAθ hθ1
    have g2 : r * H < (θ - A) / sqrt (1 - A ^ 2) := by
      have hs2 : 0 < sqrt (1 - A ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
      rw [hH, lt_div_iff₀ hs2, mul_div_assoc', div_mul_eq_mul_div, div_lt_iff₀ hs1]
      have l1 : r * B * sqrt (1 - A ^ 2) = sqrt (r ^ 2 * B ^ 2 * (1 - A ^ 2)) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hr0,
          Real.sqrt_sq hB.le]
      have l2 : (θ - A) * sqrt (1 - (A + B) ^ 2) = sqrt ((θ - A) ^ 2 * (1 - (A + B) ^ 2)) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith)]
      rw [l1, l2]
      exact Real.sqrt_lt_sqrt (mul_nonneg (by positivity) (by nlinarith)) htest
    have g3 : H / π * arccos θ < r * H := by
      have := arccos_theta_lt hm
      rw [div_mul_eq_mul_div, div_lt_iff₀ pi_pos]
      nlinarith
    nlinarith
  have hfar : ∀ a b, a ≠ b → inner ℝ (w' a) (w' b) < θ := by
    intro a b hab
    have h1 := hw'2 a b hab
    have h2 := hl a b hab
    have hA1 : 0 ≤ arccos A := arccos_nonneg A
    have hden : 0 < 1 + (∑ c, z c) / π := by
      have := Finset.sum_nonneg fun c (_ : c ∈ Finset.univ) => hz0 c
      positivity
    have h3 : arccos A / (1 + H / π) ≤ (ell (w a) (w b) + z a + z b) / (1 + (∑ c, z c) / π) := by
      calc arccos A / (1 + H / π) ≤ arccos A / (1 + (∑ c, z c) / π) := by
            apply div_le_div_of_nonneg_left hA1 hden
            have := div_le_div_of_nonneg_right hZ pi_pos.le
            linarith
        _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hden.le
    have h4 : arccos θ < arccos A / (1 + H / π) := by
      rw [lt_div_iff₀ (by positivity)]; exact hkey
    have h5 : arccos θ < ell (w' a) (w' b) := by linarith
    by_contra hc; push_neg at hc
    have := Real.arccos_le_arccos hc
    unfold ell at h5; linarith
  rcases hm with rfl | rfl
  · obtain ⟨i, j, hij, hle⟩ := hT.1 w' hw'1
    have := hfar i j hij
    simp only [hθdef, thetaC] at this
    norm_num at this
    linarith
  · obtain ⟨i, j, hij, hle⟩ := hT.2 w' hw'1
    have := hfar i j hij
    simp only [hθdef, thetaC] at this
    norm_num at this
    linarith

/-! ## Projection from the pole -/

/-- The cosine `Π(x̄; η, η') = (x̄ − ηη')/√((1 − η²)(1 − η'²))` of two projected points. -/
noncomputable def PiF (x η η' : ℝ) : ℝ := (x - η * η') / sqrt ((1 - η ^ 2) * (1 - η' ^ 2))

theorem PiF_comm (x η η' : ℝ) : PiF x η η' = PiF x η' η := by
  unfold PiF; rw [mul_comm η η', mul_comm (1 - η ^ 2)]

theorem PiF_same {x q : ℝ} (hq : q ^ 2 < 1) : PiF x q q = (x - q ^ 2) / (1 - q ^ 2) := by
  unfold PiF
  rw [show (1 - q ^ 2) * (1 - q ^ 2) = (1 - q ^ 2) ^ 2 by ring, Real.sqrt_sq (by linarith)]; ring_nf

theorem PiF_mono_x {x x' η η' : ℝ} (h : x ≤ x') : PiF x η η' ≤ PiF x' η η' := by
  unfold PiF
  exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

/-- The projection from the pole: unit vectors `x_i` with `|x_{i*}| < 1` give unit vectors `x̂_i` of
`S²` with `⟨x̂_i, x̂_j⟩ = Π(x_ij; x_{i*}, x_{j*})` (the unit sphere of the orthogonal complement of
`x_*` is carried to `S²` by a linear isometry). -/
theorem project {ι : Type} (xs : E4) (hxs : ‖xs‖ = 1) (x : ι → E4) (hx : ∀ i, ‖x i‖ = 1)
    (hη : ∀ i, inner ℝ xs (x i) ^ 2 < 1) :
    ∃ p : ι → R3, (∀ i, ‖p i‖ = 1) ∧ ∀ i j,
      inner ℝ (p i) (p j) = PiF (inner ℝ (x i) (x j)) (inner ℝ xs (x i)) (inner ℝ xs (x j)) := by
  haveI : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩
  have h3 : Module.finrank ℝ (ℝ ∙ xs)ᗮ = 3 :=
    Submodule.finrank_orthogonal_span_singleton
        (by intro h; rw [h, norm_zero] at hxs; norm_num at hxs)
  have hxx := inner_self_one hxs
  have hvv : ∀ i j, inner ℝ (x i - inner ℝ xs (x i) • xs) (x j - inner ℝ xs (x j) • xs) =
      inner ℝ (x i) (x j) - inner ℝ xs (x i) * inner ℝ xs (x j) := by
    intro i j
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hxx]
    rw [real_inner_comm xs (x i)]
    ring
  have hvn : ∀ i, ‖x i - inner ℝ xs (x i) • xs‖ = sqrt (1 - inner ℝ xs (x i) ^ 2) := by
    intro i
    rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, hvv, inner_self_one (hx i)]
    ring_nf
  have hvpos : ∀ i, 0 < ‖x i - inner ℝ xs (x i) • xs‖ := fun i => by
    rw [hvn]; exact Real.sqrt_pos.mpr (by linarith [hη i])
  have hmem : ∀ i, (‖x i - inner ℝ xs (x i) • xs‖⁻¹ • (x i - inner ℝ xs (x i) • xs)) ∈
      (ℝ ∙ xs)ᗮ := by
    intro i
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_smul_right]
    have : inner ℝ xs (x i - inner ℝ xs (x i) • xs) = 0 := by
      simp only [inner_sub_right, real_inner_smul_right, hxx]; ring
    rw [this, mul_zero]
  refine ⟨fun i => ((stdOrthonormalBasis ℝ (ℝ ∙ xs)ᗮ).reindex (finCongr h3)).repr
    ⟨‖x i - inner ℝ xs (x i) • xs‖⁻¹ • (x i - inner ℝ xs (x i) • xs), hmem i⟩, ?_, ?_⟩
  · intro i
    rw [LinearIsometryEquiv.norm_map, Submodule.coe_norm]
    exact norm_smul_inv_norm (norm_pos_iff.mp (hvpos i))
  · intro i j
    rw [LinearIsometryEquiv.inner_map_map, Submodule.coe_inner]
    simp only [real_inner_smul_left, real_inner_smul_right, hvv]
    unfold PiF
    rw [Real.sqrt_mul (by linarith [hη i]), ← hvn i, ← hvn j]
    have := (hvpos i).ne'
    have := (hvpos j).ne'
    field_simp

/-! ## Monotonicity of `Π` in `η` -/

theorem num_nonpos (x η η' s : ℝ) (hs : 0 < s) (hs2 : s ^ 2 = (1 - η ^ 2) * (1 - η' ^ 2))
    (hη' : η' ^ 2 < 1) (hxe : x * η ≤ η') :
    (-η' * s - (x - η * η') * ((-(2 * η) * (1 - η' ^ 2)) / (2 * s))) / s ^ 2 ≤ 0 := by
  apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
  have e1 : (-(2 * η) * (1 - η' ^ 2)) / (2 * s) * s = -(η * (1 - η' ^ 2)) := by
    rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]; ring
  have hNs : (-η' * s - (x - η * η') * ((-(2 * η) * (1 - η' ^ 2)) / (2 * s))) * s =
      (1 - η' ^ 2) * (x * η - η') := by
    have : (-η' * s - (x - η * η') * ((-(2 * η) * (1 - η' ^ 2)) / (2 * s))) * s =
        -η' * s ^ 2 - (x - η * η') * ((-(2 * η) * (1 - η' ^ 2)) / (2 * s) * s) := by ring
    rw [this, e1, hs2]; ring
  have : (1 - η' ^ 2) * (x * η - η') ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  by_contra h; push_neg at h
  have := mul_pos h hs
  linarith

/-- `∂Π/∂η ≤ 0` where `x̄η ≤ η'`. -/
theorem hasDerivAt_PiF (x η' : ℝ) {η : ℝ} (hη : η ^ 2 < 1) (hη' : η' ^ 2 < 1) :
    ∃ D, HasDerivAt (fun e => PiF x e η') D η ∧ (x * η ≤ η' → D ≤ 0) := by
  have hgpos : 0 < (1 - η ^ 2) * (1 - η' ^ 2) := by apply mul_pos <;> linarith
  have hgd : HasDerivAt (fun e => (1 - e ^ 2) * (1 - η' ^ 2)) (-(2 * η) * (1 - η' ^ 2)) η := by
    have h := ((hasDerivAt_pow 2 η).const_sub 1).mul_const (1 - η' ^ 2)
    convert h using 1; push_cast; ring
  have hsd := hgd.sqrt hgpos.ne'
  have hnd : HasDerivAt (fun e => x - e * η') (-η') η := (hasDerivAt_mul_const η').const_sub x
  have hs0 : sqrt ((1 - η ^ 2) * (1 - η' ^ 2)) ≠ 0 := (Real.sqrt_pos.mpr hgpos).ne'
  have hq := hnd.div hsd hs0
  refine ⟨_, hq, fun hxe => ?_⟩
  exact num_nonpos x η η' _ (Real.sqrt_pos.mpr hgpos) (Real.sq_sqrt hgpos.le) hη' hxe

theorem PiF_cont {x η' : ℝ} (hη' : η' ^ 2 < 1) :
    ContinuousOn (fun e => PiF x e η') (Set.Ioo (-1) 1) := by
  intro e he
  have : e ^ 2 < 1 := by nlinarith [he.1, he.2]
  obtain ⟨D, hD, -⟩ := hasDerivAt_PiF x η' this hη'
  exact hD.continuousAt.continuousWithinAt

theorem PiF_anti {x q η' : ℝ} (hx0 : 0 ≤ x) (hxq : x < q) (hqη' : q ≤ η') (hη' : η' < 1) :
    AntitoneOn (fun e => PiF x e η') (Set.Ico q 1) := by
  have hq0 : 0 < q := by linarith
  have hη'2 : η' ^ 2 < 1 := by nlinarith
  apply antitoneOn_of_deriv_nonpos (convex_Ico q 1)
  · exact (PiF_cont hη'2).mono (fun e he => ⟨by linarith [he.1], he.2⟩)
  · rw [interior_Ico]
    intro e he
    have : e ^ 2 < 1 := by nlinarith [he.1, he.2]
    obtain ⟨D, hD, -⟩ := hasDerivAt_PiF x η' this hη'2
    exact hD.differentiableAt.differentiableWithinAt
  · rw [interior_Ico]
    intro e he
    have he2 : e ^ 2 < 1 := by nlinarith [he.1, he.2]
    obtain ⟨D, hD, hDn⟩ := hasDerivAt_PiF x η' he2 hη'2
    rw [hD.deriv]
    exact hDn (by nlinarith [he.1, he.2])

theorem PiF_le_corner {x q η η' : ℝ} (hx0 : 0 ≤ x) (hxq : x < q) (hη1 : q ≤ η) (hη2 : η < 1)
    (hη'1 : q ≤ η') (hη'2 : η' < 1) : PiF x η η' ≤ PiF x q q := by
  have hq1 : q < 1 := by linarith
  have s1 := PiF_anti hx0 hxq hη'1 hη'2 ⟨le_refl q, hq1⟩ ⟨hη1, hη2⟩ hη1
  have s2 := PiF_anti hx0 hxq (le_refl q) hq1 ⟨le_refl q, hq1⟩ ⟨hη'1, hη'2⟩ hη'1
  simp only at s1 s2
  rw [PiF_comm x q η'] at s1
  linarith

/-! ## Lemma C.4 -/

section counts
variable {N : ℕ} (xs : E4) (x : Fin N → E4)

/-- The hypotheses of Lemma C.4: unit vectors `x_*` and `x_1, …, x_N` of `ℝ⁴` and `u_i ≥ 0` with
`Σ u_i ≤ 1`, such that `x_ij ≤ ½ + α₀(u_i + u_j)` for `i ≠ j`, with `α₀ > 0`, and `x_{i*} < 1`. -/
def CountHyp (u : Fin N → ℝ) (α0 : ℝ) : Prop :=
  ‖xs‖ = 1 ∧ (∀ i, ‖x i‖ = 1) ∧ (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ 1 ∧
    (∀ i j, i ≠ j → inner ℝ (x i) (x j) ≤ 1 / 2 + α0 * (u i + u j)) ∧ 0 < α0 ∧
    ∀ i, inner ℝ (x i) xs < 1

/-- **Lemma C.4 (a).** If `(q', m', α')` passes the count test, then no `m' + 1` of the points have
`x_{i*} > q'` and numbers `u'_i ≥ 0` with `Σ u'_i ≤ 1` and `x_ij ≤ ½ + α'(u'_i + u'_j)` for `i ≠ j`.
(For any number `N` of points, with the Tammes values `TammesValues` as a hypothesis.) -/
theorem lem_counts_a (hT : TammesValues) (hxs : ‖xs‖ = 1) (hx : ∀ i, ‖x i‖ = 1)
    (hlt : ∀ i, inner ℝ (x i) xs < 1) {q : ℝ} {m : ℕ} {α : ℝ} (hct : CountTest q m α) :
    ¬ ∃ (S : Finset (Fin N)) (u' : Fin N → ℝ), S.card = m + 1 ∧ (∀ i ∈ S, q < inner ℝ (x i) xs) ∧
      (∀ i ∈ S, 0 ≤ u' i) ∧ ∑ i ∈ S, u' i ≤ 1 ∧
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → inner ℝ (x i) (x j) ≤ 1 / 2 + α * (u' i + u' j) := by
  rintro ⟨S, u', hcard, hq, hu0, hsum, hcos⟩
  obtain ⟨hm, hq0, hα0, hαq, hq1, hA0, hAθ, hAB, htest⟩ := hct
  set e := S.equivFin with he
  set f : Fin (m + 1) → Fin N := fun a => (e.symm (Fin.cast hcard.symm a) : Fin N) with hf
  have hfS : ∀ a, f a ∈ S := fun a => (e.symm (Fin.cast hcard.symm a)).2
  have hfinj : Function.Injective f := by
    intro a b hab
    have := Subtype.ext hab
    have := e.symm.injective this
    exact Fin.cast_injective _ this
  have hηi : ∀ a, q < inner ℝ xs (x (f a)) := fun a => by rw [real_inner_comm]; exact hq _ (hfS a)
  have hη1 : ∀ a, inner ℝ xs (x (f a)) < 1 := fun a => by rw [real_inner_comm]; exact hlt _
  have hη2 : ∀ a, inner ℝ xs (x (f a)) ^ 2 < 1 := fun a => by nlinarith [hηi a, hη1 a]
  obtain ⟨p, hp1, hp2⟩ := project xs hxs (fun a => x (f a)) (fun a => hx _) hη2
  have hsum' : ∑ a, u' (f a) ≤ 1 := by
    have : ∑ a, u' (f a) = ∑ i ∈ S, u' i := by
      rw [← Finset.sum_coe_sort S u']
      exact Fintype.sum_equiv ((finCongr hcard.symm).trans e.symm) _ _ (fun a => rfl)
    rw [this]; exact hsum
  apply core_count hT hm p hp1 (Acoef q) (Bcoef q α) (fun a => u' (f a))
      (fun a => hu0 _ (hfS a)) hsum'
    _ hA0 hAθ hAB (div_pos hα0 (by nlinarith)) htest
  intro a b hab
  have hne : f a ≠ f b := fun h => hab (hfinj h)
  rw [hp2]
  have hxbar := hcos _ (hfS a) _ (hfS b) hne
  have hab2 : u' (f a) + u' (f b) ≤ 1 := le_trans (pair_le_sum (fun c => u' (f c))
    (fun c => hu0 _ (hfS c)) hab) hsum'
  have hx0 : 0 ≤ 1 / 2 + α * (u' (f a) + u' (f b)) := by
    have := add_nonneg (hu0 _ (hfS a)) (hu0 _ (hfS b)); nlinarith
  have hxq : 1 / 2 + α * (u' (f a) + u' (f b)) < q := by nlinarith
  calc PiF (inner ℝ (x (f a)) (x (f b))) (inner ℝ xs (x (f a))) (inner ℝ xs (x (f b)))
      ≤ PiF (1 / 2 + α * (u' (f a) + u' (f b))) (inner ℝ xs (x (f a))) (inner ℝ xs (x (f b))) :=
        PiF_mono_x hxbar
    _ ≤ PiF (1 / 2 + α * (u' (f a) + u' (f b))) q q :=
        PiF_le_corner hx0 hxq (hηi a).le (hη1 a) (hηi b).le (hη1 b)
    _ = Acoef q + Bcoef q α * (u' (f a) + u' (f b)) := by
        rw [PiF_same (by nlinarith)]
        unfold Acoef Bcoef
        have : 1 - q ^ 2 ≠ 0 := by nlinarith
        field_simp; ring

/-- **Lemma C.4 (b).** If `(q', m', α₀)` passes the count test, then `Σ_i [x_{i*} > q'] ≤ m'`. (For
any number `N` of points, with the Tammes values `TammesValues` as a hypothesis.) -/
theorem lem_counts_b (hT : TammesValues) {u : Fin N → ℝ} {α0 : ℝ} (hH : CountHyp xs x u α0)
    {q : ℝ} {m : ℕ} (hct : CountTest q m α0) :
    ((Finset.univ.filter fun i => q < inner ℝ (x i) xs).card : ℝ) ≤ m := by
  obtain ⟨hxs, hx, hu0, hsum, hcos, hα0, hlt⟩ := hH
  by_contra hc; push_neg at hc
  have hc' : m + 1 ≤ (Finset.univ.filter fun i => q < inner ℝ (x i) xs).card := by
    have : (m : ℝ) + 1 ≤ ((Finset.univ.filter fun i => q < inner ℝ (x i) xs).card : ℝ) := by
      have h := hc
      have : (m : ℝ) < ((Finset.univ.filter fun i => q < inner ℝ (x i) xs).card : ℝ) := h
      exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast this)
    exact_mod_cast this
  obtain ⟨S, hS, hScard⟩ := Finset.exists_subset_card_eq hc'
  apply lem_counts_a xs x hT hxs hx hlt hct
  refine ⟨S, u, hScard, fun i hi => (Finset.mem_filter.mp (hS hi)).2, fun i _ => hu0 i, ?_, ?_⟩
  · exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun i _ _ => hu0 i)) hsum
  · intro i _ j _ hij; exact hcos i j hij

/-- **Lemma C.5 (a).** If `(q', 7, α₀)` and `(q', 6, α₀v')` pass the count test, where `v' > 0`,
then `Σ_i [x_{i*} > q'](1 − u_i/v')₊ ≤ 6`. (For any number `N` of points, with the Tammes values
`TammesValues` as a hypothesis.) -/
theorem lem_counts_c (hT : TammesValues) {u : Fin N → ℝ} {α0 : ℝ} (hH : CountHyp xs x u α0)
    {q v : ℝ} (hv : 0 < v) (h7 : CountTest q 7 α0) (h6 : CountTest q 6 (α0 * v)) :
    ∑ i ∈ Finset.univ.filter (fun i => q < inner ℝ (x i) xs), max (1 - u i / v) 0 ≤ 6 := by
  have hb := lem_counts_b xs x hT hH h7
  obtain ⟨hxs, hx, hu0, hsum, hcos, hα0, hlt⟩ := hH
  set F := Finset.univ.filter (fun i => q < inner ℝ (x i) xs) with hF
  have hterm : ∀ i, max (1 - u i / v) 0 ≤ 1 := fun i => by
    apply max_le _ zero_le_one
    have := div_nonneg (hu0 i) hv.le; linarith
  have hcard : F.card ≤ 7 := by exact_mod_cast hb
  rcases Nat.lt_or_ge F.card 7 with hlt7 | hge7
  · calc ∑ i ∈ F, max (1 - u i / v) 0 ≤ ∑ i ∈ F, (1 : ℝ) := Finset.sum_le_sum fun i _ => hterm i
      _ = F.card := by simp
      _ ≤ 6 := by exact_mod_cast Nat.lt_succ_iff.mp hlt7
  have h7c : F.card = 7 := le_antisymm hcard hge7
  by_cases hz : ∃ i ∈ F, max (1 - u i / v) 0 = 0
  · obtain ⟨i0, hi0, hz0⟩ := hz
    rw [← Finset.add_sum_erase F _ hi0, hz0, zero_add]
    calc ∑ i ∈ F.erase i0, max (1 - u i / v) 0 ≤ ∑ i ∈ F.erase i0, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = (F.erase i0).card := by simp
      _ = 6 := by rw [Finset.card_erase_of_mem hi0, h7c]; norm_num
  push_neg at hz
  have hpos : ∀ i ∈ F, 0 < 1 - u i / v := by
    intro i hi
    have := hz i hi
    by_contra hc; push_neg at hc
    exact this (max_eq_right hc)
  have hsum_eq : ∑ i ∈ F, max (1 - u i / v) 0 = 7 - (∑ i ∈ F, u i) / v := by
    rw [Finset.sum_congr rfl fun i hi => max_eq_left (hpos i hi).le, Finset.sum_sub_distrib,
      ← Finset.sum_div]
    simp [h7c]
  by_cases hsv : ∑ i ∈ F, u i ≤ v
  · exfalso
    apply lem_counts_a xs x hT hxs hx hlt h6
    refine ⟨F, fun i => u i / v, h7c, fun i hi => (Finset.mem_filter.mp hi).2,
      fun i _ => div_nonneg (hu0 i) hv.le, ?_, ?_⟩
    · rw [← Finset.sum_div, div_le_one hv]; exact hsv
    · intro i _ j _ hij
      have := hcos i j hij
      have e : α0 * v * (u i / v + u j / v) = α0 * (u i + u j) := by field_simp
      rw [e]; exact this
  · push_neg at hsv
    rw [hsum_eq]
    have : 1 < (∑ i ∈ F, u i) / v := by rw [lt_div_iff₀ hv]; linarith
    linarith

/-- **Lemma C.5**, last assertion, for Lemma C.4 (b): if moreover `Σ u_i ≤ S` for some `0 < S ≤ 1`,
then Lemma C.4 (b) holds as soon as `(q', m', α₀S)` passes the count test. -/
theorem lem_counts_last_b (hT : TammesValues) {u : Fin N → ℝ} {α0 : ℝ} (hH : CountHyp xs x u α0)
    {S : ℝ} (hS0 : 0 < S) (hS1 : S ≤ 1) (huS : ∑ i, u i ≤ S)
    {q : ℝ} {m : ℕ} (hct : CountTest q m (α0 * S)) :
    ((Finset.univ.filter fun i => q < inner ℝ (x i) xs).card : ℝ) ≤ m := by
  obtain ⟨hxs, hx, hu0, hsum, hcos, hα0, hlt⟩ := hH
  apply lem_counts_b xs x hT (u := fun i => u i / S) _ hct
  refine ⟨hxs, hx, fun i => div_nonneg (hu0 i) hS0.le, ?_, ?_, mul_pos hα0 hS0, hlt⟩
  · rw [← Finset.sum_div, div_le_one hS0]; exact huS
  · intro i j hij
    have e : α0 * S * (u i / S + u j / S) = α0 * (u i + u j) := by field_simp
    rw [e]; exact hcos i j hij

/-- **Lemma C.5**, last assertion, for (a): if moreover `Σ u_i ≤ S` for some `0 < S ≤ 1`, then (a)
holds as soon as `(q', 7, α₀S)` and `(q', 6, α₀v')` pass the count test. -/
theorem lem_counts_last_c (hT : TammesValues) {u : Fin N → ℝ} {α0 : ℝ} (hH : CountHyp xs x u α0)
    {S : ℝ} (hS0 : 0 < S) (hS1 : S ≤ 1) (huS : ∑ i, u i ≤ S)
    {q v : ℝ} (hv : 0 < v) (h7 : CountTest q 7 (α0 * S)) (h6 : CountTest q 6 (α0 * v)) :
    ∑ i ∈ Finset.univ.filter (fun i => q < inner ℝ (x i) xs), max (1 - u i / v) 0 ≤ 6 := by
  obtain ⟨hxs, hx, hu0, hsum, hcos, hα0, hlt⟩ := hH
  have hH' : CountHyp xs x (fun i => u i / S) (α0 * S) := by
    refine ⟨hxs, hx, fun i => div_nonneg (hu0 i) hS0.le, ?_, ?_, mul_pos hα0 hS0, hlt⟩
    · rw [← Finset.sum_div, div_le_one hS0]; exact huS
    · intro i j hij
      have e : α0 * S * (u i / S + u j / S) = α0 * (u i + u j) := by field_simp
      rw [e]; exact hcos i j hij
  have h6' : CountTest q 6 (α0 * S * (v / S)) := by
    have e : α0 * S * (v / S) = α0 * v := by field_simp
    rw [e]; exact h6
  have := lem_counts_c xs x hT hH' (div_pos hv hS0) h7 h6'
  have e : ∀ i, u i / S / (v / S) = u i / v := fun i => by field_simp
  simpa only [e] using this

end counts

end D4Packing.Radial
