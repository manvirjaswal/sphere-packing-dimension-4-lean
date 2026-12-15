/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Cases.Steps

/-!
# Lemma E.2: the caps (E.2)

Lemma E.2: under (E.1) (`BentHyp`), the cosines satisfy the bound (E.2)
`x_ij ≤ b_rs + t − γ_rs (t − t_rs)₊` with `t = w_rs u_i + w_sr u_j` (part (a), `lem_bent_a`); marks
with given lower bounds `u⁰_i` exist (part (b), `lem_bent_b`); and such lower bounds come from a
convex weight `Γ` or from the steps (parts (c)(i) and (c)(ii)). The mark bounds `ū_r` of the paper
are `h r` here.
-/

namespace D4Packing.Cases

open D4Packing.PackingBounds Real Finset
open scoped InnerProductSpace

/-- `κ(·, z)` lies below its chord on `[a, v]` for `0 < a < v` and `z ≥ 2`, as
`κ(y, z) = y/(2z) + (z² − 4)/(2zy)` is convex in `y`. -/
theorem kap_chord_left {a v y z : ℝ} (ha : 0 < a) (hav : a < v) (hay : a ≤ y) (hyv : y ≤ v)
    (hz : 2 ≤ z) :
    kap y z ≤ kap a z + (y - a) / (v - a) * (kap v z - kap a z) := by
  have hy : 0 < y := by linarith
  have hv : 0 < v := by linarith
  have hz0 : 0 < z := by linarith
  have hva : v - a ≠ 0 := by linarith
  have key : kap a z + (y - a) / (v - a) * (kap v z - kap a z) - kap y z
      = (z ^ 2 - 4) * (y - a) * (v - y) / (2 * z * a * v * y) := by
    unfold kap; field_simp; ring
  have : 0 ≤ (z ^ 2 - 4) * (y - a) * (v - y) / (2 * z * a * v * y) := by
    apply div_nonneg _ (by positivity)
    apply mul_nonneg (mul_nonneg (by nlinarith) (by linarith)) (by linarith)
  linarith

/-- The bilinear bound of the proof of Lemma E.2 (a): on `[a_r, v_r] × [a_s, v_s] ⊂ [2, ∞)²`, `κ` is
at most the function affine in each variable that agrees with `κ` at the four corners,
`κ(a_r, a_s) + (y − a_r)W₁ + (z − a_s)W₂ − (y − a_r)(z − a_s)K` with
`W₁ = (1 + (4 − a_s²)/(a_r v_r))/(2a_s)`, `W₂ = (1 + (4 − a_r²)/(a_s v_s))/(2a_r)` and
`K = (a_r v_r + a_s v_s + 4)/(2a_r v_r a_s v_s)`. -/
theorem kap_bilinear {ar vr as vs y z : ℝ} (har : 2 ≤ ar) (hrv : ar < vr) (has : 2 ≤ as)
    (hsv : as < vs)
    (hy1 : ar ≤ y) (hy2 : y ≤ vr) (hz1 : as ≤ z) (hz2 : z ≤ vs) :
    kap y z ≤ kap ar as + (y - ar) * ((1 + (4 - as ^ 2) / (ar * vr)) / (2 * as))
      + (z - as) * ((1 + (4 - ar ^ 2) / (as * vs)) / (2 * ar))
      - (y - ar) * (z - as) * ((ar * vr + as * vs + 4) / (2 * ar * vr * (as * vs))) := by
  have har0 : 0 < ar := by linarith
  have has0 : 0 < as := by linarith
  have hvr0 : 0 < vr := by linarith
  have hvs0 : 0 < vs := by linarith
  set lam := (y - ar) / (vr - ar) with hlam
  set mu := (z - as) / (vs - as) with hmu
  have hl0 : 0 ≤ lam := div_nonneg (by linarith) (by linarith)
  have hl1 : lam ≤ 1 := by rw [hlam, div_le_one (by linarith)]; linarith
  have h1 := kap_chord_left har0 hrv hy1 hy2 (by linarith : (2 : ℝ) ≤ z)
  have h2 := kap_chord_left has0 hsv hz1 hz2 har
  have h3 := kap_chord_left has0 hsv hz1 hz2 (by linarith : (2 : ℝ) ≤ vr)
  rw [kap_symm z ar, kap_symm as ar, kap_symm vs ar] at h2
  rw [kap_symm z vr, kap_symm as vr, kap_symm vs vr] at h3
  -- `κ(y, z) ≤ (1 − λ)κ(a_r, z) + λκ(v_r, z)`, which is at most the bilinear interpolant
  have h4 : kap y z ≤ (1 - lam) * (kap ar as + mu * (kap ar vs - kap ar as))
      + lam * (kap vr as + mu * (kap vr vs - kap vr as)) := by
    have e : kap ar z + lam * (kap vr z - kap ar z) = (1 - lam) * kap ar z + lam * kap vr z :=
        by ring
    rw [← hlam] at h1
    rw [← hmu] at h2 h3
    nlinarith [mul_le_mul_of_nonneg_left h2 (by linarith : (0:ℝ) ≤ 1 - lam),
        mul_le_mul_of_nonneg_left h3 hl0]
  have hid : (1 - lam) * (kap ar as + mu * (kap ar vs - kap ar as))
      + lam * (kap vr as + mu * (kap vr vs - kap vr as))
      = kap ar as + (y - ar) * ((1 + (4 - as ^ 2) / (ar * vr)) / (2 * as))
      + (z - as) * ((1 + (4 - ar ^ 2) / (as * vs)) / (2 * ar))
      - (y - ar) * (z - as) * ((ar * vr + as * vs + 4) / (2 * ar * vr * (as * vs))) := by
    have hr : vr - ar ≠ 0 := by linarith
    have hs : vs - as ≠ 0 := by linarith
    rw [hlam, hmu]; unfold kap; field_simp; ring
  linarith

/-- `t_rs = max{w_rs ū_r, w_sr ū_s}`, as in Lemma E.2. -/
noncomputable def tb {κ : Type*} (h : κ → ℝ) (w : κ → κ → ℝ) (r s : κ) :
    ℝ := max (w r s * h r) (w s r * h s)

/-- `c_rs = d_r d_s (a_r v_r + a_s v_s + 4)/(2a_r v_r a_s v_s)`, as in Lemma E.2. -/
noncomputable def cb {κ : Type*} (a v d : κ → ℝ) (r s : κ) : ℝ :=
  d r * d s * (a r * v r + a s * v s + 4) / (2 * a r * v r * (a s * v s))

/-- The right side `b + t − γ (t − t_*)₊` of (E.2). -/
noncomputable def bentRHS (b t γ ts : ℝ) : ℝ := b + t - γ * max (t - ts) 0

set_option maxHeartbeats 400000 in
/-- The core of Lemma E.2 (a): the bound (E.2) with `κ(y, z)` in place of `x_ij`. -/
theorem bent_scalar {ar vr as vs dr ds hr hs y z ui uj b w w' γ : ℝ}
    (har : 2 ≤ ar) (hrv : ar < vr) (hvr : vr ≤ 2.64) (has : 2 ≤ as) (hsv : as < vs)
        (hvs : vs ≤ 2.64)
    (hdr : 0 < dr) (hds : 0 < ds) (hhr : 0 ≤ hr) (hhs : 0 ≤ hs)
    (hy1 : ar ≤ y) (hy2 : y ≤ vr) (hz1 : as ≤ z) (hz2 : z ≤ vs)
    (hb : kap ar as ≤ b) (hw : dr / (2 * as) * (1 + (4 - as ^ 2) / (ar * vr)) ≤ w)
    (hw' : ds / (2 * ar) * (1 + (4 - ar ^ 2) / (as * vs)) ≤ w')
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hγw : γ * w * w' ≤ max (w * hr) (w' * hs) *
        (dr * ds * (ar * vr + as * vs + 4) / (2 * ar * vr * (as * vs))))
    (hui1 : (y - ar) / dr ≤ ui) (hui2 : ui ≤ hr) (huj1 : (z - as) / ds ≤ uj) (huj2 : uj ≤ hs) :
    kap y z ≤ bentRHS b (w * ui + w' * uj) γ (max (w * hr) (w' * hs)) := by
  have har0 : 0 < ar := by linarith
  have has0 : 0 < as := by linarith
  have hvr0 : 0 < vr := by linarith
  have hvs0 : 0 < vs := by linarith
  set W1 := (1 + (4 - as ^ 2) / (ar * vr)) / (2 * as) with hW1
  set W2 := (1 + (4 - ar ^ 2) / (as * vs)) / (2 * ar) with hW2
  set K := (ar * vr + as * vs + 4) / (2 * ar * vr * (as * vs)) with hK
  set c := dr * ds * (ar * vr + as * vs + 4) / (2 * ar * vr * (as * vs)) with hc
  set ts := max (w * hr) (w' * hs) with hts
  have hW1p : 0 < W1 := div_pos (bracket_pos har (by linarith) (by linarith) (by linarith))
      (by linarith)
  have hW2p : 0 < W2 := div_pos (bracket_pos has (by linarith) (by linarith) (by linarith))
      (by linarith)
  have hK0 : 0 ≤ K := by positivity
  have hc0 : 0 ≤ c := by positivity
  have hcK : c = dr * ds * K := by rw [hc, hK]; ring
  set ub := (y - ar) / dr with hub
  set vb := (z - as) / ds with hvb
  have hub0 : 0 ≤ ub := div_nonneg (by linarith) hdr.le
  have hvb0 : 0 ≤ vb := div_nonneg (by linarith) hds.le
  have hyu : y - ar = dr * ub := by rw [hub]; field_simp
  have hzv : z - as = ds * vb := by rw [hvb]; field_simp
  have hω : dr * W1 ≤ w := by rw [hW1]; convert hw using 1; ring
  have hω' : ds * W2 ≤ w' := by rw [hW2]; convert hw' using 1; ring
  have hwp : 0 < w := lt_of_lt_of_le (mul_pos hdr hW1p) hω
  have hwp' : 0 < w' := lt_of_lt_of_le (mul_pos hds hW2p) hω'
  -- `κ(y, z) ≤ b + t̄ − c ū v̄`
  have hbil := kap_bilinear har hrv has hsv hy1 hy2 hz1 hz2
  rw [← hW1, ← hW2, ← hK, hyu, hzv] at hbil
  set tbar := w * ub + w' * vb with htbar
  have step1 : kap y z ≤ b + tbar - c * (ub * vb) := by
    have e1 : dr * W1 * ub ≤ w * ub := mul_le_mul_of_nonneg_right hω hub0
    have e2 : ds * W2 * vb ≤ w' * vb := mul_le_mul_of_nonneg_right hω' hvb0
    have e3 : dr * ub * (ds * vb) * K = c * (ub * vb) := by rw [hcK]; ring
    linarith
  -- `γ (t̄ − t_*)₊ ≤ c ū v̄`
  have hwu : w * ub ≤ ts := le_trans (mul_le_mul_of_nonneg_left (le_trans hui1 hui2) hwp.le)
      (le_max_left _ _)
  have hwv : w' * vb ≤ ts := le_trans (mul_le_mul_of_nonneg_left (le_trans huj1 huj2) hwp'.le)
      (le_max_right _ _)
  have hts0 : 0 ≤ ts := le_trans (mul_nonneg hwp.le hub0) hwu
  have hP : ts * max (tbar - ts) 0 ≤ w * w' * (ub * vb) := by
    rcases le_total (tbar - ts) 0 with h | h
    · rw [max_eq_right h, mul_zero]; positivity
    · rw [max_eq_left h]
      have := mul_nonneg (sub_nonneg.2 hwu) (sub_nonneg.2 hwv)
      have e : (ts - w * ub) * (ts - w' * vb) = w * w' * (ub * vb) - ts * (tbar - ts) := by
        rw [htbar]; ring
      linarith
  have hM0 : 0 ≤ max (tbar - ts) 0 := le_max_right _ _
  have step2 : γ * max (tbar - ts) 0 ≤ c * (ub * vb) := by
    have h1 : γ * w * w' * max (tbar - ts) 0 ≤ ts * c * max (tbar - ts) 0 :=
      mul_le_mul_of_nonneg_right hγw hM0
    have h2 : ts * c * max (tbar - ts) 0 ≤ c * (w * w' * (ub * vb)) := by
      have := mul_le_mul_of_nonneg_left hP hc0; linarith
    have hww : 0 < w * w' := mul_pos hwp hwp'
    by_contra hcon
    push_neg at hcon
    have := mul_lt_mul_of_pos_right hcon hww
    linarith
  -- `t ↦ t − γ (t − t_*)₊` increases, and `t ≥ t̄`
  have htt : tbar ≤ w * ui + w' * uj := by
    have := mul_le_mul_of_nonneg_left hui1 hwp.le
    have := mul_le_mul_of_nonneg_left huj1 hwp'.le
    rw [htbar]; linarith
  have hmono : tbar - γ * max (tbar - ts) 0 ≤
      (w * ui + w' * uj) - γ * max ((w * ui + w' * uj) - ts) 0 := by
    have hmax : max ((w * ui + w' * uj) - ts) 0 - max (tbar - ts) 0 ≤
        (w * ui + w' * uj) - tbar := by
      rcases le_total (tbar - ts) 0 with h | h <;>
          rcases le_total ((w * ui + w' * uj) - ts) 0 with h' | h'
      · rw [max_eq_right h, max_eq_right h']; linarith
      · rw [max_eq_right h, max_eq_left h']; linarith
      · rw [max_eq_left h, max_eq_right h']; linarith
      · rw [max_eq_left h, max_eq_left h']; linarith
    have hmax2 : max (tbar - ts) 0 ≤ max ((w * ui + w' * uj) - ts) 0 :=
        max_le_max (by linarith) le_rfl
    have := mul_le_mul_of_nonneg_right hγ1.le (sub_nonneg.2 hmax2)
    linarith
  unfold bentRHS
  linarith

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The hypotheses of Lemma E.2 on the numbers: windows `[a_r, v_r] ⊂ [2, 2.64]` with `a_r < v_r`
(the points and classes are `Classes`), `d_r > 0`, `ū_r ∈ [0, 1]`, `b_rs = b_sr`, `γ_rs = γ_sr`, and
(E.1). -/
structure BentHyp (a v d h : κ → ℝ) (b w γ : κ → κ → ℝ) : Prop where
  /-- `a_r < v_r`. -/
  win_lt : ∀ r, a r < v r
  /-- `d_r > 0`. -/
  d_pos : ∀ r, 0 < d r
  /-- `ū_r ∈ [0, 1]`. -/
  h_mem : ∀ r, 0 ≤ h r ∧ h r ≤ 1
  /-- `b_rs = b_sr`. -/
  b_symm : ∀ r s, b r s = b s r
  /-- `γ_rs = γ_sr`. -/
  γ_symm : ∀ r s, γ r s = γ s r
  /-- (E.1): `b_rs ≥ κ(a_r, a_s)`. -/
  b_ge : ∀ r s, kap (a r) (a s) ≤ b r s
  /-- (E.1): `w_rs ≥ (d_r/(2a_s))(1 + (4 − a_s²)/(a_r v_r))`. -/
  w_ge : ∀ r s, d r / (2 * a s) * (1 + (4 - a s ^ 2) / (a r * v r)) ≤ w r s
  /-- (E.1): `0 ≤ γ_rs < 1`. -/
  γ_mem : ∀ r s, 0 ≤ γ r s ∧ γ r s < 1
  /-- (E.1): `γ_rs w_rs w_sr ≤ t_rs c_rs`. -/
  γ_le : ∀ r s, γ r s * w r s * w s r ≤ tb h w r s * cb a v d r s

/-- **Lemma E.2 (a).** Let `i ≠ j`, `r = r_i`, `s = r_j`, and let `u_i`, `u_j` be numbers with
`(s_i − a_r)/d_r ≤ u_i ≤ ū_r` and `(s_j − a_s)/d_s ≤ u_j ≤ ū_s`. Then, with
`t = w_rs u_i + w_sr u_j`, `x_ij ≤ b_rs + t − γ_rs (t − t_rs)₊` (E.2). -/
theorem lem_bent_a (y : ι → E4) (cl : ι → κ) (a v d h : κ → ℝ) (b w γ : κ → κ → ℝ)
    (hY : Classes y cl a v) (hB : BentHyp a v d h b w γ) (i j : ι) (hij : i ≠ j) (ui uj : ℝ)
    (hui1 : (‖y i‖ - a (cl i)) / d (cl i) ≤ ui) (hui2 : ui ≤ h (cl i))
    (huj1 : (‖y j‖ - a (cl j)) / d (cl j) ≤ uj) (huj2 : uj ≤ h (cl j)) :
    xc y i j ≤ bentRHS (b (cl i) (cl j)) (w (cl i) (cl j) * ui + w (cl j) (cl i) * uj)
        (γ (cl i) (cl j))
      (tb h w (cl i) (cl j)) := by
  have hi2 : 2 ≤ ‖y i‖ := le_trans (hY.win_lo _) (hY.mem_lo i)
  have hj2 : 2 ≤ ‖y j‖ := le_trans (hY.win_lo _) (hY.mem_lo j)
  refine le_trans (xc_le_kap hi2 hj2 (hY.sep i j hij)) ?_
  exact bent_scalar (hY.win_lo _) (hB.win_lt _) (hY.win_hi _) (hY.win_lo _) (hB.win_lt _)
      (hY.win_hi _)
    (hB.d_pos _) (hB.d_pos _) (hB.h_mem _).1 (hB.h_mem _).1 (hY.mem_lo i) (hY.mem_hi i)
        (hY.mem_lo j)
    (hY.mem_hi j) (hB.b_ge _ _) (hB.w_ge _ _) (hB.w_ge _ _) (hB.γ_mem _ _).1 (hB.γ_mem _ _).2
    (by have := hB.γ_le (cl i) (cl j); simpa only [tb, cb] using this) hui1 hui2 huj1 huj2

/-- Numbers `u⁰_i` as in Lemma E.2 (b): `(s_i − a_{r_i})/d_{r_i} ≤ u⁰_i ≤ ū_{r_i}` for all `i`, and
`Σ_i u⁰_i ≤ 1`. -/
def U0 (y : ι → E4) (cl : ι → κ) (a d h : κ → ℝ) (u0 : ι → ℝ) : Prop :=
  (∀ i, (‖y i‖ - a (cl i)) / d (cl i) ≤ u0 i ∧ u0 i ≤ h (cl i)) ∧ ∑ i, u0 i ≤ 1

/-- **Lemma E.2 (b).** Suppose `Σ_r n_r ū_r ≥ 1`, and let `u⁰_i` be numbers with
`(s_i − a_{r_i})/d_{r_i} ≤ u⁰_i ≤ ū_{r_i}` for all `i` and `Σ_i u⁰_i ≤ 1`. Then there are numbers
`u_i` with `u⁰_i ≤ u_i ≤ ū_{r_i}` and `Σ_i u_i = 1`, and every such choice satisfies
`s_i ≤ a_{r_i} + d_{r_i} u_i` for all `i` and (E.2) for all `i ≠ j`. -/
theorem lem_bent_b (y : ι → E4) (cl : ι → κ) (a v d h : κ → ℝ) (b w γ : κ → κ → ℝ)
    (hY : Classes y cl a v) (hB : BentHyp a v d h b w γ)
    (hn : 1 ≤ ∑ r, (ncl cl r : ℝ) * h r) (u0 : ι → ℝ) (hu0 : U0 y cl a d h u0) :
    (∃ u : ι → ℝ, (∀ i, u0 i ≤ u i ∧ u i ≤ h (cl i)) ∧ ∑ i, u i = 1) ∧
    ∀ u : ι → ℝ, (∀ i, u0 i ≤ u i ∧ u i ≤ h (cl i)) → ∑ i, u i = 1 →
      (∀ i, ‖y i‖ ≤ a (cl i) + d (cl i) * u i) ∧
      ∀ i j, i ≠ j → xc y i j ≤
          bentRHS (b (cl i) (cl j)) (w (cl i) (cl j) * u i + w (cl j) (cl i) * u j)
        (γ (cl i) (cl j)) (tb h w (cl i) (cl j)) := by
  rw [sum_ncl] at hn
  refine ⟨raise u0 (fun i => h (cl i)) (fun i => (hu0.1 i).2) hu0.2 hn,
      fun u hu _ => ⟨fun i => ?_, ?_⟩⟩
  · have h1 := le_trans (hu0.1 i).1 (hu i).1
    rw [div_le_iff₀ (hB.d_pos _)] at h1
    linarith
  · intro i j hij
    exact lem_bent_a y cl a v d h b w γ hY hB i j hij (u i) (u j) (le_trans (hu0.1 i).1 (hu i).1)
        (hu i).2
      (le_trans (hu0.1 j).1 (hu j).1) (hu j).2

/-- A convex function lies below its chord. -/
theorem chord_le_on {f : ℝ → ℝ} {S : Set ℝ} (hf : ConvexOn ℝ S f) {a v s : ℝ} (ha : a ∈ S)
    (hv : v ∈ S)
    (hav : a < v) (has : a ≤ s) (hsv : s ≤ v) : f s ≤ f a + (f v - f a) * ((s - a) / (v - a)) := by
  have hva : 0 < v - a := by linarith
  set t := (s - a) / (v - a) with ht
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hva.le
  have ht1 : t ≤ 1 := by rw [ht, div_le_one hva]; linarith
  have hs : (1 - t) • a + t • v = s := by
    simp only [smul_eq_mul]; rw [ht]; field_simp; ring
  have key := hf.2 ha hv (by linarith : (0:ℝ) ≤ 1 - t) ht0 (by ring)
  rw [hs] at key
  simp only [smul_eq_mul] at key
  linarith

/-- **Lemma E.2 (c) (i).** Let `Γ` be a convex nonincreasing function on `[2, 2.64]` with
`Γ(a_r) > Γ(v_r)` for all `r`, let `σ ≥ 0` and `T = Σ_r n_r Γ(a_r) − 24 + σ > 0`, and suppose
`d_r = (v_r − a_r)T/(Γ(a_r) − Γ(v_r))` and `ū_r ≥ min{1, (Γ(a_r) − Γ(v_r))/T}`. If
`Σ_i Γ(s_i) ≥ 24 − σ`, take `u⁰_i = (Γ(a_{r_i}) − Γ(s_i))/T`. For a point of class `r` with
`s_i ≥ p₀` this gives `u⁰_i ≥ (Γ(a_r) − Γ(p₀))/T`. (Lean asks `p₀ ≥ 2`; of the hypotheses of the
lemma it uses only `Classes`.) -/
theorem lem_bent_c_i (y : ι → E4) (cl : ι → κ) (a v d h : κ → ℝ) (hY : Classes y cl a v) (Γ : ℝ → ℝ)
    (hΓc : ConvexOn ℝ (Set.Icc 2 2.64) Γ) (hΓa : AntitoneOn Γ (Set.Icc 2 2.64))
        (hΓr : ∀ r, Γ (v r) < Γ (a r))
    (σ : ℝ) (_hσ : 0 ≤ σ) (hT : 0 < ∑ r, (ncl cl r : ℝ) * Γ (a r) - 24 + σ)
    (hd : ∀ r, d r = (v r - a r) * (∑ r, (ncl cl r : ℝ) * Γ (a r) - 24 + σ) / (Γ (a r) - Γ (v r)))
    (hh : ∀ r, min 1 ((Γ (a r) - Γ (v r)) / (∑ r, (ncl cl r : ℝ) * Γ (a r) - 24 + σ)) ≤ h r)
    (hsum : 24 - σ ≤ ∑ i, Γ ‖y i‖) :
    U0 y cl a d h (fun i => (Γ (a (cl i)) - Γ ‖y i‖) / (∑ r, (ncl cl r : ℝ) * Γ (a r) - 24 + σ)) ∧
    ∀ i (p₀ : ℝ), 2 ≤ p₀ → p₀ ≤ ‖y i‖ →
      (Γ (a (cl i)) - Γ p₀) / (∑ r, (ncl cl r : ℝ) * Γ (a r) - 24 + σ) ≤
        (Γ (a (cl i)) - Γ ‖y i‖) / (∑ r, (ncl cl r : ℝ) * Γ (a r) - 24 + σ) := by
  set T := ∑ r, (ncl cl r : ℝ) * Γ (a r) - 24 + σ with hTdef
  have memA : ∀ r, a r ∈ Set.Icc (2 : ℝ) 2.64 := fun r =>
    ⟨hY.win_lo r, le_trans (hY.win_le r) (hY.win_hi r)⟩
  have memV : ∀ r, v r ∈ Set.Icc (2 : ℝ) 2.64 := fun r =>
    ⟨le_trans (hY.win_lo r) (hY.win_le r), hY.win_hi r⟩
  have memS : ∀ i, ‖y i‖ ∈ Set.Icc (2 : ℝ) 2.64 := fun i =>
    ⟨le_trans (hY.win_lo _) (hY.mem_lo i), le_trans (hY.mem_hi i) (hY.win_hi _)⟩
  have hlt : ∀ r, a r < v r := fun r => by
    rcases eq_or_lt_of_le (hY.win_le r) with h | h
    · exact absurd (h ▸ le_rfl : Γ (v r) ≥ Γ (a r)) (not_le.2 (hΓr r))
    · exact h
  set e : ι → ℝ := fun i => Γ (a (cl i)) - Γ ‖y i‖ with he
  have e0 : ∀ i, 0 ≤ e i := fun i => by
    have := hΓa (memA _) (memS i) (hY.mem_lo i); simp only [he]; linarith
  have e1 : ∀ i, e i ≤ Γ (a (cl i)) - Γ (v (cl i)) := fun i => by
    have := hΓa (memS i) (memV _) (hY.mem_hi i); simp only [he]; linarith
  have esum : ∑ i, e i ≤ T := by
    have : ∑ i, e i = ∑ i, Γ (a (cl i)) - ∑ i, Γ ‖y i‖ := by rw [← Finset.sum_sub_distrib]
    rw [this, hTdef, sum_ncl cl (fun r => Γ (a r))]; linarith
  have eT : ∀ i, e i ≤ T := fun i =>
    le_trans (Finset.single_le_sum (fun j _ => e0 j) (Finset.mem_univ i)) esum
  refine ⟨⟨fun i => ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · -- the chord: s_i − a_r ≤ d_r u⁰_i
    have hch := chord_le_on hΓc (memA (cl i)) (memV (cl i)) (hlt _) (hY.mem_lo i) (hY.mem_hi i)
    have hG : 0 < Γ (a (cl i)) - Γ (v (cl i)) := by linarith [hΓr (cl i)]
    have hva : 0 < v (cl i) - a (cl i) := by linarith [hlt (cl i)]
    rw [hd, div_le_div_iff₀ (by positivity) hT]
    have key : (‖y i‖ - a (cl i)) * (Γ (a (cl i)) - Γ (v (cl i))) ≤
        e i * (v (cl i) - a (cl i)) := by
      have h2 : (Γ (v (cl i)) - Γ (a (cl i))) * ((‖y i‖ - a (cl i)) / (v (cl i) - a (cl i))) *
          (v (cl i) - a (cl i))
          = (Γ (v (cl i)) - Γ (a (cl i))) * (‖y i‖ - a (cl i)) := by field_simp
      simp only [he]; nlinarith
    -- `(s − a)T ≤ e d`, after multiplying out
    calc (‖y i‖ - a (cl i)) * T = (‖y i‖ - a (cl i)) * (Γ (a (cl i)) - Γ (v (cl i))) * T / (Γ
        (a (cl i)) - Γ (v (cl i))) := by
          field_simp [hG.ne']
      _ ≤ e i * (v (cl i) - a (cl i)) * T / (Γ (a (cl i)) - Γ (v (cl i))) := by
          apply div_le_div_of_nonneg_right _ hG.le
          exact mul_le_mul_of_nonneg_right key hT.le
      _ = (Γ (a (cl i)) - Γ ‖y i‖) *
          ((v (cl i) - a (cl i)) * T / (Γ (a (cl i)) - Γ (v (cl i)))) := by
          simp only [he]; ring
  · refine le_trans (le_min ?_ ?_) (hh (cl i))
    · rw [div_le_one hT]; exact eT i
    · exact div_le_div_of_nonneg_right (e1 i) hT.le
  · rw [← Finset.sum_div, div_le_one hT]; exact esum
  · intro i p₀ hp₀ hps
    apply div_le_div_of_nonneg_right _ hT.le
    have := hΓa ⟨hp₀, le_trans hps (memS i).2⟩ (memS i) hps
    linarith

/-- **Lemma E.2 (c) (ii).** Suppose `ū_r ≥ min{1, (v_r − a_r)/d_r}` for all `r`, let `k` be one of
the points, `r = r_k`, and let `0 ≤ ℓ ≤ ū_r`. If
`L_ℓ = max{ℓ, (s_k − a_r)/d_r} + Σ_{i ≠ k} (s_i − a_{r_i})/d_{r_i} ≤ 1`, take for the `u⁰_i` the
summands of `L_ℓ`. This gives `u⁰_k ≥ ℓ`. -/
theorem lem_bent_c_ii (y : ι → E4) (cl : ι → κ) (a v d h : κ → ℝ) (hY : Classes y cl a v)
    (hd : ∀ r, 0 < d r) (hh : ∀ r, min 1 ((v r - a r) / d r) ≤ h r) (k : ι) (ℓ : ℝ) (hℓ0 : 0 ≤ ℓ)
    (hℓ : ℓ ≤ h (cl k))
    (hL : max ℓ ((‖y k‖ - a (cl k)) / d (cl k)) + ∑ i ∈ univ.erase k,
        (‖y i‖ - a (cl i)) / d (cl i) ≤ 1) :
    U0 y cl a d h (fun i => if i = k then max ℓ ((‖y k‖ - a (cl k)) / d (cl k))
      else (‖y i‖ - a (cl i)) / d (cl i)) ∧
    ℓ ≤ (if k = k then max ℓ ((‖y k‖ - a (cl k)) / d (cl k)) else (‖y k‖ - a (cl k)) / d
        (cl k)) := by
  set t : ι → ℝ := fun i => (‖y i‖ - a (cl i)) / d (cl i) with ht
  have t0 : ∀ i, 0 ≤ t i := fun i => div_nonneg (by linarith [hY.mem_lo i]) (hd _).le
  have tsum : ∑ i, t i ≤ 1 := by
    rw [← Finset.add_sum_erase univ t (mem_univ k)]
    have : t k ≤ max ℓ (t k) := le_max_right _ _
    simp only [ht] at this hL ⊢; linarith
  have th : ∀ i, t i ≤ h (cl i) := fun i =>
    le_trans (le_min (le_one_of_sum t t0 tsum i)
      (div_le_div_of_nonneg_right (by linarith [hY.mem_hi i]) (hd _).le)) (hh _)
  refine ⟨⟨fun i => ?_, ?_⟩, by simp⟩
  · by_cases hik : i = k
    · subst hik; simp only [if_true]
      exact ⟨le_max_right _ _, max_le hℓ (th i)⟩
    · simp only [hik, if_false]; exact ⟨le_rfl, th i⟩
  · rw [← Finset.add_sum_erase univ _ (mem_univ k)]
    simp only [if_true]
    rw [Finset.sum_congr rfl (fun i hi => if_neg (ne_of_mem_erase hi))]
    exact hL

end D4Packing.Cases
