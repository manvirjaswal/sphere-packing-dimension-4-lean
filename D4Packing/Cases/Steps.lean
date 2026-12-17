/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Cases.Common

/-!
# Lemma 6.3: marks from fixed steps

The points sorted into classes with windows as in Section 4.2 (`Classes`), the conclusion of Lemma
4.2 as a proposition (`ChordConcl`), and Lemma 6.3 (`lem_steps`): with steps `d_r` fixed in advance,
`L ≤ 1` gives the conclusion of Lemma 4.2 with `κ(v'_r, v'_s)` in place of `κ(v_r, v_s)`. The mark
bounds `ū_r` of the paper are `h r` here.
-/

namespace D4Packing.Cases

open D4Packing.PackingBounds Real Finset
open scoped InnerProductSpace

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The points `y_i` sorted into classes `r_i` with windows `[a_r, v_r]` as in Section 4.2 (the
conditions `n_r ≥ 1` and `K₁(a_r) > K₁(v_r)` or `a_r = v_r` of Section 4.2 are not needed here and
are left out). -/
structure Classes (y : ι → E4) (cl : ι → κ) (a v : κ → ℝ) : Prop where
  /-- Mutual distances at least `2`. -/
  sep : ∀ i j, i ≠ j → 2 ≤ dist (y i) (y j)
  /-- `a_r ≥ 2`. -/
  win_lo : ∀ r, 2 ≤ a r
  /-- `a_r ≤ v_r`. -/
  win_le : ∀ r, a r ≤ v r
  /-- `v_r ≤ 2.64`. -/
  win_hi : ∀ r, v r ≤ 2.64
  /-- `s_i ≥ a_{r_i}`. -/
  mem_lo : ∀ i, a (cl i) ≤ ‖y i‖
  /-- `s_i ≤ v_{r_i}`. -/
  mem_hi : ∀ i, ‖y i‖ ≤ v (cl i)

/-- The coefficient `w_rs = (d_r/(2a_s))(1 + (4 − a_s²)/(a_r v_r))` of Section 4.2. -/
noncomputable def wcap (a v d : κ → ℝ) (r s : κ) : ℝ :=
    d r / (2 * a s) * (1 + (4 - a s ^ 2) / (a r * v r))

/-- The conclusion of Lemma 4.2 for windows `[a_r, v_r]` (in the cap `κ(v_r, v_s)`), steps `d_r`,
mark bounds `ū_r` (`h r`) and coefficients `w_rs`: there are numbers `u_i` with `0 ≤ u_i ≤ ū_{r_i}`
and `Σ u_i = 1` such that `s_i ≤ a_r + d_r u_i` and
`x_ij ≤ min{κ(v_r, v_s), κ(a_r, a_s) + w_rs u_i + w_sr u_j, 1 − 2/2.64²}` for all `i ≠ j`, with
`r = r_i` and `s = r_j`. -/
def ChordConcl (y : ι → E4) (cl : ι → κ) (a v d h : κ → ℝ) (w : κ → κ → ℝ) : Prop :=
  ∃ u : ι → ℝ, (∀ i, 0 ≤ u i ∧ u i ≤ h (cl i)) ∧ ∑ i, u i = 1 ∧
    ∀ i j, i ≠ j → ‖y i‖ ≤ a (cl i) + d (cl i) * u i ∧
      xc y i j ≤ min (kap (v (cl i)) (v (cl j)))
        (min (kap (a (cl i)) (a (cl j)) + w (cl i) (cl j) * u i + w (cl j) (cl i) * u j)
            (1 - 2 / 2.64 ^ 2))

/-- The affine cap of (4.2) from the steps: for `y ∈ [a_r, v_r]` and `z ∈ [a_s, v_s]` with
`y − a_r ≤ d_r u` and `z − a_s ≤ d_s u'`, `κ(y, z) ≤ κ(a_r, a_s) + w_rs u + w_sr u'`. -/
theorem kap_le_affine {ar vr as vs dr ds y z u u' : ℝ} (har : 2 ≤ ar) (has : 2 ≤ as)
    (hvr : vr ≤ 2.64)
    (hvs : vs ≤ 2.64) (hy1 : ar ≤ y) (hy2 : y ≤ vr) (hz1 : as ≤ z) (hz2 : z ≤ vs)
    (_hdr : 0 ≤ dr) (_hds : 0 ≤ ds) (hu : y - ar ≤ dr * u) (hu' : z - as ≤ ds * u') :
    kap y z ≤ kap ar as + dr / (2 * as) * (1 + (4 - as ^ 2) / (ar * vr)) * u
      + ds / (2 * ar) * (1 + (4 - ar ^ 2) / (as * vs)) * u' := by
  -- one variable: `κ(y, zz) − κ(a, zz) ≤ (y − a)(1 + (4 − c²)/(av))/(2c)` for `a ≤ y ≤ v`,
  -- `c ≤ zz ≤ 2.64`
  have step : ∀ a v c yy zz : ℝ, 2 ≤ a → 2 ≤ c → a ≤ yy → yy ≤ v → c ≤ zz → zz ≤ 2.64 →
      kap yy zz - kap a zz ≤ (yy - a) * ((1 + (4 - c ^ 2) / (a * v)) / (2 * c)) := by
    intro a v c yy zz ha hc hay hyv hczz hzz
    have ha0 : 0 < a := by linarith
    have hy0 : 0 < yy := by linarith
    have hc0 : 0 < c := by linarith
    have hz0 : 0 < zz := by linarith
    have hv0 : 0 < v := by linarith
    rw [kap_sub a yy zz ha0.ne' hy0.ne' hz0.ne']
    have hb := bracket_pos ha (le_trans ha hay) hzz hz0.le
    -- the bracket at `(zz, a, yy)` is at most the bracket at `(c, a, v)`
    have hb1 : (4 - zz ^ 2) / (a * yy) ≤ (4 - c ^ 2) / (a * v) := by
      have h4 : 4 - zz ^ 2 ≤ 4 - c ^ 2 := by nlinarith
      have h4' : 4 - zz ^ 2 ≤ 0 := by nlinarith
      calc (4 - zz ^ 2) / (a * yy) ≤ (4 - zz ^ 2) / (a * v) :=
            by rw [div_le_div_iff₀ (by positivity) (by positivity)]
               exact mul_le_mul_of_nonpos_left (by nlinarith) h4'
        _ ≤ (4 - c ^ 2) / (a * v) := div_le_div_of_nonneg_right h4 (by positivity)
    have hdiv : 1 / (2 * zz) ≤ 1 / (2 * c) := one_div_le_one_div_of_le (by positivity) (by linarith)
    have hya : 0 ≤ yy - a := by linarith
    calc (yy - a) / (2 * zz) * (1 + (4 - zz ^ 2) / (a * yy))
        = (yy - a) * (1 / (2 * zz)) * (1 + (4 - zz ^ 2) / (a * yy)) := by ring
      _ ≤ (yy - a) * (1 / (2 * c)) * (1 + (4 - c ^ 2) / (a * v)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hdiv hya) (by linarith) hb.le
          exact mul_nonneg hya (by positivity)
      _ = (yy - a) * ((1 + (4 - c ^ 2) / (a * v)) / (2 * c)) := by ring
  have e1 := step ar vr as y z har has hy1 hy2 hz1 (le_trans hz2 hvs)
  have e2 := step as vs ar z ar has har hz1 hz2 le_rfl (by linarith)
  rw [kap_symm z ar, kap_symm as ar] at e2
  have p1 : 0 ≤ (1 + (4 - as ^ 2) / (ar * vr)) / (2 * as) :=
    div_nonneg (bracket_pos har (by linarith) (by linarith) (by linarith)).le (by linarith)
  have p2 : 0 ≤ (1 + (4 - ar ^ 2) / (as * vs)) / (2 * ar) :=
    div_nonneg (bracket_pos has (by linarith) (by linarith) (by linarith)).le (by linarith)
  have m1 := mul_le_mul_of_nonneg_right hu p1
  have m2 := mul_le_mul_of_nonneg_right hu' p2
  have q1 : dr / (2 * as) * (1 + (4 - as ^ 2) / (ar * vr)) * u
      = dr * u * ((1 + (4 - as ^ 2) / (ar * vr)) / (2 * as)) := by ring
  have q2 : ds / (2 * ar) * (1 + (4 - ar ^ 2) / (as * vs)) * u'
      = ds * u' * ((1 + (4 - ar ^ 2) / (as * vs)) / (2 * ar)) := by ring
  rw [q1, q2]
  linarith

omit [DecidableEq ι] in
/-- **Lemma 6.3.** Let the points of `Y` be sorted into classes with windows `[a_r, v_r]` as in
Section 4.2, let `d_r > 0`, let `ū_r ∈ [min{1, (v_r − a_r)/d_r}, 1]`, put
`v'_r = min{v_r, a_r + d_r}`, and form `w_rs` as in Section 4.2 with these `d_r` and with `v'_r` in
place of `v_r`. If
`Σ_r n_r ū_r ≥ 1` and `L = Σ_i (s_i − a_{r_i})/d_{r_i} ≤ 1`, then the conclusion of Lemma 4.2 holds,
with `κ(v'_r, v'_s)` in place of `κ(v_r, v_s)`. (The conclusion is `ChordConcl`, whose first
inequality is stated for the points of a pair `i ≠ j`.) -/
theorem lem_steps (y : ι → E4) (cl : ι → κ) (a v : κ → ℝ) (hY : Classes y cl a v) (d : κ → ℝ)
    (hd : ∀ r, 0 < d r) (ub : κ → ℝ) (hub : ∀ r, min 1 ((v r - a r) / d r) ≤ ub r ∧ ub r ≤ 1)
    (hn : 1 ≤ ∑ r, (ncl cl r : ℝ) * ub r)
    (hL : ∑ i, (‖y i‖ - a (cl i)) / d (cl i) ≤ 1) :
    ChordConcl y cl a (fun r => min (v r) (a r + d r)) d ub
      (wcap a (fun r => min (v r) (a r + d r)) d) := by
  set t : ι → ℝ := fun i => (‖y i‖ - a (cl i)) / d (cl i) with ht
  have t0 : ∀ i, 0 ≤ t i := fun i => div_nonneg (by linarith [hY.mem_lo i]) (hd _).le
  have t1 : ∀ i, t i ≤ 1 := le_one_of_sum t t0 hL
  have tH : ∀ i, t i ≤ (v (cl i) - a (cl i)) / d (cl i) := fun i =>
    div_le_div_of_nonneg_right (by linarith [hY.mem_hi i]) (hd _).le
  have th : ∀ i, t i ≤ ub (cl i) := fun i => le_trans (le_min (t1 i) (tH i)) (hub (cl i)).1
  -- `s_i = a_r + d_r t_i` and `s_i ≤ a_r + d_r`
  have hs_eq : ∀ i, ‖y i‖ = a (cl i) + d (cl i) * t i := fun i => by
    rw [ht]; field_simp [(hd (cl i)).ne']; ring
  have hsv' : ∀ i, ‖y i‖ ≤ min (v (cl i)) (a (cl i) + d (cl i)) := fun i => by
    refine le_min (hY.mem_hi i) ?_
    rw [hs_eq i]; nlinarith [t1 i, hd (cl i)]
  rw [sum_ncl cl ub] at hn
  obtain ⟨u, hu, hsum⟩ := raise t (fun i => ub (cl i)) th hL hn
  refine ⟨u, fun i => ⟨le_trans (t0 i) (hu i).1, (hu i).2⟩, hsum, ?_⟩
  intro i j hij
  have hsu : ∀ k, ‖y k‖ ≤ a (cl k) + d (cl k) * u k := fun k => by
    rw [hs_eq k]; nlinarith [(hu k).1, hd (cl k)]
  have hi2 : 2 ≤ ‖y i‖ := le_trans (hY.win_lo _) (hY.mem_lo i)
  have hj2 : 2 ≤ ‖y j‖ := le_trans (hY.win_lo _) (hY.mem_lo j)
  have hk := xc_le_kap hi2 hj2 (hY.sep i j hij)
  have hv'2 : ∀ r, 2 ≤ min (v r) (a r + d r) := fun r =>
    le_min (le_trans (hY.win_lo r) (hY.win_le r)) (by linarith [hY.win_lo r, hd r])
  have hv'h : ∀ r, min (v r) (a r + d r) ≤ 2.64 := fun r => le_trans (min_le_left _ _) (hY.win_hi r)
  refine ⟨hsu i, le_min ?_ (le_min ?_ ?_)⟩
  · exact le_trans hk (kap_mono hi2 (hsv' i) (hv'h _) hj2 (hsv' j) (hv'h _))
  · refine le_trans hk ?_
    have := kap_le_affine (ar := a (cl i)) (vr := min (v (cl i)) (a (cl i) + d (cl i)))
      (as := a (cl j)) (vs := min (v (cl j)) (a (cl j) + d (cl j))) (dr := d (cl i))
          (ds := d (cl j))
      (hY.win_lo _) (hY.win_lo _) (hv'h _) (hv'h _) (hY.mem_lo i) (hsv' i) (hY.mem_lo j) (hsv' j)
      (hd _).le (hd _).le (u := u i) (u' := u j) (by linarith [hsu i]) (by linarith [hsu j])
    simpa only [wcap] using this
  · exact le_trans hk (kap_le_top hi2 (le_trans (hY.mem_hi i) (hY.win_hi _)) hj2
      (le_trans (hY.mem_hi j) (hY.win_hi _)))

end D4Packing.Cases
