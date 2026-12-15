/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Counts.Defs

/-!
# The pair (32,24) from Lemma 4.2 and a certificate

The pair `(32,24)` of the second row of Table 1 (the case `n = 32`, `N = 24` of Theorem 6.12) is
closed as in the proof of Proposition 6.1: class `0` holds the `24` inner points, with window
`[2, 2.11525]`, class `1` the `8` outer points, with window `[2.115246, 2.572730]`, and `σ = 0`.
`count_of_excludes` proves the count `Count3224` from two hypotheses: the parameters satisfy the
conditions of Lemma 4.2 (`ChordParams`), and the system (𝒮) with the affine caps
`β_rs(u, v) = b_rs + w_rs u + w_sr v` and `𝒰 = {0 ≤ u_i ≤ ū_{r_i}, Σ u_i = 1}` has no solution
(`Excludes`). The inequalities on `κ` here (`kap_le`) also serve `Marked/Chord.lean`.
-/

namespace D4Packing.TwoClassCount

open D4Packing.PackingBounds Real Finset
open scoped InnerProductSpace

/-- The statement of Theorem 6.12 for the pair `(32,24)`: `32` points of `ℝ⁴` with norms in `[2, ζ)`
and mutual distances at least `2`, `24` of them of norm at most `ρ`, have `Σ K₁ < 24`. -/
def Count3224 : Prop :=
  ∀ y : Fin 32 → E4, Monotone (fun i => ‖y i‖) →
    (∀ i, 2 ≤ ‖y i‖ ∧ ‖y i‖ < ζ) → Sep 2 y →
    (univ.filter (fun i => ‖y i‖ ≤ ρ)).card = 24 → ∑ i, K1 ‖y i‖ < 24

/-- The mark bounds `ū_r` (`h`) and the coefficients `b_rs`, `w_rs` of the affine caps of a
certificate with two classes. -/
structure Params where
  h : Fin 2 → ℝ
  b : Fin 2 → Fin 2 → ℝ
  w : Fin 2 → Fin 2 → ℝ

/-- The class of a point: the `24` points of least norm are of class `0`. -/
def cls (i : Fin 32) : Fin 2 := if (i : ℕ) < 24 then 0 else 1

/-- The affine cap `β_rs(u, v) = b_rs + w_rs u + w_sr v`. -/
def capβ (P : Params) (r s : Fin 2) (u v : ℝ) : ℝ := P.b r s + P.w r s * u + P.w s r * v

/-- A solution of the system (𝒮) of Section 4.3 with these caps and
`𝒰 = {0 ≤ u_i ≤ ū_{r_i}, Σ u_i = 1}`, for `24` points of class `0` and `8` of class `1`. -/
def SolS (P : Params) (x : Fin 32 → E4) (u : Fin 32 → ℝ) : Prop :=
  (∀ i, ‖x i‖ = 1) ∧ (∀ i, 0 ≤ u i ∧ u i ≤ P.h (cls i)) ∧ ∑ i, u i = 1 ∧
    ∀ i j, i ≠ j → inner ℝ (x i) (x j) ≤ capβ P (cls i) (cls j) (u i) (u j)

/-- The system (𝒮) with these caps has no solution. -/
def Excludes (P : Params) : Prop := ∀ x u, ¬ SolS P x u

/-! ## The quantities of Lemma 4.2 for the classes of (32,24) -/

/-- The lower ends `a_0 = 2` and `a_1 = 2.115246` of the windows. -/
noncomputable def winA : Fin 2 → ℝ := ![2, 2.115246]
/-- The upper ends `v_0 = 2.11525` and `v_1 = 2.57273` of the windows. -/
noncomputable def winV : Fin 2 → ℝ := ![2.11525, 2.57273]
/-- The numbers `n_0 = 24` and `n_1 = 8` of points of the classes. -/
noncomputable def cnt : Fin 2 → ℝ := ![24, 8]

@[simp] theorem winA0 : winA 0 = 2 := rfl
@[simp] theorem winA1 : winA 1 = 2.115246 := rfl
@[simp] theorem winV0 : winV 0 = 2.11525 := rfl
@[simp] theorem winV1 : winV 1 = 2.57273 := rfl
@[simp] theorem cnt0 : cnt 0 = 24 := rfl
@[simp] theorem cnt1 : cnt 1 = 8 := rfl
theorem cls_lt {i : Fin 32} (h : (i : ℕ) < 24) : cls i = 0 := by simp [cls, h]
theorem cls_ge {i : Fin 32} (h : ¬ (i : ℕ) < 24) : cls i = 1 := by simp [cls, h]

/-- `T = Σ_r n_r K₁(a_r) − 24 + σ`, with `σ = 0`. -/
noncomputable def Tc : ℝ := 24 * K1 2 + 8 * K1 2.115246 - 24
/-- `A_r = (K₁(a_r) − K₁(v_r))/T`. -/
noncomputable def Ac (r : Fin 2) : ℝ := (K1 (winA r) - K1 (winV r)) / Tc
/-- `d_r = (v_r − a_r)/A_r`. -/
noncomputable def dc (r : Fin 2) : ℝ := (winV r - winA r) / Ac r
/-- `κ(y, z) = (y² + z² − 4)/(2yz)`, as in (4.1). -/
noncomputable def kap (y z : ℝ) : ℝ := (y ^ 2 + z ^ 2 - 4) / (2 * y * z)

/-- The conditions of Lemma 4.2 on the parameters: `T > 0`, `A_r > 0`, `ū_r ≥ min{1, A_r}`,
`Σ_r n_r ū_r ≥ 1`, and affine caps at least those of (4.2): `b_rs ≥ κ(a_r, a_s)` and
`w_rs ≥ d_r (1 + (4 − a_s²)/(a_r v_r))/(2a_s)`. -/
def ChordParams (P : Params) : Prop :=
  0 < Tc ∧ (∀ r, 0 < Ac r) ∧ (∀ r, min 1 (Ac r) ≤ P.h r) ∧ 1 ≤ ∑ r, cnt r * P.h r ∧
    (∀ r s, kap (winA r) (winA s) ≤ P.b r s) ∧
    (∀ r s, dc r * (1 + (4 - winA s ^ 2) / (winA r * winV r)) / (2 * winA s) ≤ P.w r s)

/-! ## Two inequalities -/

/-- A convex function lies below its chord (the step of the proof of Lemma 4.2). -/
theorem chord_le {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 2) f) {a v s : ℝ} (ha : 2 ≤ a) (hav : a < v)
    (has : a ≤ s) (hsv : s ≤ v) : f s ≤ f a + (f v - f a) * ((s - a) / (v - a)) := by
  have hva : 0 < v - a := by linarith
  set t := (s - a) / (v - a) with ht
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hva.le
  have ht1 : t ≤ 1 := by rw [ht, div_le_one hva]; linarith
  have hs : (1 - t) • a + t • v = s := by
    simp only [smul_eq_mul]; rw [ht]; field_simp; ring
  have key := hf.2 (Set.mem_Ici.2 ha) (Set.mem_Ici.2 (by linarith : (2:ℝ) ≤ v))
    (by linarith : (0:ℝ) ≤ 1 - t) ht0 (by ring)
  rw [hs] at key
  simp only [smul_eq_mul] at key
  linarith

theorem kap_sub (a y z : ℝ) (ha : a ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    kap y z - kap a z = (y - a) / (2 * z) * (1 + (4 - z ^ 2) / (a * y)) := by
  unfold kap; field_simp; ring

theorem kap_symm (y z : ℝ) : kap y z = kap z y := by unfold kap; ring_nf

/-- The bound in the proof of Lemma 4.2: `κ(y, z) ≤ κ(a_r, a_s) + (y − a_r) c_rs + (z − a_s) c_sr`
for `y, z` in the windows, with `c_rs = (1 + (4 − a_s²)/(a_r v_r))/(2a_s)`. -/
theorem kap_le {ar vr as vs y z : ℝ} (har : 2 ≤ ar) (has : 2 ≤ as) (hy1 : ar ≤ y) (hy2 : y ≤ vr)
    (hz1 : as ≤ z) (hz2 : z ≤ vs)
    (hp1 : 0 ≤ 1 + (4 - as ^ 2) / (ar * vr)) (hp2 : 0 ≤ 1 + (4 - ar ^ 2) / (as * vs)) :
    kap y z ≤ kap ar as + (y - ar) * ((1 + (4 - as ^ 2) / (ar * vr)) / (2 * as))
      + (z - as) * ((1 + (4 - ar ^ 2) / (as * vs)) / (2 * ar)) := by
  have har0 : 0 < ar := by linarith
  have has0 : 0 < as := by linarith
  have hy0 : 0 < y := by linarith
  have hz0 : 0 < z := by linarith
  -- one variable at a time; the general step
  have step : ∀ a v c w : ℝ, 2 ≤ a → 2 ≤ c → a ≤ w → w ≤ v → c ≤ c →
      ∀ zz : ℝ, c ≤ zz → 0 ≤ 1 + (4 - c ^ 2) / (a * v) →
      (w - a) / (2 * zz) * (1 + (4 - zz ^ 2) / (a * w)) ≤
          (w - a) * ((1 + (4 - c ^ 2) / (a * v)) / (2 * c)) := by
    intro a v c w ha hc haw hwv _ zz hczz hp
    have ha0 : 0 < a := by linarith
    have hc0 : 0 < c := by linarith
    have hw0 : 0 < w := by linarith
    have hzz0 : 0 < zz := by linarith
    have hwa : 0 ≤ w - a := by linarith
    -- the bracket at `(w, zz)` is at most the bracket at `(v, c)`
    have hB : 1 + (4 - zz ^ 2) / (a * w) ≤ 1 + (4 - c ^ 2) / (a * v) := by
      have h1 : (4 - zz ^ 2) / (a * w) ≤ (4 - c ^ 2) / (a * w) := by
        rw [div_le_div_iff₀ (mul_pos ha0 hw0) (mul_pos ha0 hw0)]
        apply mul_le_mul_of_nonneg_right _ (mul_pos ha0 hw0).le; nlinarith
      have h2 : (4 - c ^ 2) / (a * w) ≤ (4 - c ^ 2) / (a * v) := by
        rw [div_le_div_iff₀ (mul_pos ha0 hw0) (by nlinarith)]
        have : 4 - c ^ 2 ≤ 0 := by nlinarith
        have : a * w ≤ a * v := by nlinarith
        nlinarith
      linarith
    rcases le_or_gt (1 + (4 - zz ^ 2) / (a * w)) 0 with hneg | hpos
    · have : (w - a) / (2 * zz) * (1 + (4 - zz ^ 2) / (a * w)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (div_nonneg hwa (by linarith)) hneg
      have : 0 ≤ (w - a) * ((1 + (4 - c ^ 2) / (a * v)) / (2 * c)) :=
        mul_nonneg hwa (div_nonneg hp (by linarith))
      linarith
    · rw [div_mul_eq_mul_div, mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ hwa
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
  have e1 := kap_sub ar y z har0.ne' hy0.ne' hz0.ne'
  have e2 := kap_sub as z ar has0.ne' hz0.ne' har0.ne'
  rw [kap_symm z ar, kap_symm as ar] at e2
  have s1 := step ar vr as y har has hy1 hy2 le_rfl z hz1 hp1
  have s2 := step as vs ar z has har hz1 hz2 le_rfl ar le_rfl hp2
  linarith

/-! ## Numbers -/

theorem rho_bounds : 2.115246 < ρ ∧ ρ < 2.11525 := by
  unfold ρ
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-! ## Lemma 4.2 and the configuration of Section 6 -/

/-- The count of the pair `(32,24)` from `ChordParams` and `Excludes`, through Lemma 4.2 and the
passage from the configuration of Section 6 to the two classes. -/
theorem count_of_excludes (P' : Params) (hP : ChordParams P') (hS : Excludes P') : Count3224 := by
  obtain ⟨hT, hA, hh, hsum, hb, hw⟩ := hP
  intro y hmono hnorm hsep hcard
  by_contra hcon
  push Not at hcon
  set s : Fin 32 → ℝ := fun i => ‖y i‖ with hs_def
  -- the inner points are the first 24
  have hinner : ∀ i : Fin 32, s i ≤ ρ ↔ (i : ℕ) < 24 := by
    intro i
    set S := univ.filter (fun i : Fin 32 => ‖y i‖ ≤ ρ) with hS_def
    constructor
    · intro hi
      by_contra hge
      push Not at hge
      have hsub : Finset.Iic i ⊆ S := by
        intro j hj
        rw [Finset.mem_Iic] at hj
        rw [hS_def, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, le_trans (hmono hj) hi⟩
      have := Finset.card_le_card hsub
      rw [Fin.card_Iic, hcard] at this
      omega
    · intro hi
      by_contra hgt
      have hsub : S ⊆ Finset.Iio i := by
        intro j hj
        rw [hS_def, Finset.mem_filter] at hj
        rw [Finset.mem_Iio]
        by_contra hji
        push Not at hji
        exact hgt (le_trans (hmono hji) hj.2)
      have := Finset.card_le_card hsub
      rw [Fin.card_Iio, hcard] at this
      omega
  obtain ⟨hρ1, hρ2⟩ := rho_bounds
  -- every norm lies in the window of its class
  have hwin : ∀ i, winA (cls i) ≤ s i ∧ s i ≤ winV (cls i) := by
    intro i
    by_cases hi : (i : ℕ) < 24
    · have h1 := (hinner i).2 hi
      rw [cls_lt hi, winA0, winV0]
      exact ⟨(hnorm i).1, by linarith⟩
    · have h1 : ¬ s i ≤ ρ := fun h => hi ((hinner i).1 h)
      push Not at h1
      rw [cls_ge hi, winA1, winV1]
      exact ⟨by linarith, by linarith [(hnorm i).2, ζ_bounds.2]⟩
  -- the losses `e_i = K₁(a_{r_i}) − K₁(s_i)`
  set e : Fin 32 → ℝ := fun i => K1 (winA (cls i)) - K1 (s i) with he_def
  have hA2 : ∀ r, 2 ≤ winA r := by
    intro r; fin_cases r <;> simp [winA] <;> norm_num
  have hAV : ∀ r, winA r < winV r := by
    intro r; fin_cases r <;> simp [winA, winV] <;> norm_num
  have he0 : ∀ i, 0 ≤ e i := by
    intro i
    have := K1_antitoneOn (Set.mem_Ici.2 (hA2 (cls i)))
        (Set.mem_Ici.2 (le_trans (hA2 _) (hwin i).1)) (hwin i).1
    simp only [he_def]; linarith
  have heA : ∀ i, e i ≤ Ac (cls i) * Tc := by
    intro i
    have := K1_antitoneOn (Set.mem_Ici.2 (le_trans (hA2 _) (hwin i).1))
      (Set.mem_Ici.2 (le_trans (hA2 _) (le_trans (hwin i).1 (hwin i).2))) (hwin i).2
    simp only [he_def, Ac]; rw [div_mul_cancel₀ _ hT.ne']; linarith
  -- the chord: `s_i − a_r ≤ d_r e_i/T`
  have hchord : ∀ i, s i - winA (cls i) ≤ dc (cls i) * (e i / Tc) := by
    intro i
    have hc := chord_le K1_convexOn (hA2 (cls i)) (hAV (cls i)) (hwin i).1 (hwin i).2
    have hAr := hA (cls i)
    have hva : 0 < winV (cls i) - winA (cls i) := by linarith [hAV (cls i)]
    have hAdef : K1 (winA (cls i)) - K1 (winV (cls i)) = Ac (cls i) * Tc := by
      simp only [Ac]; rw [div_mul_cancel₀ _ hT.ne']
    have hprod : (K1 (winV (cls i)) - K1 (winA (cls i))) *
        ((s i - winA (cls i)) / (winV (cls i) - winA (cls i)))
        = -(Ac (cls i) * Tc * ((s i - winA (cls i)) / (winV (cls i) - winA (cls i)))) := by
      rw [show K1 (winV (cls i)) - K1 (winA (cls i)) = -(Ac (cls i) * Tc) by linarith]; ring
    have hge : Ac (cls i) * Tc * ((s i - winA (cls i)) / (winV (cls i) - winA (cls i))) ≤ e i := by
      simp only [he_def]; linarith
    have key : dc (cls i) * (e i / Tc) - (s i - winA (cls i))
        = (winV (cls i) - winA (cls i)) / (Ac (cls i) * Tc)
          * (e i - Ac (cls i) * Tc * ((s i - winA (cls i)) / (winV (cls i) - winA (cls i)))) := by
      simp only [dc]; field_simp
    have : 0 ≤ dc (cls i) * (e i / Tc) - (s i - winA (cls i)) := by
      rw [key]; exact mul_nonneg (div_nonneg hva.le (mul_pos hAr hT).le) (by linarith)
    linarith
  -- the sum of the losses is at most T
  have hsplit : ∀ f : Fin 2 → ℝ, ∑ i : Fin 32, f (cls i) = 24 * f 0 + 8 * f 1 := by
    intro f
    simp only [cls, Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num
    ring
  have hE : ∑ i, e i ≤ Tc := by
    simp only [he_def, Finset.sum_sub_distrib]
    rw [hsplit (fun r => K1 (winA r))]
    simp only [Tc, winA0, winA1]
    have : 24 ≤ ∑ i, K1 (s i) := hcon
    linarith
  have hE0 : 0 ≤ ∑ i, e i := Finset.sum_nonneg (fun i _ => he0 i)
  -- `e_i/T ≤ ū_r`
  have heh : ∀ i, e i / Tc ≤ P'.h (cls i) := by
    intro i
    rcases le_or_gt (Ac (cls i)) 1 with h1 | h1
    · have := hh (cls i); rw [min_eq_right h1] at this
      rw [div_le_iff₀ hT]; nlinarith [heA i]
    · have := hh (cls i); rw [min_eq_left h1.le] at this
      have hei : e i ≤ ∑ j, e j := Finset.single_le_sum (fun j _ => he0 j) (Finset.mem_univ i)
      rw [div_le_iff₀ hT]; nlinarith
  -- raise the numbers `e_i/T` within `[e_i/T, ū_{r_i}]` until they add up to `1`
  set H : ℝ := ∑ i, P'.h (cls i) with hH_def
  have hH1 : 1 ≤ H := by
    rw [hH_def, hsplit P'.h]
    have := hsum
    simp only [Fin.sum_univ_two, cnt0, cnt1] at this
    linarith
  set E : ℝ := (∑ i, e i) / Tc with hE_def
  have hE1 : E ≤ 1 := by rw [hE_def, div_le_one hT]; exact hE
  have hEH : E ≤ H := le_trans hE1 hH1
  set lam : ℝ := if H - E = 0 then 0 else (1 - E) / (H - E) with hlam
  set u : Fin 32 → ℝ := fun i => e i / Tc + lam * (P'.h (cls i) - e i / Tc) with hu_def
  have hlam0 : 0 ≤ lam := by
    rw [hlam]; split_ifs with h
    · exact le_rfl
    · exact div_nonneg (by linarith) (by linarith)
  have hlam1 : lam ≤ 1 := by
    rw [hlam]; split_ifs with h
    · norm_num
    · rw [div_le_one (lt_of_le_of_ne (by linarith) (Ne.symm h))]; linarith
  have hsumu : ∑ i, u i = 1 := by
    simp only [hu_def, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
        ← Finset.sum_div]
    rw [← hH_def, ← hE_def]
    rw [hlam]; split_ifs with h
    · have : E = H := by linarith
      have : E = 1 := le_antisymm hE1 (this ▸ hH1)
      simp [this]
    · field_simp; ring
  have hu0 : ∀ i, e i / Tc ≤ u i := by
    intro i; simp only [hu_def]
    have := heh i; nlinarith
  have huh : ∀ i, u i ≤ P'.h (cls i) := by
    intro i; simp only [hu_def]
    have := heh i; nlinarith
  -- the directions
  have hs0 : ∀ i, 0 < s i := fun i => by linarith [(hnorm i).1]
  set x : Fin 32 → E4 := fun i => (s i)⁻¹ • y i with hx_def
  have hxunit : ∀ i, ‖x i‖ = 1 := by
    intro i
    simp only [hx_def, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (hs0 i)]
    exact inv_mul_cancel₀ (hs0 i).ne'
  -- the caps
  have hcap : ∀ i j, i ≠ j → inner ℝ (x i) (x j) ≤ capβ P' (cls i) (cls j) (u i) (u j) := by
    intro i j hij
    have hd : 2 ≤ dist (y i) (y j) := hsep i j hij
    rw [dist_eq_norm] at hd
    have hsq : ‖y i - y j‖ ^ 2 = s i ^ 2 + s j ^ 2 - 2 * inner ℝ (y i) (y j) := by
      rw [@norm_sub_sq_real]; ring
    have hinn : inner ℝ (x i) (x j) = inner ℝ (y i) (y j) / (s i * s j) := by
      simp only [hx_def, real_inner_smul_left, real_inner_smul_right]
      field_simp
    have hk : inner ℝ (x i) (x j) ≤ kap (s i) (s j) := by
      rw [hinn, kap, div_le_div_iff₀ (mul_pos (hs0 i) (hs0 j))
        (by have := hs0 i; have := hs0 j; nlinarith)]
      have h4 : 4 ≤ ‖y i - y j‖ ^ 2 := by nlinarith
      have h2 : 2 * inner ℝ (y i) (y j) ≤ s i ^ 2 + s j ^ 2 - 4 := by linarith
      nlinarith [mul_le_mul_of_nonneg_right h2 (mul_pos (hs0 i) (hs0 j)).le]
    have hp : ∀ r t : Fin 2, 0 ≤ 1 + (4 - winA t ^ 2) / (winA r * winV r) := by
      intro r t; fin_cases r <;> fin_cases t <;> simp [winA, winV] <;> norm_num
    have hkl := kap_le (hA2 (cls i)) (hA2 (cls j)) (hwin i).1 (hwin i).2 (hwin j).1 (hwin j).2
      (hp (cls i) (cls j)) (hp (cls j) (cls i))
    have hci := hchord i
    have hcj := hchord j
    have hwi := hw (cls i) (cls j)
    have hwj := hw (cls j) (cls i)
    have hbi := hb (cls i) (cls j)
    have hq1 : 0 ≤ (1 + (4 - winA (cls j) ^ 2) / (winA (cls i) * winV (cls i))) /
        (2 * winA (cls j)) :=
      div_nonneg (hp _ _) (by linarith [hA2 (cls j)])
    have hq2 : 0 ≤ (1 + (4 - winA (cls i) ^ 2) / (winA (cls j) * winV (cls j))) /
        (2 * winA (cls i)) :=
      div_nonneg (hp _ _) (by linarith [hA2 (cls i)])
    have hd1 : 0 ≤ dc (cls i) := div_nonneg (by linarith [hAV (cls i)]) (hA (cls i)).le
    have hd2 : 0 ≤ dc (cls j) := div_nonneg (by linarith [hAV (cls j)]) (hA (cls j)).le
    have hui := hu0 i
    have huj := hu0 j
    have he0i := he0 i
    have he0j := he0 j
    -- `(s_i − a_r) c_rs ≤ d_r u_i c_rs ≤ w_rs u_i`
    have t1 : (s i - winA (cls i)) *
        ((1 + (4 - winA (cls j) ^ 2) / (winA (cls i) * winV (cls i))) / (2 * winA (cls j)))
        ≤ P'.w (cls i) (cls j) * u i := by
      have a1 : s i - winA (cls i) ≤ dc (cls i) * u i :=
          le_trans hci (mul_le_mul_of_nonneg_left hui hd1)
      have a2 : 0 ≤ u i := le_trans (div_nonneg he0i hT.le) hui
      calc (s i - winA (cls i)) * ((1 + (4 - winA (cls j) ^ 2) / (winA (cls i) * winV (cls i))) /
          (2 * winA (cls j)))
          ≤ dc (cls i) * u i *
              ((1 + (4 - winA (cls j) ^ 2) / (winA (cls i) * winV (cls i))) / (2 * winA (cls j))) :=
            mul_le_mul_of_nonneg_right a1 hq1
        _ = (dc (cls i) * (1 + (4 - winA (cls j) ^ 2) / (winA (cls i) * winV (cls i))) /
            (2 * winA (cls j))) * u i := by
            ring
        _ ≤ P'.w (cls i) (cls j) * u i := mul_le_mul_of_nonneg_right hwi a2
    have t2 : (s j - winA (cls j)) *
        ((1 + (4 - winA (cls i) ^ 2) / (winA (cls j) * winV (cls j))) / (2 * winA (cls i)))
        ≤ P'.w (cls j) (cls i) * u j := by
      have a1 : s j - winA (cls j) ≤ dc (cls j) * u j :=
          le_trans hcj (mul_le_mul_of_nonneg_left huj hd2)
      have a2 : 0 ≤ u j := le_trans (div_nonneg he0j hT.le) huj
      calc (s j - winA (cls j)) * ((1 + (4 - winA (cls i) ^ 2) / (winA (cls j) * winV (cls j))) /
          (2 * winA (cls i)))
          ≤ dc (cls j) * u j *
              ((1 + (4 - winA (cls i) ^ 2) / (winA (cls j) * winV (cls j))) / (2 * winA (cls i))) :=
            mul_le_mul_of_nonneg_right a1 hq2
        _ = (dc (cls j) * (1 + (4 - winA (cls i) ^ 2) / (winA (cls j) * winV (cls j))) /
            (2 * winA (cls i))) * u j := by
            ring
        _ ≤ P'.w (cls j) (cls i) * u j := mul_le_mul_of_nonneg_right hwj a2
    simp only [capβ]
    linarith
  -- a solution of (𝒮), against `Excludes`
  apply hS x u
  refine ⟨hxunit, fun i => ⟨le_trans (div_nonneg (he0 i) hT.le) (hu0 i), huh i⟩, hsumu, hcap⟩

end D4Packing.TwoClassCount
