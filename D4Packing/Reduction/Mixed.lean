/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Reduction.Three

/-!
# Proposition 3.7

Proposition 3.7 (`prop_mixed`) from its certificates, as proved in Appendix B. `three_point` adds
the form (B.2), the two-point form of the proof of Lemma 3.4 and identities (B.3) and (B.4), and
with the one-point, pair and triple tests gives (B.6); `raise_to_level` raises the norms towards
`R` until `Σ g = 24`; `mixed_a` and `mixed_b` are parts (a) and (b). In the tests the weight
`μ_h`, the number `δ_h` and the constant `W` are written `Mw h`, `τ h` and `Mtot`.
-/

namespace D4Packing.Reduction

open Real Finset D4Packing.PackingBounds

/-! ## Separation under an increase of norms -/

/-- For a pair `hu, kv` at distance at least `1`, written `2hk⟨u, v⟩ ≤ h² + k² − 1`, with `h ≥ 1`,
`1 ≤ k` and `k² ≤ 2`, the distance stays at least `1` when `h` increases to `R'`, as in the proof
of Proposition 3.7, where `∂_h|hu − kv|² = 2h − 2k⟨u, v⟩ ≥ (h² + 1 − k²)/h > 0`. -/
theorem sep_raise {h k c R' : ℝ} (hh : 1 ≤ h) (hR : h ≤ R') (_hk : 1 ≤ k) (hk2 : k ^ 2 ≤ 2)
    (hs : 2 * h * k * c ≤ h ^ 2 + k ^ 2 - 1) : 2 * R' * k * c ≤ R' ^ 2 + k ^ 2 - 1 := by
  have hR1 : 1 ≤ R' := hh.trans hR
  have hRh : 1 ≤ R' * h := by nlinarith
  have key : 0 ≤ (R' - h) * (R' * h - k ^ 2 + 1) := mul_nonneg (by linarith) (by linarith)
  have h1 := mul_le_mul_of_nonneg_left hs (by linarith : (0 : ℝ) ≤ R')
  have h2 : h * (2 * R' * k * c) ≤ h * (R' ^ 2 + k ^ 2 - 1) := by nlinarith
  exact le_of_mul_le_mul_left h2 (by linarith)

/-- The bound on cosines, by which the cosines of three points lie in the domain
`[−1, 1 − 1/(2R²)]` of the triple test. -/
theorem cos_top {ι : Type} {R : ℝ} {h : ι → ℝ} {x : ι → E4} (cfg : Config R h x) (hR : R ≤ 1.32)
    {i j : ι} (hij : i ≠ j) : inner ℝ (x i) (x j) ≤ 1 - 1 / (2 * R ^ 2) := by
  have hR1 : 1 ≤ R := (cfg.lo i).trans (cfg.hi i)
  have hj2 : h j ^ 2 ≤ 2 := by nlinarith [cfg.lo j, cfg.hi j]
  have hR2 : R ^ 2 ≤ 2 := by nlinarith
  have a1 := sep_raise (cfg.lo i) (cfg.hi i) (cfg.lo j) hj2 (cfg.sep i j hij)
  have a2 := sep_raise (c := inner ℝ (x i) (x j)) (cfg.lo j) (cfg.hi j) hR1 hR2 (by linarith)
  have e : 1 - 1 / (2 * R ^ 2) = (2 * R ^ 2 - 1) / (2 * R ^ 2) := by
    field_simp
  rw [e, le_div_iff₀ (by positivity)]
  nlinarith

/-- The Gram determinant `1 + 2xyz − x² − y² − z²` of three unit vectors is nonnegative. -/
theorem gram3 (a b d : E4) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hd : ‖d‖ = 1) :
    0 ≤ 1 + 2 * inner ℝ a b * inner ℝ a d * inner ℝ b d - inner ℝ a b ^ 2 - inner ℝ a d ^ 2
      - inner ℝ b d ^ 2 := by
  have key : ∀ α β γ : ℝ, 0 ≤ α ^ 2 + β ^ 2 + γ ^ 2 + 2 * α * β * inner ℝ a b
      + 2 * α * γ * inner ℝ a d + 2 * β * γ * inner ℝ b d := by
    intro α β γ
    have h := real_inner_self_nonneg (x := α • a + β • b + γ • d)
    have haa : inner ℝ a a = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, ha]; norm_num
    have hbb : inner ℝ b b = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hb]; norm_num
    have hdd : inner ℝ d d = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hd]; norm_num
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial,
      haa, hbb, hdd, real_inner_comm a b, real_inner_comm a d, real_inner_comm b d] at h
    nlinarith [h]
  set x := inner ℝ a b with hx
  set y := inner ℝ a d with hy
  set z := inner ℝ b d with hz
  have e : 1 + 2 * x * y * z - x ^ 2 - y ^ 2 - z ^ 2 = (1 - x ^ 2) * (1 - z ^ 2) - (y
      - x * z) ^ 2 := by ring
  have hD : 0 ≤ 1 - x ^ 2 := by nlinarith [key 1 (-x) 0]
  have hmul : 0 ≤ (1 - x ^ 2) * (1 + 2 * x * y * z - x ^ 2 - y ^ 2 - z ^ 2) := by
    nlinarith [key (x * z - y) (x * y - z) (1 - x ^ 2)]
  rcases hD.lt_or_eq with hpos | hzero
  · by_contra hc
    push Not at hc
    nlinarith [mul_neg_of_pos_of_neg hpos hc]
  · have hw : y - x * z = 0 := by
      by_contra hw
      have h1 := key (-(1 / (y - x * z))) (x / (y - x * z)) 1
      have h2 : (-(1 / (y - x * z))) ^ 2 + (x / (y - x * z)) ^ 2 + 1 ^ 2
          + 2 * (-(1 / (y - x * z))) * (x / (y - x * z)) * x + 2 * (-(1 / (y - x * z))) * 1 * y
          + 2 * (x / (y - x * z)) * 1 * z = (1 - x ^ 2) / (y - x * z) ^ 2 - 1 := by
        field_simp
        ring
      rw [h2, ← hzero] at h1
      norm_num at h1
    rw [e, ← hzero, hw]
    norm_num

/-! ## The three tests give the bound -/

/-- The bound (B.6) of the proof of Proposition 3.7: the one-point, pair and triple tests give
`Σ_i g(h_i) ≤ c + Σ_i β_{l(i)} + εn(n − 1)`, with `l(i) = 0` for inner and `l(i) = 1` for outer
points, for a configuration with `Σ_i μ_{h_i} = W` and `Σ_i δ_{h_i} = L`. -/
theorem three_point (hposA : PosAHyp) (hposB : PosBHyp) (hcon : ContractStmt) {X : RadialData}
    {T : TripleData} {Hf S F Q Mw τ : ℝ → ℝ} {ξ : ℝ → Fin T.e → ℝ} {R n Mtot L ε β0 β1 : ℝ}
    (hR : R ≤ 1.32) (hT : MixedTests X T Hf S F Q Mw τ ξ R n Mtot L ε β0 β1)
    (hMw : ∀ h, 1 ≤ h → h ≤ R → 0 ≤ Mw h)
    {ι : Type} [Fintype ι] (h : ι → ℝ) (x : ι → E4) (cfg : Config R h x)
    (hn : (Fintype.card ι : ℝ) = n) (hM : ∑ i, Mw (h i) = Mtot) (hL : ∑ i, τ (h i) = L) :
    ∑ i, g (h i) ≤ X.c + ∑ i, (if h i ≤ r_w then β0 else β1) + ε * (n * (n - 1)) := by
  classical
  have hm : ∀ i, 0 ≤ Mw (h i) := fun i => hMw _ (cfg.lo i) (cfg.hi i)
  have htri : ∀ i j l, i ≠ j → i ≠ l → j ≠ l →
      T.C (cs x i j) (cs x i l) (cs x j l) + T.C (cs x i j) (cs x j l) (cs x i l)
        + T.C (cs x i l) (cs x j l) (cs x i j) ≤ S (cs x i j) + S (cs x i l) + S (cs x j l) := by
    intro i j l hij hil hjl
    exact hT.triple _ _ _ (inner_ge_neg_one (cfg.unit i) (cfg.unit j)) (cos_top cfg hR hij)
      (inner_ge_neg_one (cfg.unit i) (cfg.unit l)) (cos_top cfg hR hil)
      (inner_ge_neg_one (cfg.unit j) (cfg.unit l)) (cos_top cfg hR hjl)
      (gram3 _ _ _ (cfg.unit i) (cfg.unit j) (cfg.unit l))
  have h3 := three_core hposB T hT.psdT x cfg.unit (fun i => Mw (h i)) hm (fun i => ξ (h i)) S htri
  beta_reduce at h3
  rw [hM] at h3
  have hc := radial_core hposA hcon X hT.psdX hR Hf hT.Hnonneg h x cfg
    (fun i j => mixedExtra T S F Q Mw τ ξ Mtot (h i) (h j) (inner ℝ (x i) (x j))) ε
    (fun i j hij => hT.pair (h i) (h j) _ (cfg.lo i) (cfg.hi i) (cfg.lo j) (cfg.hi j)
      (inner_ge_neg_one (cfg.unit i) (cfg.unit j)) (cfg.cos_le hij))
  rw [hn] at hc
  have hsplit : offd (fun i j => mixedExtra T S F Q Mw τ ξ Mtot (h i) (h j) (inner ℝ (x i) (x j)))
      = offd (fun i j => Mw (h i) * Mw (h j) * ((Mw (h i) + Mw (h j)) / 2 *
          T.C (cs x i j) (cs x i j) 1
          + bil T.Jstar0 (ξ (h i) + ξ (h j)) (T.V 0 (cs x i j))
          + (Mtot - Mw (h i) - Mw (h j)) * S (cs x i j)))
        + offd (fun i j =>
            (F (τ (h i)) + F (τ (h j)) + τ (h i) * Q (τ (h j)) + τ (h j) * Q (τ (h i))) / 2) := by
    rw [← offd_add]
    exact offd_congr fun i j _ => rfl
  have hFQ : offd (fun i j =>
        (F (τ (h i)) + F (τ (h j)) + τ (h i) * Q (τ (h j)) + τ (h j) * Q (τ (h i))) / 2)
      = (n - 1) * ∑ i, F (τ (h i)) + (L * ∑ i, Q (τ (h i)) - ∑ i, τ (h i) * Q (τ (h i))) := by
    have a0 : offd (fun i j =>
          (F (τ (h i)) + F (τ (h j)) + τ (h i) * Q (τ (h j)) + τ (h j) * Q (τ (h i))) / 2)
        = offd (fun i j => F (τ (h i)) * 1 + τ (h i) * Q (τ (h j))) := by
      rw [offd_symm2 (fun i j => F (τ (h i)) * 1 + τ (h i) * Q (τ (h j)))]
      exact offd_congr fun i j _ => by ring
    have a1 := offd_mul (fun i => F (τ (h i))) (fun _ => (1 : ℝ))
    have a2 := offd_mul (fun i => τ (h i)) (fun i => Q (τ (h i)))
    rw [a0, offd_add, a1, a2, hL]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hn]
    ring
  have hpt : ∀ i, mixedOne X T Hf F Q Mw τ ξ n L (h i) ≤ (if h i ≤ r_w then β0 else β1) := by
    intro i
    have := hT.one (h i) (cfg.lo i) (cfg.hi i)
    split_ifs with hi
    · exact this.1 hi
    · exact this.2 (le_of_lt (not_le.mp hi))
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ (univ : Finset ι)) => hpt i)
  have hexp : ∑ i, mixedOne X T Hf F Q Mw τ ξ n L (h i)
      = ∑ i, Mw (h i) * bil T.Jstar (ξ (h i)) (ξ (h i)) + ∑ i, onePt X Hf (h i) + ∑ i, g (h i)
        - (n - 1) * ∑ i, F (τ (h i)) - (L * ∑ i, Q (τ (h i)) - ∑ i, τ (h i) * Q (τ (h i))) := by
    simp only [mixedOne, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, sub_mul]
  rw [hexp] at hs
  rw [hsplit, hFQ] at hc
  linarith

/-! ## The continuity step -/

theorem g_eq {h : ℝ} (hh : h ≤ 1.32) : g h = ((33 - 25 * h) / 8) ^ 2 := by
  unfold g G
  rw [max_eq_left (by linarith)]
  ring

theorem g_nonneg (h : ℝ) : 0 ≤ g h := by unfold g G; positivity

theorem g_continuous : Continuous g := by
  unfold g G
  exact Continuous.pow (Continuous.div_const (Continuous.max (by fun_prop) continuous_const) _) 2

/-- If `Σ g ≥ 24` and `n·g(R) < 24`, the norms can be increased towards `R`, keeping separation,
until `Σ g = 24`, as in the proof of Proposition 3.7 (following [HST10, Theorem 1]). -/
theorem raise_to_level {ι : Type} [Fintype ι] {R : ℝ} (hR : R ≤ 1.32) {h : ι → ℝ} {x : ι → E4}
    (cfg : Config R h x) (hlow : (Fintype.card ι : ℝ) * g R < 24) (hhigh : 24 ≤ ∑ i, g (h i)) :
    ∃ h' : ι → ℝ, Config R h' x ∧ (∀ i, h i ≤ h' i) ∧ ∑ i, g (h' i) = 24 := by
  set f : ℝ → ℝ := fun s => ∑ i, g (h i + s * (R - h i)) with hf
  have hcont : ContinuousOn f (Set.Icc 0 1) := by
    refine Continuous.continuousOn ?_
    refine continuous_finsetSum _ fun i _ => ?_
    exact g_continuous.comp (continuous_const.add (continuous_id.mul continuous_const))
  have h0 : f 0 = ∑ i, g (h i) := by simp [hf]
  have h1 : f 1 = (Fintype.card ι : ℝ) * g R := by simp [hf]
  have hmem : (24 : ℝ) ∈ Set.Icc (f 1) (f 0) := ⟨by rw [h1]; exact hlow.le, by rw [h0]; exact hhigh⟩
  obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc' zero_le_one hcont hmem
  have hge : ∀ i, h i ≤ h i + s * (R - h i) := fun i => by
    nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr (cfg.hi i))]
  have hle : ∀ i, h i + s * (R - h i) ≤ R := fun i => by
    nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr (cfg.hi i))]
  have hsq : ∀ r : ℝ, 1 ≤ r → r ≤ R → r ^ 2 ≤ 2 := fun r h1 h2 => by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1.32 - r) (by linarith : (0 : ℝ) ≤ r + 1.32)]
  refine ⟨fun i => h i + s * (R - h i), ⟨cfg.unit, fun i => (cfg.lo i).trans (hge i), hle, ?_⟩,
      hge, hfs⟩
  intro i j hij
  have a1 := sep_raise (cfg.lo i) (hge i) (cfg.lo j) (hsq _ (cfg.lo j) (cfg.hi j)) (cfg.sep i j hij)
  have a2 := sep_raise (c := inner ℝ (x i) (x j)) (cfg.lo j) (hge j) ((cfg.lo i).trans (hge i))
    (hsq _ ((cfg.lo i).trans (hge i)) (hle i)) (by linarith)
  linarith

/-! ## Proposition 3.7 -/

/-- **Proposition 3.7 (a).** Let `𝒵` be a set of points `z` with norms `h = |z|` in `[1, R]` and
mutual distances at least `1`. If `|𝒵|` and `R` are as in a row of the first table, `(25, 1.021)`,
`(26, 1.070)` or `(27, 1.100)`, then `Σ g < 24`. (Proved from the certificates `MixedACheck`, with
Lemma 4.1 and Lemma 3.3 taken as hypotheses.) -/
theorem mixed_a (hposA : PosAHyp) (hposB : PosBHyp) (hcon : ContractStmt) (hchk : MixedACheck) :
    ∀ (k : ℕ) (R : ℝ), (k, R) ∈ ([(25, 1.021), (26, 1.070), (27, 1.100)] : List (ℕ × ℝ)) →
      ∀ Z : Finset E4, Z.card = k → (∀ z ∈ Z, 1 ≤ ‖z‖ ∧
          ‖z‖ ≤ R) → SepSet 1 Z → ∑ z ∈ Z, g ‖z‖ < 24 := by
  intro k R hkR Z hcard hZ hsep
  obtain ⟨X, H, S, F, Q, β, d, Jstar, Jstar0, Jb, hT, hb⟩ := hchk k R hkR
  have hR : R ≤ 1.32 ∧ (k : ℝ) * g R < 24 := by
    simp only [List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at hkR
    rcases hkR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> refine ⟨by norm_num, ?_⟩ <;>
      (rw [g_eq (by norm_num)]; norm_num)
  by_contra hc
  push Not at hc
  have cfg := Config.of_finset Z R hZ hsep
  rw [← Finset.sum_coe_sort Z (fun z => g ‖z‖)] at hc
  have hn : (Fintype.card Z : ℝ) = k := by rw [Fintype.card_coe, hcard]
  obtain ⟨h', cfg', hge, heq⟩ := raise_to_level hR.1 cfg (by rw [hn]; exact hR.2) hc
  have hL : ∑ i, tauf R (h' i) = Lf k R := by
    unfold tauf Lf
    rw [← Finset.sum_div, Finset.sum_sub_distrib, heq]
    simp [hcard]
  have h := three_point hposA hposB hcon hR.1 hT (fun _ _ _ => zero_le_one) h' _ cfg' hn
    (by simp [hcard]) hL
  have e : ∑ i : Z, (if h' i ≤ r_w then β else β) = k * β := by simp [hcard]
  rw [e, heq] at h
  linarith

/-- **Proposition 3.7 (b).** Let `𝒵` be a set of points `z` with norms `h = |z|` in `[1, R]` and
mutual distances at least `1`. If `|𝒵|`, `n₀` and `R` are as in a row of the second table,
`(28, 19, 1.32)`, `(29, 19, 1.32)`, `(30, 20, 1.32)`, `(31, 20, 1.32)` or `(32, 21, 1.32)`, and at
most `n₀` points of `𝒵` are inner, then `Σ g < 24`. (Here `n₀` is `a` and inner means
`|z| ≤ r_w`; proved from the certificates `MixedBCheck`, with Lemma 4.1 and Lemma 3.3 taken as
hypotheses.) -/
theorem mixed_b (hposA : PosAHyp) (hposB : PosBHyp) (hcon : ContractStmt) (hchk : MixedBCheck) :
    ∀ (k a : ℕ) (R : ℝ),
      (k, a, R) ∈ ([(28, 19, 1.32), (29, 19, 1.32), (30, 20, 1.32),
          (31, 20, 1.32), (32, 21, 1.32)] :
        List (ℕ × ℕ × ℝ)) →
      ∀ Z : Finset E4, Z.card = k → (∀ z ∈ Z, 1 ≤ ‖z‖ ∧ ‖z‖ ≤ R) → SepSet 1 Z →
        (Z.filter (fun z => ‖z‖ ≤ r_w)).card ≤ a → ∑ z ∈ Z, g ‖z‖ < 24 := by
  intro k a R hkR Z hcard hZ hsep hinner
  obtain ⟨X, H, S, F, Q, β0, β1, d, Jstar, Jstar0, Jb, hT, hβ, hb⟩ := hchk k a R hkR
  have hR : R ≤ 1.32 ∧ (k : ℝ) * g R < 24 := by
    simp only [List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at hkR
    rcases hkR with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl,
        rfl, rfl⟩ <;>
      refine ⟨by norm_num, ?_⟩ <;> (rw [g_eq (by norm_num)]; norm_num)
  by_contra hc
  push Not at hc
  have cfg := Config.of_finset Z R hZ hsep
  rw [← Finset.sum_coe_sort Z (fun z => g ‖z‖)] at hc
  have hn : (Fintype.card Z : ℝ) = k := by rw [Fintype.card_coe, hcard]
  obtain ⟨h', cfg', hge, heq⟩ := raise_to_level hR.1 cfg (by rw [hn]; exact hR.2) hc
  have hL : ∑ i, tauf R (h' i) = Lf k R := by
    unfold tauf Lf
    rw [← Finset.sum_div, Finset.sum_sub_distrib, heq]
    simp [hcard]
  have h := three_point hposA hposB hcon hR.1 hT (fun h _ _ => g_nonneg h) h' _ cfg' hn heq hL
  -- raising the norms makes no point inner
  have hmono : ∑ i : Z, (if h' i ≤ r_w then β0 else β1)
      ≤ ∑ i : Z, (if ‖(i : E4)‖ ≤ r_w then β0 else β1) := by
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h1 : h' i ≤ r_w
    · rw [ifpos h1, ifpos ((hge i).trans h1)]
    · rw [ifneg h1]
      split_ifs
      · exact hβ
      · exact le_refl _
  rw [sum_inner_outer] at hmono
  have hcount := card_inner_add_outer Z
  rw [hcard] at hcount
  have hN : ((Z.filter (fun z => ‖z‖ ≤ r_w)).card : ℝ) ≤ a := by exact_mod_cast hinner
  rw [heq] at h
  have e1 := mul_le_mul_of_nonneg_right hN (sub_nonneg.mpr hβ)
  have e2 : ((Z.filter (fun z => r_w < ‖z‖)).card : ℝ) * β1
      = ((k : ℝ) - ((Z.filter (fun z => ‖z‖ ≤ r_w)).card : ℝ)) * β1 := by
    rw [← hcount]
    ring
  nlinarith

/-- **Proposition 3.7** (`PropMixed`), from the certificates of its parts (a) and (b), with
Lemma 4.1 and Lemma 3.3 taken as hypotheses. -/
theorem prop_mixed (hposA : PosAHyp) (hposB : PosBHyp) (hcon : ContractStmt)
    (hb : MixedACheck) (hc : MixedBCheck) : PropMixed :=
  ⟨mixed_a hposA hposB hcon hb, mixed_b hposA hposB hcon hc⟩

end D4Packing.Reduction
