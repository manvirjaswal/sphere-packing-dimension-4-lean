/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.IntegralTestColumn
import D4Packing.StatementDefs
import D4Packing.Flags.Scalar.IntegralTest

/-!
# The integral test with subdivision is sound

If `boxesC` accepts a tensor `U` on a box in `(ξ, B)`, then `∫₀¹ U(η(ω), ξ, B) dω ≥ 0` at every
point `(ξ, B)` of the box and for every continuous `η` with `0 ≤ η(ω) ≤ 1 − ϑω²`,
`ϑ = Bξ/(2+B+2Bξ)` (`boxesC_sound`). This is the integral test of Appendix A.5: on a box that
passes, each pair of Bernstein indices in `(ξ, B)` passes at `ϑ₀` (`col_bound`), and `ϑ ≥ ϑ₀` on the
box as `ϑ` is increasing in both variables; a box that fails is halved by de Casteljau's algorithm,
alternately in `B` and in `ξ`.
-/

namespace D4Packing.Scalar.Dep

open Finset intervalIntegral

/-! ## de Casteljau halves -/

theorem length_halfL (v : List ℤ) (n : ℕ) (hv : v.length = n + 1) : (halfL v).length = n + 1 := by
  simp [halfL, hv]

theorem bv_halfL (n : ℕ) (v : List ℤ) (hv : v.length = n + 1) (s : ℝ) :
    bv n (halfL v) s = 2 ^ n * bv n v (s / 2) := by
  set f : ℕ → ℕ → ℝ := fun i m => 2 ^ (n - (i + m)) * ((n - i).choose m : ℝ) * (coef v i :
      ℝ) * bb n (i + m) s with hf
  have hcoef : ∀ j ∈ range (n + 1), (coef (halfL v) j :
      ℝ) * bb n j s = ∑ i ∈ range (j + 1), f i (j - i) := by
    intro j hj
    have hj' : j < n + 1 := by simpa using hj
    have : coef (halfL v) j = ∑ i ∈ range (j + 1), 2 ^ (n - j) * ((n - i).choose
        (j - i) : ℤ) * coef v i := by
      unfold halfL
      simp only [hv, Nat.add_sub_cancel]
      rw [coef_map_range _ hj', lsum_range]
      simp only [bin_choose]
    rw [this]; push_cast; rw [sum_mul]
    apply sum_congr rfl; intro i hi
    simp only [mem_range] at hi
    simp only [hf]; rw [show i + (j - i) = j by omega]
  unfold bv
  rw [sum_congr rfl hcoef, sum_range_diag_flip (n + 1) f, mul_sum]
  apply sum_congr rfl; intro i hi
  simp only [mem_range] at hi
  have hb := add_pow s (2 * (1 - s)) (n - i)
  have e2 : (2 : ℝ) ^ n * bb n i (s / 2) = s ^ i * (s + 2 * (1 - s)) ^ (n - i) := by
    unfold bb
    have : (2 : ℝ) ^ n = 2 ^ i * 2 ^ (n - i) := by rw [← pow_add]; congr 1; omega
    rw [this, show s + 2 * (1 - s) = 2 * (1 - s / 2) by ring, mul_pow 2 (1 - s / 2), div_pow]
    field_simp
  rw [show (2 : ℝ) ^ n * ((coef v i : ℝ) * bb n i (s / 2)) = (coef v i : ℝ) *
      (2 ^ n * bb n i (s / 2)) by ring, e2, hb,
    mul_sum, mul_sum, show n + 1 - i = n - i + 1 by omega]
  apply sum_congr rfl; intro m hm
  simp only [mem_range] at hm
  simp only [hf, bb]
  rw [show n - (i + m) = n - i - m by omega, pow_add, mul_pow]; ring

theorem bv_reverse (n : ℕ) (v : List ℤ) (hv : v.length = n + 1) (s :
    ℝ) : bv n v.reverse s = bv n v (1 - s) := by
  unfold bv
  rw [← sum_range_reflect]
  apply sum_congr rfl; intro i hi
  simp only [mem_range] at hi
  have e : coef v.reverse (n + 1 - 1 - i) = coef v i := by
    unfold coef
    rw [List.getD_eq_getElem _ _
        (by rw [List.length_reverse]; omega), List.getD_eq_getElem _ _ (by omega),
      List.getElem_reverse]
    congr 1; omega
  rw [e]; unfold bb
  rw [show n + 1 - 1 - i = n - i by omega, show n - (n - i) = i by omega]; ring

/-- The half of a coefficient list chosen by `splitT`. -/
def halfS (side : Bool) (v : List ℤ) : List ℤ := (if side then halfR else halfL) v

/-- `0` for the lower half, `1` for the upper half. -/
noncomputable def sd (side : Bool) : ℝ := if side then 1 else 0

theorem length_halfS (side : Bool) (v : List ℤ) (n : ℕ) (hv :
    v.length = n + 1) : (halfS side v).length = n + 1 := by
  cases side
  · exact length_halfL v n hv
  · show (halfL v.reverse).reverse.length = n + 1
    rw [List.length_reverse]; exact length_halfL _ n (by simpa using hv)

theorem bv_halfS (side : Bool) (n : ℕ) (v : List ℤ) (hv : v.length = n + 1) (s : ℝ) :
    bv n (halfS side v) s = 2 ^ n * bv n v ((s + sd side) / 2) := by
  cases side
  · show bv n (halfL v) s = _
    rw [bv_halfL n v hv]; simp [sd]
  · show bv n (halfL v.reverse).reverse s = _
    have hr : v.reverse.length = n + 1 := by simpa using hv
    rw [bv_reverse n _ (length_halfL _ n hr), bv_halfL n _ hr, bv_reverse n v hv]
    simp only [sd, ite_true]
    congr 2; ring

/-! ## `split` on a row -/

/-- The entries `k(r+1), …, k(r+1) + r` of a row: the coefficients in `B` that multiply
`ξᵏ(1−ξ)ⁿ⁻ᵏ`. -/
def chunk (r : ℕ) (row : List ℤ) (k : ℕ) : List ℤ := (row.drop (k * (r + 1))).take (r + 1)

/-- The action of `splitT` on one row (`splitT_eq`). -/
def splR (n r : ℕ) (axis side : Bool) (row : List ℤ) : List ℤ :=
  (if axis then ((List.range (n + 1)).map (chunk r row)).map (halfS side)
    else transpose ((transpose ((List.range (n + 1)).map (chunk r row)) (r + 1)).map (halfS side))
        (n + 1)).flatten

theorem splitT_eq (U : Mat) (n r : ℕ) (axis side :
    Bool) : splitT U n r axis side = U.map (splR n r axis side) := rfl

theorem coef_chunk (r : ℕ) (row : List ℤ) (k : ℕ) {l : ℕ} (hl : l < r + 1) :
    coef (chunk r row k) l = coef row (k * (r + 1) + l) := by
  unfold chunk coef
  rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hl, List.getElem?_drop,
      List.getD_eq_getElem?_getD]

theorem length_chunk (n r : ℕ) (row : List ℤ) (hrow : row.length = (n + 1) *
    (r + 1)) (k : ℕ) (hk : k ≤ n) :
    (chunk r row k).length = r + 1 := by
  unfold chunk
  rw [List.length_take, List.length_drop, hrow]
  have : (k + 1) * (r + 1) ≤ (n + 1) * (r + 1) := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.succ_mul] at this
  omega

theorem rv_chunk (n r : ℕ) (row : List ℤ) (s t : ℝ) :
    rv n r row s t = ∑ k ∈ range (n + 1), bb n k s * bv r (chunk r row k) t := by
  unfold rv bv
  apply sum_congr rfl; intro k _
  rw [mul_sum]; apply sum_congr rfl; intro l hl
  rw [coef_chunk r row k (by simpa using hl)]; ring

theorem rv_col (n r : ℕ) (row : List ℤ) (s t : ℝ) : rv n r row s t = ∑ l ∈ range (r + 1), bb r l t *
    bv n (((List.range (n + 1)).map (chunk r row)).map fun c => coef c l) s := by
  unfold rv bv
  rw [sum_comm]
  apply sum_congr rfl; intro l hl
  rw [mul_sum]; apply sum_congr rfl; intro k hk
  rw [coef_col, getD_map_range _ (by simpa using hk), coef_chunk r row k (by simpa using hl)]; ring

theorem rv_split_B (n r : ℕ) (side : Bool) (row : List ℤ) (hrow : row.length = (n + 1) *
    (r + 1)) (s t : ℝ) :
    rv n r (splR n r true side row) s t = 2 ^ r * rv n r row s ((t + sd side) / 2) := by
  rw [rv_chunk n r row, mul_sum]
  unfold rv
  apply sum_congr rfl; intro k hk
  have hk' : k < n + 1 := by simpa using hk
  have hlen := length_chunk n r row hrow k (by omega)
  have : bb n k s * bv r (halfS side (chunk r row k)) t =
      2 ^ r * (bb n k s * bv r (chunk r row k) ((t + sd side) / 2)) := by
    rw [bv_halfS side r _ hlen]; ring
  rw [← this]
  unfold bv
  rw [mul_sum]; apply sum_congr rfl; intro l hl
  have hl' : l < r + 1 := by simpa using hl
  have e : coef (splR n r true side row) (k * (r + 1) + l) = coef (halfS side
      (chunk r row k)) l := by
    unfold splR
    rw [ite_eq_left rfl, coef_flatten (r + 1) hl' _ (by
      intro c hc
      simp only [List.mem_map, List.mem_range] at hc
      obtain ⟨_, ⟨j, hj, rfl⟩, rfl⟩ := hc
      exact length_halfS side _ r (length_chunk n r row hrow j
          (by omega))), getD_map_lt _ _ (by simpa using hk'),
      getD_map_range _ hk']
  rw [e]; ring

theorem rv_split_X (n r : ℕ) (side : Bool) (row : List ℤ) (s t : ℝ) :
    rv n r (splR n r false side row) s t = 2 ^ n * rv n r row ((s + sd side) / 2) t := by
  rw [rv_col n r row, mul_sum]
  unfold rv
  rw [sum_comm]
  apply sum_congr rfl; intro l hl
  have hl' : l < r + 1 := by simpa using hl
  set col := ((List.range (n + 1)).map (chunk r row)).map fun c => coef c l with hcol
  have hlen : col.length = n + 1 := by simp [hcol]
  have : bb r l t * bv n (halfS side col) s = 2 ^ n * (bb r l t * bv n col
      ((s + sd side) / 2)) := by
    rw [bv_halfS side n _ hlen]; ring
  rw [← this]
  unfold bv
  rw [mul_sum]; apply sum_congr rfl; intro k hk
  have hk' : k < n + 1 := by simpa using hk
  have e : coef (splR n r false side row) (k * (r + 1) + l) = coef (halfS side col) k := by
    unfold splR
    rw [ite_eq_right (by simp), coef_flatten (r + 1) hl' _ (by
      intro c hc
      unfold transpose at hc
      simp only [List.mem_map] at hc
      obtain ⟨j, _, rfl⟩ := hc
      simp), transpose_getD _ hk', coef_col, getD_map_lt _ _ (by simpa [transpose] using hl'),
      transpose_getD _ hl']
  rw [e]; ring

/-! ## `split` on a tensor -/

/-- Every row of `U` has length `(n+1)(r+1)`. -/
def sizeOK (n r : ℕ) (U : Mat) : Prop := ∀ row ∈ U, row.length = (n + 1) * (r + 1)

theorem row_mem {U : Mat} {i : ℕ} (hi : i < U.length) : U.getD i [] ∈ U := by
  rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi

theorem tv_split_B (N n r : ℕ) (side : Bool) (U : Mat) (hN : U.length = N + 1) (hU :
    sizeOK n r U) (e s t : ℝ) :
    tv N n r (splitT U n r true side) e s t = 2 ^ r * tv N n r U e s ((t + sd side) / 2) := by
  unfold tv
  rw [mul_sum]; apply sum_congr rfl; intro i hi
  have hi' : i < U.length := by rw [hN]; simpa using hi
  rw [splitT_eq, getD_map_lt _ _ hi', rv_split_B n r side _ (hU _ (row_mem hi'))]; ring

theorem tv_split_X (N n r : ℕ) (side : Bool) (U : Mat) (hN : U.length = N + 1) (e s t : ℝ) :
    tv N n r (splitT U n r false side) e s t = 2 ^ n * tv N n r U e ((s + sd side) / 2) t := by
  unfold tv
  rw [mul_sum]; apply sum_congr rfl; intro i hi
  have hi' : i < U.length := by rw [hN]; simpa using hi
  rw [splitT_eq, getD_map_lt _ _ hi', rv_split_X]; ring

/-- The value of a tensor as a sum over the pairs of Bernstein indices in `(ξ, B)`. -/
theorem tv_cols (N n r : ℕ) (U : Mat) (e s t : ℝ) : tv N n r U e s t =
    ∑ k ∈ range (n + 1), ∑ l ∈ range (r + 1), bb n k s * bb r l t *
      bv N (U.map fun row => coef row (k * (r + 1) + l)) e := by
  unfold tv rv bv
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro k _
  rw [sum_comm]
  apply sum_congr rfl; intro l _
  apply sum_congr rfl; intro i _
  rw [coef_col]; ring

/-! ## The test of one box -/

theorem fold_zero (f : ℕ → ℕ → Option ℕ) (Good : ℕ → Prop)
    (hf : ∀ j miss c, f j miss = some c → (c = miss ∧ Good j) ∨ c = miss + 1) : ∀ K : ℕ,
    (List.range K).foldl (fun acc j => acc.bind (f j)) (some 0) = some 0 → ∀ j < K, Good j
  | 0, _, j, hj => by omega
  | K + 1, h, j, hj => by
    rw [List.range_succ, List.foldl_append] at h
    simp only [List.foldl_cons, List.foldl_nil] at h
    obtain ⟨p, hp, hK⟩ := Option.bind_eq_some_iff.mp h
    rcases hf K p 0 hK with ⟨h0, hg⟩ | h0
    · rw [← h0] at hp
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h1 | h1
      · exact fold_zero f Good hf K hp j h1
      · rw [h1]; exact hg
    · omega

theorem boundC_some {m : List ℤ} {θ : ℚ} {v : ℤ} (h : boundC m θ = some v) : bound m θ = v := by
  unfold boundC at h
  split_ifs at h with h1
  exact Option.some.inj h

theorem missed_zero (U : Mat) (n r : ℕ) (x B dx dB : ℚ) (h : boxMissedC U n r x B dx dB = some 0) :
    ∀ j < (n + 1) * (r + 1), (U.map fun row => coef row j).all (0 ≤ ·) = true ∨
      0 ≤ bound (U.map fun row => coef row j) (thetaOf x B) := by
  unfold boxMissedC at h
  simp only at h
  refine fold_zero _ _ ?_ _ h
  intro j miss c hc
  by_cases ha : (U.map fun row => coef row j).all (0 ≤ ·) = true
  · rw [ite_eq_left ha] at hc
    exact Or.inl ⟨(Option.some.inj hc).symm, Or.inl ha⟩
  rw [ite_eq_right ha] at hc
  obtain ⟨v, hv, hc⟩ := Option.bind_eq_some_iff.mp hc
  by_cases hv0 : 0 ≤ v
  · rw [ite_eq_left hv0] at hc
    exact Or.inl ⟨(Option.some.inj hc).symm, Or.inr (by rw [boundC_some hv]; exact hv0)⟩
  rw [ite_eq_right hv0] at hc
  right
  split at hc
  · obtain ⟨w, _, hc⟩ := Option.bind_eq_some_iff.mp hc
    split_ifs at hc with hw
    exact (Option.some.inj hc).symm
  · exact (Option.some.inj hc).symm

/-! ## The boxes -/

/-- `ϑ = Bξ/(2+B+2Bξ)` of Appendix A.3, over the reals. -/
noncomputable def thR (x B : ℝ) : ℝ := B * x / (2 + B + 2 * B * x)

theorem thR_mono {x x' B B' : ℝ} (hx : 0 ≤ x) (hB : 0 ≤ B) (hxx : x ≤ x') (hBB :
    B ≤ B') : thR x B ≤ thR x' B' := by
  have hx' := hx.trans hxx
  have hB' := hB.trans hBB
  unfold thR
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : B * x ≤ B' * x' := mul_le_mul hBB hxx hx hB'
  have h2 : B * B' * x ≤ B * B' * x' := mul_le_mul_of_nonneg_left hxx (mul_nonneg hB hB')
  nlinarith

theorem thetaOf_cast (x B : ℚ) : ((thetaOf x B : ℚ) :
    ℝ) = thR x B := by unfold thetaOf thR; push_cast; rfl

theorem thetaOf_range {x B : ℚ} (hx : 0 ≤ x) (hB : 0 ≤ B) : 0 ≤ thetaOf x B ∧ thetaOf x B ≤ 1 := by
  unfold thetaOf
  have : 0 ≤ B * x := mul_nonneg hB hx
  constructor
  · apply div_nonneg this; nlinarith
  · rw [div_le_one (by nlinarith)]; nlinarith

/-- The integral test of Appendix A.5 is sound: if `boxesC` accepts `U` on the box with lower corner
`(x, B)` and sides `dx`, `dB`, then `∫₀¹ U(η(ω), ξ, B) dω ≥ 0` at each point of the box, for every
continuous `η` with `0 ≤ η(ω) ≤ 1 − ϑω²`. -/
theorem boxesC_sound (N n r : ℕ) : ∀ (fuel : ℕ) (U : Mat) (plen : ℕ) (x B dx dB : ℚ) (res : ℕ × ℕ),
    U.length = N + 1 → 0 ≤ x → 0 ≤ B → 0 ≤ dx → 0 ≤ dB →
    boxesC n r fuel U plen x B dx dB = some res →
    ∀ s t : ℝ, 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 → ∀ η : ℝ → ℝ, Continuous η →
      (∀ ω, 0 ≤ ω → ω ≤ 1 → 0 ≤ η ω ∧ η ω ≤ 1 - thR (x + s * dx) (B + t * dB) * ω ^ 2) →
      0 ≤ ∫ ω in (0 : ℝ)..1, tv N n r U (η ω) s t
  | 0, U, plen, x, B, dx, dB, res, _, _, _, _, _, h => by simp [boxesC] at h
  | fuel + 1, U, plen, x, B, dx, dB, res, hN, hx, hB, hdx, hdB, h => by
    intro s t hs0 hs1 ht0 ht1 η hc hη
    have hxR : (0 : ℝ) ≤ x := by exact_mod_cast hx
    have hBR : (0 : ℝ) ≤ B := by exact_mod_cast hB
    have hdxR : (0 : ℝ) ≤ dx := by exact_mod_cast hdx
    have hdBR : (0 : ℝ) ≤ dB := by exact_mod_cast hdB
    unfold boxesC at h
    by_cases hsz : (U.all fun row => row.length == (n + 1) * (r + 1)) = true
    swap
    · rw [ite_eq_left (by simpa using hsz)] at h; exact absurd h (by simp)
    rw [ite_eq_right (by simp [hsz])] at h
    have hU : sizeOK n r U := by
      intro row hrow
      rw [List.all_eq_true] at hsz
      simpa using hsz row hrow
    split at h
    · exact absurd h (by simp)
    · rename_i hm
      -- a box in which every pair of indices passes the integral test
      have hcol := missed_zero U n r x B dx dB hm
      obtain ⟨hθ0, hθ1⟩ := thetaOf_range hx hB
      simp_rw [tv_cols]
      rw [intervalIntegral.integral_finsetSum]
      · apply sum_nonneg; intro k hk
        rw [intervalIntegral.integral_finsetSum]
        · apply sum_nonneg; intro l hl
          simp only [mem_range] at hk hl
          rw [intervalIntegral.integral_const_mul]
          apply mul_nonneg (mul_nonneg (bb_nonneg n k hs0 hs1) (bb_nonneg r l ht0 ht1))
          have hj : k * (r + 1) + l < (n + 1) * (r + 1) := by nlinarith
          have hth : ((thetaOf x B : ℚ) : ℝ) ≤ thR (x + s * dx) (B + t * dB) := by
            rw [thetaOf_cast]
            exact thR_mono hxR hBR (le_add_of_nonneg_right (mul_nonneg hs0 hdxR))
              (le_add_of_nonneg_right (mul_nonneg ht0 hdBR))
          have hη' : ∀ ω, 0 ≤ ω → ω ≤ 1 → 0 ≤ η ω ∧ η ω ≤ 1 - ((thetaOf x B : ℚ) : ℝ) * ω ^ 2 := by
            intro ω h0 h1
            refine ⟨(hη ω h0 h1).1, (hη ω h0 h1).2.trans ?_⟩
            have := mul_le_mul_of_nonneg_right hth (sq_nonneg ω)
            linarith
          rcases hcol _ hj with h1 | h1
          · apply intervalIntegral.integral_nonneg zero_le_one
            intro ω hω
            obtain ⟨e0, e1⟩ := hη' ω hω.1 hω.2
            have hθ0' : (0 : ℝ) ≤ ((thetaOf x B : ℚ) : ℝ) := by exact_mod_cast hθ0
            exact col_nonneg N _ h1 e0 (e1.trans (by linarith [mul_nonneg hθ0' (sq_nonneg ω)]))
          · exact col_bound N _ (by simpa using hN) _ hθ0 hθ1 h1 hc hη'
        · intro l _; exact ((bv_cont N _ hc).const_mul _).intervalIntegrable _ _
      · intro k _
        exact (continuous_finsetSum _ fun l _ =>
            (bv_cont N _ hc).const_mul _).intervalIntegrable _ _
    · -- a box that is halved
      by_cases hpl : 12 ≤ plen
      · rw [ite_eq_left hpl] at h; exact absurd h (by simp)
      rw [ite_eq_right hpl] at h
      dsimp only at h
      split at h
      · rename_i a d b e h0 h1
        have hlen : ∀ ax sd', (splitT U n r ax sd').length = N + 1 := by
          intro ax sd'; rw [splitT_eq, List.length_map, hN]
        rcases Bool.eq_false_or_eq_true (plen % 2 == 0) with hax | hax
        · -- halved in `B`
          rw [hax] at h0 h1
          simp only [ite_true] at h0 h1
          have hdB2 : 0 ≤ dB / 2 := by linarith
          rcases le_total t (1 / 2) with htt | htt
          · have ih := boxesC_sound N n r fuel _ _ _ _ _ _ _ (hlen true
              false) hx hB hdx hdB2 h0 s (2 * t) hs0 hs1
              (by linarith) (by linarith) η hc (by
                intro ω w0 w1
                have := hη ω w0 w1
                rw [show ((B : ℝ) + 2 * t * ((dB / 2 : ℚ) : ℝ)) = B + t * dB by push_cast; ring]
                exact this)
            simp_rw [tv_split_B N n r false U hN hU] at ih
            rw [intervalIntegral.integral_const_mul,
                show (2 * t + sd false) / 2 = t by simp [sd]] at ih
            exact nonneg_of_mul_nonneg_right ih (by positivity)
          · have ih := boxesC_sound N n r fuel _ _ _ _ _ _ _ (hlen true
              true) hx (by linarith) hdx hdB2 h1 s (2 * t - 1)
              hs0 hs1 (by linarith) (by linarith) η hc (by
                intro ω w0 w1
                have := hη ω w0 w1
                rw [show (((B + dB / 2 : ℚ) : ℝ) + (2 * t - 1) * ((dB / 2 : ℚ) : ℝ)) = B + t * dB
                    by push_cast; ring]
                exact this)
            simp_rw [tv_split_B N n r true U hN hU] at ih
            rw [intervalIntegral.integral_const_mul,
                show (2 * t - 1 + sd true) / 2 = t by simp [sd]] at ih
            exact nonneg_of_mul_nonneg_right ih (by positivity)
        · -- halved in `ξ`
          rw [hax] at h0 h1
          simp only [Bool.false_eq_true, ite_false] at h0 h1
          have hdx2 : 0 ≤ dx / 2 := by linarith
          rcases le_total s (1 / 2) with hss | hss
          · have ih := boxesC_sound N n r fuel _ _ _ _ _ _ _ (hlen false
              false) hx hB hdx2 hdB h0 (2 * s) t
              (by linarith) (by linarith) ht0 ht1 η hc (by
                intro ω w0 w1
                have := hη ω w0 w1
                rw [show ((x : ℝ) + 2 * s * ((dx / 2 : ℚ) : ℝ)) = x + s * dx by push_cast; ring]
                exact this)
            simp_rw [tv_split_X N n r false U hN] at ih
            rw [intervalIntegral.integral_const_mul,
                show (2 * s + sd false) / 2 = s by simp [sd]] at ih
            exact nonneg_of_mul_nonneg_right ih (by positivity)
          · have ih := boxesC_sound N n r fuel _ _ _ _ _ _ _ (hlen false
              true) (by linarith) hB hdx2 hdB h1 (2 * s - 1) t
              (by linarith) (by linarith) ht0 ht1 η hc (by
                intro ω w0 w1
                have := hη ω w0 w1
                rw [show (((x + dx / 2 : ℚ) : ℝ) + (2 * s - 1) * ((dx / 2 : ℚ) : ℝ)) = x + s * dx
                    by push_cast; ring]
                exact this)
            simp_rw [tv_split_X N n r true U hN] at ih
            rw [intervalIntegral.integral_const_mul,
                show (2 * s - 1 + sd true) / 2 = s by simp [sd]] at ih
            exact nonneg_of_mul_nonneg_right ih (by positivity)
      · exact absurd h (by simp)

end D4Packing.Scalar.Dep
