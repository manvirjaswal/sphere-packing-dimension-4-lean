/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.ListMatrix
import D4Packing.StatementDefs
import D4Packing.Flags.Scalar.IntegralTest
import D4Packing.Flags.Scalar.Ineq25PolyE

/-!
# The tensor of Bernstein coefficients represents the cleared polynomial

When the checks `convertOK` pass, the tensor `convert t N`, read in the unnormalized Bernstein bases
in `(η, ξ, B)`, is the cleared polynomial `(2+B+Bξ)^N Σ p(B) ξˣ S_m(r)` over the terms `(m, x, p)`
of `t`, with `r = η(2+B)/(2+B+Bξ)` as in Appendix A.3 (`convert_eval`).
-/

namespace D4Packing.Scalar.Dep

open Finset

/-! ## The parts of `convert`, named -/

/-- The polynomials `Bˡ (2+B)^(N−l)` for `l ≤ N`, from the expansion of `(2+B+Bξ)^(N−k)` in `Bξ`. -/
def extraL (N : ℕ) : List (List ℤ) := (List.range (N + 1)).map fun l => pmul (pmon l) (ppow
    two_plus_X (N - l))
/-- The sum of the polynomials `p` of the terms `(m, x, p)` of `t` with `m ≥ k`. -/
def baseL (t : List Term) (k x : ℕ) : List ℤ :=
  ((t.filter fun tm => decide (k ≤ tm.1) && tm.2.1 == x).map fun tm => tm.2.2).foldl padd []
/-- The coefficient of `ηᵏ ξ^xc` in the cleared polynomial, as a polynomial in `B`. -/
def colL (t : List Term) (N k xc : ℕ) : List ℤ :=
  ((List.range (N - k + 1)).flatMap fun l =>
    if l ≤ xc ∧ xc - l ≤ N + 2 then
      [psmul (bin (N - k) l : ℤ) (pmul ((extraL N).getD l []) (baseL t k (xc - l)))]
    else []).foldl padd []
/-- The polynomials `colL t N k xc` for `xc ≤ 2N + 2`. -/
def colsL (t : List Term) (N k : ℕ) : Mat := (List.range (2 * N + 2 + 1)).map (colL t N k)
/-- The coefficient of `ηᵏ` in the cleared polynomial, in the Bernstein bases in `ξ` and `B`, as a
flattened matrix. -/
def rowL (t : List Term) (N k : ℕ) : List ℤ :=
  (transpose
      ((transpose ((colsL t N k).map (change (3 * N + 4))) (3 * N + 4 + 1)).map
      (change (2 * N + 2)))
    (2 * N + 2 + 1)).flatten

theorem convert_eq (t : List Term) (N : ℕ) : convert t N =
    transpose ((transpose ((List.range (N + 1)).map (rowL t N))
        ((2 * N + 2 + 1) * (3 * N + 4 + 1))).map (change N))
      (N + 1) := rfl

theorem convertOK_iff (t : List Term) (N : ℕ) (h : convertOK t N = true) :
    (∀ tm ∈ t, tm.1 ≤ N → tm.2.1 ≤ N + 2) ∧
    ∀ k ≤ N, ∀ xc ≤ 2 * N + 2, ((colL t N k xc).drop (3 * N + 4 + 1)).all (· == 0) = true := by
  have h' : ((t.all fun tm => decide (tm.1 ≤ N) → decide (tm.2.1 ≤ N + 2)) &&
      (List.range (N + 1)).all fun k => (colsL t N k).all fun c =>
          (c.drop (3 * N + 4 + 1)).all (· == 0)) = true := h
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h'
  refine ⟨fun tm htm => by have h1 := h'.1 tm htm; simp at h1; omega, fun k hk xc hxc => ?_⟩
  have h2 := h'.2 k (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at h2
  exact h2 _ (List.mem_map.mpr ⟨xc, List.mem_range.mpr (by omega), rfl⟩)

/-! ## The changes of basis -/

theorem length_convert (t : List Term) (N : ℕ) : (convert t N).length = N + 1 := by
  rw [convert_eq]; simp [transpose]

theorem tv_convert (t : List Term) (N : ℕ) (e s u : ℝ) :
    tv N (2 * N + 2) (3 * N + 4) (convert t N) e s u =
      ∑ m ∈ range (N + 1), e ^ m * rv (2 * N + 2) (3 * N + 4) (rowL t N m) s u := by
  set n := 2 * N + 2
  set r := 3 * N + 4
  have hent : ∀ i ≤ N, ∀ k ≤ n, ∀ l ≤ r, coef ((convert t N).getD i []) (k * (r + 1) + l) =
      coef (change N ((List.range (N + 1)).map (rowL t N) |>.map fun row =>
          coef row (k * (r + 1) + l))) i := by
    intro i hi k hk l hl
    have hw : k * (r + 1) + l < (n + 1) * (r + 1) := by nlinarith
    rw [convert_eq,
        transpose_getD _ (by omega), coef_col, getD_map_lt _ _ (by simpa [transpose] using hw),
      transpose_getD _ hw]
  unfold tv rv
  calc _ = ∑ i ∈ range (N + 1), ∑ k ∈ range (n + 1), ∑ l ∈ range (r + 1),
        ((coef (change N ((List.range (N + 1)).map (rowL t N) |>.map fun row =>
            coef row (k * (r + 1) + l))) i : ℝ) *
          bb N i e) * (bb n k s * bb r l u) := by
        apply sum_congr rfl; intro i hi
        rw [mul_sum]; apply sum_congr rfl; intro k hk
        rw [mul_sum]; apply sum_congr rfl; intro l hl
        simp only [mem_range] at hi hk hl
        rw [hent i (by omega) k (by omega) l (by omega)]; ring
    _ = ∑ k ∈ range (n + 1), ∑ l ∈ range (r + 1), ∑ i ∈ range (N + 1),
        ((coef (change N ((List.range (N + 1)).map (rowL t N) |>.map fun row =>
            coef row (k * (r + 1) + l))) i : ℝ) *
          bb N i e) * (bb n k s * bb r l u) := by
        rw [sum_comm]; apply sum_congr rfl; intro k _; rw [sum_comm]
    _ = ∑ k ∈ range (n + 1), ∑ l ∈ range (r + 1), ∑ m ∈ range (N + 1),
        e ^ m * ((coef (rowL t N m) (k * (r + 1) + l) : ℝ) * bb n k s * bb r l u) := by
        apply sum_congr rfl; intro k _; apply sum_congr rfl; intro l _
        rw [← sum_mul]
        have := bv_change N ((List.range (N + 1)).map (rowL t N) |>.map fun row =>
            coef row (k * (r + 1) + l)) e
        unfold bv at this
        rw [this, sum_mul]
        apply sum_congr rfl; intro m hm
        rw [coef_col, getD_map_range _ (by simpa using hm)]; ring
    _ = ∑ m ∈ range (N + 1), ∑ k ∈ range (n + 1), ∑ l ∈ range (r + 1),
        e ^ m * ((coef (rowL t N m) (k * (r + 1) + l) : ℝ) * bb n k s * bb r l u) := by
        symm; rw [sum_comm]; apply sum_congr rfl; intro k _; rw [sum_comm]
    _ = _ := by
        apply sum_congr rfl; intro m _
        rw [mul_sum]; apply sum_congr rfl; intro k _
        rw [mul_sum]

theorem rv_rowL (t : List Term) (N m : ℕ) (_hm : m ≤ N)
    (hd : ∀ xc ≤ 2 * N + 2, ((colL t N m xc).drop (3 * N + 4 + 1)).all (· == 0) = true) (s u : ℝ) :
    rv (2 * N + 2) (3 * N + 4) (rowL t N m) s u =
      ∑ xc ∈ range (2 * N + 2 + 1), s ^ xc * evZ (colL t N m xc) u := by
  set n := 2 * N + 2
  set r := 3 * N + 4
  have hent : ∀ k ≤ n, ∀ l ≤ r, coef (rowL t N m) (k * (r + 1) + l) =
      coef (change n (((colsL t N m).map (change r)).map fun row => coef row l)) k := by
    intro k hk l hl
    unfold rowL
    rw [coef_flatten (r + 1) (by omega) _ (by
      intro row hrow
      unfold transpose at hrow
      simp only [List.mem_map] at hrow
      obtain ⟨j, _, rfl⟩ := hrow
      simp [r]), transpose_getD _ (by omega), coef_col,
          getD_map_lt _ _ (by simp [transpose]; omega),
      transpose_getD _ (by omega)]
  unfold rv
  calc _ = ∑ l ∈ range (r + 1), (∑ k ∈ range (n + 1),
        (coef (change n (((colsL t N m).map (change r)).map fun row =>
            coef row l)) k : ℝ) * bb n k s) * bb r l u := by
        rw [sum_comm]; apply sum_congr rfl; intro l hl
        rw [sum_mul]; apply sum_congr rfl; intro k hk
        simp only [mem_range] at hl hk
        rw [hent k (by omega) l (by omega)]
    _ = ∑ l ∈ range (r + 1), ∑ xc ∈ range (n + 1),
        s ^ xc * ((coef (change r (colL t N m xc)) l : ℝ) * bb r l u) := by
        apply sum_congr rfl; intro l _
        have := bv_change n (((colsL t N m).map (change r)).map fun row => coef row l) s
        unfold bv at this
        rw [this, sum_mul]
        apply sum_congr rfl; intro xc hxc
        have hxc' : xc < n + 1 := by simpa using hxc
        have hl : xc < (colsL t N m).length := by simp [colsL]; omega
        rw [coef_col, getD_map_lt _ _ hl]
        have : (colsL t N m).getD xc [] = colL t N m xc := getD_map_range _ hxc'
        rw [this]; ring
    _ = _ := by
        rw [sum_comm]; apply sum_congr rfl; intro xc hxc
        simp only [mem_range] at hxc
        rw [← mul_sum]
        have := bv_change r (colL t N m xc) u
        unfold bv at this
        rw [this, evZ_trunc r _ (hd xc (by omega))]

/-! ## The columns -/

theorem evZ_flatMap_ite (P : ℕ → Prop) [DecidablePred P] (f : ℕ → List ℤ) (u : ℝ) (n : ℕ) :
    evZ (((List.range n).flatMap fun l => if P l then [f l] else []).foldl padd []) u =
      ∑ l ∈ range n, if P l then evZ (f l) u else 0 := by
  rw [evZ_foldl_padd, evZ_nil, zero_add]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.map_append, List.sum_append, ih, sum_range_succ]
    congr 1
    by_cases h : P n <;> simp [h]

theorem evZ_colL (t : List Term) (N k xc : ℕ) (u : ℝ) : evZ (colL t N k xc) u =
    ∑ l ∈ range (N - k + 1), if l ≤ xc ∧ xc - l ≤ N + 2 then
      ((N - k).choose l : ℝ) * (u ^ l * (2 + u) ^ (N - l)) * evZ (baseL t k (xc - l)) u else 0 := by
  unfold colL
  rw [evZ_flatMap_ite]
  apply sum_congr rfl; intro l hl
  simp only [mem_range] at hl
  split_ifs with h
  · have : (extraL N).getD l [] = pmul (pmon l) (ppow two_plus_X
      (N - l)) := getD_map_range _ (by omega)
    rw [this, evZ_psmul, evZ_pmul, evZ_pmul, evZ_pmon, evZ_ppow, ev_two_plus_X, bin_choose]
    push_cast; ring
  · rfl

theorem shift_sum (f : ℕ → ℝ) (s : ℝ) (N l : ℕ) (hl : l ≤ N) :
    ∑ xc ∈ range (2 * N + 2 + 1), (if l ≤ xc ∧ xc - l ≤ N + 2 then s ^ xc * f (xc - l) else 0) =
      ∑ x ∈ range (N + 3), s ^ (l + x) * f x := by
  rw [← sum_filter]
  apply sum_nbij' (fun xc => xc - l) (fun x => l + x)
  · intro a ha; simp only [mem_filter, mem_range] at ha ⊢; omega
  · intro a ha; simp only [mem_filter, mem_range] at ha ⊢; omega
  · intro a ha; simp only [mem_filter, mem_range] at ha ⊢; omega
  · intro a ha; simp only [mem_range] at ha ⊢; omega
  · intro a ha; simp only [mem_filter, mem_range] at ha ⊢
    rw [show l + (a - l) = a by omega]

theorem sum_baseL (N k : ℕ) (s u : ℝ) : ∀ t : List Term, (∀ tm ∈ t, tm.2.1 ≤ N + 2) →
    ∑ x ∈ range (N + 3), s ^ x * evZ (baseL t k x) u =
      (t.map fun tm => if k ≤ tm.1 then evZ tm.2.2 u * s ^ tm.2.1 else 0).sum
  | [], _ => by simp [baseL]
  | tm :: t, h => by
    have ih := sum_baseL N k s u t (fun tm' h' => h tm' (by simp [h']))
    have hx : tm.2.1 ≤ N + 2 := h tm (by simp)
    have e : ∀ x, evZ (baseL (tm :: t) k x) u =
        (if k ≤ tm.1 ∧ tm.2.1 = x then evZ tm.2.2 u else 0) + evZ (baseL t k x) u := by
      intro x
      unfold baseL
      rw [List.filter_cons]
      by_cases hc : k ≤ tm.1 ∧ tm.2.1 = x
      · rw [ite_eq_left hc, ite_eq_left (by simp [hc.1, hc.2])]
        rw [List.map_cons, evZ_foldl_padd, List.map_cons, List.sum_cons, evZ_foldl_padd,
            evZ_nil]; ring
      · rw [ite_eq_right hc, ite_eq_right (by simpa using fun h1 => fun h2 => hc ⟨h1, h2⟩)]; ring
    simp_rw [e, mul_add, sum_add_distrib]
    rw [ih, List.map_cons, List.sum_cons]
    congr 1
    by_cases hk : k ≤ tm.1
    · simp only [hk, true_and, mul_ite, mul_zero, ite_true]
      rw [sum_ite_eq, ite_eq_left (by simp only [mem_range]; omega)]; ring
    · simp [hk]

theorem cols_sum (t : List Term) (N k : ℕ) (hk : k ≤ N) (ht : ∀ tm ∈ t, tm.2.1 ≤ N + 2) (s u : ℝ) :
    ∑ xc ∈ range (2 * N + 2 + 1), s ^ xc * evZ (colL t N k xc) u =
      (2 + u) ^ k * (2 + u + u * s) ^ (N - k) *
        (t.map fun tm => if k ≤ tm.1 then evZ tm.2.2 u * s ^ tm.2.1 else 0).sum := by
  rw [← sum_baseL N k s u t ht]
  simp_rw [evZ_colL, mul_sum]
  rw [sum_comm]
  have h1 : ∀ l ∈ range (N - k + 1), ∑ xc ∈ range (2 * N + 2 + 1), s ^ xc * (if l ≤ xc ∧ xc - l ≤
      N + 2 then
      ((N - k).choose l : ℝ) * (u ^ l * (2 + u) ^ (N - l)) * evZ (baseL t k (xc - l)) u else 0) =
      ((N - k).choose l : ℝ) * (u ^ l * (2 + u) ^ (N - l)) * s ^ l *
        ∑ x ∈ range (N + 3), s ^ x * evZ (baseL t k x) u := by
    intro l hl
    simp only [mem_range] at hl
    have := shift_sum (fun x =>
        ((N - k).choose l : ℝ) * (u ^ l * (2 + u) ^ (N - l)) * evZ (baseL t k x) u) s N l
      (by omega)
    simp only [mul_ite, mul_zero]
    rw [this, mul_sum]
    apply sum_congr rfl; intro x _; rw [pow_add]; ring
  rw [sum_congr rfl h1, ← sum_mul, ← mul_sum]
  congr 1
  rw [show 2 + u + u * s = u * s + (2 + u) by ring, add_pow (u * s) (2 + u) (N - k), mul_sum]
  apply sum_congr rfl; intro l hl
  simp only [mem_range] at hl
  rw [show N - l = k + (N - k - l) by omega, pow_add, mul_pow]; ring

/-! ## The cleared polynomial -/

theorem Edep_clear (N : ℕ) (e s u : ℝ) (hD : 2 + u + u * s ≠
    0) : ∀ t : List Term, (∀ tm ∈ t, tm.1 ≤ N) →
    (2 + u + u * s) ^ N * Edep t (e * (2 + u) / (2 + u + u * s)) s u =
      ∑ k ∈ range (N + 1), e ^ k * ((2 + u) ^ k * (2 + u + u * s) ^ (N - k) *
        (t.map fun tm => if k ≤ tm.1 then evZ tm.2.2 u * s ^ tm.2.1 else 0).sum)
  | [], _ => by simp [Edep]
  | tm :: t, h => by
    have ih := Edep_clear N e s u hD t (fun tm' h' => h tm' (by simp [h']))
    have hj : tm.1 ≤ N := h tm (by simp)
    have d1 : ∀ (k : ℕ) (x y : ℝ), e ^ k * ((2 + u) ^ k * (2 + u + u * s) ^ (N - k) * (x + y)) =
        e ^ k * ((2 + u) ^ k * (2 + u + u * s) ^ (N - k) * x) + e ^ k * ((2 + u) ^ k *
            (2 + u + u * s) ^ (N - k) * y) := by
      intro k x y; ring
    rw [Edep_cons, mul_add ((2 + u + u * s) ^ N), ih]
    simp only [List.map_cons, List.sum_cons, d1, sum_add_distrib]
    congr 1
    unfold Sr
    simp only [mul_ite, mul_zero]
    rw [← sum_filter]
    have hf : (range (N + 1)).filter (fun k => k ≤ tm.1) = range (tm.1 + 1) := by
      ext k; simp only [mem_filter, mem_range]; omega
    rw [hf, mul_sum, mul_sum]
    apply sum_congr rfl; intro k hk
    simp only [mem_range] at hk
    have : (2 + u + u * s) ^ N = (2 + u + u * s) ^ (N - k) * (2 + u + u * s) ^ k := by
      rw [← pow_add]; congr 1; omega
    rw [this, div_pow, mul_pow]
    field_simp

/-- The value of `convert t N` at `(η, ξ, B) = (e, s, u)` in the unnormalized Bernstein bases is the
cleared polynomial `(2+B+Bξ)^N Σ p(B) ξˣ S_m(r)` with `r = η(2+B)/(2+B+Bξ)`. -/
theorem convert_eval (t : List Term) (N : ℕ) (hok : convertOK t N = true) (hj : ∀ tm ∈ t,
    tm.1 ≤ N) (e s u : ℝ)
    (hD : 2 + u + u * s ≠ 0) :
    tv N (2 * N + 2) (3 * N + 4) (convert t N) e s u =
      (2 + u + u * s) ^ N * Edep t (e * (2 + u) / (2 + u + u * s)) s u := by
  obtain ⟨hx, hd⟩ := convertOK_iff t N hok
  rw [tv_convert, Edep_clear N e s u hD t hj]
  apply sum_congr rfl; intro k hk
  simp only [mem_range] at hk
  rw [rv_rowL t N k (by omega) (hd k (by omega)), cols_sum t N k (by omega) (fun tm h =>
      hx tm h (hj tm h))]

end D4Packing.Scalar.Dep
