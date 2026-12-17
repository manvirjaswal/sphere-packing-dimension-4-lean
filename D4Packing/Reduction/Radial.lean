/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Reduction.Basic
import D4Packing.Reduction.Checks

/-!
# Lemma 3.4 and Proposition 3.5

Lemma 3.4 (`lem_radialcap`) and Proposition 3.5 (`prop_near`), from Lemma 4.1 (a) and Lemma 3.3,
taken as the hypotheses `PosAHyp` and `ContractStmt`. The two-point form of the proof of Lemma 3.4
is bounded pair by pair in `radial_core`, which the proof of Proposition 3.7 uses too. Sums over
ordered pairs `i ≠ j` are written `offd`.
-/

namespace D4Packing.Reduction

open Real Finset D4Packing.PackingBounds

/-! ## Sums over ordered pairs of distinct indices -/

section offd
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The sum `Σ_{i ≠ j} F(i, j)` over ordered pairs of distinct indices. -/
def offd (F : ι → ι → ℝ) : ℝ := ∑ i, ∑ j, if i = j then 0 else F i j

theorem sum_split_diag (i : ι) (f : ι → ℝ) :
    ∑ j, f j = f i + ∑ j, (if i = j then 0 else f j) := by
  have e1 : ∀ j, f j = (if i = j then f j else 0) + (if i = j then 0 else f j) := by
    intro j; split_ifs <;> simp
  have e2 : ∑ j, f j = ∑ j, ((if i = j then f j else 0) + (if i = j then 0 else f j)) :=
    Finset.sum_congr rfl fun j _ => e1 j
  rw [e2, Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp

theorem sum_sum_eq_diag_add_offd (F : ι → ι → ℝ) : ∑ i, ∑ j, F i j = ∑ i, F i i + offd F := by
  unfold offd
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => sum_split_diag i (F i)

theorem offd_mono {F F' : ι → ι → ℝ} (hF : ∀ i j, i ≠ j → F i j ≤ F' i j) : offd F ≤ offd F' := by
  unfold offd
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  split_ifs with hij
  · exact le_refl _
  · exact hF i j hij

theorem offd_congr {F F' : ι → ι → ℝ} (hF : ∀ i j, i ≠ j → F i j = F' i j) : offd F = offd F' :=
  le_antisymm (offd_mono fun i j hij => (hF i j hij).le) (offd_mono fun i j hij => (hF i j hij).ge)

theorem offd_add (F F' : ι → ι → ℝ) : offd (fun i j => F i j + F' i j) = offd F + offd F' := by
  unfold offd
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

theorem offd_smul (c : ℝ) (F : ι → ι → ℝ) : offd (fun i j => c * F i j) = c * offd F := by
  unfold offd
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

theorem offd_swap (F : ι → ι → ℝ) : offd (fun i j => F j i) = offd F := by
  unfold offd
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · simp [hij]
  · simp [hij, Ne.symm hij]

theorem offd_const (c : ℝ) :
    offd (fun (_ _ : ι) => c) = c * ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1)) := by
  unfold offd
  have e1 : ∀ i : ι, ∑ j : ι, (if i = j then 0 else c) = ((Fintype.card ι : ℝ) - 1) * c := by
    intro i
    have h := sum_split_diag i (fun _ : ι => c)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    linarith
  simp only [e1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

theorem offd_row (a : ι → ℝ) (F : ι → ι → ℝ) :
    offd (fun i j => a i * F i j) = ∑ i, a i * ∑ j, (if i = j then 0 else F i j) := by
  unfold offd
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

end offd

/-! ## The function `𝒢_c` and the bound on cosines -/

theorem Gc_nonneg (x t : ℝ) : 0 ≤ Gc x t := by
  unfold Gc
  split_ifs
  · exact div_nonneg (le_max_right _ _) (by norm_num)
  · exact le_refl _

theorem inner_self_unit {x : E4} (hx : ‖x‖ = 1) : inner ℝ x x = (1 : ℝ) := by
  rw [real_inner_self_eq_norm_sq, hx]; norm_num

theorem inner_ge_neg_one {x y : E4} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : (-1 : ℝ) ≤ inner ℝ x y := by
  have h := abs_real_inner_le_norm x y
  rw [hx, hy] at h
  have := abs_le.mp h
  linarith [this.1]

/-- Separation gives `x_ij ≤ (1 + a_i + a_j)/(2h_ih_j)`, `a = h² − 1`, as in the proof of
Lemma 3.4. -/
theorem Config.cos_le {ι : Type} {R : ℝ} {h : ι → ℝ} {x : ι → E4} (cfg : Config R h x) {i j : ι}
    (hij : i ≠ j) :
    inner ℝ (x i) (x j) ≤ (1 + (h i ^ 2 - 1) + (h j ^ 2 - 1)) / (2 * h i * h j) := by
  have hi := cfg.pos i
  have hj := cfg.pos j
  rw [le_div_iff₀ (by positivity)]
  have := cfg.sep i j hij
  linarith

/-- The core of the proofs of Lemma 3.4 and Proposition 3.7: if each ordered pair `i ≠ j` satisfies
`𝒦(a_i, a_j, x_ij) + E_ij ≤ ½(H(a_i)𝒢_c(h_j − 1, x_ij) + H(a_j)𝒢_c(h_i − 1, x_ij)) + ε`, then
`Σ_{i ≠ j} E_ij ≤ c + Σ_i (2bᵗv(a_i) + 𝒦(a_i, a_i, 1) + H(a_i)) + εn(n − 1)`, by the two-point
form and Lemma 3.3 with `ω = x_i`. -/
theorem radial_core (hpos : PosAHyp) (hcon : ContractStmt) (X : RadialData) (hX : X.PSD) {R : ℝ}
    (hR : R ≤ 1.32) (Hf : ℝ → ℝ) (hH : ∀ a, 0 ≤ a → a ≤ R ^ 2 - 1 → 0 ≤ Hf a)
    {ι : Type} [Fintype ι] [DecidableEq ι] (h : ι → ℝ) (x : ι → E4) (cfg : Config R h x)
    (E : ι → ι → ℝ) (ε : ℝ)
    (hpair : ∀ i j, i ≠ j → X.K (h i ^ 2 - 1) (h j ^ 2 - 1) (inner ℝ (x i) (x j)) + E i j
      ≤ capCredit Hf (h i) (h j) (inner ℝ (x i) (x j)) + ε) :
    offd E ≤ X.c + ∑ i, onePt X Hf (h i) + ε * ((Fintype.card ι : ℝ) *
        ((Fintype.card ι : ℝ) - 1)) := by
  have rf := radial_form hpos X hX h x cfg.unit cfg.pos 1
  rw [sum_sum_eq_diag_add_offd] at rf
  have hdiag : ∀ i, X.K (h i ^ 2 - 1) (h i ^ 2 - 1) (inner ℝ (x i) (x i))
      = X.K (h i ^ 2 - 1) (h i ^ 2 - 1) 1 := fun i => by rw [inner_self_unit (cfg.unit i)]
  simp only [hdiag] at rf
  -- the pair inequalities, added over the ordered pairs
  have h1 := offd_mono hpair
  rw [offd_add, offd_add, offd_const] at h1
  -- the terms with `H`, by Lemma 3.3 with `ω = x_i`, add up to at most `Σ_i H(a_i)`
  have hHi : ∀ i, 0 ≤ Hf (h i ^ 2 - 1) := by
    intro i
    have h1 := cfg.lo i
    have h2 := cfg.hi i
    exact hH _ (by nlinarith) (by nlinarith)
  have hcred : offd (fun i j => capCredit Hf (h i) (h j) (inner ℝ (x i) (x j)))
      = offd (fun i j => Hf (h i ^ 2 - 1) * Gc (h j - 1) (inner ℝ (x i) (x j))) := by
    have e1 : offd (fun i j => capCredit Hf (h i) (h j) (inner ℝ (x i) (x j)))
        = offd (fun i j => (1 / 2 : ℝ) * (Hf (h i ^ 2 - 1) * Gc (h j - 1) (inner ℝ (x i) (x j))
            + Hf (h j ^ 2 - 1) * Gc (h i - 1) (inner ℝ (x j) (x i)))) := by
      refine offd_congr fun i j _ => ?_
      unfold capCredit
      rw [real_inner_comm (x i) (x j)]
      ring
    rw [e1, offd_smul, offd_add,
      offd_swap (fun i j => Hf (h i ^ 2 - 1) * Gc (h j - 1) (inner ℝ (x i) (x j)))]
    ring
  have hle : offd (fun i j => Hf (h i ^ 2 - 1) * Gc (h j - 1) (inner ℝ (x i) (x j)))
      ≤ ∑ i, Hf (h i ^ 2 - 1) := by
    rw [offd_row]
    refine Finset.sum_le_sum fun i _ => ?_
    have hc := hcon ι h x (cfg.mono hR) (x i) (cfg.unit i)
    have hsub : ∑ j, (if i = j then 0 else Gc (h j - 1) (inner ℝ (x i) (x j)))
        ≤ ∑ j, Gc (h j - 1) (inner ℝ (x i) (x j)) := by
      refine Finset.sum_le_sum fun j _ => ?_
      split_ifs
      · exact Gc_nonneg _ _
      · exact le_refl _
    nlinarith [hHi i]
  rw [hcred] at h1
  have hsum : ∑ i, onePt X Hf (h i)
      = 2 * ∑ i, X.bv (h i ^ 2 - 1) + ∑ i, X.K (h i ^ 2 - 1) (h i ^ 2 - 1) 1 + ∑ i, Hf (h i ^ 2
          - 1) := by
    simp only [onePt, Finset.sum_add_distrib, Finset.mul_sum]
  rw [hsum]
  linarith

/-- Lemma 3.4 for a configuration: `Σ_i g(h_i) ≤ c + Σ_i β_{l(i)}`, with `l(i) = 0` for inner and
`l(i) = 1` for outer points. -/
theorem radialcap_cfg (hpos : PosAHyp) (hcon : ContractStmt) (X : RadialData) (Hf : ℝ → ℝ)
    {R β0 β1 : ℝ}
    (hR : R ≤ 1.32) (hT : RadialCapTests X Hf R β0 β1)
    {ι : Type} [Fintype ι] (h : ι → ℝ) (x : ι → E4) (cfg : Config R h x) :
    ∑ i, g (h i) ≤ X.c + ∑ i, (if h i ≤ r_w then β0 else β1) := by
  classical
  obtain ⟨hX, hH, h1, h2⟩ := hT
  have hc := radial_core hpos hcon X hX hR Hf hH h x cfg (fun _ _ => 0) 0 (by
    intro i j hij
    have := h2 (h i) (h j) (inner ℝ (x i) (x j)) (cfg.lo i) (cfg.hi i) (cfg.lo j) (cfg.hi j)
      (inner_ge_neg_one (cfg.unit i) (cfg.unit j)) (cfg.cos_le hij)
    linarith)
  have hz : offd (fun (_ _ : ι) => (0 : ℝ)) = 0 := by simp [offd]
  rw [hz] at hc
  have hpt : ∀ i, onePt X Hf (h i) + g (h i) ≤ (if h i ≤ r_w then β0 else β1) := by
    intro i
    have := h1 (h i) (cfg.lo i) (cfg.hi i)
    split_ifs with hi
    · exact this.1 hi
    · exact this.2 (le_of_lt (not_le.mp hi))
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ (univ : Finset ι)) => hpt i)
  rw [Finset.sum_add_distrib] at hs
  linarith

/-! ## Sums over a finite set of points -/

theorem sum_inner_outer (Z : Finset E4) (β0 β1 : ℝ) :
    ∑ i : Z, (if ‖(i : E4)‖ ≤ r_w then β0 else β1)
      = ((Z.filter (fun z => ‖z‖ ≤ r_w)).card : ℝ) * β0 + ((Z.filter
          (fun z => r_w < ‖z‖)).card : ℝ) * β1 := by
  rw [Finset.sum_coe_sort Z (fun z => if ‖z‖ ≤ r_w then β0 else β1), Finset.sum_ite,
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  simp only [not_le]

/-- **Lemma 3.4.** Let `M₀ = [[c, bᵗ], [b, A₀]]` and `A_1, …, A_p` be positive semidefinite, let `H`
be a polynomial with `H ≥ 0` on `[0, R² − 1]`, and let `β₀, β₁` be numbers such that, for
`1 ≤ h, k ≤ R ≤ 1.32`, `2bᵗv(a) + 𝒦(a, a, 1) + H(a) + g(h) ≤ β_l` and
`𝒦(a, d, t) ≤ ½(H(a)𝒢_c(k − 1, t) + H(d)𝒢_c(h − 1, t))`, the first with `l = 0` for `h ≤ r_w` and
`l = 1` for `h ≥ r_w`, the second for `−1 ≤ t ≤ (1 + a + d)/(2hk)`. Then every finite set of points
`z` with norms `h = |z|` in `[1, R]` and mutual distances at least `1`, with `N₀` inner and `N₁`
outer points, has `Σ g(h_i) ≤ c + N₀β₀ + N₁β₁`. (The hypotheses on the data are `RadialCapTests`;
Lemma 4.1 (a) and Lemma 3.3 are taken as hypotheses.) -/
theorem lem_radialcap (hpos : PosAHyp) (hcon : ContractStmt) (X : RadialData) (H : Polynomial ℝ)
    {R β0 β1 : ℝ} (hR : R ≤ 1.32) (hT : RadialCapTests X (fun a => H.eval a) R β0 β1)
    (Z : Finset E4) (hZ : ∀ z ∈ Z, 1 ≤ ‖z‖ ∧ ‖z‖ ≤ R) (hsep : SepSet 1 Z) :
    ∑ z ∈ Z, g ‖z‖ ≤ X.c + ((Z.filter (fun z => ‖z‖ ≤ r_w)).card : ℝ) * β0
      + ((Z.filter (fun z => r_w < ‖z‖)).card : ℝ) * β1 := by
  have h := radialcap_cfg hpos hcon X (fun a => H.eval a) hR hT _ _ (Config.of_finset Z R hZ hsep)
  rw [sum_inner_outer, Finset.sum_coe_sort Z (fun z => g ‖z‖)] at h
  linarith

theorem card_inner_add_outer (Z : Finset E4) :
    ((Z.filter (fun z => ‖z‖ ≤ r_w)).card : ℝ) + ((Z.filter
        (fun z => r_w < ‖z‖)).card : ℝ) = Z.card := by
  have h := Finset.card_filter_add_card_filter_not (s := Z) (fun z => ‖z‖ ≤ r_w)
  simp only [not_le] at h
  exact_mod_cast h

/-- One row of Proposition 3.5 from its certificate: if the hypotheses of Lemma 3.4 hold with
`c + m·max{β₀, β₁} < 24`, then every `m` points with norms in `[1, R]`, `R ≤ 1.32`, and mutual
distances at least `1` have `Σ g < 24`. -/
theorem near_row_bound (hpos : PosAHyp) (hcon : ContractStmt) (m : ℕ) (R : ℝ)
    (hchk : ∃ (X : RadialData) (H : Polynomial ℝ) (β0 β1 : ℝ),
      RadialCapTests X (fun a => H.eval a) R β0 β1 ∧ X.c + m * max β0 β1 < 24)
    (hR : R ≤ 1.32) (Z : Finset E4) (hcard : Z.card = m)
    (hZ : ∀ z ∈ Z, 1 ≤ ‖z‖ ∧ ‖z‖ ≤ R) (hsep : SepSet 1 Z) : ∑ z ∈ Z, g ‖z‖ < 24 := by
  obtain ⟨X, H, β0, β1, hT, hcB⟩ := hchk
  have h := lem_radialcap hpos hcon X H hR hT Z hZ hsep
  have hcount := card_inner_add_outer Z
  set N : ℝ := ((Z.filter (fun z => ‖z‖ ≤ r_w)).card : ℝ) with hN
  set M : ℝ := ((Z.filter (fun z => r_w < ‖z‖)).card : ℝ) with hM
  have hN0 : 0 ≤ N := by positivity
  have hM0 : 0 ≤ M := by positivity
  have e1 := mul_le_mul_of_nonneg_left (le_max_left β0 β1) hN0
  have e2 := mul_le_mul_of_nonneg_left (le_max_right β0 β1) hM0
  have e3 : N * max β0 β1 + M * max β0 β1 = (m : ℝ) * max β0 β1 := by
    rw [← hcard, ← hcount]; ring
  linarith

/-- **Proposition 3.5.** For `(m, R) = (28, 1.110)`, `(29, 1.160)`, `(30, 1.200)`, `(31, 1.235)` and
`(32, 1.265)`, every `m` points `z` with norms `h = |z|` in `[1, R]` and mutual distances at least
`1` have `Σ g(h_i) < 24`. (The statement is `PropNear`; it is proved from the certificates
`NearCheck`, with Lemma 4.1 (a) and Lemma 3.3 taken as hypotheses.) -/
theorem prop_near (hpos : PosAHyp) (hcon : ContractStmt) (hchk : NearCheck) : PropNear := by
  intro r hr Z hcard hZ hsep
  simp only [nearRows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact near_row_bound hpos hcon 28 1.110 (hchk (28, 1.110)
      (by simp [nearRows])) (by norm_num) Z hcard hZ hsep
  · exact near_row_bound hpos hcon 29 1.160 (hchk (29, 1.160)
      (by simp [nearRows])) (by norm_num) Z hcard hZ hsep
  · exact near_row_bound hpos hcon 30 1.200 (hchk (30, 1.200)
      (by simp [nearRows])) (by norm_num) Z hcard hZ hsep
  · exact near_row_bound hpos hcon 31 1.235 (hchk (31, 1.235)
      (by simp [nearRows])) (by norm_num) Z hcard hZ hsep
  · exact near_row_bound hpos hcon 32 1.265 (hchk (32, 1.265)
      (by simp [nearRows])) (by norm_num) Z hcard hZ hsep

end D4Packing.Reduction
