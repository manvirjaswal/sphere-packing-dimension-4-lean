/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib
import D4Packing.Bridge.RowCert

/-!
# Method (ii): gaps by exclusion with cuts

The cuts of method (ii) of Section D.4 and the certificates of the gaps it proves (Section D.6,
"Gaps by exclusion"). The defect cuts and the far cuts are valid inequalities for the Gram matrix of
a transversal of a code as in the definition of a gap (`defect_cut_one`, and the proof of
`excl_gap`), and a cut rounded to a dyadic grid stays valid with the rounding error added to its
right side (`frob_le_of_err`). `ExclCheck Σ̄ e` is the certificate of a gap `e` at `(Σ̄, 3/4)` in
the form the deposit's program `checker.py` tests it, and `excl_gap` proves that it gives a gap.
-/

namespace D4Packing.Bridge
open Finset
noncomputable section
open Classical

/-- The defect cut for one pair (Section D.4, method (ii), "Defect cuts"): for points `p, p′` and
`q ≠ p, p′` with `ε = 1 + x_pp′`, and for `b > a`, `θ ≥ 0` with `θ²(1 − b²) ≥ 1 − a²` and a sign
`σ = ±1`, `(θb − a) σ x_pq ≤ ε + θ − 1`. -/
theorem defect_cut_one {W : Fin 24 → E4} (hW : IsCode (318 / 625) W) {p p' q : Fin 24}
    (hpq : p ≠ q) (hp'q : p' ≠ q) {b K σ : ℝ} (hb1 : 318 / 625 < b) (hb2 : b < 1) (hK : 0 ≤ K)
    (hKb : 1 - (318 / 625 : ℝ) ^ 2 ≤ K ^ 2 * (1 - b ^ 2)) (hσ : |σ| = 1) :
    (K * b - 318 / 625) * (σ * inner ℝ (W p) (W q)) ≤ (1 + inner ℝ (W p) (W p')) + K - 1 := by
  have hb2' : 0 < 1 - b ^ 2 := by nlinarith
  have hK1 : 1 < K := by
    by_contra h
    push_neg at h
    have h1 : K ^ 2 ≤ 1 := by nlinarith
    have h2 := mul_le_mul_of_nonneg_right h1 hb2'.le
    nlinarith
  have hm : 0 < K * b - 318 / 625 := by nlinarith
  have hx := hW.cap p q hpq
  have hy := hW.cap p' q hp'q
  have hε : 0 ≤ 1 + inner ℝ (W p) (W p') := by
    have := neg_one_le_inner (hW.unit p) (hW.unit p'); linarith
  have habs : σ * inner ℝ (W p) (W q) ≤ |inner ℝ (W p) (W q)| := by
    calc σ * inner ℝ (W p) (W q) ≤ |σ * inner ℝ (W p) (W q)| := le_abs_self _
      _ = |inner ℝ (W p) (W q)| := by rw [abs_mul, hσ, one_mul]
  refine (mul_le_mul_of_nonneg_left habs hm.le).trans ?_
  rcases le_or_gt (inner ℝ (W p) (W q)) 0 with hx0 | hx0
  · rw [abs_of_nonpos hx0]
    have hn : ‖W p' + (K * b - 318 / 625) • W q‖ ^ 2 ≤ K ^ 2 := by
      rw [norm_add_sq_real, norm_smul, real_inner_smul_right, hW.unit p', hW.unit q,
        Real.norm_eq_abs, abs_of_pos hm]
      have := mul_le_mul_of_nonneg_left hy hm.le
      nlinarith
    have hn' : ‖W p' + (K * b - 318 / 625) • W q‖ ≤ K := (abs_le_of_sq_le_sq' hn hK).2
    have hin := real_inner_le_norm (W p) (-(W p' + (K * b - 318 / 625) • W q))
    rw [hW.unit p, norm_neg, one_mul, inner_neg_right, inner_add_right,
        real_inner_smul_right] at hin
    linarith
  · rw [abs_of_pos hx0]
    have h2 : (1 - (318 / 625 : ℝ) ^ 2) * (1 - b ^ 2) ≤ (1 - 318 / 625 * b) ^ 2 := by
      nlinarith [sq_nonneg (318 / 625 - b)]
    have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg K)
    have h4 := mul_le_mul_of_nonneg_left hKb (by norm_num : (0 : ℝ) ≤ 1 - (318 / 625) ^ 2)
    have hsq : (1 - (318 / 625 : ℝ) ^ 2) ^ 2 ≤ (K * (1 - 318 / 625 * b)) ^ 2 := by nlinarith
    have h5 : 0 ≤ K * (1 - 318 / 625 * b) := mul_nonneg hK (by nlinarith)
    have h1 : 1 - (318 / 625 : ℝ) ^ 2 ≤ K * (1 - 318 / 625 * b) := (abs_le_of_sq_le_sq' hsq h5).2
    have := mul_le_mul_of_nonneg_left hx hm.le
    nlinarith

/-- The defects of the nearly antipodal pairs of the points of a transversal add up to `Σ`. -/
theorem sum_defect_transversal {W : Fin 24 → E4} (hW : IsCode (318 / 625) W) (hm : mStrong W = 12)
    {t : Fin 12 → Fin 24} (ht : IsTransversal W t) :
    ∑ k, (1 + inner ℝ (W (t k)) (W (partner W (t k)))) = SigmaW W := by
  have hperf : ∀ i, Matched W i := perfect_of_m12 hW hm
  rw [sigma_eq_half_sum hW (partner W) (fun i => strong_partner (hperf i))]
  set τ : Fin 12 × Bool ≃ Fin 24 := Equiv.ofBijective (trMap W t)
    ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨trMap_injective hW hperf ht, by simp⟩) with hτ
  rw [← Equiv.sum_comp τ (fun i => 1 + inner ℝ (W i) (W (partner W i))), Fintype.sum_prod_type]
  have e : ∀ k : Fin 12, ∑ s : Bool, (1 + inner ℝ (W (τ (k, s))) (W (partner W (τ (k, s)))))
      = 2 * (1 + inner ℝ (W (t k)) (W (partner W (t k)))) := by
    intro k
    rw [Fintype.sum_bool]
    have e1 : τ (k, true) = partner W (t k) := rfl
    have e2 : τ (k, false) = t k := rfl
    rw [e1, e2, partner_partner hW, real_inner_comm (W (t k)) (W (partner W (t k)))]
    ring
  rw [Finset.sum_congr rfl fun k _ => e k, ← Finset.mul_sum]
  ring

/-- A cut rounded to a dyadic grid stays valid with the rounding error added to its right side
(Section D.4, method (ii)): `⟨Ξ, G⟩ ≤ ⟨H, G⟩ + Σ|Ξ_ij − H_ij|` when `|G_ij| ≤ 1`. -/
theorem frob_le_of_err (Ξ H G : Matrix (Fin 12) (Fin 12) ℝ) (hG : ∀ i j, |G i j| ≤ 1) :
    frob Ξ G ≤ frob H G + ∑ i, ∑ j, |Ξ i j - H i j| := by
  unfold frob
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have h1 : (Ξ i j - H i j) * G i j ≤ |Ξ i j - H i j| := by
    calc (Ξ i j - H i j) * G i j ≤ |(Ξ i j - H i j) * G i j| := le_abs_self _
      _ = |Ξ i j - H i j| * |G i j| := abs_mul _ _
      _ ≤ |Ξ i j - H i j| * 1 := mul_le_mul_of_nonneg_left (hG i j) (abs_nonneg _)
      _ = |Ξ i j - H i j| := mul_one _
  nlinarith

theorem cast_err (A B : Matrix (Fin 12) (Fin 12) ℚ) :
    ((∑ p, ∑ q, |A p q - B p q| : ℚ) : ℝ) = ∑ p, ∑ q, |castM A p q - castM B p q| := by
  rw [Rat.cast_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Rat.cast_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Rat.cast_abs, Rat.cast_sub]
  rfl

theorem sum_ind (G : Matrix (Fin 12) (Fin 12) ℝ) (i j : Fin 12) :
    ∑ p, ∑ q, (if p = i ∧ q = j then G p q else 0) = G i j := by
  calc ∑ p, ∑ q, (if p = i ∧ q = j then G p q else 0)
      = ∑ q, (if i = i ∧ q = j then G i q else 0) :=
        Finset.sum_eq_single i (fun p _ hp =>
            Finset.sum_eq_zero fun q _ => if_neg (fun h => hp h.1))
          (fun h => absurd (Finset.mem_univ i) h)
    _ = (if i = i ∧ j = j then G i j else 0) :=
        Finset.sum_eq_single j (fun q _ hq => if_neg (fun h => hq h.2))
          (fun h => absurd (Finset.mem_univ j) h)
    _ = G i j := if_pos ⟨rfl, rfl⟩

theorem frob_ind (c : Fin 12 → ℝ) (jj : Fin 12 → Fin 12) (G : Matrix (Fin 12) (Fin 12) ℝ) :
    ∑ p, ∑ q,
        (∑ i, c i * ((if p = i ∧ q = jj i then 1 else 0) + (if p = jj i ∧ q = i then 1 else 0)))
        * G p q = ∑ i, c i * (G i (jj i) + G (jj i) i) := by
  have e1 : ∀ p q, (∑ i, c i * ((if p = i ∧ q = jj i then 1 else 0)
        + (if p = jj i ∧ q = i then 1 else 0))) * G p q
      = ∑ i, c i *
          ((if p = i ∧ q = jj i then G p q else 0) + (if p = jj i ∧ q = i then G p q else 0)) := by
    intro p q
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => e1 p q]
  rw [Finset.sum_congr rfl fun p _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sum_ind G i (jj i), ← sum_ind G (jj i) i, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]

/-- The integer matrix `h` of a cut as the rational matrix `Ξ = h/2^25`. -/
def hQ (h : Matrix (Fin 12) (Fin 12) ℤ) : Matrix (Fin 12) (Fin 12) ℚ :=
    Matrix.of fun i j => (h i j : ℚ) / 2 ^ 25

/-- `1` if `l > 0`, else `−1`. -/
def sgnQ (l : ℚ) : ℚ := if 0 < l then 1 else -1

/-- The coefficient `(θ_i b_i − a) sgn(L_{i j(i)})/2` of a defect cut at the index `i`, `0` if `i`
is not used. -/
def defC (L : Matrix (Fin 12) (Fin 12) ℚ) (act : Fin 12 → Bool) (jj : Fin 12 → Fin 12)
    (bb KK : Fin 12 → ℚ)
    (i : Fin 12) : ℚ :=
  if act i then (KK i * bb i - 318 / 625) * sgnQ (L i (jj i)) / 2 else 0

/-- The exact matrix `H` of a defect cut: `H_{i j(i)}` and `H_{j(i) i}` each get
`(θ_i b_i − a) sgn(L_{i j(i)})/2`. -/
def defH (L : Matrix (Fin 12) (Fin 12) ℚ) (act : Fin 12 → Bool) (jj : Fin 12 → Fin 12)
    (bb KK : Fin 12 → ℚ) :
    Matrix (Fin 12) (Fin 12) ℚ :=
  Matrix.of fun p q => ∑ i, defC L act jj bb KK i
    * ((if p = i ∧ q = jj i then 1 else 0) + (if p = jj i ∧ q = i then 1 else 0))

/-- A far cut (Section D.4, method (ii), "Far cuts"), as the deposit's function `check_cut` tests
it: twelve roots, no two equal or opposite, with Gram matrix `G⁰`, `C = L − G⁰`, and the cut
`⟨Ξ, G⟩ ≤ r` with `r ≥ −(ℓ − e + ⟨C, L⟩ − ½‖C‖_F²) + Σ|Ξ_ij + C_ij|`, `ℓ` a rational lower bound for
`L_lim`. -/
def FarCut (L : Matrix (Fin 12) (Fin 12) ℚ) (E ll : ℚ) (h : Matrix (Fin 12) (Fin 12) ℤ)
    (r : ℚ) : Prop :=
  ∃ ρ : Fin 12 → Fin 24, (∀ i j, i ≠ j → ρ i ≠ ρ j ∧ ρ i ≠ negIdx (ρ j))
    ∧ -(ll - E + frobQ (L - gramQ ρ) L - frobQ (L - gramQ ρ) (L - gramQ ρ) / 2)
      + ∑ p, ∑ q, |hQ h p q - (-(L - gramQ ρ)) p q| ≤ r

/-- A defect cut (Section D.4, method (ii), "Defect cuts"), as the deposit's function `check_cut`
tests it: the indices `i` with `act i`, each with one `j(i) ≠ i`, `L_{i j(i)} ≠ 0`, `a < b_i < 1`,
`θ_i ≥ 0` and `θ_i²(1 − b_i²) ≥ 1 − a²`, and the cut `⟨Ξ, G⟩ ≤ r` with
`r ≥ Σ̄ + Σ_i (θ_i − 1) + Σ|Ξ − H|`. -/
def DefCut (L : Matrix (Fin 12) (Fin 12) ℚ) (s : ℚ) (h : Matrix (Fin 12) (Fin 12) ℤ)
    (r : ℚ) : Prop :=
  ∃ (act : Fin 12 → Bool) (jj : Fin 12 → Fin 12) (bb KK : Fin 12 → ℚ),
    (∀ i, act i = true → i ≠ jj i ∧ L i (jj i) ≠ 0 ∧ 318 / 625 < bb i ∧ bb i < 1 ∧ 0 ≤ KK i
      ∧ 1 - (318 / 625 : ℚ) ^ 2 ≤ KK i ^ 2 * (1 - bb i ^ 2))
    ∧ s + ∑ i, (if act i then KK i - 1 else 0) + ∑ p, ∑ q, |hQ h p q - defH L act jj bb KK p q| ≤ r

/-- `M = Y + 2 Σ_t w_t Ξ_t` with `Y = y/2^30`, `w_t = k_t/2^30`, `Ξ_t = h_t/2^25`. -/
def mQ {N : ℕ} (y : Matrix (Fin 12) (Fin 12) ℤ) (h : Fin N → Matrix (Fin 12) (Fin 12) ℤ)
    (km : Fin N → ℕ) :
    Matrix (Fin 12) (Fin 12) ℚ :=
  Matrix.of fun i j => (y i j : ℚ) / 2 ^ 30 + 2 * ∑ t, (km t : ℚ) / 2 ^ 30 * hQ (h t) i j

/-- The ends of a box `[lo, hi]` chosen by the sign of `Y`. -/
def boxB (lo hi Y : Matrix (Fin 12) (Fin 12) ℚ) : Matrix (Fin 12) (Fin 12) ℚ :=
  Matrix.of fun i j => if 0 ≤ Y i j then hi i j else lo i j

/-- The exclusion of the pattern `L` at `e` by (D.5) with cuts (Section D.4, method (ii)), as the
deposit's functions `check_cut`, `contains` and `leaf_bound` test it: cuts `(h_t, r_t)`, each a far
cut or a defect cut, with symmetric `h_t`; a box `[lo, hi]` containing the cells of `L` at cap `c`,
with unit diagonal; a symmetric integer matrix `y`; multipliers `k_t`; an integer matrix
`T = D (L − M/2)`; an eigenvalue certificate for `T` with value `tot`; and
`e < tot/(2D²) + ½⟨M, L⟩ − ⅛‖M‖_F² − ½⟨Y, B⟩ − Σ_t w_t r_t`. -/
def ExclCert (L : Matrix (Fin 12) (Fin 12) ℚ) (c s E ll : ℚ) : Prop :=
  ∃ (N : ℕ) (h : Fin N → Matrix (Fin 12) (Fin 12) ℤ) (r : Fin N → ℚ) (km : Fin N → ℕ)
    (lo hi : Matrix (Fin 12) (Fin 12) ℚ) (y T : Matrix (Fin 12) (Fin 12) ℤ) (Dn : ℕ) (tot : ℚ),
    (∀ t i j, h t i j = h t j i)
    ∧ (∀ t, FarCut L E ll (h t) (r t) ∨ DefCut L s (h t) (r t))
    ∧ (∀ i j, i ≠ j → lo i j ≤ cellLoQ (L i j) c ∧ cellHiQ (L i j) c ≤ hi i j)
    ∧ (∀ i, lo i i = 1 ∧ hi i i = 1)
    ∧ (∀ i j, y i j = y j i) ∧ 0 < Dn
    ∧ (∀ i j, (T i j : ℚ) = Dn * (L i j - mQ y h km i j / 2))
    ∧ PhiCert T tot
    ∧ E < tot / (2 * (Dn : ℚ) ^ 2) +
        1 / 2 * frobQ (mQ y h km) L - 1 / 8 * frobQ (mQ y h km) (mQ y h km)
        - 1 / 2 * frobQ (yQ y (2 ^ 30)) (boxB lo hi (yQ y (2 ^ 30)))
        - ∑ t, (km t : ℚ) / 2 ^ 30 * r t

/-- The pattern `c` of the 28 as a rational matrix. -/
def classQ (c : Fin 28) : Matrix (Fin 12) (Fin 12) ℚ := Matrix.of fun i j => (class2 c i j : ℚ) / 2

/-- The pattern `c` of the 4 at `18/100` as a rational matrix. -/
def classQ18 (c : Fin 4) : Matrix (Fin 12) (Fin 12) ℚ :=
    Matrix.of fun i j => (class18 c i j : ℚ) / 2

theorem castM_classQ (c : Fin 28) : castM (classQ c) = classM c := by
  ext i j
  simp [castM, classQ, classM]

theorem castM_classQ18 (c : Fin 4) : castM (classQ18 c) = classM18 c := by
  ext i j
  simp [castM, classQ18, classM18]

/-- The certificate of a gap `e` at `(Σ̄, 3/4)` by exclusion (Section D.6, "Gaps by exclusion"), as
the deposit's function `check_file` tests it: a cap `c` allowed by Lemma D.2 (`c ≥ c_*`, or
`Σ̄/2 ≤ 1 − a` and `κ_a(Σ̄/2) ≤ c`), a rational `t ≥ 0` with `t² ≤ 3` and `t ≤ t_0`
(`ℓ = 3t² − t⁴/2`), both in a form without square roots, and for each of the 28 patterns either
twelve roots, no two equal or opposite, with Gram matrix the pattern and `e ≤ ℓ`, or an exclusion
`ExclCert`. -/
def ExclCheck (s E : ℚ) : Prop :=
  ∃ c t : ℚ,
    (87 / 100 ≤ c ∨ (s / 2 ≤ 1 - 318 / 625 ∧ 0 ≤ c - 318 / 625 * (1 - s / 2)
      ∧ (1 - (318 / 625 : ℚ) ^ 2) * (s / 2) * (2 - s / 2) ≤ (c - 318 / 625 * (1 - s / 2)) ^ 2))
    ∧ 0 ≤ t ∧ t ^ 2 ≤ 3 ∧ 0 ≤ 2 * (3 / 4 : ℚ) - 2 * s - 4 * t ^ 2 - 2 * s
    ∧ 32 * t ^ 2 * s ≤ (2 * (3 / 4 : ℚ) - 2 * s - 4 * t ^ 2 - 2 * s) ^ 2
    ∧ ∀ k : Fin 28, HalfFrameCert (classQ k) E (3 * t ^ 2 - t ^ 4 / 2)
        ∨ ExclCert (classQ k) c s E (3 * t ^ 2 - t ^ 4 / 2)

/-- `t ≤ t_0` from the test without square roots of `ExclCheck`. -/
theorem le_tzero {t s R2 : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (hX : 0 ≤ 2 * R2 - 2 * s)
    (hY : 0 ≤ 2 * R2 - 2 * s - 4 * t ^ 2 - 2 * s)
    (h32 : 32 * t ^ 2 * s ≤ (2 * R2 - 2 * s - 4 * t ^ 2 - 2 * s) ^ 2) : t ≤ tzero R2 s := by
  unfold tzero
  have hb2 : Real.sqrt (2 * s) ^ 2 = 2 * s := Real.sq_sqrt (by linarith)
  have hb0 := Real.sqrt_nonneg (2 * s)
  have h1 : 4 * t * Real.sqrt (2 * s) ≤ 2 * R2 - 2 * s - 4 * t ^ 2 - 2 * s := by
    refine (abs_le_of_sq_le_sq' ?_ hY).2
    have : (4 * t * Real.sqrt (2 * s)) ^ 2 = 16 * t ^ 2 * Real.sqrt (2 * s) ^ 2 := by ring
    rw [this, hb2]
    linarith
  have h2 : 2 * t + Real.sqrt (2 * s) ≤ Real.sqrt (2 * R2 - 2 * s) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith
  linarith

theorem ll_le_Llim {t R2 s : ℝ} (ht : 0 ≤ t) (ht0 : t ≤ tzero R2 s) (h3 : tzero R2 s ^ 2 ≤ 3) :
    3 * t ^ 2 - t ^ 4 / 2 ≤ Llim R2 s := by
  unfold Llim
  have h1 : t ^ 2 ≤ tzero R2 s ^ 2 := by nlinarith
  have h2 : 0 ≤ t ^ 2 := sq_nonneg t
  nlinarith [mul_nonneg (sub_nonneg.mpr h1)
      (by linarith : (0 : ℝ) ≤ 3 - (tzero R2 s ^ 2 + t ^ 2) / 2)]

/-- Method (ii) gives a gap (Section D.4): given Lemma D.6 at `13/50` and Lemma D.4, if
`0 < Σ̄ ≤ 3/8`, `e ≤ 13/50` and `ExclCheck Σ̄ e` holds, then `e` is a gap at `(Σ̄, 3/4)`. -/
theorem excl_gap (hG : LemGramframe) (hc26 : RoundCover classM (13 / 50)) {s E : ℚ} (hs0 : 0 < s)
    (hs : s ≤ 3 / 8) (hE : E ≤ 13 / 50) (h : ExclCheck s E) : IsGap (E : ℝ) (s : ℝ) (3 / 4) := by
  obtain ⟨c, t, hcap, ht0, ht3, hY, h32, hcls⟩ := h
  have hs0R : (0 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs0.le
  have hsR : (s : ℝ) ≤ (3 / 4 : ℝ) / 2 := by
    have := (Rat.cast_le (K := ℝ)).mpr hs
    push_cast at this
    linarith
  have ht0R : (0 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht0
  have hYR := (Rat.cast_le (K := ℝ)).mpr hY
  have h32R := (Rat.cast_le (K := ℝ)).mpr h32
  push_cast at hYR h32R
  have htz : (t : ℝ) ≤ tzero (3 / 4) (s : ℝ) := le_tzero ht0R hs0R (by linarith) hYR h32R
  have hll : ((3 * t ^ 2 - t ^ 4 / 2 : ℚ) : ℝ) ≤ Llim (3 / 4) (s : ℝ) := by
    push_cast
    exact ll_le_Llim ht0R htz (tzero_sq_le hs0R hsR (by norm_num))
  have hcR : (87 / 100 : ℝ) ≤ (c : ℝ) ∨ ((s : ℝ) ≤ 49 / 50 ∧ kappaA ((s : ℝ) / 2) ≤ (c : ℝ)) := by
    rcases hcap with h1 | ⟨h1, h2, h3⟩
    · left
      have := (Rat.cast_le (K := ℝ)).mpr h1
      push_cast at this
      exact this
    · right
      refine ⟨by linarith, ?_⟩
      have h2R := (Rat.cast_le (K := ℝ)).mpr h2
      have h3R := (Rat.cast_le (K := ℝ)).mpr h3
      push_cast at h2R h3R
      unfold kappaA
      have : Real.sqrt ((1 - (318 / 625 : ℝ) ^ 2) * ((s : ℝ) / 2) * (2 - (s : ℝ) / 2))
          ≤ (c : ℝ) - 318 / 625 * (1 - (s : ℝ) / 2) := Real.sqrt_le_iff.mpr ⟨h2R, h3R⟩
      linarith
  have hca : (318 / 625 : ℝ) ≤ (c : ℝ) := by
    rcases hcR with h1 | ⟨_, h2⟩
    · linarith
    · have hk := kappaA_mono (e1 := 0) (e2 := (s : ℝ) / 2) le_rfl (by linarith) (by linarith)
      have h0 : kappaA 0 = 318 / 625 := by unfold kappaA; simp
      linarith
  have hc26' : RoundCover (fun k => castM (classQ k)) (13 / 50) := by
    have e : (fun k => castM (classQ k)) = classM := funext castM_classQ
    rw [e]
    exact hc26
  have hER : (E : ℝ) ≤ 13 / 50 := by
    have := (Rat.cast_le (K := ℝ)).mpr hE
    push_cast at this
    exact this
  refine gap_of_classes hc26' hER fun k W hW hm hS hfar tr htr η hcell => ?_
  set V : Fin 12 → E4 := fun k => sg (η k) • W (tr k) with hVdef
  have hV : ∀ k, ‖V k‖ = 1 := by
    intro k
    show ‖sg (η k) • W (tr k)‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_sg, one_mul, hW.unit]
  have hne : ∀ i j, i ≠ j → tr i ≠ tr j := fun i j hij e0 =>
    hij ((htr (tr i)).unique (Or.inl rfl) (Or.inl e0.symm))
  have hnp : ∀ i j, i ≠ j → partner W (tr i) ≠ tr j := fun i j hij e0 =>
    hij ((htr (tr i)).unique (Or.inl rfl) (Or.inr e0.symm))
  have hperf : ∀ i, Matched W i := perfect_of_m12 hW hm
  have hGval : ∀ i j, gramM V i j = sg (η i) * sg (η j) * inner ℝ (W (tr i)) (W (tr j)) := by
    intro i j
    show inner ℝ (sg (η i) • W (tr i)) (sg (η j) • W (tr j)) = _
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  have hcapV : ∀ i j, i ≠ j → |inner ℝ (V i) (V j)| ≤ (c : ℝ) := by
    intro i j hij
    have hns : ¬ Strong W (tr i) (tr j) := fun hs => hnp i j hij (partner_eq hW hs)
    have := cross_abs_le hW hm hS hca hcR (hne i j hij) hns
    show |inner ℝ (sg (η i) • W (tr i)) (sg (η j) • W (tr j))| ≤ (c : ℝ)
    rw [real_inner_smul_left, real_inner_smul_right, abs_mul, abs_mul, abs_sg, abs_sg,
        one_mul, one_mul]
    exact this
  have hLs : ∀ i j, castM (classQ k) i j = castM (classQ k) j i := fun i j => by
    rw [castM_classQ]; exact classM_symm k i j
  have hLd : ∀ i, castM (classQ k) i i = 1 := fun i => by rw [castM_classQ]; exact classM_diag k i
  have hLsQ : ∀ i j, classQ k i j = classQ k j i := fun i j => by
    simp only [classQ, Matrix.of_apply]; rw [class2_symm k i j]
  have hG1 : ∀ i j, |gramM V i j| ≤ 1 := by
    intro i j
    have := abs_real_inner_le_norm (V i) (V j)
    rw [hV i, hV j, one_mul] at this
    exact this
  have hGsym : ∀ i j, gramM V i j = gramM V j i := fun i j => by
    show inner ℝ (V i) (V j) = inner ℝ (V j) (V i)
    exact real_inner_comm _ _
  by_contra hle
  have hΛ : 1 / 2 * ∑ i, ∑ j, (gramM V i j - castM (classQ k) i j) ^ 2 ≤ (E : ℝ) := by
    rw [← lam_eq_half_frob V hV (castM (classQ k)) hLs hLd hcell]
    exact not_lt.mp hle
  -- the hypothesis in the definition of a gap, against every half-frame
  have hfarρ : ∀ ρ : Fin 12 → Fin 24, IsHalfFrame ρ → Llim (3 / 4) (s : ℝ) < Eall V ρ := by
    intro ρ hρ
    by_contra hcon
    exact fit_not_far hG hW hm htr η hρ hs0R hsR (by norm_num) hS (not_lt.mp hcon) hfar
  rcases hcls k with h4 | hex
  · obtain ⟨ρ, hρ, hL, hb⟩ := d4_sound h4
    have hEall : Eall V ρ ≤ (E : ℝ) := by
      rw [Eall_eq_half_frob V hV ρ]
      have e0 : ∑ i, ∑ j, (gramM V i j - gramM (fun k => root (ρ k)) i j) ^ 2
          = ∑ i, ∑ j, (gramM V i j - castM (classQ k) i j) ^ 2 :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hL i j]
      rw [e0]
      exact hΛ
    have := hfarρ ρ hρ
    linarith
  · obtain ⟨N, h, r, km, lo, hi, y, T, Dn, tot, hsym, hcuts, hbox, hdiag, hy, hDn, hT, hphi, hb⟩ :=
      hex
    -- the cuts are valid inequalities for `G`
    have hK : ∀ t, frob (castM (hQ (h t))) (gramM V) ≤ (r t : ℝ) := by
      intro t
      rcases hcuts t with ⟨ρ, hρd, hr⟩ | ⟨act, jj, bb, KK, hd, hr⟩
      · have hρ := isHalfFrame_of_distinct ρ hρd
        have hrR := (Rat.cast_le (K := ℝ)).mpr hr
        rw [Rat.cast_add, cast_err, Rat.cast_neg, Rat.cast_sub, Rat.cast_add,
          Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat, ← frob_cast, ← frob_cast] at hrR
        have h1 := frob_le_of_err (castM (hQ (h t))) (castM (-(classQ k - gramQ ρ))) (gramM V) hG1
        have hCe : ∀ i j, castM (classQ k - gramQ ρ) i j
            = castM (classQ k) i j - gramM (fun k => root (ρ k)) i j := by
          intro i j
          rw [gramM_root]
          simp only [castM, Matrix.sub_apply, Matrix.of_apply]
          push_cast
          rfl
        have hneg : frob (castM (-(classQ k - gramQ ρ))) (gramM V)
            = -frob (castM (classQ k - gramQ ρ)) (gramM V) := by
          unfold frob
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [castM, Matrix.neg_apply, Matrix.of_apply]
          push_cast
          ring
        have h2 := hfarρ ρ hρ
        rw [Eall_eq_half_frob V hV ρ] at h2
        have e : ∑ i, ∑ j, (gramM V i j - gramM (fun k => root (ρ k)) i j) ^ 2
            = ∑ i, ∑ j, (gramM V i j - castM (classQ k) i j) ^ 2
              + 2 * frob (castM (classQ k - gramQ ρ)) (gramM V)
              - 2 * frob (castM (classQ k - gramQ ρ)) (castM (classQ k))
              + frob (castM (classQ k - gramQ ρ)) (castM (classQ k - gramQ ρ)) := by
          unfold frob
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [hCe]
          ring
        rw [e] at h2
        rw [hneg] at h1
        linarith
      · have hrR := (Rat.cast_le (K := ℝ)).mpr hr
        rw [Rat.cast_add, Rat.cast_add, cast_err] at hrR
        have h1 :=
            frob_le_of_err (castM (hQ (h t))) (castM (defH (classQ k) act jj bb KK)) (gramM V) hG1
        have h2 : frob (castM (defH (classQ k) act jj bb KK)) (gramM V)
            = ∑ i,
                (defC (classQ k) act jj bb KK i : ℝ) * (gramM V i (jj i) + gramM V (jj i) i) := by
          rw [← frob_ind]
          unfold frob
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          congr 1
          simp only [castM, defH, Matrix.of_apply]
          rw [Rat.cast_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Rat.cast_mul, Rat.cast_add]
          congr 2 <;> split_ifs <;> simp
        have h3 : ∀ i, (defC (classQ k) act jj bb KK i : ℝ) * (gramM V i (jj i) + gramM V (jj i) i)
            ≤ (1 + inner ℝ (W (tr i)) (W (partner W (tr i))))
              + ((if act i then KK i - 1 else 0 : ℚ) : ℝ) := by
          intro i
          have hε : 0 ≤ 1 + inner ℝ (W (tr i)) (W (partner W (tr i))) := by
            have := neg_one_le_inner (hW.unit (tr i)) (hW.unit (partner W (tr i))); linarith
          by_cases ha : act i = true
          · obtain ⟨hij, hL0, hb1, hb2, hK0, hKb⟩ := hd i ha
            have hb1R : (318 / 625 : ℝ) < (bb i : ℝ) := by
              have := (Rat.cast_lt (K := ℝ)).mpr hb1; push_cast at this; exact this
            have hb2R : (bb i : ℝ) < 1 := by exact_mod_cast hb2
            have hK0R : (0 : ℝ) ≤ (KK i : ℝ) := by exact_mod_cast hK0
            have hKbR := (Rat.cast_le (K := ℝ)).mpr hKb
            push_cast at hKbR
            have hσ : |((sgnQ (classQ k i (jj i)) : ℚ) : ℝ) * sg (η i) * sg (η (jj i))| = 1 := by
              rw [abs_mul, abs_mul, abs_sg, abs_sg, mul_one, mul_one]
              unfold sgnQ
              split_ifs <;> simp
            have hcut :=
                defect_cut_one hW (hne i (jj i) hij) (hnp i (jj i) hij) hb1R hb2R hK0R hKbR hσ
            rw [← hGsym i (jj i), hGval i (jj i)]
            have e1 : (defC (classQ k) act jj bb KK i : ℝ)
                = ((KK i : ℝ) * (bb i : ℝ) - 318 / 625) *
                    ((sgnQ (classQ k i (jj i)) : ℚ) : ℝ) / 2 := by
              unfold defC
              rw [if_pos ha]
              push_cast
              ring
            have e2 : ((if act i then KK i - 1 else 0 : ℚ) : ℝ) = (KK i : ℝ) - 1 := by
              rw [if_pos ha]; push_cast; ring
            rw [e1, e2]
            linarith
          · have e1 : (defC (classQ k) act jj bb KK i : ℝ) = 0 := by
              unfold defC
              rw [if_neg ha]
              simp
            have e2 : ((if act i then KK i - 1 else 0 : ℚ) : ℝ) = 0 := by
              rw [if_neg ha]; simp
            rw [e1, e2]
            linarith
        have h4 := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin 12))) => h3 i
        rw [Finset.sum_add_distrib, sum_defect_transversal hW hm htr, ← Rat.cast_sum] at h4
        rw [h2] at h1
        linarith
    -- the entries of `G` lie in the box, which gives `Y_ij (G_ij − B_ij) ≤ 0`
    have hbnd : ∀ i j, (lo i j : ℝ) ≤ gramM V i j ∧ gramM V i j ≤ (hi i j : ℝ) := by
      intro i j
      by_cases hij : i = j
      · subst hij
        have e1 : gramM V i i = 1 := inner_self_of_unit (hV i)
        have e2 : (lo i i : ℝ) = 1 := by exact_mod_cast (hdiag i).1
        have e3 : (hi i i : ℝ) = 1 := by exact_mod_cast (hdiag i).2
        rw [e1, e2, e3]
        exact ⟨le_rfl, le_rfl⟩
      · obtain ⟨b1, b2⟩ := cell_bounds (hcell i j hij) (hcapV i j hij)
        have c1 : castM (classQ k) i j = ((classQ k i j : ℚ) : ℝ) := rfl
        rw [c1, cellLo_cast] at b1
        rw [c1, cellHi_cast] at b2
        have d1 : (lo i j : ℝ) ≤ (cellLoQ (classQ k i j) c : ℝ) := Rat.cast_le.mpr (hbox i j hij).1
        have d2 : (cellHiQ (classQ k i j) c : ℝ) ≤ (hi i j : ℝ) := Rat.cast_le.mpr (hbox i j hij).2
        exact ⟨d1.trans b1, b2.trans d2⟩
    have hYB : ∀ i j, castM (yQ y (2 ^ 30)) i j
        * (gramM V i j - castM (boxB lo hi (yQ y (2 ^ 30))) i j) ≤ 0 := by
      intro i j
      obtain ⟨b1, b2⟩ := hbnd i j
      by_cases hy0 : 0 ≤ yQ y (2 ^ 30) i j
      · have e : castM (boxB lo hi (yQ y (2 ^ 30))) i j = (hi i j : ℝ) := by
          simp only [castM, boxB, Matrix.of_apply]
          rw [if_pos hy0]
        rw [e]
        have hy0R : (0 : ℝ) ≤ castM (yQ y (2 ^ 30)) i j := Rat.cast_nonneg.mpr hy0
        exact mul_nonpos_of_nonneg_of_nonpos hy0R (by linarith)
      · have e : castM (boxB lo hi (yQ y (2 ^ 30))) i j = (lo i j : ℝ) := by
          simp only [castM, boxB, Matrix.of_apply]
          rw [if_neg hy0]
        rw [e]
        have hy0R : castM (yQ y (2 ^ 30)) i j ≤ (0 : ℝ) := by
          have h0 : yQ y (2 ^ 30) i j ≤ 0 := (not_le.mp hy0).le
          have : ((yQ y (2 ^ 30) i j : ℚ) : ℝ) ≤ 0 := by exact_mod_cast h0
          exact this
        exact mul_nonpos_of_nonpos_of_nonneg hy0R (by linarith)
    have hM : ∀ i j, castM (mQ y h km) i j = castM (yQ y (2 ^ 30)) i j
        + 2 * ∑ t, ((km t : ℚ) : ℝ) / 2 ^ 30 * castM (hQ (h t)) i j := by
      intro i j
      simp only [castM, mQ, yQ, Matrix.of_apply]
      push_cast
      rfl
    have hmsym : ∀ i j, mQ y h km i j = mQ y h km j i := by
      intro i j
      simp only [mQ, hQ, Matrix.of_apply]
      rw [hy i j]
      congr 2
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [hsym t i j]
    have hA : (castM (classQ k) - (1 / 2 : ℝ) • castM (mQ y h km)).IsHermitian :=
      Matrix.IsHermitian.ext fun i j => by
        simp only [Matrix.sub_apply, Matrix.smul_apply, star_trivial, smul_eq_mul]
        rw [hLs j i]
        simp only [castM, Matrix.of_apply]
        rw [hmsym j i]
    have hDnR : (0 : ℝ) < (Dn : ℝ) := by exact_mod_cast hDn
    have hD := phiCert_sound hphi (Dn : ℝ) hDnR _ hA (fun i j => by
      have h1 := congrArg (Rat.cast : ℚ → ℝ) (hT i j)
      push_cast at h1
      simp only [castM, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      rw [h1]
      field_simp)
    have hbR := (Rat.cast_lt (K := ℝ)).mpr hb
    rw [Rat.cast_sub, Rat.cast_sub, Rat.cast_sub, Rat.cast_add, Rat.cast_mul,
      Rat.cast_mul, Rat.cast_mul, ← frob_cast, ← frob_cast, ← frob_cast, Rat.cast_sum] at hbR
    push_cast at hbR
    have hfin := class_excluded (ι := Fin N) V hV (castM (classQ k)) (castM (yQ y (2 ^ 30)))
      (castM (boxB lo hi (yQ y (2 ^ 30)))) hLs hLd hcell (fun t => castM (hQ (h t)))
      (fun t => ((km t : ℚ) : ℝ) / 2 ^ 30) (fun t => (r t : ℝ)) (fun t => by positivity) hK hYB
      (castM (mQ y h km)) hM hA (E : ℝ) (by
        push_cast
        linarith)
    exact hle hfin

end

end D4Packing.Bridge
