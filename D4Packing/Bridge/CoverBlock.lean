/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib
import D4Packing.Bridge.Lagrange
import D4Packing.Bridge.LemmaD5Statement

/-!
# The discards of the search for Lemma D.6

The two ways in which the proof of Lemma D.6 (Section D.6) discards a candidate rounding of `n`
vectors. For `n` unit vectors of `ℝ⁴` whose inner products lie in the cells of a matrix of letters
(twice a rounding: entries `−1, 0, 1` for `−½, 0, ½`, diagonal `2`), the line energy is at least the
eigenvalue bound for `𝒟` (`phi_dead`) and at least a bound of the form (D.5) with `M = Y`
(`lag_dead`). The eigenvalues enter through enclosures of the eigenvalues of explicit integer
matrices (`EigEncl`), the form in which the deposit's program `c26_levels.py` certifies them. Also
the line energy of a sub-family (`en_le_enS`).
-/

namespace D4Packing.Bridge
open Finset
noncomputable section

/-- Twice the line energy of `n` vectors: the sum of `dist(x_ij, {−½, 0, ½})²` over the ordered
pairs `i ≠ j`. -/
def En {n : ℕ} (u : Fin n → E4) : ℝ := ∑ i, ∑ j, if i ≠ j then dist3sq (inner ℝ (u i) (u j)) else 0

theorem en_eq_frob {n : ℕ} (u : Fin n → E4) (hu : ∀ i, ‖u i‖ = 1) (L : Matrix (Fin n) (Fin n) ℝ)
    (hLd : ∀ i, L i i = 1) (hcell : ∀ i j, i ≠ j → InCell (L i j) (inner ℝ (u i) (u j))) :
    En u = ∑ i, ∑ j, (gramM u i j - L i j) ^ 2 := by
  unfold En
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · subst hij
    rw [if_neg (not_not.mpr rfl)]
    simp only [gramM, Matrix.of_apply]
    rw [inner_self_of_unit (hu i), hLd i]
    ring
  · rw [if_pos hij, dist3sq_of_cell (hcell i j hij)]
    simp [gramM]

theorem frob_smul_smul {n : ℕ} (s : ℝ) (X Z : Matrix (Fin n) (Fin n) ℝ) :
    frob (s • X) (s • Z) = s ^ 2 * frob X Z := by
  unfold frob
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.smul_apply, smul_eq_mul]
  ring

/-- (D.5) with `M = Y` for `n` vectors, scaled by `s`: if the inner products of `n` unit vectors lie
in the cells of `L` (unit diagonal), `Y_ij (G_ij − B_ij) ≤ 0`, and `T = s (L − Y/2)` is symmetric,
then `𝒟(T)/s² + ½⟨Y, L⟩ − ⅛‖Y‖_F² − ½⟨Y, B⟩` is at most the line energy (with `𝒟` at rank
`min{4, n}`, through its eigenvalue bound `Dlow`). -/
theorem block_bound {n : ℕ} (u : Fin n → E4) (hu : ∀ i, ‖u i‖ = 1)
    (L Y B : Matrix (Fin n) (Fin n) ℝ)
    (hLd : ∀ i, L i i = 1) (hcell : ∀ i j, i ≠ j → InCell (L i j) (inner ℝ (u i) (u j)))
    (hY : ∀ i j, Y i j * (inner ℝ (u i) (u j) - B i j) ≤ 0)
    (s : ℝ) (hs : 0 < s) (T : Matrix (Fin n) (Fin n) ℝ) (hT : T.IsHermitian)
    (hTe : ∀ i j, T i j = s * (L i j - Y i j / 2)) :
    Dlow T hT (min 4 n) / s ^ 2 + 1 / 2 * frob Y L - 1 / 8 * frob Y Y - 1 / 2 * frob Y B ≤
        1 / 2 * En u := by
  obtain rfl : T = s • L - (1 / 2 : ℝ) • (s • Y) := by
    ext i j
    rw [hTe i j]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hG : ∀ i j, gramM (fun i => Real.sqrt s • u i) i j = s * inner ℝ (u i) (u j) := by
    intro i j
    simp only [gramM, Matrix.of_apply]
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, Real.mul_self_sqrt hs.le]
  have h := eq_lagrange (ι := Fin 0) (gramM fun i => Real.sqrt s • u i)
    (gramM_posSemidef _) (min 4 n)
    (min_le_right _ _) (le_min (gramM_rank _) ((Matrix.rank_le_card_width _).trans (by simp)))
    (s • L) (s • Y) (s • B) (fun t => t.elim0) (fun t => t.elim0) (fun t => t.elim0)
        (fun t => t.elim0)
    (fun t => t.elim0)
    (fun i j => by
      rw [hG]
      simp only [Matrix.smul_apply, smul_eq_mul]
      have e : s * Y i j * (s * inner ℝ (u i) (u j) - s * B i j)
          = s ^ 2 * (Y i j * (inner ℝ (u i) (u j) - B i j)) := by ring
      rw [e]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg s) (hY i j))
    (s • Y) (fun i j => by simp) hT
  have hR :
      ∑ i, ∑ j, (gramM (fun i => Real.sqrt s • u i) i j - (s • L) i j) ^ 2 = s ^ 2 * En u := by
    rw [en_eq_frob u hu L hLd hcell, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hG]
    simp only [Matrix.smul_apply, smul_eq_mul, gramM, Matrix.of_apply]
    ring
  rw [frob_smul_smul, frob_smul_smul, frob_smul_smul, hR] at h
  simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero] at h
  have hs2 : 0 < s ^ 2 := by positivity
  have e : (1 / 2 * En u - 1 / 2 * frob Y L + 1 / 8 * frob Y Y + 1 / 2 * frob Y B) * s ^ 2
      = 1 / 2 * (s ^ 2 * En u) - 1 / 2 * (s ^ 2 * frob Y L) + 1 / 8 * (s ^ 2 * frob Y Y)
        + 1 / 2 * (s ^ 2 * frob Y B) := by ring
  have h3 : Dlow (s • L - (1 / 2 : ℝ) • (s • Y)) hT (min 4 n) / s ^ 2
      ≤ 1 / 2 * En u - 1 / 2 * frob Y L + 1 / 8 * frob Y Y + 1 / 2 * frob Y B := by
    rw [div_le_iff₀ hs2, e]
    linarith
  linarith

/-! ### Eigenvalue enclosures of an explicit integer matrix -/

/-- An integer matrix as a real matrix. -/
def castZ {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j => (T i j : ℝ)

/-- An eigenvalue enclosure: the integer matrix `T` is symmetric and its `l`-th largest eigenvalue
(with multiplicity, `l = 0, …, n − 1`) lies in `[lo_l, hi_l]`, as the deposit's function
`rawphi_lower` derives from enclosures of the roots of the exact characteristic polynomial. -/
def EigEncl {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) (lo hi : Fin n → ℚ) : Prop :=
  ∃ hT : (castZ T).IsHermitian, ∀ l : Fin n,
    (lo l : ℝ) ≤ eigM (castZ T) hT l.val ∧ eigM (castZ T) hT l.val ≤ (hi l : ℝ)

/-- The term of `rawphi_lower` for the `l`-th largest eigenvalue with enclosure `[lo, hi]`: for
`l ≥ 4`, `lo²` if `lo > 0`, else `hi²` if `hi < 0`, else `0`; for `l < 4`, `hi²` if `hi < 0`, else
`0`. -/
def rawTerm (l : ℕ) (lo hi : ℚ) : ℚ :=
  if 4 ≤ l then (if 0 < lo then lo ^ 2 else if hi < 0 then hi ^ 2
      else 0) else (if hi < 0 then hi ^ 2 else 0)

/-- The value of `rawphi_lower`: a lower bound for `2𝒟(T) = Σ_{l<4} min{μ_l, 0}² + Σ_{l≥4} μ_l²`
from the enclosures of the eigenvalues `μ_l`. -/
def rawLow {n : ℕ} (lo hi : Fin n → ℚ) : ℚ := ∑ l : Fin n, rawTerm l.val (lo l) (hi l)

/-- An eigenvalue enclosure of `T` whose bound `rawLow` exceeds `b`, so that `2𝒟(T) > b`. -/
def RawPhiGt {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) (b : ℚ) : Prop :=
  ∃ lo hi : Fin n → ℚ, EigEncl T lo hi ∧ b < rawLow lo hi

theorem dlow_fin {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) :
    2 * Dlow A hA (min 4 n)
      = ∑ l : Fin n,
          if l.val < 4 then (min (eigM A hA l.val) 0) ^ 2 else (eigM A hA l.val) ^ 2 := by
  unfold Dlow
  rw [Fin.sum_univ_eq_sum_range
    (fun l => if l < 4 then (min (eigM A hA l) 0) ^ 2 else (eigM A hA l) ^ 2) n,
    ← Finset.sum_range_add_sum_Ico _ (min_le_right 4 n)]
  have e1 : ∑ l ∈ Finset.range (min 4 n), (min (eigM A hA l) 0) ^ 2
      = ∑ l ∈ Finset.range (min 4 n),
          (if l < 4 then (min (eigM A hA l) 0) ^ 2 else (eigM A hA l) ^ 2) :=
    Finset.sum_congr rfl fun l hl => by
      rw [if_pos (lt_of_lt_of_le (Finset.mem_range.mp hl) (min_le_left 4 n))]
  have e2 : ∑ l ∈ Finset.Ico (min 4 n) n, (eigM A hA l) ^ 2
      = ∑ l ∈ Finset.Ico (min 4 n) n,
          (if l < 4 then (min (eigM A hA l) 0) ^ 2 else (eigM A hA l) ^ 2) :=
    Finset.sum_congr rfl fun l hl => by
      have h1 := Finset.mem_Ico.mp hl
      rw [if_neg (by omega)]
  rw [e1, e2]
  ring

theorem rawLow_le {n : ℕ} {T : Matrix (Fin n) (Fin n) ℤ} {lo hi : Fin n → ℚ}
    (hT : (castZ T).IsHermitian)
    (h : ∀ l : Fin n, (lo l : ℝ) ≤ eigM (castZ T) hT l.val ∧ eigM (castZ T) hT l.val ≤ (hi l : ℝ)) :
    ((rawLow lo hi : ℚ) : ℝ) ≤ 2 * Dlow (castZ T) hT (min 4 n) := by
  rw [dlow_fin]
  unfold rawLow
  rw [Rat.cast_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  obtain ⟨h1, h2⟩ := h l
  unfold rawTerm
  by_cases h4 : l.val < 4
  · rw [if_neg (by omega), if_pos h4]
    by_cases hh : hi l < 0
    · rw [if_pos hh]
      have hhR : ((hi l : ℚ) : ℝ) < 0 := by exact_mod_cast hh
      rw [min_eq_left (by linarith)]
      push_cast
      nlinarith
    · rw [if_neg hh]
      push_cast
      positivity
  · rw [if_pos (by omega), if_neg h4]
    by_cases hl : 0 < lo l
    · rw [if_pos hl]
      have hlR : (0 : ℝ) < ((lo l : ℚ) : ℝ) := by exact_mod_cast hl
      push_cast
      nlinarith
    · rw [if_neg hl]
      by_cases hh : hi l < 0
      · rw [if_pos hh]
        have hhR : ((hi l : ℚ) : ℝ) < 0 := by exact_mod_cast hh
        push_cast
        nlinarith
      · rw [if_neg hh]
        push_cast
        positivity

/-- A discard by the eigenvalue bound (Section D.6, proof of Lemma D.6): if the inner products of
`n` unit vectors lie in the cells of `T/2` (`T` an integer matrix with diagonal `2`) and an
eigenvalue enclosure gives `2𝒟(T) > 8b`, then the line energy exceeds `b`. -/
theorem phi_dead {n : ℕ} (u : Fin n → E4) (hu : ∀ i, ‖u i‖ = 1) (T : Matrix (Fin n) (Fin n) ℤ)
    (hd : ∀ i, T i i = 2) (hcell : ∀ i j, i ≠ j → InCell ((T i j : ℝ) / 2) (inner ℝ (u i) (u j)))
    (b : ℚ) (h : RawPhiGt T (8 * b)) : (2 * b : ℝ) < En u := by
  obtain ⟨lo, hi, ⟨hT, he⟩, hb⟩ := h
  have hraw := rawLow_le hT he
  have hbR : ((8 * b : ℚ) : ℝ) < ((rawLow lo hi : ℚ) : ℝ) := by exact_mod_cast hb
  have hblock := block_bound u hu (Matrix.of fun i j => (T i j : ℝ) / 2) 0 0
    (fun i => by simp only [Matrix.of_apply]; rw [hd i]; norm_num) hcell (fun i j =>
        by simp) 2 (by norm_num)
    (castZ T) hT (fun i j => by simp only [castZ, Matrix.of_apply, Matrix.zero_apply]; ring)
  have z1 : ∀ X : Matrix (Fin n) (Fin n) ℝ, frob (0 : Matrix (Fin n) (Fin n) ℝ) X = 0 := fun X => by
    simp [frob]
  simp only [z1] at hblock
  push_cast at hbR
  linarith

/-! ### The Lagrangian discard -/

theorem inCell_one {x : ℝ} (h : InCell (((1 : ℤ) : ℝ) / 2) x) : 1 / 4 ≤ x := by
  rcases h with ⟨h, _⟩ | ⟨h, _, _⟩ | ⟨_, h1⟩
  · norm_num at h
  · norm_num at h
  · exact h1

theorem inCell_zero {x : ℝ} (h : InCell (((0 : ℤ) : ℝ) / 2) x) : -(1 / 4) ≤ x ∧ x ≤ 1 / 4 := by
  rcases h with ⟨h, _⟩ | ⟨_, h1, h2⟩ | ⟨h, _⟩
  · norm_num at h
  · exact ⟨h1, h2⟩
  · norm_num at h

theorem inCell_negone {x : ℝ} (h : InCell (((-1 : ℤ) : ℝ) / 2) x) : x ≤ -(1 / 4) := by
  rcases h with ⟨_, h1⟩ | ⟨h, _, _⟩ | ⟨h, _⟩
  · exact h1
  · norm_num at h
  · norm_num at h

/-- The cap `a = 891/1024 = 3564/4096` of Lemma D.6. -/
def a26 : ℚ := 891 / 1024

/-- The end `B_ij` of the cell of the letter `l ∈ {−1, 0, 1}` chosen by the sign of `y ≠ 0`, as in
the deposit's function `check_lagr`: for `y > 0` the upper end (`a`, `¼`, `−¼` for `l = 1, 0, −1`),
for `y < 0` the lower end (`¼`, `−¼`, `−a`). -/
def endB (l y : ℤ) : ℚ :=
  if 0 < y then (if l = 1 then a26 else if l = 0 then 1 / 4 else -(1 / 4))
  else (if l = 1 then 1 / 4 else if l = 0 then -(1 / 4) else -a26)

theorem end_ok {l y : ℤ} {x : ℝ} (hl : l = -1 ∨ l = 0 ∨ l = 1) (hc : InCell ((l : ℝ) / 2) x)
    (hx : |x| ≤ 891 / 1024) (hy : y ≠ 0) : (y : ℝ) * (x - ((endB l y : ℚ) : ℝ)) ≤ 0 := by
  have hx' := abs_le.mp hx
  unfold endB
  rcases lt_or_gt_of_ne hy with hneg | hpos
  · rw [if_neg (not_lt.mpr hneg.le)]
    have hyR : (y : ℝ) ≤ 0 := by exact_mod_cast hneg.le
    refine mul_nonpos_of_nonpos_of_nonneg hyR ?_
    rcases hl with rfl | rfl | rfl
    · norm_num [a26]
      linarith [hx'.1]
    · have := inCell_zero hc
      norm_num
      linarith [this.1]
    · have := inCell_one hc
      norm_num
      linarith
  · rw [if_pos hpos]
    have hyR : (0 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hpos.le
    refine mul_nonpos_of_nonneg_of_nonpos hyR ?_
    rcases hl with rfl | rfl | rfl
    · have := inCell_negone hc
      norm_num
      linarith
    · have := inCell_zero hc
      norm_num
      linarith [this.2]
    · norm_num [a26]
      linarith [hx'.2]

/-- A Lagrangian discard, as the deposit's function `check_lagr` tests it: a symmetric integer
matrix `y` (`Y = y/2^q`) with an eigenvalue enclosure of `T = 2^q U − y = 2^{q+1}(L − Y/2)`
(`L = U/2`) such that `b < rawLow(T)/(2·4^{q+1}) + lin/(2·2^q) − sq/(8·4^q)`, where
`lin = Σ_{i≠j, y_ij≠0} y_ij (U_ij/2 − B_ij)` and `sq = Σ_{i,j} y_ij²`; the right side is at most
`𝒟(L − Y/2) + ½⟨Y, L − B⟩ − ⅛‖Y‖_F²`, the right side of (D.5) with `M = Y`. -/
def LagGt {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) (b : ℚ) : Prop :=
  ∃ (q : ℕ) (y : Matrix (Fin n) (Fin n) ℤ) (lo hi : Fin n → ℚ),
    (∀ i j, y i j = y j i)
    ∧ EigEncl (Matrix.of fun i j => 2 ^ q * U i j - y i j) lo hi
    ∧ b < rawLow lo hi / (2 * 4 ^ (q + 1))
        + (∑ i, ∑ j, if i = j ∨ y i j = 0 then 0
            else (y i j : ℚ) * ((U i j : ℚ) / 2 - endB (U i j) (y i j))) / (2 * 2 ^ q)
        - (∑ i, ∑ j, (y i j : ℚ) ^ 2) / (8 * 4 ^ q)

/-- A Lagrangian discard (Section D.6, proof of Lemma D.6): if the inner products of `n` unit
vectors lie in the cells of `U/2` at cap `891/1024` and `LagGt U b`, then the line energy exceeds
`b`. -/
theorem lag_dead {n : ℕ} (u : Fin n → E4) (hu : ∀ i, ‖u i‖ = 1) (U : Matrix (Fin n) (Fin n) ℤ)
    (hd : ∀ i, U i i = 2) (hlet : ∀ i j, i ≠ j → U i j = -1 ∨ U i j = 0 ∨ U i j = 1)
    (hcell : ∀ i j, i ≠ j → InCell ((U i j : ℝ) / 2) (inner ℝ (u i) (u j)))
    (hcap : ∀ i j, i ≠ j → |inner ℝ (u i) (u j)| ≤ 891 / 1024) (b : ℚ) (h : LagGt U b) :
    (2 * b : ℝ) < En u := by
  obtain ⟨q, y, lo, hi, -, ⟨hT, he⟩, hb⟩ := h
  have hraw := rawLow_le hT he
  have hq : (0 : ℝ) < 2 ^ q := by positivity
  set L : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => (U i j : ℝ) / 2 with hL
  set Yr : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => (y i j : ℝ) / 2 ^ q with hYr
  set B : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
    if i = j ∨ y i j = 0 then (U i j : ℝ) / 2 else ((endB (U i j) (y i j) : ℚ) : ℝ) with hB
  have hLd : ∀ i, L i i = 1 := fun i => by
    simp only [hL, Matrix.of_apply]; rw [hd i]; norm_num
  have hY : ∀ i j, Yr i j * (inner ℝ (u i) (u j) - B i j) ≤ 0 := by
    intro i j
    simp only [hYr, hB, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij
      rw [if_pos (Or.inl rfl), inner_self_of_unit (hu i), hd i]
      norm_num
    · by_cases hy0 : y i j = 0
      · rw [hy0]; simp
      · rw [if_neg (not_or.mpr ⟨hij, hy0⟩), div_mul_eq_mul_div]
        exact div_nonpos_of_nonpos_of_nonneg
          (end_ok (hlet i j hij) (hcell i j hij) (hcap i j hij) hy0) hq.le
  have hblock := block_bound u hu L Yr B hLd hcell hY (2 ^ (q + 1)) (by positivity)
    (castZ (Matrix.of fun i j => 2 ^ q * U i j - y i j)) hT (fun i j => by
      simp only [castZ, hL, hYr, Matrix.of_apply]
      push_cast
      field_simp
      ring)
  have Elin : ((∑ i, ∑ j, if i = j ∨ y i j = 0 then 0
      else (y i j : ℚ) * ((U i j : ℚ) / 2 - endB (U i j) (y i j)) : ℚ) : ℝ)
      = 2 ^ q * (frob Yr L - frob Yr B) := by
    unfold frob
    rw [Rat.cast_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Rat.cast_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hYr, hL, hB, Matrix.of_apply]
    by_cases hc : i = j ∨ y i j = 0
    · rw [if_pos hc, if_pos hc, sub_self, mul_zero]
      norm_num
    · rw [if_neg hc, if_neg hc]
      push_cast
      field_simp
  have Esq : ((∑ i, ∑ j, (y i j : ℚ) ^ 2 : ℚ) : ℝ) = 4 ^ q * frob Yr Yr := by
    unfold frob
    rw [Rat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Rat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hYr, Matrix.of_apply]
    have e4 : (4 : ℝ) ^ q = 2 ^ q * 2 ^ q := by
      rw [← mul_pow]; norm_num
    rw [e4]
    push_cast
    field_simp
  have hbR := (Rat.cast_lt (K := ℝ)).mpr hb
  simp only [Rat.cast_sub, Rat.cast_add, Rat.cast_div, Rat.cast_mul, Rat.cast_pow,
      Rat.cast_ofNat] at hbR
  rw [Elin, Esq] at hbR
  have e3 : ((2 : ℝ) ^ (q + 1)) ^ 2 = 4 ^ (q + 1) := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [e3] at hblock
  have h4 : (0 : ℝ) < 4 ^ (q + 1) := by positivity
  have h4q : (0 : ℝ) < 4 ^ q := by positivity
  have t1 : ((rawLow lo hi : ℚ) : ℝ) / (2 * 4 ^ (q + 1))
      ≤ Dlow (castZ (Matrix.of fun i j => 2 ^ q * U i j - y i j)) hT (min 4 n) / 4 ^ (q + 1) := by
    have e : ((rawLow lo hi : ℚ) : ℝ) / (2 * 4 ^ (q + 1)) =
        ((rawLow lo hi : ℚ) : ℝ) / 2 / 4 ^ (q + 1) := by
      field_simp
    rw [e, div_eq_mul_inv, div_eq_mul_inv _ ((4 : ℝ) ^ (q + 1))]
    exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr h4.le)
  have t2 : (2 : ℝ) ^ q * (frob Yr L - frob Yr B) / (2 * 2 ^ q) =
      1 / 2 * frob Yr L - 1 / 2 * frob Yr B := by
    field_simp
  have t3 : (4 : ℝ) ^ q * frob Yr Yr / (8 * 4 ^ q) = 1 / 8 * frob Yr Yr := by
    field_simp
  rw [t2, t3] at hbR
  linarith

/-! ### The energy of a sub-family -/

/-- `dist(x_ij, {−½, 0, ½})²` for `i ≠ j`, `0` for `i = j`. -/
def gE (v : Fin 12 → E4) (i j : Fin 12) : ℝ := if i ≠ j then dist3sq (inner ℝ (v i) (v j)) else 0

theorem gE_nonneg (v : Fin 12 → E4) (i j : Fin 12) : 0 ≤ gE v i j := by
  unfold gE
  split_ifs
  · exact dist3sq_nonneg _
  · exact le_rfl

theorem gE_symm (v : Fin 12 → E4) (i j : Fin 12) : gE v i j = gE v j i := by
  unfold gE
  by_cases h : i = j
  · subst h; rfl
  · rw [if_pos h, if_pos (Ne.symm h), real_inner_comm]

theorem gE_self (v : Fin 12 → E4) (i : Fin 12) : gE v i i = 0 := by
  unfold gE
  rw [if_neg (not_not.mpr rfl)]

/-- Twice the line energy of the vectors with index in `S`. -/
def EnS (v : Fin 12 → E4) (S : Finset (Fin 12)) : ℝ := ∑ i ∈ S, ∑ j ∈ S, gE v i j

/-- The line energy of a sub-family, with signs changed, is at most that of the vectors with index
in `S`; used for the first `k` vectors and for the blocks of the discards in the proof of Lemma D.6.
-/
theorem en_le_enS {n : ℕ} (v : Fin 12 → E4) (S : Finset (Fin 12)) (f : Fin n → Fin 12)
    (hf : Function.Injective f) (hS : ∀ a, f a ∈ S) (t : Fin n → ℝ) (ht : ∀ a, t a = 1 ∨ t a = -1) :
    En (fun a => t a • v (f a)) ≤ EnS v S := by
  have hg : ∀ a b, (if a ≠ b then dist3sq (inner ℝ (t a • v (f a)) (t b • v (f b))) else 0)
      = gE v (f a) (f b) := by
    intro a b
    unfold gE
    by_cases hab : a = b
    · subst hab; simp
    · rw [if_pos hab, if_pos (fun h => hab (hf h)), real_inner_smul_left, real_inner_smul_right]
      rcases ht a with h1 | h1 <;> rcases ht b with h2 | h2 <;> rw [h1, h2] <;> simp [dist3sq_neg]
  have hsub : (Finset.univ.image f) ⊆ S := fun i hi => by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
    exact hS a
  unfold En EnS
  calc ∑ a, ∑ b, (if a ≠ b then dist3sq (inner ℝ (t a • v (f a)) (t b • v (f b))) else 0)
      = ∑ a, ∑ b, gE v (f a) (f b) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hg a b
    _ = ∑ i ∈ Finset.univ.image f, ∑ j ∈ Finset.univ.image f, gE v i j := by
        rw [Finset.sum_image (fun a _ b _ h => hf h)]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_image (fun a _ b _ h => hf h)]
    _ ≤ ∑ i ∈ S, ∑ j ∈ Finset.univ.image f, gE v i j :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun i _ _ => Finset.sum_nonneg fun j _ => gE_nonneg v i j)
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, gE v i j :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun j _ _ => gE_nonneg v i j)

end

end D4Packing.Bridge
