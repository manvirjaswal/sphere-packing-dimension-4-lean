/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Bridge.EigMat
import D4Packing.Bridge.PairSum
import D4Packing.Bridge.HalfFrame

/-!
# The bound (D.5): exclusion with cuts

Method (ii) of Section D.4. The cells of a pattern `L` (the intervals that round to its entries),
the line energy `Λ = ½‖G − L‖_F²` of 12 unit vectors whose Gram matrix `G` lies in these cells, and
the bound (D.5) on `Λ`, with `𝒟(A)`, half the squared distance from `A` to the positive semidefinite
matrices of rank at most `4`, bounded below through the eigenvalues of `A` (`Dlow`). Here
`frob X Y = ⟨X, Y⟩` and `gramM V` is the Gram matrix of `V`.
-/

namespace D4Packing.Bridge
open Finset
noncomputable section

variable {n : ℕ}

/-- `⟨X, Y⟩ = Σ_{i,j} X_ij Y_ij`. -/
def frob (X Y : Matrix (Fin n) (Fin n) ℝ) : ℝ := ∑ i, ∑ j, X i j * Y i j

/-- The eigenvalue expression `½ (Σ_{l<r} min{μ_l, 0}² + Σ_{l≥r} μ_l²)` for `𝒟(A)` with rank bound
`r`, `μ_0 ≥ μ_1 ≥ …` the eigenvalues of the symmetric matrix `A`; by `dist_psd_rank_ge` it is at
most `½‖G′ − A‖_F²` for every positive semidefinite `G′` of rank at most `r`. -/
def Dlow (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (r : ℕ) : ℝ :=
  1 / 2 * (∑ l ∈ Finset.range r, (min (eigM A hA l) 0) ^ 2 +
      ∑ l ∈ Finset.Ico r n, (eigM A hA l) ^ 2)

/-- Completing the square: for `G` positive semidefinite of rank `≤ r` and `½⟨M, G⟩ ≤ c`,
`½‖G − L‖² ≥ 𝒟(L − M/2) + ½⟨M, L⟩ − ⅛‖M‖² − c`. -/
theorem lagrange_core (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosSemidef) (r : ℕ) (hr : r ≤ n)
    (hrank : G.rank ≤ r) (L M : Matrix (Fin n) (Fin n) ℝ) (hA : (L - (1 / 2 : ℝ) • M).IsHermitian)
    (c : ℝ) (hc : 1 / 2 * frob M G ≤ c) :
    Dlow (L - (1 / 2 : ℝ) • M) hA r + 1 / 2 * frob M L - 1 / 8 * frob M M - c
      ≤ 1 / 2 * ∑ i, ∑ j, (G i j - L i j) ^ 2 := by
  have h := dist_psd_rank_ge (L - (1 / 2 : ℝ) • M) hA G hG r hr hrank
  have e : ∀ i j, ((L - (1 / 2 : ℝ) • M) i j - G i j) ^ 2
      = (G i j - L i j) ^ 2 + M i j * G i j - M i j * L i j + 1 / 4 * (M i j * M i j) := by
    intro i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => e i j] at h
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  unfold Dlow frob
  unfold frob at hc
  linarith

/-- **(D.5).** Let `⟨K_t, G⟩ ≤ r_t` be linear inequalities valid for `G`, and `Y`, `B` matrices with
`Y_ij (G_ij − B_ij) ≤ 0`. For `w_t ≥ 0` and `M = Y + 2 Σ_t w_t K_t`,
`Λ ≥ 𝒟(L − M/2) + ½⟨M, L⟩ − ⅛‖M‖_F² − ½⟨Y, B⟩ − Σ_t w_t r_t`. (Here `Λ` is `½‖G − L‖_F²`, `G` is any
positive semidefinite matrix of rank at most `r`, `L − M/2` is assumed symmetric, and `𝒟` is
replaced by its eigenvalue lower bound `Dlow`.) -/
theorem eq_lagrange {ι : Type*} [Fintype ι] (G : Matrix (Fin n) (Fin n) ℝ)
    (hG : G.PosSemidef) (r : ℕ) (hr : r ≤ n) (hrank : G.rank ≤ r)
    (L Y B : Matrix (Fin n) (Fin n) ℝ)
    (K : ι → Matrix (Fin n) (Fin n) ℝ) (w rr : ι → ℝ) (hw : ∀ t, 0 ≤ w t)
    (hK : ∀ t, frob (K t) G ≤ rr t) (hY : ∀ i j, Y i j * (G i j - B i j) ≤ 0)
    (M : Matrix (Fin n) (Fin n) ℝ) (hM : ∀ i j, M i j = Y i j + 2 * ∑ t, w t * K t i j)
    (hA : (L - (1 / 2 : ℝ) • M).IsHermitian) :
    Dlow (L - (1 / 2 : ℝ) • M) hA r + 1 / 2 * frob M L - 1 / 8 * frob M M - 1 / 2 * frob Y B
        - ∑ t, w t * rr t
      ≤ 1 / 2 * ∑ i, ∑ j, (G i j - L i j) ^ 2 := by
  have hMG : frob M G = frob Y G + 2 * ∑ t, w t * frob (K t) G := by
    unfold frob
    have e : ∀ i j, M i j * G i j = Y i j * G i j + 2 * ∑ t, w t * (K t i j * G i j) := by
      intro i j
      rw [hM, add_mul, mul_assoc, Finset.sum_mul]
      congr 2
      refine Finset.sum_congr rfl fun t _ => ?_
      ring
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => e i j]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 2
    have : ∀ i : Fin n, ∑ j, ∑ t, w t * (K t i j * G i j) = ∑ t, ∑ j, w t * (K t i j * G i j) :=
      fun i => Finset.sum_comm
    rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  have hYG : frob Y G ≤ frob Y B := by
    unfold frob
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have := hY i j
    linarith
  have hKs : ∑ t, w t * frob (K t) G ≤ ∑ t, w t * rr t :=
    Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hK t) (hw t)
  have h := lagrange_core G hG r hr hrank L M hA (1 / 2 * frob Y B + ∑ t, w t * rr t)
    (by rw [hMG]; linarith)
  linarith

/-! ### The Gram matrix of vectors of ℝ⁴ -/

/-- The Gram matrix of `n` vectors. -/
def gramM (V : Fin n → E4) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => inner ℝ (V i) (V j)

/-- The `n × 4` matrix of the coordinates. -/
def coordM (V : Fin n → E4) : Matrix (Fin n) (Fin 4) ℝ := Matrix.of fun i c => V i c

theorem gramM_eq (V : Fin n → E4) : gramM V = coordM V * (coordM V).conjTranspose := by
  ext i j
  simp [gramM, coordM, Matrix.mul_apply, PiLp.inner_apply, mul_comm]

theorem gramM_posSemidef (V : Fin n → E4) : (gramM V).PosSemidef := by
  rw [gramM_eq]
  exact Matrix.posSemidef_self_mul_conjTranspose _

theorem gramM_rank (V : Fin n → E4) : (gramM V).rank ≤ 4 := by
  rw [gramM_eq]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)

/-! ### Rounding -/

/-- `x` lies in the cell of the entry `l ∈ {−½, 0, ½}`: `x ≤ −¼`, `−¼ ≤ x ≤ ¼` or `x ≥ ¼`
respectively, so that `±¼` lies in two cells (the bound `|x| ≤ c` of the rounding in Section D.4 is
imposed separately). -/
def InCell (l x : ℝ) : Prop :=
  (l = -(1 / 2) ∧ x ≤ -(1 / 4)) ∨ (l = 0 ∧ -(1 / 4) ≤ x ∧ x ≤ 1 / 4) ∨ (l = 1 / 2 ∧ 1 / 4 ≤ x)

theorem dist3sq_of_cell {l x : ℝ} (h : InCell l x) : dist3sq x = (x - l) ^ 2 := by
  unfold dist3sq
  rcases h with ⟨rfl, hx⟩ | ⟨rfl, hx1, hx2⟩ | ⟨rfl, hx⟩
  · have hAB : (x + 1 / 2) ^ 2 ≤ x ^ 2 := by nlinarith
    have hAC : (x + 1 / 2) ^ 2 ≤ (x - 1 / 2) ^ 2 := by nlinarith
    rw [min_eq_left hAB, min_eq_left hAC]
    ring
  · have hBA : x ^ 2 ≤ (x + 1 / 2) ^ 2 := by nlinarith
    have hBC : x ^ 2 ≤ (x - 1 / 2) ^ 2 := by nlinarith
    rw [min_eq_right hBA, min_eq_left hBC]
    ring
  · have hCA : (x - 1 / 2) ^ 2 ≤ (x + 1 / 2) ^ 2 := by nlinarith
    have hCB : (x - 1 / 2) ^ 2 ≤ x ^ 2 := by nlinarith
    rw [min_eq_right (le_min hCA hCB)]

theorem dist3sq_neg (x : ℝ) : dist3sq (-x) = dist3sq x := by
  unfold dist3sq
  have e1 : (-x + 1 / 2) ^ 2 = (x - 1 / 2) ^ 2 := by ring
  have e2 : (-x) ^ 2 = x ^ 2 := by ring
  have e3 : (-x - 1 / 2) ^ 2 = (x + 1 / 2) ^ 2 := by ring
  rw [e1, e2, e3, min_comm ((x - 1 / 2) ^ 2) (x ^ 2), min_assoc,
    min_comm ((x - 1 / 2) ^ 2), ← min_assoc, min_comm (x ^ 2)]

/-- The line energy on the cells of a pattern (Section D.4): if the Gram matrix `G` of 12 unit
vectors has its off-diagonal entries in the cells of a symmetric matrix `L` with unit diagonal, then
`Λ = ½‖G − L‖_F²`. -/
theorem lam_eq_half_frob (V : Fin 12 → E4) (hV : ∀ k, ‖V k‖ = 1) (L : Matrix (Fin 12) (Fin 12) ℝ)
    (hLs : ∀ i j, L i j = L j i) (hLd : ∀ i, L i i = 1)
    (hcell : ∀ i j, i ≠ j → InCell (L i j) (inner ℝ (V i) (V j))) :
    ∑ k, ∑ l, (if k < l then dist3sq (inner ℝ (V k) (V l)) else 0)
      = 1 / 2 * ∑ i, ∑ j, (gramM V i j - L i j) ^ 2 := by
  have h := sum_sum_eq_two_lt (fun i j => (gramM V i j - L i j) ^ 2)
    (fun i j => by simp only [gramM, Matrix.of_apply]; rw [real_inner_comm, hLs i j])
  have hd : ∑ i, (gramM V i i - L i i) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [gramM, Matrix.of_apply]
    rw [inner_self_of_unit (hV i), hLd i]
    ring
  have he : ∑ k, ∑ l, (if k < l then dist3sq (inner ℝ (V k) (V l)) else 0)
      = ∑ i, ∑ j, if i < j then (gramM V i j - L i j) ^ 2 else 0 := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i < j
    · rw [ite_eq_left hij, ite_eq_left hij, dist3sq_of_cell (hcell i j hij.ne)]
      simp [gramM]
    · rw [ite_eq_right hij, ite_eq_right hij]
  rw [he, h, hd]
  ring

/-- A pattern excluded at `e` (Section D.4, method (ii)): for 12 unit vectors of `ℝ⁴` whose Gram
matrix lies in the cells of `L` and satisfies the cuts, if the right side of (D.5) exceeds `e`, then
`Λ > e`. -/
theorem class_excluded {ι : Type*} [Fintype ι] (V : Fin 12 → E4) (hV : ∀ k, ‖V k‖ = 1)
    (L Y B : Matrix (Fin 12) (Fin 12) ℝ) (hLs : ∀ i j, L i j = L j i) (hLd : ∀ i, L i i = 1)
    (hcell : ∀ i j, i ≠ j → InCell (L i j) (inner ℝ (V i) (V j)))
    (K : ι → Matrix (Fin 12) (Fin 12) ℝ) (w rr : ι → ℝ) (hw : ∀ t, 0 ≤ w t)
    (hK : ∀ t, frob (K t) (gramM V) ≤ rr t) (hY : ∀ i j, Y i j * (gramM V i j - B i j) ≤ 0)
    (M : Matrix (Fin 12) (Fin 12) ℝ) (hM : ∀ i j, M i j = Y i j + 2 * ∑ t, w t * K t i j)
    (hA : (L - (1 / 2 : ℝ) • M).IsHermitian) (e : ℝ)
    (he : e <
        Dlow (L - (1 / 2 : ℝ) • M) hA 4 + 1 / 2 * frob M L - 1 / 8 * frob M M - 1 / 2 * frob Y B
        - ∑ t, w t * rr t) :
    e < ∑ k, ∑ l, (if k < l then dist3sq (inner ℝ (V k) (V l)) else 0) := by
  rw [lam_eq_half_frob V hV L hLs hLd hcell]
  exact lt_of_lt_of_le he
    (eq_lagrange (gramM V) (gramM_posSemidef V) 4 (by norm_num) (gramM_rank V) L Y B K w rr
        hw hK hY M hM hA)

end

end D4Packing.Bridge
