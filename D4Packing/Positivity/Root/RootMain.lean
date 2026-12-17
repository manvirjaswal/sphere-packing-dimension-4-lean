/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Positivity.Zonal.Tensor
import D4Packing.Positivity.Zonal.Quat
import D4Packing.Positivity.Root.Entry
import D4Packing.Positivity.Root.Legendre
import D4Packing.Positivity.Root.Geom

/-!
# Lemma 4.1 (b) for scalar coefficients: positivity of the root kernels

For unit vectors `e, x₁, …, x_n` of `ℝ⁴`, real numbers `c_j` and `k ≥ 0`,
`Σ_{j,l} c_j c_l H_k(⟨e, x_j⟩, ⟨e, x_l⟩, ⟨x_j, x_l⟩) ≥ 0` (`root`), where `H_0 = 1`, `H_1 = z − xy`
and `(k + 2) H_(k+2) = (2k + 3)(z − xy) H_(k+1) − (k + 1)(1 − x²)(1 − y²) H_k`. Writing
`Hm e x_j = V_j diag(l_j, −l_j) V_jᴴ` (`Geom.lean`),
`l_j^k l_l^k (S_{2k} T_{2k}(V_jᴴ V_l))_{s0, s0}` is `(k!)² H_k(⟨e, x_j⟩, ⟨e, x_l⟩, ⟨x_j, x_l⟩)`
(`kernel_entry`), and the left side is a Gram form because `S_{2k}` is self-adjoint with
`S_{2k}² = (2k)! S_{2k}` and commutes with tensor powers.
-/

namespace D4Packing.KernelPSD
open Finset

/-- The three-point polynomials (the same recurrence as `D4Packing.TwoClass.Hk`). -/
noncomputable def Hk : ℕ → ℝ → ℝ → ℝ → ℝ
  | 0, _, _, _ => 1
  | 1, x, y, z => z - x * y
  | k + 2, x, y, z =>
    ((2 * k + 3) * (z - x * y) * Hk (k + 1) x y z - (k + 1) *
        ((1 - x ^ 2) * (1 - y ^ 2)) * Hk k x y z) / (k + 2)

/-- If `c + d = z − xy` and `(c − d)² = (1 − x²)(1 − y²)`, then `L_k(c, d) = H_k(x, y, z)` (with the
next value of `k`, for the induction). -/
theorem Lk_eq_Hk (c d : ℂ) (x y z : ℝ) (h1 : c + d = ((z - x * y : ℝ) : ℂ))
    (h2 : (c - d) ^ 2 = (((1 - x ^ 2) * (1 - y ^ 2) : ℝ) : ℂ)) :
    ∀ k : ℕ, Lk c d k = ((Hk k x y z : ℝ) : ℂ) ∧ Lk c d (k + 1) = ((Hk (k + 1) x y z : ℝ) : ℂ) := by
  intro k
  induction k with
  | zero =>
    have e1 : Lk c d 1 = c + d := by
      unfold Lk
      simp [Finset.sum_range_succ]
      ring
    have e2 : Hk 1 x y z = z - x * y := by
      simp [Hk]
    refine ⟨by simp [Lk, Hk], ?_⟩
    show Lk c d 1 = ((Hk 1 x y z : ℝ) : ℂ)
    rw [e1, e2, h1]
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    show Lk c d (k + 2) = ((Hk (k + 2) x y z : ℝ) : ℂ)
    have hrec := Lk_rec c d k
    have hk : ((k : ℝ) + 2) ≠ 0 := by positivity
    have hkc : ((k : ℂ) + 2) ≠ 0 := by exact_mod_cast hk
    have hr : Hk (k + 2) x y z * ((k : ℝ) + 2)
        = (2 * (k : ℝ) + 3) * (z - x * y) * Hk (k + 1) x y z
          - ((k : ℝ) + 1) * ((1 - x ^ 2) * (1 - y ^ 2)) * Hk k x y z := by
      simp only [Hk]
      rw [div_mul_cancel₀ _ hk]
    have hH : ((Hk (k + 2) x y z : ℝ) : ℂ) * ((k : ℂ) + 2)
        = (2 * (k : ℂ) + 3) * ((z - x * y : ℝ) : ℂ) * ((Hk (k + 1) x y z : ℝ) : ℂ)
          - ((k : ℂ) + 1) * (((1 - x ^ 2) * (1 - y ^ 2) : ℝ) : ℂ) * ((Hk k x y z : ℝ) : ℂ) := by
      exact_mod_cast hr
    apply mul_right_cancel₀ hkc
    linear_combination hrec - hH
      + (2 * (k : ℂ) + 3) * ((c + d) * ih.2 + ((Hk (k + 1) x y z : ℝ) : ℂ) * h1)
      - ((k : ℂ) + 1) * ((c - d) ^ 2 * ih.1 + ((Hk k x y z : ℝ) : ℂ) * h2)

theorem diag_conjTranspose_mul_self_re_nonneg {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) (s : ι) :
    0 ≤ ((M.conjTranspose * M) s s).re := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_nonneg fun r _ => ?_
  have e : (star (M r s) * M r s).re = (M r s).re * (M r s).re + (M r s).im * (M r s).im := by
    simp [Complex.mul_re]
  rw [e]
  nlinarith [mul_self_nonneg (M r s).re, mul_self_nonneg (M r s).im]

/-- If `Hm e z = U diag(m, −m) Uᴴ` with `U` unitary of determinant 1 and `z` a unit vector, then
`m² = 1 − ⟨e, z⟩²`. -/
theorem l_sq (e z : E4) (he : ‖e‖ = 1) (hz : ‖z‖ = 1) (U : Matrix (Fin 2) (Fin 2) ℂ) (m : ℝ)
    (h1 : U.conjTranspose * U = 1) (h2 : U * U.conjTranspose = 1) (h3 : U.det = 1)
    (h4 : Hm e z = U * Matrix.diagonal ![(m : ℂ), -(m : ℂ)] * U.conjTranspose) :
    (m : ℂ) ^ 2 = ((1 - inner ℝ e z ^ 2 : ℝ) : ℂ) := by
  have hp := (pair_trace U U (m : ℂ) (m : ℂ) h1 h2 h3 h3 1 h1.symm).2
  rw [← h4, Hm_trace_mul e z z he] at hp
  have hzz : inner ℝ z z = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, hz]
    norm_num
  have o00 : (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 1 := Matrix.one_apply_eq 0
  have o11 : (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 1 := Matrix.one_apply_eq 1
  have o10 : (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := Matrix.one_apply_ne (by decide)
  have o01 : (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := Matrix.one_apply_ne (by decide)
  rw [hzz, o00, o11, o10, o01] at hp
  push_cast at hp ⊢
  linear_combination (-1 / 2 : ℂ) * hp

/-- The kernel as an entry of the symmetrized tensor power: if `Hm e x = V diag(l, −l) Vᴴ` and
`Hm e y = V' diag(l', −l') V'ᴴ`, then `l^k l'^k (S_{2k} T_{2k}(Vᴴ V'))_{s0, s0}` is
`(k!)² H_k(⟨e, x⟩, ⟨e, y⟩, ⟨x, y⟩)`. -/
theorem kernel_entry (k : ℕ) (e x y : E4) (he : ‖e‖ = 1) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (V V' : Matrix (Fin 2) (Fin 2) ℂ) (l l' : ℝ)
    (hV1 : V.conjTranspose * V = 1) (hV2 : V * V.conjTranspose = 1) (hV3 : V.det = 1)
    (hV4 : Hm e x = V * Matrix.diagonal ![(l : ℂ), -(l : ℂ)] * V.conjTranspose)
    (hV1' : V'.conjTranspose * V' = 1) (hV2' : V' * V'.conjTranspose = 1) (hV3' : V'.det = 1)
    (hV4' : Hm e y = V' * Matrix.diagonal ![(l' : ℂ), -(l' : ℂ)] * V'.conjTranspose) :
    ((l : ℂ) ^ k * (l' : ℂ) ^ k) * (S (k + k) * tp (k + k) (V.conjTranspose * V')) (s0 k) (s0 k)
      = ((k.factorial : ℂ)) ^ 2
        * ((Hk k (inner ℝ e x) (inner ℝ e y) (inner ℝ x y) : ℝ) : ℂ) := by
  obtain ⟨g, hg⟩ : ∃ g : Matrix (Fin 2) (Fin 2) ℂ, g = V.conjTranspose * V' := ⟨_, rfl⟩
  obtain ⟨hp1, hp2⟩ := pair_trace V V' (l : ℂ) (l' : ℂ) hV1 hV2' hV3 hV3' g hg
  rw [← hV4, ← hV4', Hm_trace_mul e x y he] at hp2
  have h1 : (l : ℂ) * (l' : ℂ) * (g 0 0 * g 1 1) + (l : ℂ) * (l' : ℂ) * (g 1 0 * g 0 1)
      = ((inner ℝ x y - inner ℝ e x * inner ℝ e y : ℝ) : ℂ) := by
    linear_combination (-1 / 2 : ℂ) * hp2
  have h2 : ((l : ℂ) * (l' : ℂ) * (g 0 0 * g 1 1) - (l : ℂ) * (l' : ℂ) * (g 1 0 * g 0 1)) ^ 2
      = (((1 - inner ℝ e x ^ 2) * (1 - inner ℝ e y ^ 2) : ℝ) : ℂ) := by
    have s1 := l_sq e x he hx V l hV1 hV2 hV3 hV4
    have s2 := l_sq e y he hy V' l' hV1' hV2' hV3' hV4'
    have e0 : (l : ℂ) * (l' : ℂ) * (g 0 0 * g 1 1) - (l : ℂ) * (l' : ℂ) * (g 1 0 * g 0 1)
        = (l : ℂ) * (l' : ℂ) := by
      linear_combination (l : ℂ) * (l' : ℂ) * hp1
    rw [e0, mul_pow, s1, s2]
    push_cast
    ring
  have sc := Lk_scale ((l : ℂ) * (l' : ℂ)) (g 0 0 * g 1 1) (g 1 0 * g 0 1) k
  have hL := (Lk_eq_Hk _ _ _ _ _ h1 h2 k).1
  rw [← hg, entry_s0, ← hL, ← sc, mul_pow]
  ring

/-- **Lemma 4.1 (b)** for `1 × 1` matrices: let `e, x₁, …, x_n` be unit vectors in `ℝ⁴`, `c_j` real
numbers and `k ≥ 0`; then `Σ_{j,l} c_j c_l H_k(⟨e, x_j⟩, ⟨e, x_l⟩, ⟨x_j, x_l⟩) ≥ 0`, the sum running
over ordered pairs, `j = l` included. (The root, the paper's `x_i`, is `e` here, and the paper's
vector `e` is `0`.) -/
theorem root (k n : ℕ) (e : E4) (x : Fin n → E4) (cf : Fin n → ℝ) (he : ‖e‖ = 1)
    (hx : ∀ i, ‖x i‖ = 1) :
    0 ≤ ∑ i, ∑ j, cf i * cf j * Hk k (inner ℝ e (x i)) (inner ℝ e (x j)) (inner ℝ (x i) (x j)) := by
  have hd := fun i => special_diag (Hm e (x i)) (Hm_conj e (x i)) (Hm_trace e (x i))
  choose V l hV1 hV2 hV3 hV4 using hd
  obtain ⟨X, hX⟩ : ∃ X : Matrix (W (k + k)) (W (k + k)) ℂ,
      X = ∑ j, ((cf j * l j ^ k : ℝ) : ℂ) • tp (k + k) (V j) := ⟨_, rfl⟩
  have hXH : X.conjTranspose
      = ∑ i, ((cf i * l i ^ k : ℝ) : ℂ) • (tp (k + k) (V i)).conjTranspose := by
    rw [hX, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
  have key : (X.conjTranspose * (S (k + k) * X)) (s0 k) (s0 k)
      = ((k.factorial : ℂ)) ^ 2 * ((∑ i, ∑ j, cf i * cf j
          * Hk k (inner ℝ e (x i)) (inner ℝ e (x j)) (inner ℝ (x i) (x j)) : ℝ) : ℂ) := by
    have e1 : X.conjTranspose * (S (k + k) * X)
        = ∑ i, ∑ j, (((cf i * l i ^ k : ℝ) : ℂ) * ((cf j * l j ^ k : ℝ) : ℂ)) •
            (S (k + k) * tp (k + k) ((V i).conjTranspose * V j)) := by
      rw [hXH, hX, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, smul_smul, ← tp_conjTranspose,
        ← Matrix.mul_assoc, ← S_tp_comm, Matrix.mul_assoc, ← tp_mul]
    rw [e1, Matrix.sum_apply]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_apply, smul_eq_mul]
    have ke := kernel_entry k e (x i) (x j) he (hx i) (hx j) (V i) (V j) (l i) (l j)
      (hV1 i) (hV2 i) (hV3 i) (hV4 i) (hV1 j) (hV2 j) (hV3 j) (hV4 j)
    linear_combination ((cf i : ℂ) * (cf j : ℂ)) * ke
  have link : ((S (k + k) * X).conjTranspose * (S (k + k) * X)) (s0 k) (s0 k)
      = (((k + k).factorial : ℕ) : ℂ) * (X.conjTranspose * (S (k + k) * X)) (s0 k) (s0 k) := by
    rw [Matrix.conjTranspose_mul, S_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc (S (k + k)),
      S_mul_S, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
  have pos := diag_conjTranspose_mul_self_re_nonneg (S (k + k) * X) (s0 k)
  rw [link, key] at pos
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = ∑ i, ∑ j, cf i * cf j
      * Hk k (inner ℝ e (x i)) (inner ℝ e (x j)) (inner ℝ (x i) (x j)) := ⟨_, rfl⟩
  rw [← hσ] at pos ⊢
  have hf1 : (0 : ℝ) < ((k + k).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (k + k)
  have hf2 : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have e : (((k + k).factorial : ℕ) : ℂ) * ((k.factorial : ℂ) ^ 2 * (σ : ℂ))
      = ((((k + k).factorial : ℝ) * ((k.factorial : ℝ) ^ 2 * σ) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [e, Complex.ofReal_re] at pos
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right pos hf1) (pow_pos hf2 2)

end D4Packing.KernelPSD
