/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib
import D4Packing.Bridge.EigMat
import D4Packing.Bridge.Lagrange

/-!
# Eigenvalue enclosures from approximate eigenvectors

How `𝒟` is bounded below exactly through the eigenvalues (Section D.4, method (ii)) in the line
tables and the gaps by exclusion of Section D.6: the eigenvalues of a symmetric matrix are enclosed
from rounded eigenvectors, as the deposit's programs `check_lines.py` and `checker.py` do. For a
real symmetric `A` and any real matrix `Ẑ`, let `C = ẐᵗAẐ`, `S = ẐᵗẐ`, `e ≥ ‖offdiag C‖_F`,
`f ≥ ‖S − I‖_F` with `f < 1`, `R` at least every absolute row sum of `A`, and `c_(0) ≥ c_(1) ≥ …`
the diagonal of `C` in decreasing order; then `|μ_k(A) − c_(k)| ≤ e + R f` for the sorted
eigenvalues `μ_k` (`eigM_enclosure`). `PhiCert` is this certificate in integers, and `phiCert_sound`
the lower bound for `𝒟` that it gives.
-/

namespace D4Packing.Bridge
open Finset Module
noncomputable section

section op
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {n : ℕ} {T : E →ₗ[ℝ] E}

/-- The other half of the min-max principle: if `⟨Tx, x⟩ ≤ t‖x‖²` on a subspace of dimension at
least `n − k`, then `μ_k ≤ t`. -/
theorem eigenvalue_le_of_subspace (hT : T.IsSymmetric) (hn : finrank ℝ E = n) (V : Submodule ℝ E)
    (k : Fin n) (t : ℝ) (hV : n ≤ finrank ℝ V + k)
    (hq : ∀ x ∈ V, inner ℝ (T x) x ≤ t * ‖x‖ ^ 2) : hT.eigenvalues hn k ≤ t := by
  have hU := finrank_eigSpan hT hn (Finset.Iic k)
  rw [Fin.card_Iic] at hU
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq V (eigSpan hT hn (Finset.Iic k))
  have hle := Submodule.finrank_le (V ⊔ eigSpan hT hn (Finset.Iic k))
  have hpos : 1 ≤ finrank ℝ ↥(V ⊓ eigSpan hT hn (Finset.Iic k)) := by omega
  obtain ⟨x, hx, hx0⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.one_le_finrank_iff.mp hpos)
  have hnorm : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx0) 2
  have h1 := hq x hx.1
  have h2 := eigSpan_Iic_rayleigh hT hn k hx.2
  exact le_of_mul_le_mul_right (h2.trans h1) hnorm

/-- The combination `Σ_a c_a z_a`. -/
def comb (z : Fin n → E) (c : Fin n → ℝ) : E := ∑ a, c a • z a

theorem norm_comb (z : Fin n → E) (c : Fin n → ℝ) :
    ‖comb z c‖ ^ 2 = ∑ a, ∑ b, c a * c b * inner ℝ (z a) (z b) := by
  unfold comb
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right]; ring

theorem inner_T_comb (T : E →ₗ[ℝ] E) (z : Fin n → E) (c : Fin n → ℝ) :
    inner ℝ (T (comb z c)) (comb z c) = ∑ a, ∑ b, c a * c b * inner ℝ (T (z a)) (z b) := by
  unfold comb
  rw [map_sum, sum_inner]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [inner_sum, map_smul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right]; ring

/-- Cauchy–Schwarz for a quadratic form: `|Σ c_a c_b N_ab| ≤ ‖N‖_F |c|²`. -/
theorem quad_abs_le (c : Fin n → ℝ) (N : Fin n → Fin n → ℝ) (F : ℝ) (hF0 : 0 ≤ F)
    (hF : ∑ a, ∑ b, N a b ^ 2 ≤ F ^ 2) : |∑ a, ∑ b, c a * c b * N a b| ≤ F * ∑ a, c a ^ 2 := by
  have h1 : (∑ a, ∑ b, c a * c b * N a b) ^ 2
      ≤ (∑ a, ∑ b, (c a * c b) ^ 2) * (∑ a, ∑ b, N a b ^ 2) := by
    have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin n))
      (fun p => c p.1 * c p.2) (fun p => N p.1 p.2)
    simp only [Fintype.sum_prod_type] at this
    exact this
  have h2 : ∑ a, ∑ b, (c a * c b) ^ 2 = (∑ a, c a ^ 2) ^ 2 := by
    rw [sq (∑ a, c a ^ 2), Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hc0 : 0 ≤ ∑ a, c a ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  rw [h2] at h1
  have h3 : (∑ a, ∑ b, c a * c b * N a b) ^ 2 ≤ (F * ∑ a, c a ^ 2) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hF (sq_nonneg (∑ a, c a ^ 2))
    have e : (F * ∑ a, c a ^ 2) ^ 2 = (∑ a, c a ^ 2) ^ 2 * F ^ 2 := by ring
    rw [e]
    exact h1.trans this
  exact abs_le.mpr (abs_le_of_sq_le_sq' h3 (mul_nonneg hF0 hc0))

theorem diag_split (c : Fin n → ℝ) (M : Fin n → Fin n → ℝ) :
    ∑ a, ∑ b, c a * c b * M a b
      = ∑ a, c a ^ 2 * M a a + ∑ a, ∑ b, c a * c b * (if a = b then 0 else M a b) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 : ∀ b, c a * c b * M a b
      = (if a = b then c a ^ 2 * M a a else 0) + c a * c b * (if a = b then 0 else M a b) := by
    intro b
    by_cases h : a = b
    · subst h; rw [if_pos rfl, if_pos rfl]; ring
    · rw [if_neg h, if_neg h]; ring
  rw [Finset.sum_congr rfl fun b _ => h1 b, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ a)]

theorem norm_comb_bounds (z : Fin n → E) (c : Fin n → ℝ) (f : ℝ) (hf0 : 0 ≤ f)
    (hF : ∑ a, ∑ b, (inner ℝ (z a) (z b) - if a = b then 1 else 0) ^ 2 ≤ f ^ 2) :
    (1 - f) * ∑ a, c a ^ 2 ≤ ‖comb z c‖ ^ 2 ∧ ‖comb z c‖ ^ 2 ≤ (1 + f) * ∑ a, c a ^ 2 := by
  have h := quad_abs_le c (fun a b => inner ℝ (z a) (z b) - if a = b then 1 else 0) f hf0 hF
  have e : ‖comb z c‖ ^ 2
      = ∑ a, c a ^ 2 + ∑ a, ∑ b, c a * c b * (inner ℝ (z a) (z b) - if a = b then 1 else 0) := by
    rw [norm_comb, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h1 : ∀ b, c a * c b * inner ℝ (z a) (z b)
        = (if a = b then c a ^ 2 else 0)
          + c a * c b * (inner ℝ (z a) (z b) - if a = b then 1 else 0) := by
      intro b
      by_cases h : a = b
      · subst h; rw [if_pos rfl, if_pos rfl]; ring
      · rw [if_neg h, if_neg h]; ring
    rw [Finset.sum_congr rfl fun b _ => h1 b, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ a)]
  obtain ⟨h1, h2⟩ := abs_le.mp h
  rw [e]
  constructor <;> linarith

theorem linInd_of_gram (z : Fin n → E) (f : ℝ) (hf0 : 0 ≤ f) (hf1 : f < 1)
    (hF : ∑ a, ∑ b, (inner ℝ (z a) (z b) - if a = b then 1 else 0) ^ 2 ≤ f ^ 2) :
    LinearIndependent ℝ z := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hN := (norm_comb_bounds z c f hf0 hF).1
  have h0 : comb z c = 0 := hc
  rw [h0, norm_zero] at hN
  have hs : ∑ a, c a ^ 2 ≤ 0 := by
    have h1 : 0 < 1 - f := by linarith
    nlinarith [Finset.sum_nonneg fun a (_ : a ∈ (Finset.univ : Finset (Fin n))) => sq_nonneg (c a)]
  intro i
  have h2 : c i ^ 2 ≤ ∑ a, c a ^ 2 :=
    Finset.single_le_sum (f := fun a => c a ^ 2) (fun a _ => sq_nonneg (c a)) (Finset.mem_univ i)
  have h3 : c i ^ 2 ≤ 0 := h2.trans hs
  exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm h3 (sq_nonneg _))

theorem mem_span_comb (z : Fin n → E) (J : Finset (Fin n)) {y : E}
    (hy : y ∈ Submodule.span ℝ (Set.range fun j : J => z j)) :
    ∃ c : Fin n → ℝ, (∀ a, a ∉ J → c a = 0) ∧ y = comb z c := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j, rfl⟩ := hy
    refine ⟨Pi.single j.1 1, fun a ha => ?_, ?_⟩
    · rw [Pi.single_apply, if_neg]
      rintro rfl
      exact ha j.2
    · unfold comb
      simp [Pi.single_apply]
  | zero => exact ⟨0, fun _ _ => rfl, by simp [comb]⟩
  | add y w _ _ hy hw =>
    obtain ⟨c, hc, rfl⟩ := hy
    obtain ⟨d, hd, rfl⟩ := hw
    refine ⟨c + d, fun a ha => by simp [hc a ha, hd a ha], ?_⟩
    unfold comb
    simp [add_smul, Finset.sum_add_distrib]
  | smul r y _ hy =>
    obtain ⟨c, hc, rfl⟩ := hy
    refine ⟨r • c, fun a ha => by simp [hc a ha], ?_⟩
    unfold comb
    simp [Finset.smul_sum, smul_smul]

theorem ray_lower {q D c2 N R f : ℝ} (hq : D * c2 ≤ q) (hR : |q| ≤ R * N) (hN1 : (1 - f) * c2 ≤ N)
    (hN2 : N ≤ (1 + f) * c2) (hf : 0 ≤ f) (hf1 : f < 1) : (D - R * f) * N ≤ q := by
  obtain ⟨h1, h2⟩ := abs_le.mp hR
  rcases le_total 0 D with hD | hD
  · have a1 : D * N ≤ D * ((1 + f) * c2) := mul_le_mul_of_nonneg_left hN2 hD
    have a2 : f * q ≤ f * (R * N) := mul_le_mul_of_nonneg_left h2 hf
    have a3 : (1 + f) * (D * c2) ≤ (1 + f) * q := mul_le_mul_of_nonneg_left hq (by linarith)
    linarith
  · have a1 : D * N ≤ D * ((1 - f) * c2) := mul_le_mul_of_nonpos_left hN1 hD
    have a2 : f * (-(R * N)) ≤ f * q := mul_le_mul_of_nonneg_left h1 hf
    have a3 : (1 - f) * (D * c2) ≤ (1 - f) * q := mul_le_mul_of_nonneg_left hq (by linarith)
    linarith

theorem ray_upper {q D c2 N R f : ℝ} (hq : q ≤ D * c2) (hR : |q| ≤ R * N) (hN1 : (1 - f) * c2 ≤ N)
    (hN2 : N ≤ (1 + f) * c2) (hf : 0 ≤ f) (hf1 : f < 1) : q ≤ (D + R * f) * N := by
  have := ray_lower (q := -q) (D := -D) (c2 := c2) (N := N) (R := R) (f := f) (by linarith)
    (by rw [abs_neg]; exact hR) hN1 hN2 hf hf1
  linarith

/-- The enclosure of the eigenvalues from approximate eigenvectors `z_a`, for operators, with the
diagonal `⟨T z_a, z_a⟩` already in decreasing order. -/
theorem eig_enclosure (hT : T.IsSymmetric) (hn : finrank ℝ E = n) (z : Fin n → E) (e f R : ℝ)
    (he : 0 ≤ e) (hf0 : 0 ≤ f) (hf1 : f < 1)
    (hE : ∑ a, ∑ b, (if a = b then 0 else inner ℝ (T (z a)) (z b)) ^ 2 ≤ e ^ 2)
    (hF : ∑ a, ∑ b, (inner ℝ (z a) (z b) - if a = b then 1 else 0) ^ 2 ≤ f ^ 2)
    (hR : ∀ x, |inner ℝ (T x) x| ≤ R * ‖x‖ ^ 2)
    (hd : ∀ a b : Fin n, a ≤ b → inner ℝ (T (z b)) (z b) ≤ inner ℝ (T (z a)) (z a)) (k : Fin n) :
    |hT.eigenvalues hn k - inner ℝ (T (z k)) (z k)| ≤ e + R * f := by
  have hli := linInd_of_gram z f hf0 hf1 hF
  have hrank : ∀ J : Finset (Fin n),
      finrank ℝ (Submodule.span ℝ (Set.range fun j : J => z j)) = J.card := by
    intro J
    rw [finrank_span_eq_card, Fintype.card_coe]
    exact hli.comp _ Subtype.val_injective
  have hquad : ∀ c : Fin n → ℝ,
      |inner ℝ (T (comb z c)) (comb z c) - ∑ a, c a ^ 2 * inner ℝ (T (z a)) (z a)|
        ≤ e * ∑ a, c a ^ 2 := by
    intro c
    have e1 := diag_split c (fun a b => inner ℝ (T (z a)) (z b))
    beta_reduce at e1
    rw [inner_T_comb, e1, add_sub_cancel_left]
    exact quad_abs_le c _ e he hE
  have hk := k.2
  rw [abs_le]
  constructor
  · have : inner ℝ (T (z k)) (z k) - e - R * f ≤ hT.eigenvalues hn k := by
      refine le_eigenvalue_of_subspace hT hn
        (Submodule.span ℝ (Set.range fun j : (Finset.Iic k : Finset (Fin n)) => z j)) k _ ?_ ?_
      · rw [hrank, Fin.card_Iic]; omega
      · intro y hy
        obtain ⟨c, hc, rfl⟩ := mem_span_comb z (Finset.Iic k) hy
        obtain ⟨n1, n2⟩ := norm_comb_bounds z c f hf0 hF
        have hq := (abs_le.mp (hquad c)).1
        have hdk : inner ℝ (T (z k)) (z k) * ∑ a, c a ^ 2
            ≤ ∑ a, c a ^ 2 * inner ℝ (T (z a)) (z a) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun a _ => ?_
          by_cases ha : a ≤ k
          · have := mul_le_mul_of_nonneg_left (hd a k ha) (sq_nonneg (c a))
            linarith
          · rw [hc a (by simpa using ha)]; simp
        have := ray_lower (q := inner ℝ (T (comb z c)) (comb z c))
          (D := inner ℝ (T (z k)) (z k) - e)
          (c2 := ∑ a, c a ^ 2) (N := ‖comb z c‖ ^ 2) (R := R) (f := f) (by linarith)
              (hR _) n1 n2 hf0 hf1
        linarith
    linarith
  · have : hT.eigenvalues hn k ≤ inner ℝ (T (z k)) (z k) + e + R * f := by
      refine eigenvalue_le_of_subspace hT hn
        (Submodule.span ℝ (Set.range fun j : (Finset.Ici k : Finset (Fin n)) => z j)) k _ ?_ ?_
      · rw [hrank, Fin.card_Ici]; omega
      · intro y hy
        obtain ⟨c, hc, rfl⟩ := mem_span_comb z (Finset.Ici k) hy
        obtain ⟨n1, n2⟩ := norm_comb_bounds z c f hf0 hF
        have hq := (abs_le.mp (hquad c)).2
        have hdk : ∑ a, c a ^ 2 * inner ℝ (T (z a)) (z a)
            ≤ inner ℝ (T (z k)) (z k) * ∑ a, c a ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun a _ => ?_
          by_cases ha : k ≤ a
          · have := mul_le_mul_of_nonneg_left (hd k a ha) (sq_nonneg (c a))
            linarith
          · rw [hc a (by simpa using ha)]; simp
        have := ray_upper (q := inner ℝ (T (comb z c)) (comb z c))
          (D := inner ℝ (T (z k)) (z k) + e)
          (c2 := ∑ a, c a ^ 2) (N := ‖comb z c‖ ^ 2) (R := R) (f := f) (by linarith)
              (hR _) n1 n2 hf0 hf1
        linarith
    linarith

end op

variable {n : ℕ}

/-- `(Ẑᵗ A Ẑ)_ab = Σ_i Σ_l Ẑ_ia A_il Ẑ_lb`. -/
def congrM {K : Type*} [CommRing K] (Z A : Matrix (Fin n) (Fin n) K) (a b : Fin n) : K :=
  ∑ i, ∑ l, Z i a * A i l * Z l b

/-- `(Ẑᵗ Ẑ)_ab`. -/
def gramCol {K : Type*} [CommRing K] (Z : Matrix (Fin n) (Fin n) K) (a b : Fin n) : K :=
  ∑ i, Z i a * Z i b

/-- The column `a` of a matrix as a vector. -/
def colV (Z : Matrix (Fin n) (Fin n) ℝ) (a : Fin n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => Z i a

theorem toEuclideanLin_coord (A : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (Matrix.toEuclideanLin A x) i = ∑ l, A i l * x l := by
  rw [Matrix.toLpLin_apply]
  rfl

theorem inner_eq_sum (x y : EuclideanSpace ℝ (Fin n)) : inner ℝ x y = ∑ i, x i * y i := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

theorem inner_colV (A Z : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n) :
    inner ℝ (Matrix.toEuclideanLin A (colV Z a)) (colV Z b) = congrM Z A b a := by
  rw [inner_eq_sum]
  unfold congrM
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [toEuclideanLin_coord, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  show A i l * Z l a * Z i b = Z i b * A i l * Z l a
  ring

theorem inner_colV_self (Z : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n) :
    inner ℝ (colV Z a) (colV Z b) = gramCol Z a b := by
  rw [inner_eq_sum]
  rfl

theorem rayleigh_abs_le (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (R : ℝ)
    (hRow : ∀ i, ∑ j, |A i j| ≤ R) (x : EuclideanSpace ℝ (Fin n)) :
    |inner ℝ (Matrix.toEuclideanLin A x) x| ≤ R * ‖x‖ ^ 2 := by
  have e1 : inner ℝ (Matrix.toEuclideanLin A x) x = ∑ i, ∑ j, A i j * x j * x i := by
    rw [inner_eq_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [toEuclideanLin_coord, Finset.sum_mul]
  have e2 : ‖x‖ ^ 2 = ∑ i, x i ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hb : ∀ i j, |A i j * x j * x i| ≤ |A i j| * x i ^ 2 / 2 + |A i j| * x j ^ 2 / 2 := by
    intro i j
    rw [abs_mul, abs_mul]
    have h1 := mul_nonneg (abs_nonneg (A i j)) (sq_nonneg (|x i| - |x j|))
    rw [← sq_abs (x i), ← sq_abs (x j)]
    nlinarith [h1]
  have hsym : ∀ i j, |A i j| = |A j i| := fun i j => by
    have := hA.apply j i
    simp only [star_trivial] at this
    rw [this]
  have h1 : |∑ i, ∑ j, A i j * x j * x i| ≤ ∑ i, ∑ j, |A i j * x j * x i| :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
  have h2 : ∑ i, ∑ j, |A i j * x j * x i|
      ≤ ∑ i, ∑ j, (|A i j| * x i ^ 2 / 2 + |A i j| * x j ^ 2 / 2) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hb i j
  have h3 : ∑ i, ∑ j, (|A i j| * x i ^ 2 / 2 + |A i j| * x j ^ 2 / 2)
      = ∑ i, (∑ j, |A i j|) * x i ^ 2 := by
    simp only [Finset.sum_add_distrib]
    have a1 : ∑ i, ∑ j, |A i j| * x i ^ 2 / 2 = ∑ i, (∑ j, |A i j|) * x i ^ 2 / 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul, Finset.sum_div]
    have a2 : ∑ i, ∑ j, |A i j| * x j ^ 2 / 2 = ∑ i, (∑ j, |A i j|) * x i ^ 2 / 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hsym j i]
    rw [a1, a2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have h4 : ∑ i, (∑ j, |A i j|) * x i ^ 2 ≤ R * ∑ i, x i ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hRow i) (sq_nonneg _)
  rw [e1, e2]
  exact h1.trans (h2.trans (h3.le.trans h4))

/-- The enclosure of the eigenvalues of a symmetric matrix from rounded eigenvectors: with
`C = ẐᵗAẐ`, `S = ẐᵗẐ`, `e ≥ ‖offdiag C‖_F`, `f ≥ ‖S − I‖_F`, `f < 1`, `R` at least every absolute
row sum of `A`, and `σ` a permutation putting the diagonal of `C` in decreasing order,
`|μ_k(A) − C_σ(k)σ(k)| ≤ e + R f`. -/
theorem eigM_enclosure (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (Z : Matrix (Fin n) (Fin n) ℝ)
    (e f R : ℝ) (he : 0 ≤ e) (hf0 : 0 ≤ f) (hf1 : f < 1)
    (hE : ∑ a, ∑ b, (if a = b then 0 else congrM Z A a b) ^ 2 ≤ e ^ 2)
    (hF : ∑ a, ∑ b, (gramCol Z a b - if a = b then 1 else 0) ^ 2 ≤ f ^ 2)
    (hRow : ∀ i, ∑ j, |A i j| ≤ R) (σ : Equiv.Perm (Fin n))
    (hd : ∀ a b : Fin n, a ≤ b → congrM Z A (σ b) (σ b) ≤ congrM Z A (σ a) (σ a)) (k : Fin n) :
    |eigM A hA k - congrM Z A (σ k) (σ k)| ≤ e + R * f := by
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have key := eig_enclosure hT finrank_euclideanSpace_fin (fun a =>
      colV Z (σ a)) e f R he hf0 hf1 ?_ ?_
    (rayleigh_abs_le A hA R hRow) ?_ k
  · rw [inner_colV] at key
    unfold eigM eigN
    rw [dif_pos k.2]
    exact key
  · have e1 : ∑ a, ∑ b, (if a = b then 0
          else inner ℝ (Matrix.toEuclideanLin A (colV Z (σ a))) (colV Z (σ b))) ^ 2
        = ∑ a, ∑ b, (if a = b then 0 else congrM Z A a b) ^ 2 := by
      have e2 : ∀ a b, (if a = b then 0
          else inner ℝ (Matrix.toEuclideanLin A (colV Z (σ a))) (colV Z (σ b))) ^ 2
          = (fun p q : Fin n => (if q = p then 0 else congrM Z A q p) ^ 2) (σ a) (σ b) := by
        intro a b
        show _ = (if σ b = σ a then 0 else congrM Z A (σ b) (σ a)) ^ 2
        rw [inner_colV]
        by_cases h : a = b
        · subst h; rw [if_pos rfl, if_pos rfl]
        · rw [if_neg h, if_neg (fun h' => h (σ.injective h').symm)]
      rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => e2 a b]
      rw [Equiv.sum_comp σ
          (fun p => ∑ b, (fun p q : Fin n => (if q = p then 0 else congrM Z A q p) ^ 2) p (σ b))]
      rw [Finset.sum_congr rfl fun p _ =>
        Equiv.sum_comp σ (fun q =>
            (fun p q : Fin n => (if q = p then 0 else congrM Z A q p) ^ 2) p q)]
      exact Finset.sum_comm
    rw [e1]
    exact hE
  · have e1 : ∑ a, ∑ b, (inner ℝ (colV Z (σ a)) (colV Z (σ b)) - if a = b then 1 else 0) ^ 2
        = ∑ a, ∑ b, (gramCol Z a b - if a = b then 1 else 0) ^ 2 := by
      have e2 : ∀ a b, (inner ℝ (colV Z (σ a)) (colV Z (σ b)) - if a = b then 1 else 0) ^ 2
          = (fun p q : Fin n => (gramCol Z p q - if p = q then 1 else 0) ^ 2) (σ a) (σ b) := by
        intro a b
        show _ = (gramCol Z (σ a) (σ b) - if σ a = σ b then 1 else 0) ^ 2
        rw [inner_colV_self]
        by_cases h : a = b
        · subst h; rw [if_pos rfl, if_pos rfl]
        · rw [if_neg h, if_neg (fun h' => h (σ.injective h'))]
      rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => e2 a b]
      rw [Equiv.sum_comp σ
        (fun p => ∑ b, (fun p q : Fin n => (gramCol Z p q - if p = q then 1 else 0) ^ 2) p (σ b))]
      rw [Finset.sum_congr rfl fun p _ =>
        Equiv.sum_comp σ (fun q =>
            (fun p q : Fin n => (gramCol Z p q - if p = q then 1 else 0) ^ 2) p q)]
    rw [e1]
    exact hF
  · intro a b hab
    rw [inner_colV, inner_colV]
    exact hd a b hab

/-- From an enclosure `|μ_k − d_k| ≤ δ` of the eigenvalues to a lower bound for `𝒟` at rank 4. -/
theorem dlow_ge_of_enclosure (A : Matrix (Fin 12) (Fin 12) ℝ) (hA : A.IsHermitian)
    (d : ℕ → ℝ) (δ : ℝ)
    (h : ∀ k, k < 12 → |eigM A hA k - d k| ≤ δ) :
    1 / 2 * (∑ k ∈ Finset.range 4, (max (-d k - δ) 0) ^ 2
        + ∑ k ∈ Finset.Ico 4 12, (max (|d k| - δ) 0) ^ 2) ≤ Dlow A hA 4 := by
  unfold Dlow
  have h1 : ∑ k ∈ Finset.range 4, (max (-d k - δ) 0) ^ 2
      ≤ ∑ l ∈ Finset.range 4, (min (eigM A hA l) 0) ^ 2 := by
    refine Finset.sum_le_sum fun k hk => ?_
    have hk' : k < 12 := by have := Finset.mem_range.mp hk; omega
    obtain ⟨a1, a2⟩ := abs_le.mp (h k hk')
    rcases le_or_gt (-d k - δ) 0 with h0 | h0
    · rw [max_eq_right h0]; nlinarith [sq_nonneg (min (eigM A hA k) 0)]
    · rw [max_eq_left h0.le, min_eq_left (by linarith)]
      nlinarith
  have h2 : ∑ k ∈ Finset.Ico 4 12, (max (|d k| - δ) 0) ^ 2
      ≤ ∑ l ∈ Finset.Ico 4 12, (eigM A hA l) ^ 2 := by
    refine Finset.sum_le_sum fun k hk => ?_
    have hk' : k < 12 := (Finset.mem_Ico.mp hk).2
    have a1 := h k hk'
    have a2 := abs_sub_abs_le_abs_sub (d k) (eigM A hA k)
    rw [abs_sub_comm] at a2
    rcases le_or_gt (|d k| - δ) 0 with h0 | h0
    · rw [max_eq_right h0]; nlinarith [sq_nonneg (eigM A hA k)]
    · rw [max_eq_left h0.le, ← sq_abs (eigM A hA k)]
      have : |d k| - δ ≤ |eigM A hA k| := by linarith
      nlinarith [abs_nonneg (eigM A hA k)]
  linarith

/-- The eigenvalue certificate for an integer symmetric matrix `T` and a rational `tot`, as the
deposit's functions `phi_low` (`check_lines.py`) and `rawphi_low` (`checker.py`) test it: there are
an integer matrix `Z` (the eigenvectors scaled by `2^60`), rationals `e, f, R` and an order `σ` of
the columns with `(e·2^120)² ≥ Σ_{a≠b} (ZᵗTZ)_ab²`, `(f·2^120)² ≥ Σ_{a,b} ((ZᵗZ)_ab − 2^120 δ_ab)²`,
`f < 1`, `R` at least every absolute row sum of `T`, the diagonal `c_k = (ZᵗTZ)_σ(k)σ(k) / 2^120` in
decreasing order, and `tot ≤ Σ_{k<4} max(−c_k − δ, 0)² + Σ_{k≥4} max(|c_k| − δ, 0)²` with
`δ = e + R f`. -/
def PhiCert (T : Matrix (Fin 12) (Fin 12) ℤ) (tot : ℚ) : Prop :=
  ∃ (Z : Matrix (Fin 12) (Fin 12) ℤ) (σ : Equiv.Perm (Fin 12)) (e f R : ℚ),
    0 ≤ e ∧ 0 ≤ f ∧ f < 1
    ∧ ((∑ a, ∑ b, (if a = b then 0 else congrM Z T a b) ^ 2 : ℤ) : ℚ) ≤ (e * 2 ^ 120) ^ 2
    ∧ ((∑ a, ∑ b, (gramCol Z a b - if a = b then 2 ^ 120 else 0) ^ 2 : ℤ) : ℚ) ≤ (f * 2 ^ 120) ^ 2
    ∧ (∀ i, ((∑ j, |T i j| : ℤ) : ℚ) ≤ R)
    ∧ (∀ a b : Fin 12, a ≤ b → congrM Z T (σ b) (σ b) ≤ congrM Z T (σ a) (σ a))
    ∧ tot ≤ ∑ k : Fin 12, (max ((if (k : ℕ) < 4 then -((congrM Z T (σ k) (σ k) : ℤ) : ℚ) / 2 ^ 120
        else |((congrM Z T (σ k) (σ k) : ℤ) : ℚ) / 2 ^ 120|) - (e + R * f)) 0) ^ 2

/-- The lower bound for `𝒟` from an eigenvalue certificate: if `A = T/D` with `D > 0`, then
`tot/(2D²) ≤ 𝒟(A)` (through its eigenvalue bound `Dlow` at rank 4). -/
theorem phiCert_sound {T : Matrix (Fin 12) (Fin 12) ℤ} {tot : ℚ} (h : PhiCert T tot) (Dn : ℝ)
    (hDn : 0 < Dn) (A : Matrix (Fin 12) (Fin 12) ℝ) (hA : A.IsHermitian)
    (hAT : ∀ i j, A i j = (T i j : ℝ) / Dn) : (tot : ℝ) / (2 * Dn ^ 2) ≤ Dlow A hA 4 := by
  obtain ⟨Z, σ, e, f, R, he, hf0, hf1, hE, hF, hRow, hd, htot⟩ := h
  set Zh : Matrix (Fin 12) (Fin 12) ℝ := Matrix.of fun i j => (Z i j : ℝ) / 2 ^ 60 with hZh
  have hC : ∀ a b, congrM Zh A a b = ((congrM Z T a b : ℤ) : ℝ) / (2 ^ 120 * Dn) := by
    intro a b
    unfold congrM
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hZh, Matrix.of_apply, Matrix.of_apply, hAT]
    field_simp
  have hS : ∀ a b, gramCol Zh a b = ((gramCol Z a b : ℤ) : ℝ) / 2 ^ 120 := by
    intro a b
    unfold gramCol
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hZh, Matrix.of_apply, Matrix.of_apply]
    field_simp
  have hER : (((∑ a, ∑ b, (if a = b then 0 else congrM Z T a b) ^ 2 : ℤ) : ℚ) : ℝ)
      ≤ (((e * 2 ^ 120) ^ 2 : ℚ) : ℝ) := Rat.cast_le.mpr hE
  have hFR : (((∑ a, ∑ b, (gramCol Z a b - if a = b then 2 ^ 120 else 0) ^ 2 : ℤ) : ℚ) : ℝ)
      ≤ (((f * 2 ^ 120) ^ 2 : ℚ) : ℝ) := Rat.cast_le.mpr hF
  push_cast at hER hFR
  have hE' : ∑ a, ∑ b, (if a = b then 0 else congrM Zh A a b) ^ 2 ≤ ((e : ℝ) / Dn) ^ 2 := by
    have e1 : ∑ a, ∑ b, (if a = b then 0 else congrM Zh A a b) ^ 2
        = (∑ a : Fin 12, ∑ b : Fin 12,
          ((if a = b then (0 : ℝ) else ((congrM Z T a b : ℤ) : ℝ))) ^ 2)
          / (2 ^ 120 * Dn) ^ 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hab : a = b
      · rw [if_pos hab, if_pos hab]; simp
      · rw [if_neg hab, if_neg hab, hC, div_pow]
    rw [e1, div_le_iff₀ (by positivity)]
    have e2 : ((e : ℝ) / Dn) ^ 2 * (2 ^ 120 * Dn) ^ 2 = ((e : ℝ) * 2 ^ 120) ^ 2 := by
      field_simp
    rw [e2]
    refine le_trans (le_of_eq ?_) hER
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases hab : a = b <;> simp [hab] <;> norm_num
  have hF' : ∑ a, ∑ b, (gramCol Zh a b - if a = b then 1 else 0) ^ 2 ≤ (f : ℝ) ^ 2 := by
    have e1 : ∑ a, ∑ b, (gramCol Zh a b - if a = b then 1 else 0) ^ 2
        = (∑ a : Fin 12, ∑ b : Fin 12,
            (((gramCol Z a b : ℤ) : ℝ) - if a = b then (2 : ℝ) ^ 120 else 0) ^ 2) /
                (2 ^ 120) ^ 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hS, ← div_pow]
      congr 1
      by_cases hab : a = b
      · rw [if_pos hab, if_pos hab]; field_simp
      · rw [if_neg hab, if_neg hab]; ring
    rw [e1, div_le_iff₀ (by positivity)]
    have e2 : (f : ℝ) ^ 2 * (2 ^ 120) ^ 2 = ((f : ℝ) * 2 ^ 120) ^ 2 := by ring
    rw [e2]
    refine le_trans (le_of_eq ?_) hFR
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases hab : a = b <;> simp [hab] <;> norm_num
  have hRow' : ∀ i, ∑ j, |A i j| ≤ (R : ℝ) / Dn := by
    intro i
    have h1 : (((∑ j, |T i j| : ℤ) : ℚ) : ℝ) ≤ (R : ℝ) := Rat.cast_le.mpr (hRow i)
    push_cast at h1
    rw [le_div_iff₀ hDn, Finset.sum_mul]
    refine le_trans (le_of_eq ?_) h1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hAT, abs_div, abs_of_pos hDn]
    field_simp
  have hd' : ∀ a b : Fin 12, a ≤ b → congrM Zh A (σ b) (σ b) ≤ congrM Zh A (σ a) (σ a) := by
    intro a b hab
    rw [hC, hC]
    have : ((congrM Z T (σ b) (σ b) : ℤ) : ℝ) ≤ ((congrM Z T (σ a) (σ a) : ℤ) : ℝ) :=
      Int.cast_le.mpr (hd a b hab)
    exact div_le_div_of_nonneg_right this (by positivity)
  have hencl := eigM_enclosure A hA Zh ((e : ℝ) / Dn) (f : ℝ) ((R : ℝ) / Dn)
    (div_nonneg (by exact_mod_cast he) hDn.le) (by exact_mod_cast hf0)
        (by exact_mod_cast hf1) hE' hF' hRow' σ
    hd'
  set dd : ℕ → ℝ := fun k => if hk : k < 12 then congrM Zh A (σ ⟨k, hk⟩) (σ ⟨k, hk⟩) else 0 with hdd
  have hbound := dlow_ge_of_enclosure A hA dd ((e : ℝ) / Dn + (R : ℝ) / Dn * f) (fun k hk => by
    have := hencl ⟨k, hk⟩
    simp only [hdd, dif_pos hk]
    exact this)
  refine le_trans ?_ hbound
  have htotR : (tot : ℝ) ≤ ((∑ k : Fin 12, (max ((if (k : ℕ) < 4
      then -((congrM Z T (σ k) (σ k) : ℤ) : ℚ) / 2 ^ 120
      else |((congrM Z T (σ k) (σ k) : ℤ) : ℚ) / 2 ^ 120|) - (e + R * f)) 0) ^ 2 : ℚ) : ℝ) :=
    Rat.cast_le.mpr htot
  have hterm : ∀ k : Fin 12, (((max ((if (k : ℕ) < 4
      then -((congrM Z T (σ k) (σ k) : ℤ) : ℚ) / 2 ^ 120
      else |((congrM Z T (σ k) (σ k) : ℤ) : ℚ) / 2 ^ 120|) - (e + R * f)) 0) ^ 2 : ℚ) : ℝ) / Dn ^ 2
      = if (k : ℕ) < 4 then (max (-dd k - ((e : ℝ) / Dn + (R : ℝ) / Dn * f)) 0) ^ 2
        else (max (|dd k| - ((e : ℝ) / Dn + (R : ℝ) / Dn * f)) 0) ^ 2 := by
    intro k
    have hk := k.2
    have hddk : dd k = ((congrM Z T (σ k) (σ k) : ℤ) : ℝ) / (2 ^ 120 * Dn) := by
      simp only [hdd, dif_pos hk]
      rw [hC]
    have hmax : ∀ x : ℝ, (max x 0) ^ 2 / Dn ^ 2 = (max (x / Dn) 0) ^ 2 := by
      intro x
      rcases le_total x 0 with h0 | h0
      · rw [max_eq_right h0, max_eq_right (div_nonpos_of_nonpos_of_nonneg h0 hDn.le)]; simp
      · rw [max_eq_left h0, max_eq_left (div_nonneg h0 hDn.le), div_pow]
    by_cases h4 : (k : ℕ) < 4
    · rw [if_pos h4, if_pos h4]
      push_cast
      rw [hmax, hddk]
      congr 2
      field_simp
      try ring
    · rw [if_neg h4, if_neg h4]
      push_cast
      rw [hmax, hddk, abs_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 120 * Dn),
        abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 120)]
      congr 2
      field_simp
      try ring
  have hsplit : ∑ k ∈ Finset.range 4, (max (-dd k - ((e : ℝ) / Dn + (R : ℝ) / Dn * f)) 0) ^ 2
        + ∑ k ∈ Finset.Ico 4 12, (max (|dd k| - ((e : ℝ) / Dn + (R : ℝ) / Dn * f)) 0) ^ 2
      = ∑ k : Fin 12, (if (k : ℕ) < 4 then (max (-dd k - ((e : ℝ) / Dn + (R : ℝ) / Dn * f)) 0) ^ 2
        else (max (|dd k| - ((e : ℝ) / Dn + (R : ℝ) / Dn * f)) 0) ^ 2) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => if k < 4
        then (max (-dd k - ((e : ℝ) / Dn + (R : ℝ) / Dn * f)) 0) ^ 2
        else (max (|dd k| - ((e : ℝ) / Dn + (R : ℝ) / Dn * f)) 0) ^ 2) 12,
      ← Finset.sum_range_add_sum_Ico _ (by norm_num : 4 ≤ 12)]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k hk => ?_)
        (Finset.sum_congr rfl fun k hk => ?_)
    · rw [if_pos (Finset.mem_range.mp hk)]
    · rw [if_neg (by have := (Finset.mem_Ico.mp hk).1; omega)]
  rw [hsplit, ← Finset.sum_congr rfl fun k _ => hterm k, ← Finset.sum_div]
  have hpos : (0 : ℝ) < Dn ^ 2 := by positivity
  have h9 := div_le_div_of_nonneg_right htotR hpos.le
  push_cast at h9 ⊢
  rw [div_mul_eq_div_div_swap] at *
  linarith

end

end D4Packing.Bridge
