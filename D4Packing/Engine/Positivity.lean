/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib
import D4Packing.Positivity.Zonal.Final
import D4Packing.Positivity.Root.RootFinal

/-!
# Lemma 4.1: positive forms

Lemma 4.1 as printed, with positive semidefinite matrices `Q`, `F` and vectors `p_i`, `q_j`
(`lem_positivity_a`, `lem_positivity_a'`, `lem_positivity_b`), from the scalar cases proved in
`Positivity/Zonal` and `Positivity/Root`, by writing a positive semidefinite matrix as a sum of
matrices `g gᵀ`. Here `Z_k = U_k/(k + 1)` (`Zk`), and `H_k` (`Hk`) is the polynomial with `H_0 = 1`,
`H_1 = z − xy` and `(k + 1) H_{k+1} = (2k + 1)(z − xy) H_k − k(1 − x²)(1 − y²) H_{k−1}`.
-/

namespace D4Packing.Engine
open Matrix Finset D4Packing.PackingBounds

/-- The zonal harmonics of `S³` normalized by `Z_k(1) = 1`: `Z_k = U_k/(k + 1)`, `U_k` the Chebyshev
polynomials of the second kind. -/
noncomputable def Zk (k : ℕ) (x : ℝ) : ℝ := D4Packing.TwoClass.Uk k x / (k + 1)

/-- The polynomials `H_k` of Section 4.1, by the properties printed there: `H_0 = 1`, `H_1 = z − xy`
and `(k + 1) H_{k+1} = (2k + 1)(z − xy) H_k − k(1 − x²)(1 − y²) H_{k−1}` (`Hk_zero`, `Hk_one`,
`Hk_rec`). -/
noncomputable abbrev Hk (k : ℕ) (x y z : ℝ) : ℝ := D4Packing.TwoClass.Hk k x y z

theorem Hk_zero (x y z : ℝ) : Hk 0 x y z = 1 := by simp [Hk, D4Packing.TwoClass.Hk]
theorem Hk_one (x y z : ℝ) : Hk 1 x y z = z - x * y := by simp [Hk, D4Packing.TwoClass.Hk]
theorem Hk_rec (k : ℕ) (x y z : ℝ) :
    ((k + 1 : ℕ) : ℝ) * Hk (k + 1) x y z
      = (2 * (k : ℝ) + 1) * (z - x * y) * Hk k x y z - k * ((1 - x ^ 2) * (1 - y ^ 2)) * Hk
          (k - 1) x y z := by
  rcases k with _ | k
  · simp [Hk, D4Packing.TwoClass.Hk]
  · simp only [Hk, D4Packing.TwoClass.Hk, Nat.add_sub_cancel]
    push_cast
    field_simp
    ring

/-- `U_k(1) = k + 1` (with the next value of `k`, for the induction), so that `Z_k(1) = 1`. -/
theorem Uk_one : ∀ k : ℕ, D4Packing.TwoClass.Uk k 1 = k + 1 ∧ D4Packing.TwoClass.Uk
    (k + 1) 1 = k + 2 := by
  intro k
  induction k with
  | zero => constructor <;> simp [D4Packing.TwoClass.Uk] <;> norm_num
  | succ k ih =>
    refine ⟨by rw [ih.2]; push_cast; ring, ?_⟩
    simp only [D4Packing.TwoClass.Uk, ih.1, ih.2]
    push_cast
    ring

theorem Zk_one (k : ℕ) : Zk k 1 = 1 := by
  unfold Zk
  rw [(Uk_one k).1]
  have : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- `Z_1(x) = x` and `Z_2(x) = (4x² − 1)/3`, the values used in the proof of Lemma C.1. -/
theorem Zk_one_two (x : ℝ) : Zk 1 x = x ∧ Zk 2 x = (4 * x ^ 2 - 1) / 3 := by
  constructor <;> simp [Zk, D4Packing.TwoClass.Uk] <;> ring

/-! ## Scalar forms over any finite index set -/

theorem zonal_scalar {ι : Type*} [Fintype ι] (k : ℕ) (hk : 1 ≤ k) (x : ι → E4) (hx : ∀ i, ‖x i‖ = 1)
    (c : ι → ℝ) : 0 ≤ ∑ i, ∑ j, c i * c j * D4Packing.TwoClass.Uk k (inner ℝ (x i) (x j)) := by
  let e := Fintype.equivFin ι
  have h := D4Packing.KernelPSD.zonalPSD k hk (Fintype.card ι) (x ∘ e.symm) (c ∘ e.symm)
      (fun i => hx _)
  have h2 : ∑ a, ∑ b, (c ∘ e.symm) a * (c ∘ e.symm) b
      * D4Packing.TwoClass.Uk k (inner ℝ ((x ∘ e.symm) a) ((x ∘ e.symm) b))
      = ∑ i, ∑ j, c i * c j * D4Packing.TwoClass.Uk k (inner ℝ (x i) (x j)) := by
    rw [← Equiv.sum_comp e.symm.symm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp e.symm.symm]
    simp
  rw [h2] at h
  exact h

theorem root_scalar {ι : Type*} [Fintype ι] (k : ℕ) (hk : 1 ≤ k) (e : E4) (he : ‖e‖ = 1)
    (x : ι → E4)
    (hx : ∀ i, ‖x i‖ = 1) (c : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j * D4Packing.TwoClass.Hk k (inner ℝ e (x i)) (inner ℝ e (x j))
        (inner ℝ (x i) (x j)) := by
  let f := Fintype.equivFin ι
  have h := D4Packing.KernelPSD.rootPSD k hk (Fintype.card ι) e (x ∘ f.symm) (c ∘ f.symm) he
      (fun i => hx _)
  have h2 : ∑ a, ∑ b, (c ∘ f.symm) a * (c ∘ f.symm) b
      * D4Packing.TwoClass.Hk k (inner ℝ e ((x ∘ f.symm) a)) (inner ℝ e ((x ∘ f.symm) b))
          (inner ℝ ((x ∘ f.symm) a) ((x ∘ f.symm) b))
      = ∑ i, ∑ j, c i * c j * D4Packing.TwoClass.Hk k (inner ℝ e (x i)) (inner ℝ e (x j))
          (inner ℝ (x i) (x j)) := by
    rw [← Equiv.sum_comp f.symm.symm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp f.symm.symm]
    simp
  rw [h2] at h
  exact h

/-- The three-point form over a finite subset `S` of the points. -/
theorem root_scalar_finset {ι : Type*} (S : Finset ι) (k : ℕ) (hk : 1 ≤ k) (e : E4) (he : ‖e‖ = 1)
    (x : ι → E4) (hx : ∀ i, ‖x i‖ = 1) (c : ι → ℝ) :
    0 ≤ ∑ j ∈ S, ∑ l ∈ S, c j * c l * D4Packing.TwoClass.Hk k (inner ℝ e (x j)) (inner ℝ e (x l))
        (inner ℝ (x j) (x l)) := by
  have h := root_scalar (ι := S) k hk e he (fun j => x j) (fun j => hx j) (fun j => c j)
  have h1 := Finset.sum_coe_sort S (fun j => ∑ l ∈ S, c j * c l
    * D4Packing.TwoClass.Hk k (inner ℝ e (x j)) (inner ℝ e (x l)) (inner ℝ (x j) (x l)))
  have h2 : ∀ j : S, ∑ l ∈ S, c j * c l * D4Packing.TwoClass.Hk k (inner ℝ e (x j))
      (inner ℝ e (x l)) (inner ℝ (x j) (x l))
      = ∑ l : S, c j * c l * D4Packing.TwoClass.Hk k (inner ℝ e (x j)) (inner ℝ e (x l))
          (inner ℝ (x j) (x l)) :=
    fun j => (Finset.sum_coe_sort S (fun l => c j * c l
      * D4Packing.TwoClass.Hk k (inner ℝ e (x j)) (inner ℝ e (x l)) (inner ℝ (x j) (x l)))).symm
  rw [← h1]
  simp only [h2]
  exact h

/-! ## Factorization of a positive semidefinite matrix -/

/-- For `Q = Σ_s g_s g_sᵀ`, `aᵀ Q b = Σ_s (a·g_s)(g_s·b)`. -/
theorem form_of_sum {m : Type*} [Fintype m] {r : ℕ} (g : Fin r → m → ℝ) (a b : m → ℝ) :
    a ⬝ᵥ (∑ s, vecMulVec (g s) (star (g s))) *ᵥ b = ∑ s, (a ⬝ᵥ g s) * (g s ⬝ᵥ b) := by
  simp only [dotProduct, mulVec, Matrix.sum_apply, vecMulVec_apply, star_trivial, Finset.mul_sum,
    Finset.sum_mul]
  calc ∑ x, ∑ y, ∑ s, a x * (g s x * g s y * b y)
      = ∑ x, ∑ s, ∑ y, a x * (g s x * g s y * b y) := Finset.sum_congr rfl fun x _ =>
          Finset.sum_comm
    _ = ∑ s, ∑ x, ∑ y, a x * (g s x * g s y * b y) := Finset.sum_comm
    _ = ∑ s, ∑ y, ∑ x, a x * (g s x * g s y * b y) := Finset.sum_congr rfl fun s _ =>
        Finset.sum_comm
    _ = ∑ s, ∑ y, ∑ x, a x * g s x * (g s y * b y) :=
        Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun y _ =>
          Finset.sum_congr rfl fun x _ => by ring

theorem psd_factor {m : Type*} [Fintype m] (Q : Matrix m m ℝ) (hQ : Q.PosSemidef) :
    ∃ (r : ℕ) (g : Fin r → m → ℝ), ∀ a b : m → ℝ, a ⬝ᵥ Q *ᵥ b = ∑ s, (a ⬝ᵥ g s) * (g s ⬝ᵥ b) := by
  obtain ⟨r, g, hg⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hQ
  exact ⟨r, g, fun a b => by rw [hg]; exact form_of_sum g a b⟩

/-! ## Lemma 4.1 -/

/-- **Lemma 4.1 (a).** Let `x₁, …, x_n` be unit vectors in `ℝ⁴` and `x_ij = ⟨x_i, x_j⟩`. Let `Q` be
a positive semidefinite matrix and `p₁, …, p_n` vectors of its size. Then for `k ≥ 1`
`Σ_{i,j} p_iᵀ Q p_j Z_k(x_ij) ≥ 0`, the sum running over all ordered pairs, `i = j` included. (The
first claim; the points are indexed by any finite type.) -/
theorem lem_positivity_a {ι m : Type*} [Fintype ι] [Fintype m] (x : ι → E4) (hx : ∀ i, ‖x i‖ = 1)
    (Q : Matrix m m ℝ) (hQ : Q.PosSemidef) (p : ι → m → ℝ) (k : ℕ) (hk : 1 ≤ k) :
    0 ≤ ∑ i, ∑ j, (p i ⬝ᵥ Q *ᵥ p j) * Zk k (inner ℝ (x i) (x j)) := by
  obtain ⟨r, g, hg⟩ := psd_factor Q hQ
  set f : ι → ι → Fin r → ℝ := fun i j s =>
    (p i ⬝ᵥ g s) * (p j ⬝ᵥ g s) * D4Packing.TwoClass.Uk k (inner ℝ (x i) (x j)) / (k + 1) with hf
  have e1 : ∀ i j, (p i ⬝ᵥ Q *ᵥ p j) * Zk k (inner ℝ (x i) (x j)) = ∑ s, f i j s := by
    intro i j
    rw [hg, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [hf, Zk]
    rw [dotProduct_comm (g s) (p j)]
    ring
  simp only [e1]
  have e2 : ∑ i, ∑ j, ∑ s, f i j s = ∑ s, ∑ i, ∑ j, f i j s := by
    calc ∑ i, ∑ j, ∑ s, f i j s = ∑ i, ∑ s, ∑ j, f i j s :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ s, ∑ i, ∑ j, f i j s := Finset.sum_comm
  rw [e2]
  refine Finset.sum_nonneg fun s _ => ?_
  have e3 : ∑ i, ∑ j, f i j s
      = (∑ i, ∑ j, (p i ⬝ᵥ g s) * (p j ⬝ᵥ g s) * D4Packing.TwoClass.Uk k (inner ℝ (x i) (x j))) /
          (k + 1) := by
    simp only [hf, Finset.sum_div]
  rw [e3]
  exact div_nonneg (zonal_scalar k hk x hx _) (by positivity)

/-- **Lemma 4.1 (a)**, second claim: `(e + Σ_i p_i)ᵀ Q (e + Σ_i p_i) ≥ 0` for every vector `e` of
the size of `Q`. -/
theorem lem_positivity_a' {ι m : Type*} [Fintype ι] [Fintype m] (Q : Matrix m m ℝ)
    (hQ : Q.PosSemidef)
    (p : ι → m → ℝ) (e : m → ℝ) : 0 ≤ (e + ∑ i, p i) ⬝ᵥ Q *ᵥ (e + ∑ i, p i) := by
  have h := hQ.dotProduct_mulVec_nonneg (e + ∑ i, p i)
  simpa only [star_trivial] using h

/-- The left side of Lemma 4.1 (b),
`eᵀFe + 2 Σ_{j ≠ i} eᵀFq_j + Σ_{j,l ≠ i} q_jᵀFq_l H_k(x_ij, x_il, x_jl)`, for the fixed index `i`
(`q i` is not used). -/
noncomputable def formB {ι m : Type*} [Fintype ι] [DecidableEq ι] [Fintype m] (x : ι → E4) (i : ι)
    (F : Matrix m m ℝ) (q : ι → m → ℝ) (k : ℕ) (e : m → ℝ) : ℝ :=
  e ⬝ᵥ F *ᵥ e + 2 * ∑ j ∈ univ.erase i, e ⬝ᵥ F *ᵥ q j
    + ∑ j ∈ univ.erase i, ∑ l ∈ univ.erase i,
        (q j ⬝ᵥ F *ᵥ q l) * Hk k (inner ℝ (x i) (x j)) (inner ℝ (x i) (x l)) (inner ℝ (x j) (x l))

/-- **Lemma 4.1 (b).** Let `x₁, …, x_n` be unit vectors in `ℝ⁴` and `x_ij = ⟨x_i, x_j⟩`. Fix an
index `i`. Let `F` be a positive semidefinite matrix, let `q_j` for `j ≠ i` be vectors of its size,
let `k ≥ 0`, and let `e` be a vector of that size, with `e = 0` unless `k = 0`. Then
`eᵀFe + 2 Σ_{j ≠ i} eᵀFq_j + Σ_{j,l ≠ i} q_jᵀFq_l H_k(x_ij, x_il, x_jl) ≥ 0`, the last sum running
over ordered pairs, `j = l` included. (The left side is `formB`.) -/
theorem lem_positivity_b {ι m : Type*} [Fintype ι] [DecidableEq ι] [Fintype m] (x : ι → E4)
    (hx : ∀ i, ‖x i‖ = 1) (i : ι) (F : Matrix m m ℝ) (hF : F.PosSemidef) (q : ι → m → ℝ) (k : ℕ)
    (e : m → ℝ) (he : k ≠ 0 → e = 0) : 0 ≤ formB x i F q k e := by
  obtain ⟨r, g, hg⟩ := psd_factor F hF
  unfold formB
  set E := univ.erase i with hE
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · -- `k = 0`: `H_0 = 1`, and the form is `Σ_s (e·g_s + Σ_j q_j·g_s)²`.
    have T1 : e ⬝ᵥ F *ᵥ e = ∑ s, (e ⬝ᵥ g s) ^ 2 := by
      rw [hg]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [dotProduct_comm (g s) e, sq]
    have T2 : ∑ j ∈ E, e ⬝ᵥ F *ᵥ q j = ∑ s, (e ⬝ᵥ g s) * ∑ j ∈ E, q j ⬝ᵥ g s := by
      simp only [hg]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [dotProduct_comm (g s) (q j)]
    have T3 : ∑ j ∈ E, ∑ l ∈ E,
          (q j ⬝ᵥ F *ᵥ q l) * Hk 0 (inner ℝ (x i) (x j)) (inner ℝ (x i) (x l)) (inner ℝ (x j) (x l))
        = ∑ s, (∑ j ∈ E, q j ⬝ᵥ g s) ^ 2 := by
      simp only [Hk_zero, mul_one, hg]
      have e2 : ∑ j ∈ E, ∑ l ∈ E, ∑ s, (q j ⬝ᵥ g s) * (g s ⬝ᵥ q l)
          = ∑ s, ∑ j ∈ E, ∑ l ∈ E, (q j ⬝ᵥ g s) * (g s ⬝ᵥ q l) := by
        calc ∑ j ∈ E, ∑ l ∈ E, ∑ s, (q j ⬝ᵥ g s) * (g s ⬝ᵥ q l)
            = ∑ j ∈ E, ∑ s, ∑ l ∈ E, (q j ⬝ᵥ g s) * (g s ⬝ᵥ q l) :=
              Finset.sum_congr rfl fun j _ => Finset.sum_comm
          _ = ∑ s, ∑ j ∈ E, ∑ l ∈ E, (q j ⬝ᵥ g s) * (g s ⬝ᵥ q l) := Finset.sum_comm
      rw [e2]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [dotProduct_comm (g s) (q l)]
    rw [T1, T2, T3, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_nonneg fun s _ => ?_
    nlinarith [sq_nonneg (e ⬝ᵥ g s + ∑ j ∈ E, q j ⬝ᵥ g s)]
  · -- `k ≥ 1`: `e = 0`, and the form is `Σ_s` of three-point forms with root `x_i` on the
    -- points `j ≠ i`.
    have he0 := he (by omega)
    subst he0
    simp only [zero_dotProduct, Finset.sum_const_zero, mul_zero, zero_add]
    set f : ι → ι → Fin r → ℝ := fun j l s => (q j ⬝ᵥ g s) * (q l ⬝ᵥ g s)
      * D4Packing.TwoClass.Hk k (inner ℝ (x i) (x j)) (inner ℝ (x i) (x l))
          (inner ℝ (x j) (x l)) with hf
    have e1 : ∀ j l, (q j ⬝ᵥ F *ᵥ q l) * Hk k (inner ℝ (x i) (x j)) (inner ℝ (x i) (x l))
        (inner ℝ (x j) (x l)) = ∑ s, f j l s := by
      intro j l
      rw [hg, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [hf, Hk]
      rw [dotProduct_comm (g s) (q l)]
    simp only [e1]
    have e2 : ∑ j ∈ E, ∑ l ∈ E, ∑ s, f j l s = ∑ s, ∑ j ∈ E, ∑ l ∈ E, f j l s := by
      calc ∑ j ∈ E, ∑ l ∈ E, ∑ s, f j l s = ∑ j ∈ E, ∑ s, ∑ l ∈ E, f j l s :=
            Finset.sum_congr rfl fun j _ => Finset.sum_comm
        _ = ∑ s, ∑ j ∈ E, ∑ l ∈ E, f j l s := Finset.sum_comm
    rw [e2]
    exact Finset.sum_nonneg fun s _ => root_scalar_finset E k hk (x i) (hx i) x hx _

end D4Packing.Engine
