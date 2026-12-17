/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib.Data.List.GetD
import D4Packing.StatementDefs
import D4Packing.Rigidity.Roots
import D4Packing.Rigidity.RowChecks

/-!
# The rigidity operator of the 24-cell and its spectrum

The operator `M` of the proof of Lemma 5.4 on displacements `v = (v_1, …, v_24)`, `v_i ∈ ℝ⁴`:
`(Mv)_{ij} = ⟨u_j − u_i/2, v_i⟩ + ⟨u_i − u_j/2, v_j⟩` on adjacent pairs. Sums over edges are taken
over ordered adjacent pairs (`edgeSum`), so each edge is counted twice.

The tables of `D4Packing.Rigidity.Data` give an orthogonal basis `b_k` (`k < 96`) of displacements
with `M b_k` pairwise orthogonal and `‖M b_k‖² = λ_k ‖b_k‖²`, where `λ = 0, 1, 5/2, 3, 4` with
multiplicities `30, 29, 8, 21, 8`, the first 30 being the radial moves and the rotations
(`lam2_values`, `B_radial`, `B_rot`). `spectral` is the resulting decomposition of `‖v‖²` and of
the sum of `(Mv)²` over the edges; the spectral gap is in `D4Packing.Rigidity.Gap`.
-/

open Matrix Finset

namespace D4Packing.Rigidity

/-! ### Integer lists and finite sums -/

lemma dotL_nil_left (b : List ℤ) : dotL [] b = 0 := by simp [dotL]

lemma dotL_nil_right (a : List ℤ) : dotL a [] = 0 := by cases a <;> simp [dotL]

lemma dotL_cons (x y : ℤ) (xs ys : List ℤ) : dotL (x :: xs) (y :: ys) = x * y + dotL xs ys := by
  simp [dotL]

lemma dotL_eq (a b : List ℤ) (n : ℕ) (h : a.length ≤ n) :
    dotL a b = ∑ i ∈ range n, a.getD i 0 * b.getD i 0 := by
  induction a generalizing b n with
  | nil => simp [dotL_nil_left]
  | cons x xs ih =>
    cases b with
    | nil => simp [dotL_nil_right]
    | cons y ys =>
      cases n with
      | zero => simp at h
      | succ m =>
        rw [dotL_cons, Finset.sum_range_succ', ih ys m (by simpa using h)]
        simp [add_comm]

lemma dotLL_nil_left (b : List (List ℤ)) : dotLL [] b = 0 := by simp [dotLL]

lemma dotLL_nil_right (a : List (List ℤ)) : dotLL a [] = 0 := by cases a <;> simp [dotLL]

lemma dotLL_cons (x y : List ℤ) (xs ys : List (List ℤ)) :
    dotLL (x :: xs) (y :: ys) = dotL x y + dotLL xs ys := by
  simp [dotLL]

lemma dotLL_eq (a b : List (List ℤ)) (n m : ℕ) (h : a.length ≤ n) (hm : ∀ x ∈ a, x.length ≤ m) :
    dotLL a b = ∑ i ∈ range n, ∑ c ∈ range m, (a.getD i []).getD c 0 * (b.getD i []).getD c 0 := by
  induction a generalizing b n with
  | nil => simp [dotLL_nil_left]
  | cons x xs ih =>
    cases b with
    | nil => simp [dotLL_nil_right]
    | cons y ys =>
      cases n with
      | zero => simp at h
      | succ k =>
        have hx : x.length ≤ m := hm x (by simp)
        have hxs : ∀ z ∈ xs, z.length ≤ m := fun z hz => hm z (by simp [hz])
        rw [dotLL_cons, Finset.sum_range_succ', ih ys k (by simpa using h) hxs, dotL_eq x y m hx]
        simp [add_comm]

lemma shape_get (R : List (List (List ℤ))) (n m w : ℕ) (h : shapeOK R n m w = true) (k : ℕ)
    (hk : k < n) : (R.getD k []).length = m ∧ ∀ x ∈ R.getD k [], x.length = w := by
  simp only [shapeOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨hlen, hall⟩ := h
  have hmem : R.getD k [] ∈ R := by
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _
  exact hall _ hmem

/-! ### The tables as functions -/

/-- Coordinate `a` at the root `i` of the basis displacement `b_k`, read from the table `Bl`. -/
def Bz (k : ℕ) (i : Fin 24) (a : Fin 4) : ℤ := ((Bl.getD k []).getD i.val []).getD a.val 0

/-- Entry `(i, j)` of `4M b_k`, read from the table `ABl` (`0` at the pairs that are not
adjacent). -/
def ABz (k : ℕ) (i j : Fin 24) : ℤ := ((ABl.getD k []).getD i.val []).getD j.val 0

/-- The squared norm of `b_k`. -/
def dz (k : ℕ) : ℤ := dl.getD k 0

/-- Twice the eigenvalue `λ_k` of `b_k`. -/
def lam2 (k : ℕ) : ℤ := lam2l.getD k 0

/-- The basis displacement `b_k`, with real coordinates. -/
noncomputable def bV (k : ℕ) : Fin 24 → Fin 4 → ℝ := fun i a => (Bz k i a : ℝ)

theorem B_gram (k l : ℕ) (hk : k < 96) (hl : l < 96) :
    ∑ i : Fin 24, ∑ a : Fin 4, Bz k i a * Bz l i a = if k = l then dz k else 0 := by
  have h := gramB_all k hk
  simp only [gramRow, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  have h2 := h l hl
  obtain ⟨s1, s2⟩ := shape_get Bl 96 24 4 shapeB k hk
  rw [dotLL_eq _ _ 24 4 s1.le (fun x hx => (s2 x hx).le)] at h2
  simp only [Finset.sum_range] at h2
  exact h2

theorem AB_gram (k l : ℕ) (hk : k < 96) (hl : l < 96) :
    ∑ i : Fin 24, ∑ j : Fin 24, ABz k i j * ABz l i j = if k = l then gl.getD k 0 else 0 := by
  have h := gramAB_all k hk
  simp only [gramRow, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  have h2 := h l hl
  obtain ⟨s1, s2⟩ := shape_get ABl 96 24 24 shapeAB k hk
  rw [dotLL_eq _ _ 24 24 s1.le (fun x hx => (s2 x hx).le)] at h2
  simp only [Finset.sum_range] at h2
  exact h2

theorem AB_entry (k : ℕ) (hk : k < 96) (i j : Fin 24) :
    ABz k i j = mentry (Bl.getD k []) i.val j.val := by
  have h := applyAB_all k hk
  simp only [applyRow, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact (h i.val i.isLt j.val j.isLt).symm

lemma mentry_eq (k : ℕ) (i j : Fin 24) :
    mentry (Bl.getD k []) i.val j.val = if adjZ i j then
      (2 * U2 j 0 - U2 i 0) * Bz k i 0 + (2 * U2 j 1 - U2 i 1) * Bz k i 1
        + (2 * U2 j 2 - U2 i 2) * Bz k i 2 + (2 * U2 j 3 - U2 i 3) * Bz k i 3
        + ((2 * U2 i 0 - U2 j 0) * Bz k j 0 + (2 * U2 i 1 - U2 j 1) * Bz k j 1
        + (2 * U2 i 2 - U2 j 2) * Bz k j 2 + (2 * U2 i 3 - U2 j 3) * Bz k j 3)
      else 0 := rfl

theorem gl_eq : ∀ k : Fin 96, gl.getD k.val 0 = 16 * lam2 k.val * dz k.val := by decide +kernel

/-- The eigenvalues: `2λ_k = 0` for `k < 30`, then `2` (29 times), `5` (8), `6` (21), `8` (8). -/
theorem lam2_values : ∀ k : Fin 96, lam2 k.val =
    if k.val < 30 then 0 else if k.val < 59 then 2 else if k.val < 67 then 5
    else if k.val < 88 then 6 else 8 := by decide +kernel

theorem dz_pos : ∀ k : Fin 96, 0 < dz k.val := by decide +kernel

/-- The first 24 basis displacements are the radial moves: `b_k` is `2u_k` at the root `k` and `0`
elsewhere. -/
theorem B_radial : ∀ k : Fin 24, dz k.val = 4 ∧
    ∀ (i : Fin 24) (a : Fin 4), Bz k.val i a = if i = k then U2 k a else 0 := by decide +kernel

/-- The next 6 basis displacements are the infinitesimal rotations `v_i = A(2u_i)`,
`A = E_{ab} − E_{ba}`. -/
theorem B_rot : ∀ r : Fin 6, ∃ a b : Fin 4, a ≠ b ∧
    ∀ (i : Fin 24) (c : Fin 4),
      Bz (24 + r.val) i c = if c = a then U2 i b else if c = b then - U2 i a else 0 := by
  decide +kernel

/-! ### The operator and edge sums -/

/-- The rigidity operator of the 24-cell, `(Mv)_{ij} = ⟨u_j − u_i/2, v_i⟩ + ⟨u_i − u_j/2, v_j⟩`
(proof of Lemma 5.4). -/
noncomputable def Mop (v : Fin 24 → Fin 4 → ℝ) (i j : Fin 24) : ℝ :=
  (u j - (1 / 2 : ℝ) • u i) ⬝ᵥ v i + (u i - (1 / 2 : ℝ) • u j) ⬝ᵥ v j

/-- The sum of `F` over the ordered adjacent pairs: twice the sum over the 96 edges, for symmetric
`F`. -/
noncomputable def edgeSum (F : Fin 24 → Fin 24 → ℝ) : ℝ :=
  ∑ e : Fin 24 × Fin 24, if adjZ e.1 e.2 then F e.1 e.2 else 0

theorem four_Mop_bV (k : ℕ) (hk : k < 96) (i j : Fin 24) :
    (ABz k i j : ℝ) = if adjZ i j then 4 * Mop (bV k) i j else 0 := by
  rw [AB_entry k hk, mentry_eq]
  split_ifs with h
  · simp only [Mop, dotProduct, Fin.sum_univ_four, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, u, bV]
    push_cast
    ring
  · simp

lemma Mop_expand (v : Fin 24 → Fin 4 → ℝ) (c : Fin 96 → ℝ)
    (hv : ∀ i a, v i a = ∑ k : Fin 96, c k * bV k.val i a) (i j : Fin 24) :
    Mop v i j = ∑ k : Fin 96, c k * Mop (bV k.val) i j := by
  simp only [Mop, dotProduct, Fin.sum_univ_four, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [hv i 0, hv i 1, hv i 2, hv i 3, hv j 0, hv j 1, hv j 2, hv j 3]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

/-! ### Expansion in an orthogonal basis -/

lemma expand {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (e : m ≃ n)
    (B : Matrix m n ℝ) (d : m → ℝ) (hd : ∀ k, d k ≠ 0) (hB : B * Bᵀ = diagonal d) (x : n → ℝ) :
    (∀ p, x p = ∑ k, (B *ᵥ x) k / d k * B k p) ∧ x ⬝ᵥ x = ∑ k, (B *ᵥ x) k ^ 2 / d k := by
  have h1 : B * (Bᵀ * diagonal (fun k => (d k)⁻¹)) = 1 := by
    rw [← Matrix.mul_assoc, hB, diagonal_mul_diagonal]
    have : (fun k => d k * (d k)⁻¹) = fun _ => (1 : ℝ) := funext fun k => mul_inv_cancel₀ (hd k)
    rw [this, diagonal_one]
  have h2 : (Bᵀ * diagonal (fun k => (d k)⁻¹)) * B = 1 := (mul_eq_one_comm_of_equiv e).mp h1
  have h3 : ∀ p, x p = ∑ k, (B *ᵥ x) k / d k * B k p := by
    intro p
    have hx : x = Bᵀ *ᵥ (diagonal (fun k => (d k)⁻¹) *ᵥ (B *ᵥ x)) := by
      rw [mulVec_mulVec, mulVec_mulVec, h2, one_mulVec]
    have hdiag : diagonal (fun k => (d k)⁻¹) *ᵥ (B *ᵥ x) = fun k => (d k)⁻¹ * (B *ᵥ x) k :=
      funext fun k => mulVec_diagonal _ _ _
    have h4 := congrFun hx p
    rw [hdiag] at h4
    rw [h4]
    simp only [mulVec, dotProduct, transpose_apply]
    exact Finset.sum_congr rfl fun k _ => by ring
  refine ⟨h3, ?_⟩
  calc x ⬝ᵥ x = ∑ p, x p * ∑ k, (B *ᵥ x) k / d k * B k p := by
        simp only [dotProduct]
        exact Finset.sum_congr rfl fun p _ => by rw [← h3 p]
    _ = ∑ k, (B *ᵥ x) k / d k * ∑ p, B k p * x p := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun p _ => by ring
    _ = ∑ k, (B *ᵥ x) k ^ 2 / d k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [mulVec, dotProduct]
        ring

lemma sq_sum_expand {K E : Type*} [Fintype K] [Fintype E] [DecidableEq K] (c : K → ℝ)
    (m : K → E → ℝ) (g : K → ℝ) (hg : ∀ k l, ∑ e, m k e * m l e = if k = l then g k else 0) :
    ∑ e, (∑ k, c k * m k e) ^ 2 = ∑ k, c k ^ 2 * g k := by
  calc ∑ e, (∑ k, c k * m k e) ^ 2 = ∑ e, ∑ k, ∑ l, (c k * c l) * (m k e * m l e) := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [sq, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    _ = ∑ k, ∑ l, (c k * c l) * ∑ e, m k e * m l e := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ k, c k ^ 2 * g k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [hg, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        ring

/-! ### The spectral decomposition -/

/-- The coefficient `⟨b_k, v⟩` of a displacement `v` on the basis displacement `b_k`. -/
noncomputable def coef (v : Fin 24 → Fin 4 → ℝ) (k : ℕ) : ℝ := ∑ i, ∑ a, (Bz k i a : ℝ) * v i a

lemma dz_ne (k : Fin 96) : (dz k.val : ℝ) ≠ 0 := by
  have := dz_pos k
  exact_mod_cast this.ne'

/-- The basis displacements as the rows of a matrix. -/
noncomputable def Bmat : Matrix (Fin 96) (Fin 24 × Fin 4) ℝ := fun k p => (Bz k.val p.1 p.2 : ℝ)

theorem expand_v (v : Fin 24 → Fin 4 → ℝ) :
    (∀ i a, v i a = ∑ k : Fin 96, coef v k.val / dz k.val * bV k.val i a)
      ∧ ∑ i, v i ⬝ᵥ v i = ∑ k : Fin 96, coef v k.val ^ 2 / dz k.val := by
  set B : Matrix (Fin 96) (Fin 24 × Fin 4) ℝ := Bmat with hBdef
  set x : Fin 24 × Fin 4 → ℝ := fun p => v p.1 p.2 with hxdef
  have hB : B * Bᵀ = diagonal (fun k : Fin 96 => (dz k.val : ℝ)) := by
    ext k l
    rw [Matrix.mul_apply, diagonal_apply]
    simp only [transpose_apply, hBdef, Bmat]
    rw [Fintype.sum_prod_type]
    have h := congrArg (Int.cast : ℤ → ℝ) (B_gram k.val l.val k.isLt l.isLt)
    push_cast at h
    rw [h]
    by_cases hkl : k = l
    · subst hkl; simp
    · have : k.val ≠ l.val := fun h' => hkl (Fin.ext h')
      simp [hkl, this]
  have hBx : ∀ k : Fin 96, (B *ᵥ x) k = coef v k.val := by
    intro k
    simp only [mulVec, dotProduct, hBdef, Bmat, hxdef, coef]
    rw [Fintype.sum_prod_type]
  have e : Fin 96 ≃ Fin 24 × Fin 4 := (finProdFinEquiv (m := 24) (n := 4)).symm
  obtain ⟨h1, h2⟩ := expand e B (fun k : Fin 96 => (dz k.val : ℝ)) dz_ne hB x
  refine ⟨fun i a => ?_, ?_⟩
  · have := h1 (i, a)
    simp only [hBx] at this
    exact this
  · simp only [hBx] at h2
    rw [← h2]
    simp only [dotProduct, hxdef]
    rw [Fintype.sum_prod_type]

theorem edgeSum_Mop_sq (v : Fin 24 → Fin 4 → ℝ) :
    edgeSum (fun i j => Mop v i j ^ 2) =
      ∑ k : Fin 96, (lam2 k.val : ℝ) * (coef v k.val ^ 2 / dz k.val) := by
  obtain ⟨hv, -⟩ := expand_v v
  set c : Fin 96 → ℝ := fun k => coef v k.val / dz k.val with hc
  have hterm : ∀ e : Fin 24 × Fin 24, (if adjZ e.1 e.2 then Mop v e.1 e.2 ^ 2 else 0)
      = (∑ k : Fin 96, c k * ((ABz k.val e.1 e.2 : ℝ) / 4)) ^ 2 := by
    intro e
    have hm : ∀ k : Fin 96, c k * ((ABz k.val e.1 e.2 : ℝ) / 4)
        = if adjZ e.1 e.2 then c k * Mop (bV k.val) e.1 e.2 else 0 := by
      intro k
      rw [four_Mop_bV k.val k.isLt]
      split_ifs <;> ring
    simp only [hm]
    split_ifs with h
    · rw [Mop_expand v c hv]
    · simp
  have hg : ∀ k l : Fin 96, ∑ e : Fin 24 × Fin 24,
      ((ABz k.val e.1 e.2 : ℝ) / 4) * ((ABz l.val e.1 e.2 : ℝ) / 4)
      = if k = l then (lam2 k.val : ℝ) * dz k.val else 0 := by
    intro k l
    rw [Fintype.sum_prod_type]
    have h := congrArg (Int.cast : ℤ → ℝ) (AB_gram k.val l.val k.isLt l.isLt)
    push_cast at h
    have h' : ∑ i : Fin 24, ∑ j : Fin 24, ((ABz k.val i j : ℝ) / 4) * ((ABz l.val i j : ℝ) / 4)
        = (∑ i : Fin 24, ∑ j : Fin 24, (ABz k.val i j : ℝ) * (ABz l.val i j : ℝ)) / 16 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h', h]
    by_cases hkl : k = l
    · subst hkl
      have hgl := congrArg (Int.cast : ℤ → ℝ) (gl_eq k)
      push_cast at hgl
      simp only [ite_true]
      rw [hgl]; ring
    · have : k.val ≠ l.val := fun h' => hkl (Fin.ext h')
      simp [hkl, this]
  unfold edgeSum
  rw [Finset.sum_congr rfl fun e _ => hterm e, sq_sum_expand c _ _ hg]
  refine Finset.sum_congr rfl fun k _ => ?_
  have := dz_ne k
  simp only [hc]
  field_simp

/-- The spectral decomposition of `MᵗM` in the basis `b_k`: with `q_k = ⟨b_k, v⟩²/‖b_k‖²`, the
squared norm of `v` is `Σ q_k`, and the sum of `(Mv)²` over ordered adjacent pairs is
`Σ 2λ_k q_k`. -/
theorem spectral (v : Fin 24 → Fin 4 → ℝ) :
    (∑ i, v i ⬝ᵥ v i = ∑ k : Fin 96, coef v k.val ^ 2 / dz k.val)
      ∧ edgeSum (fun i j => Mop v i j ^ 2)
        = ∑ k : Fin 96, (lam2 k.val : ℝ) * (coef v k.val ^ 2 / dz k.val) :=
  ⟨(expand_v v).2, edgeSum_Mop_sq v⟩

end D4Packing.Rigidity
