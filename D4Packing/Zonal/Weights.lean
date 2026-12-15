/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Zonal.Frame

/-!
# Bidegrees and the Hermitian product

`Bi r m p` says that every monomial of `p` has degree `r` in `v₁, v₂` and degree `m` in `e₁, e₂`.
The polynomials `gen h m k a b` of `Model` have bidegree `(m + 2h, m)` (`bi_gen`); the pairing `fp`
of two polynomials of different degrees in `e₁, e₂` vanishes (`fp_disjoint`); and the weighted
Hermitian product `hermRe r m` of `Model` is `scale r m · Re fp(bar f, g)` (`herm_eq`).
-/

noncomputable section
namespace D4Packing.Zonal
open D4Packing.SliceKernel MvPolynomial Finset
open scoped Pointwise
set_option maxHeartbeats 1200000

/-- Every monomial of `p` has degree `r` in `v₁, v₂` and degree `m` in `e₁, e₂`. -/
def Bi (r m : ℕ) (p : P4) : Prop :=
  ∀ d ∈ p.support, d 0 + d 1 = r ∧ d 2 + d 3 = m

variable {f g : P4} {r m s t : ℕ}
theorem Bi.mul (hf : Bi r m f) (hg : Bi s t g) : Bi (r+s) (m+t) (f*g) := by
  intro d hd
  obtain ⟨i,hi,j,hj,rfl⟩ := Finset.mem_add.mp (support_mul _ _ hd)
  obtain ⟨e₁,e₂⟩ := hf i hi
  obtain ⟨e₃,e₄⟩ := hg j hj
  simp only [Finsupp.add_apply]
  omega
theorem Bi.add (hf : Bi r m f) (hg : Bi r m g) : Bi r m (f+g) := by
  intro d hd
  exact (mem_union.mp (support_add hd)).elim (hf d) (hg d)
theorem Bi.sub (hf : Bi r m f) (hg : Bi r m g) : Bi r m (f-g) := by
  intro d hd
  exact (mem_union.mp (support_sub _ _ _ hd)).elim (hf d) (hg d)
theorem Bi.pow (hf : Bi r m f) (n : ℕ) : Bi (r*n) (m*n) (f^n) := by
  induction n with
  | zero =>
    intro d h
    simp at h
    subst d
    simp
  | succ n ih => rw [pow_succ, Nat.mul_succ, Nat.mul_succ]; exact ih.mul hf
theorem Bi.bar (hf : Bi r m f) : Bi r m (D4Packing.Zonal.bar f) := by
  intro d hd
  apply hf
  rw [mem_support_iff] at hd ⊢
  intro h
  exact hd (by rw [D4Packing.Zonal.bar, coeff_map, h, map_zero])

theorem bi_C (c : ℂ) : Bi 0 0 (C c) := by
  intro d h
  by_cases e : c = 0
  · simp [e] at h
  · simp [support_C, e] at h
    subst d
    simp

theorem bi_X (i : I4) : Bi (if i.val < 2 then 1 else 0) (if i.val < 2 then 0 else 1) (X i) := by
  intro d h
  rw [support_X, mem_singleton] at h
  subst d
  fin_cases i <;> simp [Finsupp.single_apply]

theorem bi_gen (h m k : ℕ) (hk : k ≤ m) (a b : R4) :
    Bi (m+2*h) m (gen h m k a b) := by
  have x0 : Bi 1 0 (X 0) := bi_X 0
  have x1 : Bi 1 0 (X 1) := bi_X 1
  have x2 : Bi 0 1 (X 2) := bi_X 2
  have x3 : Bi 0 1 (X 3) := bi_X 3
  have t1 (x : R4) : Bi 1 0 (T1 x) :=
    ((bi_C _).mul x0).add ((bi_C _).mul x1)
  have t2 (x : R4) : Bi 1 0 (T2 x) :=
    ((bi_C _).mul x0).sub ((bi_C _).mul x1)
  have hd : Bi 2 0 (detP a b) := ((t1 a).mul (t2 b)).sub ((t1 b).mul (t2 a))
  have hv (x : R4) : Bi 1 1 (vecP x) := ((t1 x).mul x2).add ((t2 x).mul x3)
  have e := ((hd.pow h).mul ((hv a).pow (m-k))).mul ((hv b).pow k)
  simp only [zero_mul, one_mul, zero_add, Nat.sub_add_cancel hk, add_assoc] at e
  rw [add_comm m]
  exact e

theorem fp_disjoint (hf : Bi r m f) (hg : Bi s t g) (h : m ≠ t) : fp f g = 0 := by
  apply sum_eq_zero
  intro d hd
  have z : g.coeff d = 0 := by
    by_contra he
    exact h ((hf d hd).2.symm.trans (hg d (mem_support_iff.mpr he)).2)
  rw [z, mul_zero]

theorem fp_bi (hf : Bi r m f) (g : P4) :
    fp f g = ∑ i ∈ range (r+1), ∑ j ∈ range (m+1),
      fac (mon r m i j) * f.coeff (mon r m i j) * g.coeff (mon r m i j) := by
  let M (p : ℕ × ℕ) := mon r m p.1 p.2
  have e (p : ℕ × ℕ) : (M p) 0 = p.1 ∧ (M p) 3 = p.2 := by
    simp [M, mon, Finsupp.single_apply]
  have hinj : Function.Injective M := by
    intro p q hp
    apply Prod.ext
    · rw [← (e p).1, hp, (e q).1]
    · rw [← (e p).2, hp, (e q).2]
  have sub : f.support ⊆ ((range (r+1) ×ˢ range (m+1)).image M) := by
    intro d hd
    obtain ⟨h₁,h₂⟩ := hf d hd
    refine mem_image.mpr ⟨(d 0,d 3), ?_, ?_⟩
    · simp only [mem_product, mem_range]
      omega
    · apply Finsupp.ext
      intro i
      fin_cases i <;> simp [M, mon, Finsupp.single_apply] <;> omega
  rw [fp_on f g sub, sum_image hinj.injOn, Finset.sum_product]

/-- `2^m / (2(m+1) · m! · (r+1)!)`. -/
def scale (r m : ℕ) : ℝ :=
  2^m / (2 * ((m:ℝ)+1) * (m.factorial:ℝ) * ((r+1).factorial:ℝ))

theorem herm_eq (hf : Bi r m f) (g : P4) :
    hermRe r m f g = scale r m * (fp (bar f) g).re := by
  rw [hermRe, fp_bi hf.bar, Complex.re_sum, Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [Complex.re_sum, Finset.mul_sum]
  apply sum_congr rfl
  intro j hj
  have cj : j ≤ m := Nat.le_of_lt_succ (mem_range.mp hj)
  have e : (m.choose j : ℝ) * j.factorial * (m-j).factorial = (m.factorial:ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial cj
  have hfac : fac (mon r m i j) =
      ((i.factorial * (r-i).factorial * (m-j).factorial * j.factorial : ℝ) : ℂ) := by
    simp [fac, mon, Fin.prod_univ_four, Finsupp.single_apply]
  rw [bar, coeff_map, hfac, mul_assoc, Complex.re_ofReal_mul]
  have pos := Nat.choose_pos cj
  unfold wt scale
  rw [← e]
  field_simp

end D4Packing.Zonal
