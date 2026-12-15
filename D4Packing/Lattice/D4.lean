/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Density.CubeLattice
import D4Packing.Basic.DensityStatement

/-!
# The lattice `√2D₄`

The lattice `√2D₄ ⊂ ℝ⁴` with the basis `√2(e₁ − e₂), √2(e₂ − e₃), √2(e₃ − e₄), √2(e₃ + e₄)`, as in
Section 1: it is the set `D4set` of the statements, its minimal distance is `2` and its covolume is
`8`.
-/

namespace D4Packing.PackingBounds

open MeasureTheory Module Real

/-- The rows `e₁ − e₂, e₂ − e₃, e₃ − e₄, e₃ + e₄` of a basis of `D₄`. -/
def d4row : Fin 4 → Fin 4 → ℝ :=
  ![![1, -1, 0, 0], ![0, 1, -1, 0], ![0, 0, 1, -1], ![0, 0, 1, 1]]

/-- The basis vectors `√2(e₁ − e₂), √2(e₂ − e₃), √2(e₃ − e₄), √2(e₃ + e₄)` of `√2D₄`. -/
noncomputable def d4vec (i : Fin 4) : E4 := WithLp.toLp 2 (fun j => √2 * d4row i j)

theorem d4vec_apply (i j : Fin 4) : d4vec i j = √2 * d4row i j := rfl

theorem sum_d4vec (g : Fin 4 → ℝ) (j : Fin 4) :
    (∑ i, g i • d4vec i) j = √2 * ∑ i, g i * d4row i j := by
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _; rw [d4vec_apply]; ring

theorem d4vec_li : LinearIndependent ℝ d4vec := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h2 : √2 ≠ 0 := by positivity
  have e : ∀ j, ∑ i, g i * d4row i j = 0 := by
    intro j
    have := congrArg (fun v : E4 => v j) hg
    simp only [sum_d4vec, WithLp.ofLp_zero, Pi.zero_apply] at this
    exact (mul_eq_zero.mp this).resolve_left h2
  have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3
  simp [Fin.sum_univ_four, d4row] at e0 e1 e2 e3
  intro i; fin_cases i <;> simp <;> linarith

/-- The vectors `d4vec` as a basis of `ℝ⁴`. -/
noncomputable def d4basis : Basis (Fin 4) ℝ E4 :=
  basisOfLinearIndependentOfCardEqFinrank d4vec_li (by simp)

theorem d4basis_apply (i : Fin 4) : d4basis i = d4vec i := by
  simp [d4basis]

/-- The lattice `√2D₄`, the integer span of the basis. -/
noncomputable def D4lat : Submodule ℤ E4 := Submodule.span ℤ (Set.range d4basis)

instance : DiscreteTopology D4lat := by unfold D4lat; infer_instance
instance : IsZLattice ℝ D4lat := by unfold D4lat; infer_instance

theorem mem_D4lat {x : E4} : x ∈ D4lat ↔ ∃ g : Fin 4 → ℤ, x = ∑ i, (g i : ℝ) • d4vec i := by
  unfold D4lat
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨g, ?_⟩
    apply Finset.sum_congr rfl; intro i _
    rw [d4basis_apply, Int.cast_smul_eq_zsmul]
  · rintro ⟨g, rfl⟩
    refine ⟨g, ?_⟩
    apply Finset.sum_congr rfl; intro i _
    rw [d4basis_apply, Int.cast_smul_eq_zsmul]

theorem mem_evenLatticeInt {v : Fin 4 → ℤ} : v ∈ Submodule.evenLatticeInt 4 ↔ (2 :
    ℤ) ∣ ∑ i, v i := by
  show (∑ i, v i ≡ 0 [PMOD 2]) ↔ _
  rw [AddCommGroup.modEq_iff_intModEq, Int.modEq_zero_iff_dvd]

theorem D4set_eq : D4set = (D4lat : Set E4) := by
  ext x
  simp only [D4set, Set.mem_setOf_eq, SetLike.mem_coe, mem_D4lat]
  constructor
  · rintro ⟨v, hv, rfl⟩
    simp only [Submodule.evenLattice, Submodule.mem_map] at hv
    obtain ⟨n, hn, rfl⟩ := hv
    obtain ⟨k, hk⟩ := mem_evenLatticeInt.mp hn
    simp only [Fin.sum_univ_four] at hk
    have hk' : ((n 0 : ℝ) + n 1 + n 2 + n 3) = 2 * k := by exact_mod_cast hk
    refine ⟨![n 0, n 0 + n 1, k - n 3, k], ?_⟩
    ext j
    rw [sum_d4vec]
    fin_cases j <;> simp [Fin.sum_univ_four, d4row, WithLp.equiv, LinearMap.intCast] <;> linarith
  · rintro ⟨g, rfl⟩
    refine ⟨fun j => ∑ i, (g i : ℝ) * d4row i j, ?_, ?_⟩
    · simp only [Submodule.evenLattice, Submodule.mem_map]
      refine ⟨![g 0, g 1 - g 0, g 2 + g 3 - g 1, g 3 - g 2], ?_, ?_⟩
      · rw [mem_evenLatticeInt]
        exact ⟨g 3, by simp [Fin.sum_univ_four]; ring⟩
      · ext j
        fin_cases j <;> simp [Fin.sum_univ_four, d4row, LinearMap.intCast] <;> ring
    · ext j
      rw [sum_d4vec]
      simp [WithLp.equiv]

/-- Nonzero points of `D₄` have squared norm at least `2`, in the coordinates of the basis
`d4row`. -/
theorem d4_min_int (g : Fin 4 → ℤ) (hg : g ≠ 0) :
    2 ≤ g 0 ^ 2 + (g 1 - g 0) ^ 2 + (g 2 + g 3 - g 1) ^ 2 + (g 3 - g 2) ^ 2 := by
  have hnz : g 0 ≠ 0 ∨ g 1 - g 0 ≠ 0 ∨ g 2 + g 3 - g 1 ≠ 0 ∨ g 3 - g 2 ≠ 0 := by
    by_contra h
    push_neg at h
    apply hg
    funext i
    fin_cases i <;> simp <;> omega
  have hpos : 1 ≤ g 0 ^ 2 + (g 1 - g 0) ^ 2 + (g 2 + g 3 - g 1) ^ 2 + (g 3 - g 2) ^ 2 := by
    have s0 := sq_nonneg (g 0); have s1 := sq_nonneg (g 1 - g 0)
    have s2 := sq_nonneg (g 2 + g 3 - g 1); have s3 := sq_nonneg (g 3 - g 2)
    rcases hnz with h | h | h | h
    · have : 0 < g 0 ^ 2 := by positivity
      linarith
    · have : 0 < (g 1 - g 0) ^ 2 := by positivity
      linarith
    · have : 0 < (g 2 + g 3 - g 1) ^ 2 := by positivity
      linarith
    · have : 0 < (g 3 - g 2) ^ 2 := by positivity
      linarith
  obtain ⟨r0, h0⟩ := Int.even_mul_pred_self (g 0)
  obtain ⟨r1, h1⟩ := Int.even_mul_pred_self (g 1 - g 0)
  obtain ⟨r2, h2⟩ := Int.even_mul_pred_self (g 2 + g 3 - g 1)
  obtain ⟨r3, h3⟩ := Int.even_mul_pred_self (g 3 - g 2)
  have hM : g 0 ^ 2 + (g 1 - g 0) ^ 2 + (g 2 + g 3 - g 1) ^ 2 + (g 3 - g 2) ^ 2 =
      2 * (g 3 + r0 + r1 + r2 + r3) := by
    linear_combination h0 + h1 + h2 + h3
  rw [hM] at hpos ⊢
  have : 1 ≤ g 3 + r0 + r1 + r2 + r3 := by omega
  linarith

theorem d4_min (g : Fin 4 → ℤ) (hg : g ≠ 0) :
    2 ≤ ∑ j : Fin 4, (∑ i, (g i : ℝ) * d4row i j) ^ 2 := by
  have key := d4_min_int g hg
  have : ((2 : ℤ) : ℝ) ≤ ((g 0 ^ 2 + (g 1 - g 0) ^ 2 + (g 2 + g 3 - g 1) ^ 2 + (g 3 - g 2) ^
      2 : ℤ) : ℝ) := by
    exact_mod_cast key
  push_cast at this
  simp only [Fin.sum_univ_four, d4row]
  simp
  linarith

theorem D4lat_sep : ∀ x ∈ (D4lat : Set E4), ∀ y ∈ (D4lat : Set E4), x ≠ y → 2 ≤ dist x y := by
  intro x hx y hy hxy
  have hm : x - y ∈ D4lat := Submodule.sub_mem _ hx hy
  obtain ⟨g, hg⟩ := mem_D4lat.mp hm
  have hg0 : g ≠ 0 := by
    rintro rfl
    apply hxy
    rw [← sub_eq_zero, hg]; simp
  have hn : ‖x - y‖ ^ 2 = 2 * ∑ j : Fin 4, (∑ i, (g i : ℝ) * d4row i j) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), hg]
    simp only [sum_d4vec, Real.norm_eq_abs, sq_abs, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [← Finset.mul_sum, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have := d4_min g hg0
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (x - y)]

theorem covolume_D4lat : ZLattice.covolume D4lat = 8 := by
  rw [ZLattice.covolume_eq_measure_fundamentalDomain D4lat volume
    (ZSpan.isAddFundamentalDomain d4basis volume)]
  rw [measureReal_def, ZSpan.measure_fundamentalDomain d4basis volume
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis, volume_fd_basisFun, mul_one]
  rw [Basis.det_apply]
  have hm : (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.toMatrix d4basis =
      Matrix.of (fun i j => √2 * d4row j i) := by
    ext i j
    rw [Basis.toMatrix_apply, d4basis_apply]
    simp [d4vec_apply]
  rw [hm, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_succ_row_zero, d4row, Fin.succAbove, Matrix.submatrix]
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  ring_nf
  rw [abs_of_pos (by positivity : (0 : ℝ) < √2), h2]
  norm_num

end D4Packing.PackingBounds
