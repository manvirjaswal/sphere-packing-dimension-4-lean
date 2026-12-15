/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Voronoi.OmegaInt
import D4Packing.Voronoi.ThetaGeo

/-!
# The fraction `Ω` of a flag with four orthogonal edges

The computation of `Ω` in the proof of Lemma 2.3. Let `e₁, e₂, e₃, e₄` be pairwise orthogonal
nonzero vectors of `ℝ⁴` with lengths `h, f₂, f₃, f₄`, and
`S = conv{q₀, q₀ + e₁, …, q₀ + e₁ + e₂ + e₃ + e₄}`, a flag with `e_i = q_i − q_{i−1}`. In the
orthonormal basis `e_i/|e_i|`, the cone of
directions at `q₀` along which rays enter `S`, cut by the unit ball, contains the image of the
domain `B` (`Bset`) under `(s, λ, u, v) ↦ (s h, s λ f₂, s λ u f₃, s λ v f₄)` and lies in that image
and the null set `{c₁ = 0}`. Hence its volume is `(h f₂ f₃ f₄/8) 𝔼 ∫₀¹ λ² dλ/(h² + λ²t²)²`, and the
fraction `Ω` is `h f₂ f₃ f₄/(4π²)` times the same mean (`dirFrac_flagS`).
-/

namespace D4Packing.Voronoi

open MeasureTheory Metric Set Real D4Packing.CellBounds D4Packing.PackingBounds

noncomputable section

/-- Four pairwise orthogonal nonzero vectors `e₁, e₂, e₃, e₄` of `ℝ⁴`, the edges of a flag. -/
structure FlagData (e1 e2 e3 e4 : E4) : Prop where
  /-- `e₁` and `e₂` are orthogonal. -/
  h12 : inner ℝ e1 e2 = 0
  /-- `e₁` and `e₃` are orthogonal. -/
  h13 : inner ℝ e1 e3 = 0
  /-- `e₁` and `e₄` are orthogonal. -/
  h14 : inner ℝ e1 e4 = 0
  /-- `e₂` and `e₃` are orthogonal. -/
  h23 : inner ℝ e2 e3 = 0
  /-- `e₂` and `e₄` are orthogonal. -/
  h24 : inner ℝ e2 e4 = 0
  /-- `e₃` and `e₄` are orthogonal. -/
  h34 : inner ℝ e3 e4 = 0
  /-- `e₁ ≠ 0`. -/
  p1 : 0 < ‖e1‖
  /-- `e₂ ≠ 0`. -/
  p2 : 0 < ‖e2‖
  /-- `e₃ ≠ 0`. -/
  p3 : 0 < ‖e3‖
  /-- `e₄ ≠ 0`. -/
  p4 : 0 < ‖e4‖

variable {e1 e2 e3 e4 : E4}

theorem norm_sq_comb4 (H : FlagData e1 e2 e3 e4) (α β γ δ : ℝ) :
    ‖α • e1 + β • e2 + γ • e3 + δ • e4‖ ^ 2 =
      α ^ 2 * ‖e1‖ ^ 2 + β ^ 2 * ‖e2‖ ^ 2 + γ ^ 2 * ‖e3‖ ^ 2 + δ ^ 2 * ‖e4‖ ^ 2 := by
  have h21 : inner ℝ e2 e1 = 0 := by rw [real_inner_comm]; exact H.h12
  have h31 : inner ℝ e3 e1 = 0 := by rw [real_inner_comm]; exact H.h13
  have h41 : inner ℝ e4 e1 = 0 := by rw [real_inner_comm]; exact H.h14
  have h32 : inner ℝ e3 e2 = 0 := by rw [real_inner_comm]; exact H.h23
  have h42 : inner ℝ e4 e2 = 0 := by rw [real_inner_comm]; exact H.h24
  have h43 : inner ℝ e4 e3 = 0 := by rw [real_inner_comm]; exact H.h34
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, H.h12,
    H.h13, H.h14, H.h23, H.h24, H.h34, h21, h31, h41, h32, h42, h43]
  ring

theorem comb4_eq_zero (H : FlagData e1 e2 e3 e4) {α β γ δ : ℝ}
    (h : α • e1 + β • e2 + γ • e3 + δ • e4 = 0) : α = 0 ∧ β = 0 ∧ γ = 0 ∧ δ = 0 := by
  have hn := norm_sq_comb4 H α β γ δ
  rw [h, norm_zero] at hn
  have q1 : 0 < ‖e1‖ ^ 2 := pow_pos H.p1 2
  have q2 : 0 < ‖e2‖ ^ 2 := pow_pos H.p2 2
  have q3 : 0 < ‖e3‖ ^ 2 := pow_pos H.p3 2
  have q4 : 0 < ‖e4‖ ^ 2 := pow_pos H.p4 2
  have m1 := mul_nonneg (sq_nonneg α) q1.le
  have m2 := mul_nonneg (sq_nonneg β) q2.le
  have m3 := mul_nonneg (sq_nonneg γ) q3.le
  have m4 := mul_nonneg (sq_nonneg δ) q4.le
  have z1 : α ^ 2 * ‖e1‖ ^ 2 = 0 := by nlinarith
  have z2 : β ^ 2 * ‖e2‖ ^ 2 = 0 := by nlinarith
  have z3 : γ ^ 2 * ‖e3‖ ^ 2 = 0 := by nlinarith
  have z4 : δ ^ 2 * ‖e4‖ ^ 2 = 0 := by nlinarith
  exact ⟨(pow_eq_zero_iff two_ne_zero).1 ((mul_eq_zero.1 z1).resolve_right q1.ne'),
    (pow_eq_zero_iff two_ne_zero).1 ((mul_eq_zero.1 z2).resolve_right q2.ne'),
    (pow_eq_zero_iff two_ne_zero).1 ((mul_eq_zero.1 z3).resolve_right q3.ne'),
    (pow_eq_zero_iff two_ne_zero).1 ((mul_eq_zero.1 z4).resolve_right q4.ne')⟩

theorem coord_unique4 (H : FlagData e1 e2 e3 e4) (q0 : E4) {a b c d a' b' c' d' : ℝ}
    (h : q0 + a • e1 + b • e2 + c • e3 + d • e4 = q0 + a' • e1 + b' • e2 + c' • e3 + d' • e4) :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  rw [← sub_eq_zero] at h
  have h' : (a - a') • e1 + (b - b') • e2 + (c - c') • e3 + (d - d') • e4 = 0 := by
    rw [← h]
    module
  obtain ⟨h1, h2, h3, h4⟩ := comb4_eq_zero H h'
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The flag `conv{q₀, q₀ + e₁, q₀ + e₁ + e₂, q₀ + e₁ + e₂ + e₃, q₀ + e₁ + e₂ + e₃ + e₄}`. -/
def flagS (q0 e1 e2 e3 e4 : E4) : Set E4 :=
  convexHull ℝ (range ![q0, q0 + e1, q0 + e1 + e2, q0 + e1 + e2 + e3, q0 + e1 + e2 + e3 + e4])

theorem mem_flagS_iff (q0 y : E4) :
    y ∈ flagS q0 e1 e2 e3 e4 ↔ ∃ L1 L2 L3 L4 : ℝ, 0 ≤ L4 ∧ L4 ≤ L3 ∧ L3 ≤ L2 ∧ L2 ≤ L1 ∧ L1 ≤ 1 ∧
      y = q0 + L1 • e1 + L2 • e2 + L3 • e3 + L4 • e4 := by
  rw [flagS, convexHull_range_eq_image]
  constructor
  · rintro ⟨w, ⟨hw0, hw1⟩, rfl⟩
    simp only [Fin.sum_univ_five] at hw1 ⊢
    refine ⟨w 1 + w 2 + w 3 + w 4, w 2 + w 3 + w 4, w 3 + w 4, w 4, hw0 4, by linarith [hw0 3],
      by linarith [hw0 2], by linarith [hw0 1], by linarith [hw0 0], ?_⟩
    have e0 : w 0 = 1 - (w 1 + w 2 + w 3 + w 4) := by linarith
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
    rw [e0]
    module
  · rintro ⟨L1, L2, L3, L4, h1, h2, h3, h4, h5, rfl⟩
    refine ⟨![1 - L1, L1 - L2, L2 - L3, L3 - L4, L4], ⟨fun i => ?_, ?_⟩, ?_⟩
    · fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_five]
    · simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
      module

/-- The unit vectors `e_i / |e_i|`. -/
def gvec (e1 e2 e3 e4 : E4) : Fin 4 → E4 :=
  ![‖e1‖⁻¹ • e1, ‖e2‖⁻¹ • e2, ‖e3‖⁻¹ • e3, ‖e4‖⁻¹ • e4]

theorem orthonormal_gvec (H : FlagData e1 e2 e3 e4) : Orthonormal ℝ (gvec e1 e2 e3 e4) := by
  have h21 : inner ℝ e2 e1 = 0 := by rw [real_inner_comm]; exact H.h12
  have h31 : inner ℝ e3 e1 = 0 := by rw [real_inner_comm]; exact H.h13
  have h41 : inner ℝ e4 e1 = 0 := by rw [real_inner_comm]; exact H.h14
  have h32 : inner ℝ e3 e2 = 0 := by rw [real_inner_comm]; exact H.h23
  have h42 : inner ℝ e4 e2 = 0 := by rw [real_inner_comm]; exact H.h24
  have h43 : inner ℝ e4 e3 = 0 := by rw [real_inner_comm]; exact H.h34
  have n1 := H.p1.ne'
  have n2 := H.p2.ne'
  have n3 := H.p3.ne'
  have n4 := H.p4.ne'
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [gvec, real_inner_smul_left, real_inner_smul_right, H.h12, H.h13, H.h14, H.h23, H.h24,
      H.h34, h21, h31, h41, h32, h42, h43, norm_smul, n1, n2, n3, n4]

/-- The orthonormal basis `e_i/|e_i|` of `ℝ⁴`. -/
def gbasis (H : FlagData e1 e2 e3 e4) : OrthonormalBasis (Fin 4) ℝ E4 :=
  OrthonormalBasis.mk (orthonormal_gvec H) (top_le_iff.2
    ((orthonormal_gvec H).linearIndependent.span_eq_top_of_card_eq_finrank'
      (by rw [Fintype.card_fin]; simp [E4])))

/-- Coordinates `c ↦ Σ c_i e_i / |e_i|`, a measure-preserving equivalence. -/
def Ψ4 (H : FlagData e1 e2 e3 e4) : (Fin 4 → ℝ) ≃ᵐ E4 :=
  (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).trans (gbasis H).measurableEquiv.symm

theorem measurePreserving_Ψ4 (H : FlagData e1 e2 e3 e4) :
    MeasurePreserving (Ψ4 H) volume volume :=
  ((gbasis H).measurePreserving_measurableEquiv.symm).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 4)).symm

theorem Ψ4_apply (H : FlagData e1 e2 e3 e4) (c : Fin 4 → ℝ) :
    Ψ4 H c = (c 0 / ‖e1‖) • e1 + (c 1 / ‖e2‖) • e2 + (c 2 / ‖e3‖) • e3 + (c 3 / ‖e4‖) • e4 := by
  have e : Ψ4 H c = (gbasis H).repr.symm (WithLp.toLp 2 c) := rfl
  rw [e, ← (gbasis H).sum_repr_symm, Fin.sum_univ_four]
  simp only [gbasis, OrthonormalBasis.coe_mk, gvec, PiLp.toLp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons, smul_smul, div_eq_mul_inv]

theorem norm_Ψ4_sq (H : FlagData e1 e2 e3 e4) (c : Fin 4 → ℝ) :
    ‖Ψ4 H c‖ ^ 2 = c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 + c 3 ^ 2 := by
  rw [Ψ4_apply, norm_sq_comb4 H]
  have n1 := H.p1.ne'
  have n2 := H.p2.ne'
  have n3 := H.p3.ne'
  have n4 := H.p4.ne'
  field_simp

/-- Membership in the cone cut by the unit ball, in the coordinates `c`. -/
theorem mem_cone4_iff (H : FlagData e1 e2 e3 e4) (q0 : E4) (c : Fin 4 → ℝ) :
    Ψ4 H c ∈ dirCone q0 (flagS q0 e1 e2 e3 e4) ∩ ball 0 1 ↔
      c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 + c 3 ^ 2 < 1 ∧
      ∃ t : ℝ, 0 < t ∧ (0 ≤ t * (c 3 / ‖e4‖) ∧ t * (c 3 / ‖e4‖) ≤ t * (c 2 / ‖e3‖) ∧
        t * (c 2 / ‖e3‖) ≤ t * (c 1 / ‖e2‖) ∧ t * (c 1 / ‖e2‖) ≤ t * (c 0 / ‖e1‖) ∧
        t * (c 0 / ‖e1‖) ≤ 1) := by
  have hn : ‖Ψ4 H c‖ < 1 ↔ c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 + c 3 ^ 2 < 1 := by
    rw [← norm_Ψ4_sq H c, sq_lt_one_iff₀ (norm_nonneg _)]
  have hv : ∀ t : ℝ, q0 + t • Ψ4 H c = q0 + (t * (c 0 / ‖e1‖)) • e1 + (t * (c 1 / ‖e2‖)) • e2 +
      (t * (c 2 / ‖e3‖)) • e3 + (t * (c 3 / ‖e4‖)) • e4 := by
    intro t
    rw [Ψ4_apply]
    simp only [smul_add, smul_smul]
    abel
  rw [mem_inter_iff, mem_ball_zero_iff, hn, and_comm]
  simp only [dirCone, mem_setOf_eq, hv, mem_flagS_iff]
  refine and_congr_right fun _ => exists_congr fun t => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨L1, L2, L3, L4, h1, h2, h3, h4, h5, he⟩
    obtain ⟨a, b, d, f⟩ := coord_unique4 H q0 he
    rw [a, b, d, f]
    exact ⟨h1, h2, h3, h4, h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨_, _, _, _, h1, h2, h3, h4, h5, rfl⟩

theorem sq_phi4 (h f2 f3 f4 : ℝ) (x : Fin 4 → ℝ) :
    phi4 h f2 f3 f4 x 0 ^ 2 + phi4 h f2 f3 f4 x 1 ^ 2 + phi4 h f2 f3 f4 x 2 ^ 2 +
      phi4 h f2 f3 f4 x 3 ^ 2 = x 0 ^ 2 * Kq h f2 f3 f4 (x 1) (x 2) (x 3) := by
  simp only [phi4, Kq, Tq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- The image of `B` lies in the cone. -/
theorem image_subset_cone4 (H : FlagData e1 e2 e3 e4) (q0 : E4) :
    phi4 ‖e1‖ ‖e2‖ ‖e3‖ ‖e4‖ '' Bset ‖e1‖ ‖e2‖ ‖e3‖ ‖e4‖ ⊆
      Ψ4 H ⁻¹' (dirCone q0 (flagS q0 e1 e2 e3 e4) ∩ ball 0 1) := by
  rintro _ ⟨x, ⟨h0, h1, h1', h3, h32, h2, hK⟩, rfl⟩
  have n1 := H.p1.ne'
  have n2 := H.p2.ne'
  have n3 := H.p3.ne'
  have n4 := H.p4.ne'
  have x0ne := h0.ne'
  rw [mem_preimage, mem_cone4_iff]
  refine ⟨by rw [sq_phi4]; exact hK, 1 / x 0, by positivity, ?_⟩
  have k0 : 1 / x 0 * (phi4 ‖e1‖ ‖e2‖ ‖e3‖ ‖e4‖ x 0 / ‖e1‖) = 1 := by
    simp [phi4]; field_simp
  have k1 : 1 / x 0 * (phi4 ‖e1‖ ‖e2‖ ‖e3‖ ‖e4‖ x 1 / ‖e2‖) = x 1 := by
    simp [phi4]; field_simp
  have k2 : 1 / x 0 * (phi4 ‖e1‖ ‖e2‖ ‖e3‖ ‖e4‖ x 2 / ‖e3‖) = x 1 * x 2 := by
    simp [phi4]; field_simp
  have k3 : 1 / x 0 * (phi4 ‖e1‖ ‖e2‖ ‖e3‖ ‖e4‖ x 3 / ‖e4‖) = x 1 * x 3 := by
    simp [phi4]; field_simp
  rw [k0, k1, k2, k3]
  refine ⟨mul_nonneg h1.le h3, mul_le_mul_of_nonneg_left h32 h1.le, ?_, h1', le_rfl⟩
  calc x 1 * x 2 ≤ x 1 * 1 := mul_le_mul_of_nonneg_left h2 h1.le
    _ = x 1 := mul_one _

/-- The cone lies in the image of `B` and the hyperplane `{c₁ = 0}`. -/
theorem cone_subset_image4 (H : FlagData e1 e2 e3 e4) (q0 : E4) :
    Ψ4 H ⁻¹' (dirCone q0 (flagS q0 e1 e2 e3 e4) ∩ ball 0 1) ⊆
      phi4 ‖e1‖ ‖e2‖ ‖e3‖ ‖e4‖ '' Bset ‖e1‖ ‖e2‖ ‖e3‖ ‖e4‖ ∪ {c | c 1 = 0} := by
  have n1 := H.p1
  have n2 := H.p2
  have n3 := H.p3
  have n4 := H.p4
  intro c hc
  rw [mem_preimage, mem_cone4_iff] at hc
  obtain ⟨hc, t, ht, h1, h2, h3, h4, h5⟩ := hc
  by_cases hL : t * (c 1 / ‖e2‖) = 0
  · right
    rcases mul_eq_zero.1 hL with h | h
    · exact absurd h ht.ne'
    · exact (div_eq_zero_iff.1 h).resolve_right n2.ne'
  · left
    have hL2 : 0 < t * (c 1 / ‖e2‖) := lt_of_le_of_ne (by linarith) (Ne.symm hL)
    have hL1 : 0 < t * (c 0 / ‖e1‖) := lt_of_lt_of_le hL2 h4
    have hc0 : 0 < c 0 / ‖e1‖ := pos_of_mul_pos_right hL1 ht.le
    have hc1 : 0 < c 1 / ‖e2‖ := pos_of_mul_pos_right hL2 ht.le
    have c0ne : c 0 ≠ 0 := fun h => by simp [h] at hc0
    have c1ne : c 1 ≠ 0 := fun h => by simp [h] at hc1
    have tne := ht.ne'
    have hφ : phi4 ‖e1‖ ‖e2‖ ‖e3‖ ‖e4‖
        ![c 0 / ‖e1‖, t * (c 1 / ‖e2‖) / (t * (c 0 / ‖e1‖)),
          t * (c 2 / ‖e3‖) / (t * (c 1 / ‖e2‖)), t * (c 3 / ‖e4‖) / (t * (c 1 / ‖e2‖))] = c := by
      funext i
      fin_cases i <;> simp [phi4] <;> field_simp
    refine ⟨_, ⟨hc0, div_pos hL2 hL1, ?_, ?_, ?_, ?_, ?_⟩, hφ⟩
    · simp only [Matrix.cons_val_one, Matrix.head_cons]
      exact (div_le_one hL1).2 h4
    · simp only [Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      exact div_nonneg h1 hL2.le
    · simp only [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      exact div_le_div_of_nonneg_right h2 hL2.le
    · simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      exact (div_le_one hL2).2 h3
    · have := sq_phi4 ‖e1‖ ‖e2‖ ‖e3‖ ‖e4‖ ![c 0 / ‖e1‖, t * (c 1 / ‖e2‖) / (t * (c 0 / ‖e1‖)),
          t * (c 2 / ‖e3‖) / (t * (c 1 / ‖e2‖)), t * (c 3 / ‖e4‖) / (t * (c 1 / ‖e2‖))]
      rw [hφ] at this
      rw [← this]
      exact hc

theorem volume_hyperplane1 : volume {c : Fin 4 → ℝ | c 1 = 0} = 0 := by
  have e : {c : Fin 4 → ℝ | c 1 = 0} =
      ((LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 =>
          ℝ) 1) : Submodule ℝ (Fin 4 → ℝ)) :
        Set (Fin 4 → ℝ)) := by
    ext c
    simp
  rw [e]
  refine Measure.addHaar_submodule volume _ fun htop => ?_
  have hmem : (Pi.single 1 1 : Fin 4 → ℝ) ∈
      LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1) := by
    rw [htop]; trivial
  simp at hmem

/-- The volume of the cone of directions at `q₀` into the flag, cut by the unit ball. -/
theorem volume_cone4 (H : FlagData e1 e2 e3 e4) (q0 : E4) :
    volume (dirCone q0 (flagS q0 e1 e2 e3 e4) ∩ ball 0 1) =
      ENNReal.ofReal (‖e1‖ * ‖e2‖ * ‖e3‖ * ‖e4‖ / 8 * Etri fun u v =>
        ∫ l in (0 : ℝ)..1, l ^ 2 / Kq ‖e1‖ ‖e2‖ ‖e3‖ ‖e4‖ l u v ^ 2) := by
  rw [← (measurePreserving_Ψ4 H).measure_preimage_equiv]
  have hB : volume (phi4 ‖e1‖ ‖e2‖ ‖e3‖ ‖e4‖ '' Bset ‖e1‖ ‖e2‖ ‖e3‖ ‖e4‖) =
      ENNReal.ofReal (‖e1‖ * ‖e2‖ * ‖e3‖ * ‖e4‖ / 8 * Etri fun u v =>
        ∫ l in (0 : ℝ)..1, l ^ 2 / Kq ‖e1‖ ‖e2‖ ‖e3‖ ‖e4‖ l u v ^ 2) := by
    rw [volume_image_phi4 H.p1 H.p2 H.p3 H.p4 (measurableSet_Bset _ _ _ _)
      (fun x hx => ⟨hx.1, hx.2.1⟩)]
    exact lintegral_Bset H.p1 H.p2 _ _
      (by have := H.p1; have := H.p2; have := H.p3; have := H.p4; positivity)
  refine le_antisymm ?_ (hB ▸ measure_mono (image_subset_cone4 H q0))
  calc volume (Ψ4 H ⁻¹' (dirCone q0 (flagS q0 e1 e2 e3 e4) ∩ ball 0 1))
      ≤ volume (phi4 ‖e1‖ ‖e2‖ ‖e3‖ ‖e4‖ '' Bset ‖e1‖ ‖e2‖ ‖e3‖ ‖e4‖ ∪ {c | c 1 = 0}) :=
        measure_mono (cone_subset_image4 H q0)
    _ ≤ volume (phi4 ‖e1‖ ‖e2‖ ‖e3‖ ‖e4‖ '' Bset ‖e1‖ ‖e2‖ ‖e3‖ ‖e4‖) +
        volume {c : Fin 4 → ℝ | c 1 = 0} := measure_union_le _ _
    _ = _ := by rw [volume_hyperplane1, add_zero, hB]

theorem volume_ball_E4 : volume (ball (0 : E4) 1) = ENNReal.ofReal (π ^ 2 / 2) := by
  have hk : Module.finrank ℝ E4 = 2 * 2 := by simp [E4]
  rw [InnerProductSpace.volume_ball_of_dim_even hk]
  norm_num

/-- The fraction `Ω` of a flag in terms of the lengths of its edges, as in Lemma 2.3. -/
theorem dirFrac_flagS (H : FlagData e1 e2 e3 e4) (q0 : E4) :
    dirFrac q0 (flagS q0 e1 e2 e3 e4) = ‖e1‖ * ‖e2‖ * ‖e3‖ * ‖e4‖ / (4 * π ^ 2) *
      Etri fun u v => ∫ l in (0 : ℝ)..1, l ^ 2 / Kq ‖e1‖ ‖e2‖ ‖e3‖ ‖e4‖ l u v ^ 2 := by
  have hE : 0 ≤ Etri fun u v => ∫ l in (0 : ℝ)..1, l ^ 2 / Kq ‖e1‖ ‖e2‖ ‖e3‖ ‖e4‖ l u v ^ 2 :=
    Etri_nonneg fun u v => intervalIntegral.integral_nonneg zero_le_one fun l _ => by positivity
  have hD : 0 ≤ ‖e1‖ * ‖e2‖ * ‖e3‖ * ‖e4‖ := by positivity
  unfold dirFrac
  rw [measureReal_def, measureReal_def, volume_cone4 H q0, volume_ball_E4,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
  field_simp
  ring

end

end D4Packing.Voronoi
