/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import D4Packing.Voronoi.ThetaInt
import D4Packing.Voronoi.Cone
import D4Packing.Voronoi.FlagDefs

/-!
# The fraction `Θ` of a face with an orthogonal frame

For the formula for `Θ` in Lemma 2.3. Let `e₂, e₃, e₄` be pairwise orthogonal nonzero vectors of
`ℝ⁴`, all orthogonal to `n₀`, with lengths `f₂, f₃, f₄`, and let
`F = conv{q₁, q₁ + e₂, q₁ + e₂ + e₃, q₁ + e₂ + e₃ + e₄}` (the face opposite `x₀` of a flag, with
`e_i = q_i − q_{i−1}`). In the orthonormal basis `e_i / f_i` of `n₀^⊥`, the cone of directions at
`q₁` along which rays enter `F`, cut by the unit ball, is up to the point `0` the image of the
domain `Aset` under `(r, u, v) ↦ (r f₂, r u f₃, r v f₄)`. Hence, with `t = √T(u, v)` (`Tq`), its
volume is `(f₂ f₃ f₄ / 6) 𝔼 t⁻³` and the fraction is `f₂ f₃ f₄ / (8π) · 𝔼 t⁻³`.
-/

namespace D4Packing.Voronoi

open MeasureTheory Metric Set Real D4Packing.CellBounds D4Packing.PackingBounds

noncomputable section

section Frame

variable {e2 e3 e4 : E4}

theorem norm_sq_comb (h23 : inner ℝ e2 e3 = 0) (h24 : inner ℝ e2 e4 = 0)
    (h34 : inner ℝ e3 e4 = 0) (α β γ : ℝ) :
    ‖α • e2 + β • e3 + γ • e4‖ ^ 2 = α ^ 2 * ‖e2‖ ^ 2 + β ^ 2 * ‖e3‖ ^ 2 + γ ^ 2 * ‖e4‖ ^ 2 := by
  have h32 : inner ℝ e3 e2 = 0 := by rw [real_inner_comm]; exact h23
  have h42 : inner ℝ e4 e2 = 0 := by rw [real_inner_comm]; exact h24
  have h43 : inner ℝ e4 e3 = 0 := by rw [real_inner_comm]; exact h34
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h23, h24,
    h34, h32, h42, h43]
  ring

/-- The points of the face `F` are `q₁ + L e₂ + M e₃ + N e₄` with `0 ≤ N ≤ M ≤ L ≤ 1`. -/
theorem mem_face_iff (q1 : E4) (y : E4) :
    y ∈ convexHull ℝ (range ![q1, q1 + e2, q1 + e2 + e3, q1 + e2 + e3 + e4]) ↔
      ∃ L M N : ℝ, 0 ≤ N ∧ N ≤ M ∧ M ≤ L ∧ L ≤ 1 ∧ y = q1 + L • e2 + M • e3 + N • e4 := by
  rw [convexHull_range_eq_image]
  constructor
  · rintro ⟨w, ⟨hw0, hw1⟩, rfl⟩
    simp only [Fin.sum_univ_four] at hw1 ⊢
    refine ⟨w 1 + w 2 + w 3, w 2 + w 3, w 3, hw0 3, by linarith [hw0 2], by linarith [hw0 1],
      by linarith [hw0 0], ?_⟩
    have e0 : w 0 = 1 - (w 1 + w 2 + w 3) := by linarith
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    rw [e0]
    module
  · rintro ⟨L, M, N, h1, h2, h3, h4, rfl⟩
    refine ⟨![1 - L, L - M, M - N, N], ⟨fun i => ?_, ?_⟩, ?_⟩
    · fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_four]
    · simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      module

end Frame

/-- The data of a face: `n₀` and three pairwise orthogonal nonzero vectors orthogonal to it. -/
structure FaceData (n0 e2 e3 e4 : E4) : Prop where
  /-- The normal `n₀` is nonzero. -/
  ne : n0 ≠ 0
  /-- `e₂` is orthogonal to `e₃`. -/
  h23 : inner ℝ e2 e3 = 0
  /-- `e₂` is orthogonal to `e₄`. -/
  h24 : inner ℝ e2 e4 = 0
  /-- `e₃` is orthogonal to `e₄`. -/
  h34 : inner ℝ e3 e4 = 0
  /-- `e₂` is orthogonal to `n₀`. -/
  hn2 : inner ℝ n0 e2 = 0
  /-- `e₃` is orthogonal to `n₀`. -/
  hn3 : inner ℝ n0 e3 = 0
  /-- `e₄` is orthogonal to `n₀`. -/
  hn4 : inner ℝ n0 e4 = 0
  /-- `e₂` is nonzero. -/
  p2 : 0 < ‖e2‖
  /-- `e₃` is nonzero. -/
  p3 : 0 < ‖e3‖
  /-- `e₄` is nonzero. -/
  p4 : 0 < ‖e4‖

variable {n0 e2 e3 e4 : E4}

theorem finrank_perpSp (hn : n0 ≠ 0) : Module.finrank ℝ (perpSp n0) = 3 := by
  have h := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {n0})
  have h1 : Module.finrank ℝ (Submodule.span ℝ {n0}) = 1 := finrank_span_singleton hn
  have h4 : Module.finrank ℝ E4 = 4 := by simp [E4]
  rw [h1, h4] at h
  show Module.finrank ℝ ((Submodule.span ℝ {n0})ᗮ) = 3
  omega

/-- The unit vectors `e_i / f_i` in `n₀^⊥`. -/
def fvec (H : FaceData n0 e2 e3 e4) : Fin 3 → perpSp n0 :=
  ![⟨‖e2‖⁻¹ • e2, (Submodule.mem_orthogonal_singleton_iff_inner_right).2
      (by rw [real_inner_smul_right, H.hn2, mul_zero])⟩,
    ⟨‖e3‖⁻¹ • e3, (Submodule.mem_orthogonal_singleton_iff_inner_right).2
      (by rw [real_inner_smul_right, H.hn3, mul_zero])⟩,
    ⟨‖e4‖⁻¹ • e4, (Submodule.mem_orthogonal_singleton_iff_inner_right).2
      (by rw [real_inner_smul_right, H.hn4, mul_zero])⟩]

theorem orthonormal_fvec (H : FaceData n0 e2 e3 e4) : Orthonormal ℝ (fvec H) := by
  have h32 : inner ℝ e3 e2 = 0 := by rw [real_inner_comm]; exact H.h23
  have h42 : inner ℝ e4 e2 = 0 := by rw [real_inner_comm]; exact H.h24
  have h43 : inner ℝ e4 e3 = 0 := by rw [real_inner_comm]; exact H.h34
  have s2 : inner ℝ e2 e2 = ‖e2‖ ^ 2 := real_inner_self_eq_norm_sq e2
  have s3 : inner ℝ e3 e3 = ‖e3‖ ^ 2 := real_inner_self_eq_norm_sq e3
  have s4 : inner ℝ e4 e4 = ‖e4‖ ^ 2 := real_inner_self_eq_norm_sq e4
  have n2 := H.p2.ne'
  have n3 := H.p3.ne'
  have n4 := H.p4.ne'
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [fvec, Submodule.coe_inner, real_inner_smul_left, real_inner_smul_right, H.h23, H.h24,
      H.h34, h32, h42, h43, norm_smul, n2, n3, n4]

/-- The orthonormal basis `e_i / f_i` of `n₀^⊥`. -/
def fbasis (H : FaceData n0 e2 e3 e4) : OrthonormalBasis (Fin 3) ℝ (perpSp n0) :=
  OrthonormalBasis.mk (orthonormal_fvec H) (top_le_iff.2
    ((orthonormal_fvec H).linearIndependent.span_eq_top_of_card_eq_finrank'
      (by rw [Fintype.card_fin, finrank_perpSp H.ne])))

/-- The coordinates `(c₀, c₁, c₂) ↦ c₀ e₂/f₂ + c₁ e₃/f₃ + c₂ e₄/f₄` on `n₀^⊥`, a
measure-preserving equivalence. -/
def Ψ (H : FaceData n0 e2 e3 e4) : (Fin 3 → ℝ) ≃ᵐ perpSp n0 :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).trans (fbasis H).measurableEquiv.symm

theorem measurePreserving_Ψ (H : FaceData n0 e2 e3 e4) : MeasurePreserving (Ψ H) volume volume :=
  ((fbasis H).measurePreserving_measurableEquiv.symm).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm

theorem Ψ_coe (H : FaceData n0 e2 e3 e4) (c : Fin 3 → ℝ) :
    ((Ψ H c : perpSp n0) : E4) = (c 0 / ‖e2‖) • e2 + (c 1 / ‖e3‖) • e3 + (c 2 / ‖e4‖) • e4 := by
  have e : (Ψ H c : perpSp n0) = (fbasis H).repr.symm (WithLp.toLp 2 c) := rfl
  rw [e, ← (fbasis H).sum_repr_symm, Fin.sum_univ_three]
  simp only [fbasis, OrthonormalBasis.coe_mk, fvec, Submodule.coe_add, Submodule.coe_smul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, smul_smul, div_eq_mul_inv]

theorem norm_Ψ_sq (H : FaceData n0 e2 e3 e4) (c : Fin 3 → ℝ) :
    ‖Ψ H c‖ ^ 2 = c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 := by
  rw [show ‖Ψ H c‖ = ‖((Ψ H c : perpSp n0) : E4)‖ from rfl, Ψ_coe, norm_sq_comb H.h23 H.h24 H.h34]
  have n2 := H.p2.ne'
  have n3 := H.p3.ne'
  have n4 := H.p4.ne'
  field_simp

/-- The face `F = conv{q₁, q₁ + e₂, q₁ + e₂ + e₃, q₁ + e₂ + e₃ + e₄}`. -/
def faceF (q1 e2 e3 e4 : E4) : Set E4 := convexHull ℝ (range ![q1, q1 + e2, q1 + e2 + e3,
    q1 + e2 + e3 + e4])

/-- The directions `w` in the open unit ball of `n₀^⊥` along which the ray from `q₁` meets `K`. -/
def coneSet (n0 q1 : E4) (K : Set E4) : Set (perpSp n0) :=
  {w | ‖w‖ < 1 ∧ ∃ t : ℝ, 0 < t ∧ q1 + t • (w : E4) ∈ K}

/-- The vectors `e₂, e₃, e₄` of a `FaceData` are linearly independent. -/
theorem comb_eq_zero (H : FaceData n0 e2 e3 e4) {α β γ : ℝ} (h : α • e2 + β • e3 + γ • e4 = 0) :
    α = 0 ∧ β = 0 ∧ γ = 0 := by
  have hn := norm_sq_comb H.h23 H.h24 H.h34 α β γ
  rw [h, norm_zero] at hn
  have q2 : 0 < ‖e2‖ ^ 2 := pow_pos H.p2 2
  have q3 : 0 < ‖e3‖ ^ 2 := pow_pos H.p3 2
  have q4 : 0 < ‖e4‖ ^ 2 := pow_pos H.p4 2
  have m2 := mul_nonneg (sq_nonneg α) q2.le
  have m3 := mul_nonneg (sq_nonneg β) q3.le
  have m4 := mul_nonneg (sq_nonneg γ) q4.le
  have z2 : α ^ 2 * ‖e2‖ ^ 2 = 0 := by nlinarith
  have z3 : β ^ 2 * ‖e3‖ ^ 2 = 0 := by nlinarith
  have z4 : γ ^ 2 * ‖e4‖ ^ 2 = 0 := by nlinarith
  exact ⟨(pow_eq_zero_iff two_ne_zero).1 ((mul_eq_zero.1 z2).resolve_right q2.ne'),
    (pow_eq_zero_iff two_ne_zero).1 ((mul_eq_zero.1 z3).resolve_right q3.ne'),
    (pow_eq_zero_iff two_ne_zero).1 ((mul_eq_zero.1 z4).resolve_right q4.ne')⟩

theorem coord_unique (H : FaceData n0 e2 e3 e4) (q1 : E4) {a b c a' b' c' : ℝ}
    (h : q1 + a • e2 + b • e3 + c • e4 = q1 + a' • e2 + b' • e3 + c' • e4) :
    a = a' ∧ b = b' ∧ c = c' := by
  rw [← sub_eq_zero] at h
  have h' : (a - a') • e2 + (b - b') • e3 + (c - c') • e4 = 0 := by
    rw [← h]
    module
  obtain ⟨h1, h2, h3⟩ := comb_eq_zero H h'
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Membership in the cone, in the coordinates `c`. -/
theorem mem_cone_iff (H : FaceData n0 e2 e3 e4) (q1 : E4) (c : Fin 3 → ℝ) :
    Ψ H c ∈ coneSet n0 q1 (faceF q1 e2 e3 e4) ↔ c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 < 1 ∧
      ∃ t : ℝ, 0 < t ∧ (0 ≤ t * (c 2 / ‖e4‖) ∧ t * (c 2 / ‖e4‖) ≤ t * (c 1 / ‖e3‖) ∧
        t * (c 1 / ‖e3‖) ≤ t * (c 0 / ‖e2‖) ∧ t * (c 0 / ‖e2‖) ≤ 1) := by
  have hn : ‖Ψ H c‖ < 1 ↔ c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 < 1 := by
    rw [← norm_Ψ_sq H c, sq_lt_one_iff₀ (norm_nonneg _)]
  have hv : ∀ t : ℝ, q1 + t • ((Ψ H c : perpSp n0) : E4) =
      q1 + (t * (c 0 / ‖e2‖)) • e2 + (t * (c 1 / ‖e3‖)) • e3 + (t * (c 2 / ‖e4‖)) • e4 := by
    intro t
    rw [Ψ_coe]
    simp only [smul_add, smul_smul]
    abel
  simp only [coneSet, mem_ofPred_eq, hn, hv, faceF, mem_face_iff]
  refine and_congr_right fun _ => exists_congr fun t => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨L, M, N, h1, h2, h3, h4, he⟩
    obtain ⟨a, b, d⟩ := coord_unique H q1 he
    rw [a, b, d]
    exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨_, _, _, h1, h2, h3, h4, rfl⟩

theorem sq_phi3 (f2 f3 f4 : ℝ) (x : Fin 3 → ℝ) :
    phi3 f2 f3 f4 x 0 ^ 2 + phi3 f2 f3 f4 x 1 ^ 2 + phi3 f2 f3 f4 x 2 ^ 2 =
      x 0 ^ 2 * Tq f2 f3 f4 (x 1) (x 2) := by
  simp only [phi3, Tq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

/-- In the coordinates `c`, the cone of the face is `{0} ∪ φ(A)`, with `φ = phi3` and
`A = Aset`. -/
theorem preimage_cone (H : FaceData n0 e2 e3 e4) (q1 : E4) :
    Ψ H ⁻¹' coneSet n0 q1 (faceF q1 e2 e3 e4) =
      insert 0 (phi3 ‖e2‖ ‖e3‖ ‖e4‖ '' Aset ‖e2‖ ‖e3‖ ‖e4‖) := by
  have n2 := H.p2
  have n3 := H.p3
  have n4 := H.p4
  ext c
  rw [mem_preimage, mem_cone_iff, mem_insert_iff, mem_image]
  constructor
  · rintro ⟨hc, t, ht, h1, h2, h3, h4⟩
    by_cases hL : t * (c 0 / ‖e2‖) = 0
    · left
      have hM : t * (c 1 / ‖e3‖) = 0 := by linarith
      have hN : t * (c 2 / ‖e4‖) = 0 := by linarith
      have z0 : c 0 = 0 := by
        rcases mul_eq_zero.1 hL with h | h
        · exact absurd h ht.ne'
        · exact (div_eq_zero_iff.1 h).resolve_right n2.ne'
      have z1 : c 1 = 0 := by
        rcases mul_eq_zero.1 hM with h | h
        · exact absurd h ht.ne'
        · exact (div_eq_zero_iff.1 h).resolve_right n3.ne'
      have z2 : c 2 = 0 := by
        rcases mul_eq_zero.1 hN with h | h
        · exact absurd h ht.ne'
        · exact (div_eq_zero_iff.1 h).resolve_right n4.ne'
      funext i
      fin_cases i <;> simp [z0, z1, z2]
    · right
      have hLp : 0 < t * (c 0 / ‖e2‖) := lt_of_le_of_ne (by linarith) (Ne.symm hL)
      have hc0 : 0 < c 0 / ‖e2‖ := pos_of_mul_pos_right hLp ht.le
      have c0ne : c 0 ≠ 0 := fun h => by simp [h] at hc0
      have tne := ht.ne'
      have hφ : phi3 ‖e2‖ ‖e3‖ ‖e4‖
          ![c 0 / ‖e2‖, t * (c 1 / ‖e3‖) / (t * (c 0 / ‖e2‖)),
            t * (c 2 / ‖e4‖) / (t * (c 0 / ‖e2‖))] = c := by
        funext i
        fin_cases i <;>
          simp [phi3] <;> field_simp
      refine ⟨_, ⟨hc0, div_nonneg h1 hLp.le, ?_, ?_, ?_⟩, hφ⟩
      · simp only [Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        exact div_le_div_of_nonneg_right h2 hLp.le
      · simp only [Matrix.cons_val_one]
        exact (div_le_one hLp).2 h3
      · have := sq_phi3 ‖e2‖ ‖e3‖ ‖e4‖ ![c 0 / ‖e2‖, t * (c 1 / ‖e3‖) / (t * (c 0 / ‖e2‖)),
            t * (c 2 / ‖e4‖) / (t * (c 0 / ‖e2‖))]
        rw [hφ] at this
        rw [← this]
        exact hc
  · rintro (rfl | ⟨x, hx, rfl⟩)
    · refine ⟨by simp, 1, one_pos, ?_⟩
      simp
    · obtain ⟨h0, h1, h2, h3, h4⟩ := hx
      refine ⟨by rw [sq_phi3]; exact h4, 1 / x 0, by positivity, ?_⟩
      have x0ne := h0.ne'
      have k0 : 1 / x 0 * (phi3 ‖e2‖ ‖e3‖ ‖e4‖ x 0 / ‖e2‖) = 1 := by
        simp [phi3]
        field_simp
      have k1 : 1 / x 0 * (phi3 ‖e2‖ ‖e3‖ ‖e4‖ x 1 / ‖e3‖) = x 1 := by
        simp [phi3]
        field_simp
      have k2 : 1 / x 0 * (phi3 ‖e2‖ ‖e3‖ ‖e4‖ x 2 / ‖e4‖) = x 2 := by
        simp [phi3]
        field_simp
      rw [k0, k1, k2]
      exact ⟨h1, h2, h3, le_rfl⟩

/-- The cone of the face, cut by the unit ball of `n₀^⊥`, has volume `(f₂ f₃ f₄ / 6) 𝔼 t⁻³`. -/
theorem volume_coneSet (H : FaceData n0 e2 e3 e4) (q1 : E4) :
    volume (coneSet n0 q1 (faceF q1 e2 e3 e4)) = ENNReal.ofReal (‖e2‖ * ‖e3‖ * ‖e4‖ / 6 *
      Etri fun u v => √(Tq ‖e2‖ ‖e3‖ ‖e4‖ u v) ^ (-3 : ℤ)) := by
  rw [← (measurePreserving_Ψ H).measure_preimage_equiv, preimage_cone H q1,
      measure_congr (insert_ae_eq_self 0 _),
    volume_image_phi3 H.p2 H.p3 H.p4 (measurableSet_Aset _ _ _) (fun x hx => hx.1)]
  exact lintegral_Aset H.p2 _ _ (by have := H.p2; have := H.p3; have := H.p4; positivity)

theorem volume_ball_perp (hn : n0 ≠ 0) :
    volume (ball (0 : perpSp n0) 1) = ENNReal.ofReal (π * 4 / 3) := by
  have hk : Module.finrank ℝ (perpSp n0) = 2 * 1 + 1 := finrank_perpSp hn
  rw [InnerProductSpace.volume_ball_of_dim_odd hk, hk]
  norm_num

theorem Etri_nonneg {φ : ℝ → ℝ → ℝ} (hφ : ∀ u v, 0 ≤ φ u v) : 0 ≤ Etri φ := by
  unfold Etri
  refine mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg zero_le_one fun u hu => ?_)
  exact intervalIntegral.integral_nonneg hu.1 fun v _ => hφ u v

/-- The fraction `Θ` of the face in terms of its edge lengths: `f₂ f₃ f₄ / (8π) · 𝔼 t⁻³`. -/
theorem dirFracPerp_faceF (H : FaceData n0 e2 e3 e4) (q1 : E4) :
    dirFracPerp n0 q1 (faceF q1 e2 e3 e4) = ‖e2‖ * ‖e3‖ * ‖e4‖ / (8 * π) *
      Etri fun u v => √(Tq ‖e2‖ ‖e3‖ ‖e4‖ u v) ^ (-3 : ℤ) := by
  have hE : 0 ≤ Etri fun u v => √(Tq ‖e2‖ ‖e3‖ ‖e4‖ u v) ^ (-3 : ℤ) :=
    Etri_nonneg fun u v => zpow_nonneg (Real.sqrt_nonneg _) _
  have hD : 0 ≤ ‖e2‖ * ‖e3‖ * ‖e4‖ := by positivity
  show volume.real (coneSet n0 q1 (faceF q1 e2 e3 e4)) / volume.real (ball (0 : perpSp n0) 1) = _
  rw [measureReal_def, measureReal_def, volume_coneSet H q1, volume_ball_perp H.ne,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
  field_simp
  ring

end

end D4Packing.Voronoi
