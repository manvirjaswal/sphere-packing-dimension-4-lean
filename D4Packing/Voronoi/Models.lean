/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Voronoi.Subgraph
import D4Packing.Voronoi.OmegaInt
import D4Packing.Voronoi.ThetaGeo

/-!
# Model sets for Lemma 2.3 with two and three sites

For `k ≤ 2` the fractions `Ω` and `Θ` of Lemma 2.3 are computed from three model subgraphs in
`ℝ⁴`. Each is the image of a parameter domain already integrated for four and five sites (`Bset`
for `Ω`, `Aset` for `Θ`) with some of the edge lengths `f₃, f₄` replaced by the apex length `ρ` and
others by `0`, so its volume follows from `lintegral_Bset` and `lintegral_Aset`. No hypothesis.
-/

namespace D4Packing.Voronoi

open MeasureTheory Metric Set Real D4Packing.CellBounds D4Packing.PackingBounds

noncomputable section

/-- The profile of `Ω` for two sites, in coordinates `(a, r)`. -/
def Q1 (h ρ :
    ℝ) : Set (ℝ × ℝ) := {q | 0 < q.1 ∧ 0 < q.2 ∧ q.2 * h ≤ ρ * q.1 ∧ q.1 ^ 2 + q.2 ^ 2 < 1}

/-- The profile of `Ω` for three sites, in coordinates `((a₁, a₂), r)`. -/
def Q2 (h f2 ρ : ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  {q | 0 < q.1.1 ∧ 0 < q.1.2 ∧ q.1.2 * h ≤ f2 * q.1.1 ∧ 0 ≤ q.2 ∧ q.2 * f2 ≤ ρ * q.1.2 ∧
    q.1.1 ^ 2 + q.1.2 ^ 2 + q.2 ^ 2 < 1}

/-- The profile of `Θ` for three sites, lifted to `ℝ⁴`, in coordinates `((t, a₂), r)`. -/
def Q3 (f2 ρ : ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  {q | 0 < q.1.1 ∧ q.1.1 < 1 ∧ 0 < q.1.2 ∧ 0 ≤ q.2 ∧ q.2 * f2 ≤ ρ * q.1.2 ∧ q.1.2 ^ 2 + q.2 ^ 2 < 1}

theorem measurableSet_Q1 (h ρ : ℝ) : MeasurableSet (Q1 h ρ) := by
  unfold Q1
  have a : Measurable fun q : ℝ × ℝ => q.2 * h := by fun_prop
  have b : Measurable fun q : ℝ × ℝ => ρ * q.1 := by fun_prop
  have c : Measurable fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2 := by fun_prop
  exact (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_const measurable_snd).inter
      ((measurableSet_le a b).inter (measurableSet_lt c measurable_const)))

theorem measurableSet_Q2 (h f2 ρ : ℝ) : MeasurableSet (Q2 h f2 ρ) := by
  unfold Q2
  have m11 : Measurable fun q : (ℝ × ℝ) × ℝ => q.1.1 := by fun_prop
  have m12 : Measurable fun q : (ℝ × ℝ) × ℝ => q.1.2 := by fun_prop
  have a : Measurable fun q : (ℝ × ℝ) × ℝ => q.1.2 * h := by fun_prop
  have b : Measurable fun q : (ℝ × ℝ) × ℝ => f2 * q.1.1 := by fun_prop
  have a' : Measurable fun q : (ℝ × ℝ) × ℝ => q.2 * f2 := by fun_prop
  have b' : Measurable fun q : (ℝ × ℝ) × ℝ => ρ * q.1.2 := by fun_prop
  have c : Measurable fun q : (ℝ × ℝ) × ℝ => q.1.1 ^ 2 + q.1.2 ^ 2 + q.2 ^ 2 := by fun_prop
  exact (measurableSet_lt measurable_const m11).inter
    ((measurableSet_lt measurable_const m12).inter
      ((measurableSet_le a b).inter
        ((measurableSet_le measurable_const measurable_snd).inter
          ((measurableSet_le a' b').inter (measurableSet_lt c measurable_const)))))

theorem measurableSet_Q3 (f2 ρ : ℝ) : MeasurableSet (Q3 f2 ρ) := by
  unfold Q3
  have m11 : Measurable fun q : (ℝ × ℝ) × ℝ => q.1.1 := by fun_prop
  have m12 : Measurable fun q : (ℝ × ℝ) × ℝ => q.1.2 := by fun_prop
  have a' : Measurable fun q : (ℝ × ℝ) × ℝ => q.2 * f2 := by fun_prop
  have b' : Measurable fun q : (ℝ × ℝ) × ℝ => ρ * q.1.2 := by fun_prop
  have c : Measurable fun q : (ℝ × ℝ) × ℝ => q.1.2 ^ 2 + q.2 ^ 2 := by fun_prop
  exact (measurableSet_lt measurable_const m11).inter
    ((measurableSet_lt m11 measurable_const).inter
      ((measurableSet_lt measurable_const m12).inter
        ((measurableSet_le measurable_const measurable_snd).inter
          ((measurableSet_le a' b').inter (measurableSet_lt c measurable_const)))))

variable {h f2 ρ : ℝ}

/-- The model set for `Ω` with two sites is the image of `Bset h ρ 0 0` under `phi4 h ρ ρ ρ`. -/
theorem image_Bset_one (hh : 0 < h) (hρ : 0 < ρ) :
    phi4 h ρ ρ ρ '' Bset h ρ 0 0 =
      {y : Fin 4 → ℝ | (y 0, y 1) ∈ Q1 h ρ ∧ 0 ≤ y 3 ∧ y 3 ≤ y 2 ∧ y 2 ≤ y 1} := by
  ext y
  constructor
  · rintro ⟨x, ⟨h0, h1, h1', h3, h32, h2, hK⟩, rfl⟩
    have hK' : x 0 ^ 2 * Kq h ρ 0 0 (x 1) (x 2) (x 3) = (x 0 * h) ^ 2 + (x 0 * x 1 * ρ) ^ 2 := by
      unfold Kq Tq; ring
    have a : 0 ≤ x 0 * x 1 * ρ := by positivity
    simp only [phi4, Q1, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    refine ⟨⟨by positivity, by positivity, ?_, by linarith⟩, by positivity, ?_, ?_⟩
    · nlinarith [mul_le_mul_of_nonneg_left h1' (le_of_lt (mul_pos (mul_pos h0 hρ) hh))]
    · nlinarith [mul_le_mul_of_nonneg_left h32 a]
    · nlinarith [mul_le_mul_of_nonneg_left h2 a]
  · rintro ⟨⟨hy0, hy1, hb, hn⟩, h3, h32, h21⟩
    have y0ne := hy0.ne'
    have y1ne := hy1.ne'
    have hne := hh.ne'
    have ρne := hρ.ne'
    refine ⟨![y 0 / h, y 1 * h / (y 0 * ρ), y 2 / y 1, y 3 / y 1], ?_, ?_⟩
    · simp only [Bset, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      have hK' : (y 0 / h) ^ 2 * Kq h ρ 0 0 (y 1 * h / (y 0 * ρ)) (y 2 / y 1) (y 3 / y 1) =
          y 0 ^ 2 + y 1 ^ 2 := by
        unfold Kq Tq; field_simp; ring
      refine ⟨by positivity, by positivity, (div_le_one (by positivity)).2 (by linarith),
        div_nonneg h3 hy1.le, div_le_div_of_nonneg_right h32 hy1.le, (div_le_one hy1).2 h21,
        by rw [hK']; exact hn⟩
    · funext i
      fin_cases i <;> simp [phi4] <;> field_simp

/-- The model set for `Ω` with three sites is the image of `Bset h f2 ρ 0` under `phi4`. -/
theorem image_Bset_two (hh : 0 < h) (h2 : 0 < f2) (hρ : 0 < ρ) :
    phi4 h f2 ρ ρ '' Bset h f2 ρ 0 =
      {y : Fin 4 → ℝ | ((y 0, y 1), y 2) ∈ Q2 h f2 ρ ∧ 0 ≤ y 3 ∧ y 3 ≤ y 2} := by
  ext y
  constructor
  · rintro ⟨x, ⟨h0, h1, h1', h3, h32, h2', hK⟩, rfl⟩
    have hK' : x 0 ^ 2 * Kq h f2 ρ 0 (x 1) (x 2) (x 3) =
        (x 0 * h) ^ 2 + (x 0 * x 1 * f2) ^ 2 + (x 0 * x 1 * x 2 * ρ) ^ 2 := by
      unfold Kq Tq; ring
    have a : 0 ≤ x 0 * x 1 * ρ := by positivity
    have x2 : 0 ≤ x 2 := h3.trans h32
    simp only [phi4, Q2, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    refine ⟨⟨by positivity, by positivity, ?_, by positivity, ?_, by linarith⟩, by positivity, ?_⟩
    · nlinarith [mul_le_mul_of_nonneg_left h1' (le_of_lt (mul_pos (mul_pos h0 h2) hh))]
    · nlinarith [mul_le_mul_of_nonneg_left h2' (le_of_lt (mul_pos (mul_pos (mul_pos h0 h1) hρ) h2))]
    · nlinarith [mul_le_mul_of_nonneg_left h32 a]
  · rintro ⟨⟨hy0, hy1, hb, hr, hb2, hn⟩, h3, h32⟩
    have y0ne := hy0.ne'
    have y1ne := hy1.ne'
    have hne := hh.ne'
    have f2ne := h2.ne'
    have ρne := hρ.ne'
    refine ⟨![y 0 / h, y 1 * h / (y 0 * f2), y 2 * f2 / (y 1 * ρ), y 3 * f2 / (y 1 * ρ)], ?_, ?_⟩
    · simp only [Bset, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      have hK' : (y 0 / h) ^ 2 * Kq h f2 ρ 0 (y 1 * h / (y 0 * f2)) (y 2 * f2 / (y 1 * ρ))
          (y 3 * f2 / (y 1 * ρ)) = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
        unfold Kq Tq; field_simp; ring
      refine ⟨by positivity, by positivity, (div_le_one (by positivity)).2 (by linarith),
        div_nonneg (by positivity) (by positivity),
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h32 h2.le) (by positivity),
        (div_le_one (by positivity)).2 (by linarith), by rw [hK']; exact hn⟩
    · funext i
      fin_cases i <;> simp [phi4] <;> field_simp

/-- The image of `Aset f2 ρ 0` under `phi3 f2 ρ ρ`, the base of the model set for `Θ` with three
sites. -/
theorem image_Aset_two (h2 : 0 < f2) (hρ : 0 < ρ) :
    phi3 f2 ρ ρ '' Aset f2 ρ 0 = {z : Fin 3 → ℝ | 0 < z 0 ∧ 0 ≤ z 1 ∧ z 1 * f2 ≤ ρ * z 0 ∧
      0 ≤ z 2 ∧ z 2 ≤ z 1 ∧ z 0 ^ 2 + z 1 ^ 2 < 1} := by
  ext z
  constructor
  · rintro ⟨x, ⟨h0, h3, h32, h2', hK⟩, rfl⟩
    have hK' : x 0 ^ 2 * Tq f2 ρ 0 (x 1) (x 2) = (x 0 * f2) ^ 2 + (x 0 * x 1 * ρ) ^ 2 := by
      unfold Tq; ring
    have x1 : 0 ≤ x 1 := h3.trans h32
    simp only [phi3, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    refine ⟨by positivity, by positivity, ?_, by positivity, ?_, by linarith⟩
    · nlinarith [mul_le_mul_of_nonneg_left h2' (le_of_lt (mul_pos (mul_pos h0 hρ) h2))]
    · nlinarith [mul_le_mul_of_nonneg_left h32 (le_of_lt (mul_pos h0 hρ))]
  · rintro ⟨hz0, hz1, hb, hz2, h21, hn⟩
    have z0ne := hz0.ne'
    have f2ne := h2.ne'
    have ρne := hρ.ne'
    refine ⟨![z 0 / f2, z 1 * f2 / (z 0 * ρ), z 2 * f2 / (z 0 * ρ)], ?_, ?_⟩
    · simp only [Aset, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have hK' : (z 0 / f2) ^ 2 * Tq f2 ρ 0 (z 1 * f2 / (z 0 * ρ)) (z 2 * f2 / (z 0 * ρ)) =
          z 0 ^ 2 + z 1 ^ 2 := by
        unfold Tq; field_simp; ring
      refine ⟨by positivity, div_nonneg (by positivity) (by positivity),
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h21 h2.le) (by positivity),
        (div_le_one (by positivity)).2 (by linarith), by rw [hK']; exact hn⟩
    · funext i
      fin_cases i <;> simp [phi3] <;> field_simp

/-! ### Volumes of the models -/

/-- The volume of the model set for `Ω` with two sites. -/
theorem volume_model_one (hh : 0 < h) (hρ : 0 < ρ) :
    volume {y : Fin 4 → ℝ | (y 0, y 1) ∈ Q1 h ρ ∧ 0 ≤ y 3 ∧ y 3 ≤ y 2 ∧ y 2 ≤ y 1} =
      ENNReal.ofReal (h * ρ * ρ * ρ / 8 * Etri fun u v =>
        ∫ l in (0 : ℝ)..1, l ^ 2 / Kq h ρ 0 0 l u v ^ 2) := by
  rw [← image_Bset_one hh hρ, volume_image_phi4 hh hρ hρ hρ (measurableSet_Bset _ _ _ _)
    (fun x hx => ⟨hx.1, hx.2.1⟩)]
  exact lintegral_Bset hh hρ 0 0 (by positivity)

/-- The volume of the model set for `Ω` with three sites. -/
theorem volume_model_two (hh : 0 < h) (h2 : 0 < f2) (hρ : 0 < ρ) :
    volume {y : Fin 4 → ℝ | ((y 0, y 1), y 2) ∈ Q2 h f2 ρ ∧ 0 ≤ y 3 ∧ y 3 ≤ y 2} =
      ENNReal.ofReal (h * f2 * ρ * ρ / 8 * Etri fun u v =>
        ∫ l in (0 : ℝ)..1, l ^ 2 / Kq h f2 ρ 0 l u v ^ 2) := by
  rw [← image_Bset_two hh h2 hρ, volume_image_phi4 hh h2 hρ hρ (measurableSet_Bset _ _ _ _)
    (fun x hx => ⟨hx.1, hx.2.1⟩)]
  exact lintegral_Bset hh h2 ρ 0 (by positivity)

/-- The volume of the model set for `Θ` with three sites. -/
theorem volume_model_theta (h2 : 0 < f2) (hρ : 0 < ρ) :
    volume {y : Fin 4 → ℝ | ((y 0, y 1), y 2) ∈ Q3 f2 ρ ∧ 0 ≤ y 3 ∧ y 3 ≤ y 2} =
      ENNReal.ofReal (f2 * ρ * ρ / 6 * Etri fun u v => √(Tq f2 ρ 0 u v) ^ (-3 : ℤ)) := by
  set E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0 with hE
  have hEm : MeasurePreserving E volume volume := volume_preserving_piFinSuccAbove (fun _ : Fin 4 =>
      ℝ) 0
  have hpre : {y : Fin 4 → ℝ | ((y 0, y 1), y 2) ∈ Q3 f2 ρ ∧ 0 ≤ y 3 ∧ y 3 ≤ y 2} =
      E ⁻¹' (Ioo 0 1 ×ˢ (phi3 f2 ρ ρ '' Aset f2 ρ 0)) := by
    rw [image_Aset_two h2 hρ]
    ext y
    simp only [Q3, mem_ofPred_eq, mem_preimage, mem_prod, mem_Ioo, hE]
    change _ ↔ (0 < y 0 ∧ y 0 < 1) ∧ 0 < y 1 ∧ 0 ≤ y 2 ∧ y 2 * f2 ≤ ρ * y 1 ∧ 0 ≤ y 3 ∧ y 3 ≤ y 2 ∧
      y 1 ^ 2 + y 2 ^ 2 < 1
    tauto
  rw [hpre, hEm.measure_preimage_equiv,
    show (volume : Measure (ℝ × (Fin 3 → ℝ))) = (volume : Measure ℝ).prod volume from rfl,
    Measure.prod_prod, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, one_mul,
    volume_image_phi3 h2 hρ hρ (measurableSet_Aset _ _ _) (fun x hx => hx.1)]
  exact lintegral_Aset h2 ρ 0 (by positivity)

end

end D4Packing.Voronoi
