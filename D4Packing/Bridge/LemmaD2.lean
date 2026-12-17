/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import D4Packing.StatementDefs
import D4Packing.Bridge.Matching

/-!
# Lemma D.2: inner products across nearly antipodal pairs

The function `κ_a` of Section D.3, with `a = 318/625`, and Lemma D.2: for a `(4,24,a)` code, the
inner product of two points in distinct nearly antipodal pairs is at least `−κ_a` of the smaller
defect, hence at least `−κ_a(min{Σ/2, 0.13})` and at least `−κ_a(ε_10)`.
-/

namespace D4Packing.Bridge
open Finset InnerProductGeometry
noncomputable section

/-- `κ_a(ε) = a(1 − ε) + √((1 − a²) ε (2 − ε))`, with `a = 318/625`. -/
def kappaA (e : ℝ) : ℝ :=
  (318 / 625 : ℝ) * (1 - e) + Real.sqrt ((1 - (318 / 625 : ℝ) ^ 2) * e * (2 - e))

theorem kappaA_eq_cos {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 2) :
    kappaA e = Real.cos (Real.arccos (318 / 625) - Real.arccos (1 - e)) := by
  rw [Real.cos_sub, Real.cos_arccos (by norm_num) (by norm_num),
    Real.cos_arccos (by linarith) (by linarith), Real.sin_arccos, Real.sin_arccos,
    ← Real.sqrt_mul (by norm_num)]
  unfold kappaA
  congr 2
  ring

theorem kappaA_mono {e1 e2 : ℝ} (h0 : 0 ≤ e1) (h12 : e1 ≤ e2) (h2 : e2 ≤ 1 - 318 / 625) :
    kappaA e1 ≤ kappaA e2 := by
  rw [kappaA_eq_cos h0 (by linarith), kappaA_eq_cos (by linarith) (by linarith)]
  have ha : Real.arccos (1 - e2) ≤ Real.arccos (318 / 625) := Real.arccos_le_arccos (by linarith)
  have hb : Real.arccos (1 - e1) ≤ Real.arccos (1 - e2) := Real.arccos_le_arccos (by linarith)
  have hc : Real.arccos (318 / 625) ≤ Real.pi := Real.arccos_le_pi _
  have hd : 0 ≤ Real.arccos (1 - e1) := Real.arccos_nonneg _
  exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)

/-- The triangle inequality for angles in the proof of Lemma D.2: unit vectors with
`⟨x, x'⟩ = −(1 − ε)`, `ε ≤ 1 − a`, and `⟨x', y⟩ ≤ a` have `⟨x, y⟩ ≥ −κ_a(ε)`. -/
theorem crosscap_core {x x' y : E4} (hx : ‖x‖ = 1) (hx' : ‖x'‖ = 1) (hy : ‖y‖ = 1) (e : ℝ)
    (he : inner ℝ x x' = -(1 - e)) (he1 : e ≤ 1 - 318 / 625) (hc : inner ℝ x' y ≤ (318 / 625 : ℝ)) :
    -kappaA e ≤ inner ℝ x y := by
  have he0 : 0 ≤ e := by
    have := neg_one_le_inner hx hx'
    linarith
  have hA1 : angle x (-x') = Real.arccos (1 - e) := by
    unfold angle
    rw [inner_neg_right, he, norm_neg, hx, hx']
    norm_num
  have hA3 : Real.arccos (318 / 625) ≤ angle x' y := by
    unfold angle
    rw [hx', hy]
    simp only [mul_one, div_one]
    exact Real.arccos_le_arccos hc
  have hA2 : angle (-x') y = Real.pi - angle x' y := angle_neg_left x' y
  have htri := angle_le_angle_add_angle x (-x') y
  have hle : angle x y ≤ Real.pi - (Real.arccos (318 / 625) - Real.arccos (1 - e)) := by linarith
  have hmon : Real.arccos (1 - e) ≤ Real.arccos (318 / 625) := Real.arccos_le_arccos (by linarith)
  have hcos : Real.cos (Real.pi - (Real.arccos (318 / 625) - Real.arccos (1 - e)))
      ≤ Real.cos (angle x y) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (angle_nonneg _ _) (by linarith) hle
  rw [Real.cos_pi_sub, cos_angle, hx, hy] at hcos
  rw [kappaA_eq_cos he0 (by linarith)]
  simpa using hcos

/-- **Lemma D.2.** Let `w_i` and `w_j` lie in distinct nearly antipodal pairs, of defects `ε, ε′`.
Then `x_ij ≥ −κ_a(min{ε, ε′})` and `x_ij ≥ −c_*`. (The first sentence, for a `(4,24,a)` code with
`a = 318/625`, with `c_* = 87/100`, the nearly antipodal pairs `{i, i'}` and `{j, j'}`, distinct as
`i' ≠ j` and `j' ≠ i`, and `ε = 1 + x_ii'`, `ε′ = 1 + x_jj'`.) -/
theorem lem_crosscap (W : Fin 24 → E4) (hW : IsCode (318 / 625) W) {i i' j j' : Fin 24}
    (hi : Strong W i i') (hj : Strong W j j') (h1 : i' ≠ j) (h2 : j' ≠ i) :
    -kappaA (min (1 + inner ℝ (W i) (W i')) (1 + inner ℝ (W j) (W j'))) ≤ inner ℝ (W i) (W j)
      ∧ -(87 / 100 : ℝ) ≤ inner ℝ (W i) (W j) := by
  constructor
  · rcases le_total (1 + inner ℝ (W i) (W i')) (1 + inner ℝ (W j) (W j')) with h | h
    · rw [min_eq_left h]
      refine crosscap_core (hW.unit i) (hW.unit i') (hW.unit j) _ (by ring) ?_ (hW.cap i' j h1)
      unfold Strong at hi
      norm_num
      linarith
    · rw [min_eq_right h, real_inner_comm (W j) (W i)]
      refine crosscap_core (hW.unit j) (hW.unit j') (hW.unit i) _ (by ring) ?_ (hW.cap j' i h2)
      unfold Strong at hj
      norm_num
      linarith
  · have hns : ¬ Strong W i j := fun hs => h1 (strong_unique hW hi hs)
    unfold Strong at hns
    exact not_lt.mp hns

/-- The step `min{ε, ε′} ≤ Σ/2` in the proof of Lemma D.2: the defects of two distinct nearly
antipodal pairs add up to at most `Σ`. -/
theorem two_defects_le_sigma (W : Fin 24 → E4) (hW : IsCode (318 / 625) W) {i i' j j' : Fin 24}
    (hi : Strong W i i') (hj : Strong W j j') (hij : i ≠ j) (h1 : i' ≠ j) (h2 : j' ≠ i) :
    (1 + inner ℝ (W i) (W i')) + (1 + inner ℝ (W j) (W j')) ≤ SigmaW W := by
  classical
  set f : Fin 24 → Fin 24 → ℝ := fun i j =>
    if inner ℝ (W i) (W j) < -(87 / 100 : ℝ) then 1 + inner ℝ (W i) (W j) else 0 with hf
  have hsym : ∀ i j, f i j = f j i := fun i j => by
    simp only [hf]; rw [real_inner_comm]
  have hdiag : ∀ i, f i i = 0 := fun i => by
    simp only [hf]
    rw [inner_self_of_unit (hW.unit i)]
    norm_num
  have hnn : ∀ i j, 0 ≤ f i j := fun i j => by
    simp only [hf]
    split_ifs
    · have := neg_one_le_inner (hW.unit i) (hW.unit j); linarith
    · exact le_rfl
  have h := sum_sum_eq_two_psum f hsym
  rw [Finset.sum_congr rfl fun i _ => hdiag i] at h
  simp only [Finset.sum_const_zero, add_zero] at h
  have hrow : ∀ k k', Strong W k k' → 1 + inner ℝ (W k) (W k') ≤ ∑ l, f k l := fun k k' hs => by
    have : f k k' = 1 + inner ℝ (W k) (W k') := ite_eq_left hs
    rw [← this]
    exact Finset.single_le_sum (fun l _ => hnn k l) (Finset.mem_univ k')
  have hi'j' : i' ≠ j' := fun e => hij (strong_unique hW hi.symm (e ▸ hj.symm))
  have hii' : i ≠ i' := hi.ne hW.unit
  have hjj' : j ≠ j' := hj.ne hW.unit
  have hsub : ∑ k ∈ ({i, i', j, j'} : Finset (Fin 24)), ∑ l, f k l ≤ ∑ k, ∑ l, f k l :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun k _ _ => Finset.sum_nonneg fun l _ => hnn k l)
  have hfour : ∑ k ∈ ({i, i', j, j'} : Finset (Fin 24)), ∑ l, f k l
      = (∑ l, f i l) + ((∑ l, f i' l) + ((∑ l, f j l) + ∑ l, f j' l)) := by
    rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · simp [hjj']
    · simp [h1, hi'j']
    · simp [hii', hij, h2.symm]
  have r1 := hrow i i' hi
  have r2 := hrow i' i hi.symm
  have r3 := hrow j j' hj
  have r4 := hrow j' j hj.symm
  rw [real_inner_comm (W i) (W i')] at r2
  rw [real_inner_comm (W j) (W j')] at r4
  unfold SigmaW
  linarith

/-- **Lemma D.2.** … In particular every such inner product is at least `−κ_a(min{Σ/2, 0.13})`. (The
first bound of the second sentence.) -/
theorem lem_crosscap_sigma (W : Fin 24 → E4) (hW : IsCode (318 / 625) W) {i i' j j' : Fin 24}
    (hi : Strong W i i') (hj : Strong W j j') (hij : i ≠ j) (h1 : i' ≠ j) (h2 : j' ≠ i) :
    -kappaA (min (SigmaW W / 2) 0.13) ≤ inner ℝ (W i) (W j) := by
  have h := (lem_crosscap W hW hi hj h1 h2).1
  have hs := two_defects_le_sigma W hW hi hj hij h1 h2
  have e1 : 0 ≤ 1 + inner ℝ (W i) (W i') := by
    have := neg_one_le_inner (hW.unit i) (hW.unit i'); linarith
  have e2 : 0 ≤ 1 + inner ℝ (W j) (W j') := by
    have := neg_one_le_inner (hW.unit j) (hW.unit j'); linarith
  have e3 : 1 + inner ℝ (W i) (W i') < 0.13 := by unfold Strong at hi; norm_num; linarith
  have hmin :
      min (1 + inner ℝ (W i) (W i')) (1 + inner ℝ (W j) (W j')) ≤ min (SigmaW W / 2) 0.13 := by
    refine le_min ?_ ((min_le_left _ _).trans e3.le)
    rcases le_total (1 + inner ℝ (W i) (W i')) (1 + inner ℝ (W j) (W j')) with h' | h'
    · rw [min_eq_left h']; linarith
    · rw [min_eq_right h']; linarith
  have hk := kappaA_mono (le_min e1 e2) hmin ((min_le_right _ _).trans (by norm_num))
  linarith

/-- The 12 nearly antipodal pairs of a code with `m = 12`, numbered in the order of their defects
`ε_0 ≤ … ≤ ε_11`: pair `k` is `{e(k, false), e(k, true)}`. -/
structure Frame (W : Fin 24 → E4) where
  /-- The point `e (k, s)`, `s` choosing one of the two points of the `k`-th nearly antipodal pair.
  -/
  e : Fin 12 × Bool ≃ Fin 24
  /-- The two points of each numbered pair form a nearly antipodal pair. -/
  strong : ∀ k, Strong W (e (k, false)) (e (k, true))
  /-- The defects are nondecreasing in `k`. -/
  mono : Monotone fun k => 1 + inner ℝ (W (e (k, false))) (W (e (k, true)))

/-- The defect `ε_k` of the `k`-th nearly antipodal pair. -/
def Frame.eps {W : Fin 24 → E4} (F : Frame W) (k : Fin 12) : ℝ :=
  1 + inner ℝ (W (F.e (k, false))) (W (F.e (k, true)))

theorem Frame.strong' {W : Fin 24 → E4} (F : Frame W) (k : Fin 12) (s : Bool) :
    Strong W (F.e (k, s)) (F.e (k, !s)) := by
  cases s
  · exact F.strong k
  · exact (F.strong k).symm

theorem Frame.eps_eq {W : Fin 24 → E4} (F : Frame W) (k : Fin 12) (s : Bool) :
    1 + inner ℝ (W (F.e (k, s))) (W (F.e (k, !s))) = F.eps k := by
  cases s
  · rfl
  · unfold Frame.eps; rw [real_inner_comm]; rfl

/-- **Lemma D.2.** … In particular every such inner product is … at least `−κ_a(ε_10)`. (The second
bound of the second sentence, with the defects sorted, `ε_0 ≤ … ≤ ε_11`, by `F`.) -/
theorem lem_crosscap_rank (W : Fin 24 → E4) (hW : IsCode (318 / 625) W) (F : Frame W) {k l : Fin 12}
    (hkl : k ≠ l) (s s' : Bool) :
    -kappaA (F.eps 10) ≤ inner ℝ (W (F.e (k, s))) (W (F.e (l, s'))) := by
  have h1 : F.e (k, !s) ≠ F.e (l, s') := fun h => hkl (congrArg Prod.fst (F.e.injective h))
  have h2 : F.e (l, !s') ≠ F.e (k, s) := fun h => hkl (congrArg Prod.fst (F.e.injective h)).symm
  have h := (lem_crosscap W hW (F.strong' k s) (F.strong' l s') h1 h2).1
  rw [F.eps_eq, F.eps_eq] at h
  have e0 : ∀ k, 0 ≤ F.eps k := fun k => by
    have := neg_one_le_inner (hW.unit (F.e (k, false))) (hW.unit (F.e (k, true)))
    unfold Frame.eps; linarith
  have e10 : F.eps 10 < 0.13 := by
    have := F.strong 10
    unfold Strong at this
    unfold Frame.eps; norm_num; linarith
  have hmin : min (F.eps k) (F.eps l) ≤ F.eps 10 := by
    by_cases hk : k ≤ 10
    · exact (min_le_left _ _).trans (F.mono hk)
    · have hl : l ≤ 10 := by
        rw [Fin.le_def] at hk ⊢
        have hk' : k.val = 11 := by have := k.isLt; simp at hk; omega
        have hne : k.val ≠ l.val := fun h => hkl (Fin.ext h)
        have := l.isLt
        simp; omega
      exact (min_le_right _ _).trans (F.mono hl)
  have hk := kappaA_mono (le_min (e0 k) (e0 l)) hmin (by linarith)
  linarith

end

end D4Packing.Bridge
