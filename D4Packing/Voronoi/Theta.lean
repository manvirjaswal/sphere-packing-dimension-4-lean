/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib.MeasureTheory.Measure.Haar.Unique
import D4Packing.Voronoi.Face

/-!
# Proposition 2.9: the fractions `Θ` across an edge sum to `1`

Clause 7 of `StatedOnly.PropPartition`, from Lemma 2.2: for sites `p ≠ p'` with
`|p − p'| < 2√2`, the fractions `Θ` of the pieces whose first edge is `pp'` sum to `1`.

In the hyperplane through the midpoint `m` of `pp'` orthogonal to `n₀ = p' − p`, the face pieces
(the faces opposite `x₀` of the flags of the orders `p, p', …`) seen from `m` are star-shaped, and
their cones of directions cover all directions (`face_cover`). Two face pieces of different orders
meet in a set `N` that is null in the 3-space: the cone from `p` over `N` lies in the overlap of the
two pieces, which is null in `ℝ⁴` (clause 5), and a cone `{p + θ (n + w) : w ∈ N, 1/2 ≤ θ ≤ 1}`
over a set `N` of positive measure in `n₀^⊥` has positive measure (`null_of_cone_null`: the linear
isomorphism `(w, t) ↦ w + t n` of `n₀^⊥ × ℝ` with `ℝ⁴` carries product measure to a Haar measure,
and the slices of the cone at height `θ` are `θ N`).
-/

namespace D4Packing.Voronoi

open MeasureTheory Metric Set Real D4Packing.CellBounds Pointwise D4Packing.PackingBounds

/-! ### A cone over a set of a hyperplane -/

section Lift

variable (n0 n : E4)

/-- The linear map `(w, t) ↦ w + t n` from `n₀^⊥ × ℝ` to `ℝ⁴`. -/
noncomputable def liftL : (perpSp n0 × ℝ) →ₗ[ℝ] E4 :=
  (perpSp n0).subtype.coprod (LinearMap.toSpanSingleton ℝ E4 n)

theorem liftL_apply (z : perpSp n0 × ℝ) : liftL n0 n z = (z.1 : E4) + z.2 • n := by
  simp [liftL]

theorem inner_perp {n0 : E4} (w : perpSp n0) : inner ℝ n0 (w : E4) = 0 :=
  (Submodule.mem_orthogonal_singleton_iff_inner_right).1 w.2

variable {n0 n}

theorem liftL_bijective (hn : inner ℝ n0 n ≠ 0) : Function.Bijective (liftL n0 n) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨w, t⟩ h
    rw [liftL_apply] at h
    have h1 := congrArg (inner ℝ n0) h
    rw [inner_add_right, inner_perp, real_inner_smul_right, inner_zero_right, zero_add] at h1
    have ht : t = 0 := by
      rcases mul_eq_zero.1 h1 with h2 | h2
      · exact h2
      · exact absurd h2 hn
    subst ht
    rw [zero_smul, add_zero] at h
    simp only [Prod.mk_eq_zero, and_true]
    exact Subtype.ext h
  · intro y
    set c : ℝ := inner ℝ n0 y / inner ℝ n0 n
    have hw : y - c • n ∈ perpSp n0 := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
        real_inner_smul_right]
      simp only [c]
      field_simp
      ring
    refine ⟨(⟨y - c • n, hw⟩, c), ?_⟩
    rw [liftL_apply]
    simp

/-- A cone from `c` over a set `N` of `n₀^⊥` placed at `c + n`, with `⟨n₀, n⟩ ≠ 0`, between heights
`1/2` and `1`, is null only if `N` is null. -/
theorem null_of_cone_null (hn : inner ℝ n0 n ≠ 0) (c : E4) {N : Set (perpSp n0)}
    (hN : MeasurableSet N)
    (h : volume {y : E4 | ∃ w ∈ N, ∃ θ ∈ Icc (1 / 2 : ℝ) 1, y = c + θ • (n + (w : E4))} = 0) :
    volume N = 0 := by
  set e := (LinearEquiv.ofBijective (liftL n0 n) (liftL_bijective hn)).toContinuousLinearEquiv
  have he : ∀ z, e z = (z.1 : E4) + z.2 • n := fun z => liftL_apply n0 n z
  set μP : Measure (perpSp n0 × ℝ) := (volume : Measure (perpSp n0)).prod (volume : Measure ℝ)
  have : (μP.map e).IsAddHaarMeasure := e.isAddHaarMeasure_map μP
  have hac : μP.map e ≪ volume := Measure.absolutelyContinuous_isAddHaarMeasure _ _
  set S : Set E4 := {y : E4 | ∃ w ∈ N, ∃ θ ∈ Icc (1 / 2 : ℝ) 1, y = c + θ • (n + (w : E4))}
  set T : Set (perpSp n0 × ℝ) := {z | z.2 ∈ Icc (1 / 2 : ℝ) 1 ∧ z.2⁻¹ • z.1 ∈ N}
  have hTS : T ⊆ e ⁻¹' shift c S := by
    rintro ⟨v, θ⟩ ⟨hθ, hv⟩
    have hθ0 : θ ≠ 0 := by have := hθ.1; norm_num at this; linarith
    refine ⟨_, hv, θ, hθ, ?_⟩
    show c + e (v, θ) = _
    rw [he, Submodule.coe_smul, smul_add, smul_smul, mul_inv_cancel₀ hθ0, one_smul]
    abel
  have hT0 : μP T = 0 := by
    refine measure_mono_null hTS (le_antisymm ?_ zero_le)
    calc μP (e ⁻¹' shift c S) ≤ μP.map e (shift c S) :=
          Measure.le_map_apply e.continuous.measurable.aemeasurable _
      _ = 0 := hac (by rw [volume_shift]; exact h)
  have hTm : MeasurableSet T := by
    refine (measurable_snd measurableSet_Icc).inter ?_
    exact ((measurable_snd.inv).smul measurable_fst) hN
  set d := Module.finrank ℝ (perpSp n0)
  have hlow : ∀ θ : ℝ, (Icc (1 / 2 : ℝ) 1).indicator
      (fun _ => ENNReal.ofReal ((1 / 2 : ℝ) ^ d) * volume N) θ ≤
      volume ((fun v => (v, θ)) ⁻¹' T) := by
    intro θ
    by_cases hθ : θ ∈ Icc (1 / 2 : ℝ) 1
    · rw [indicator_of_mem hθ]
      have hθ0 : θ ≠ 0 := by have := hθ.1; norm_num at this; linarith
      have hsl : (fun v => (v, θ)) ⁻¹' T = θ • N := by
        ext v
        rw [mem_smul_set_iff_inv_smul_mem₀ hθ0]
        exact ⟨fun h => h.2, fun h => ⟨hθ, h⟩⟩
      rw [hsl, Measure.addHaar_smul_of_nonneg volume (by linarith [hθ.1]) N]
      gcongr
      exact hθ.1
    · rw [indicator_of_notMem hθ]
      exact zero_le
  have hint := lintegral_mono (μ := (volume : Measure ℝ)) hlow
  have hT0' : (volume : Measure (perpSp n0)).prod (volume : Measure ℝ) T = 0 := hT0
  rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc, ← Measure.prod_apply_symm hTm,
    hT0'] at hint
  have h2 : ENNReal.ofReal ((1 / 2 : ℝ) ^ d) * volume N * ENNReal.ofReal (1 - 1 / 2) = 0 :=
    le_antisymm hint zero_le
  rcases mul_eq_zero.1 h2 with h3 | h3
  · rcases mul_eq_zero.1 h3 with h4 | h4
    · rw [ENNReal.ofReal_eq_zero] at h4
      have : (0 : ℝ) < (1 / 2) ^ d := by positivity
      linarith
    · exact h4
  · rw [ENNReal.ofReal_eq_zero] at h3
    norm_num at h3

end Lift

/-! ### Face pieces -/

variable {X : Set E4}

theorem flagFace_eq_range {k : ℕ} (x : Fin (k + 1) → E4) (a : E4) :
    flagFace x a = convexHull ℝ (range fun i : Fin 4 => qI x a ((i : ℕ) + 1)) := by
  unfold flagFace
  congr 1
  ext y
  simp only [mem_range, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp

theorem isCompact_pieceFace {k : ℕ} (X : Set E4) (x : Fin (k + 1) → E4) :
    IsCompact (pieceFace X x) := by
  unfold pieceFace
  split_ifs
  · rw [flagFace_eq_range]
    exact (finite_range _).isCompact_convexHull ℝ
  · have e : (⋃ e ∈ apexDirs X x, flagFace x (apex x e)) =
        ⋃ e ∈ apexDirs X x, convexHull ℝ (range fun i : Fin 4 =>
            qI x (apex x e) ((i : ℕ) + 1)) := by
      simp_rw [flagFace_eq_range]
    rw [e]
    exact isCompact_iUnion_convexHull (isCompact_apexDirs X x) _
      (continuous_pi fun i => (continuous_qI x _).comp (continuous_apex x))

theorem flagFace_subset_flag {k : ℕ} (x : Fin (k + 1) → E4) (a : E4) : flagFace x a ⊆ flag x a :=
  convexHull_mono (subset_insert _ _)

theorem pre_one {k : ℕ} (x : Fin (k + 1) → E4) (hk : 1 ≤ k) : pre x 1 = {x 0, x 1} := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  ext y
  constructor
  · rintro ⟨j, hj, rfl⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hj with h | h
    · left
      exact congrArg x (Fin.ext (by simp [h]))
    · right
      exact congrArg x (Fin.ext (by simp [h]))
  · rintro (rfl | rfl)
    · exact ⟨0, by simp, rfl⟩
    · exact ⟨1, by simp, rfl⟩

/-- In every face of an order `p, p', …` the first vertex `q₁` is the midpoint of `pp'`. -/
theorem qI_one {k : ℕ} (x : Fin (k + 1) → E4) (hk : 1 ≤ k) (a : E4) :
    qI x a 1 = midpoint ℝ (x 0) (x 1) := by
  simp only [qI, hk, ↓reduceIte, pre_one x hk, cc_pair]

theorem mid_mem_flagFace {k : ℕ} (x : Fin (k + 1) → E4) (hk : 1 ≤ k) (a : E4) :
    midpoint ℝ (x 0) (x 1) ∈ flagFace x a := by
  rw [← qI_one x hk a]
  exact subset_convexHull ℝ _ (mem_insert _ _)

theorem k_pos {p : E4} (a : OrdAll X p) : 1 ≤ a.1 := by
  obtain ⟨k, x, hsm, hx0⟩ := a
  have := hsm.card2
  simp at this
  show 1 ≤ k
  omega

/-- The set `K` seen from the midpoint of `pp'`, as a subset of the hyperplane `(p' − p)^⊥`. -/
def faceSet (p p' : E4) (K : Set E4) : Set (perpSp (p' - p)) :=
  {w | midpoint ℝ p p' + (w : E4) ∈ K}

theorem star_faceSet {p p' : E4} (a : OrdAll X p) (ha : a.2.1 1 = p') :
    Star0 (faceSet p p' (pieceFace X a.2.1)) := by
  obtain ⟨k, x, hsm, hx0⟩ := a
  have hk : 1 ≤ k := k_pos ⟨k, x, hsm, hx0⟩
  change x 1 = p' at ha
  intro w hw θ h0 h1
  change midpoint ℝ p p' + (w : E4) ∈ pieceFace X x at hw
  change midpoint ℝ p p' + ((θ • w : perpSp (p' - p)) : E4) ∈ pieceFace X x
  rw [Submodule.coe_smul]
  have key : ∀ b : E4, midpoint ℝ p p' + (w : E4) ∈ flagFace x b →
      midpoint ℝ p p' + θ • (w : E4) ∈ flagFace x b := by
    intro b hb
    have hm : midpoint ℝ p p' ∈ flagFace x b := by
      rw [← hx0, ← ha]
      exact mid_mem_flagFace x hk b
    have := (convex_convexHull ℝ {qI x b 1, qI x b 2, qI x b 3, qI x b 4}).add_smul_sub_mem hm hb
      ⟨h0.le, h1⟩
    simp only [add_sub_cancel_left] at this
    exact this
  unfold pieceFace at hw ⊢
  split_ifs at hw ⊢
  · exact key 0 hw
  · obtain ⟨e, he, h⟩ := mem_iUnion₂.1 hw
    exact mem_iUnion₂.2 ⟨e, he, key _ h⟩

theorem measurableSet_faceSet (p p' : E4) {K : Set E4} (hK : IsClosed K) :
    MeasurableSet (faceSet p p' K) :=
  (hK.preimage (continuous_const.add continuous_subtype_val)).measurableSet

/-- A point of a face piece, coned from `x₀`, stays in the piece. -/
theorem cone_pieceFace {k : ℕ} (x : Fin (k + 1) → E4) {y : E4} (hy : y ∈ pieceFace X x) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) : x 0 + θ • (y - x 0) ∈ piece X x := by
  have key : ∀ b : E4, y ∈ flagFace x b → x 0 + θ • (y - x 0) ∈ flag x b := fun b hb =>
    (convex_flag x b).add_smul_sub_mem (x0_mem_flag x b) (flagFace_subset_flag x b hb) hθ
  unfold pieceFace at hy
  unfold piece
  split_ifs at hy ⊢
  · exact key 0 hy
  · obtain ⟨e, he, h⟩ := mem_iUnion₂.1 hy
    exact mem_iUnion₂.2 ⟨e, he, key _ h⟩

theorem midpoint_sub_left' (p p' : E4) : midpoint ℝ p p' - p = (1 / 2 : ℝ) • (p' - p) := by
  rw [midpoint_eq_smul_add]
  simp only [invOf_eq_inv]
  module

/-- Two face pieces of different orders `p, p', …` meet in a null set of `n₀^⊥`, from Lemma 2.2
through clause 5. -/
theorem volume_faceSet_inter (hsites : LemSites) {p p' : E4} (hne : p' ≠ p) (a b : OrdAll X p)
    (ha : a.2.1 1 = p') (hb : b.2.1 1 = p') (hab : a ≠ b) :
    volume (faceSet p p' (pieceFace X a.2.1) ∩ faceSet p p' (pieceFace X b.2.1)) = 0 := by
  have hn : inner ℝ (p' - p) (midpoint ℝ p p' - p) ≠ 0 := by
    rw [midpoint_sub_left', real_inner_smul_right, real_inner_self_eq_norm_sq]
    have : 0 < ‖p' - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    positivity
  refine null_of_cone_null hn p ((measurableSet_faceSet p p'
    (isCompact_pieceFace X a.2.1).isClosed).inter
    (measurableSet_faceSet p p' (isCompact_pieceFace X b.2.1).isClosed)) ?_
  refine measure_mono_null ?_ (volume_piece_inter_piece hsites a b hab)
  rintro y ⟨w, ⟨hwa, hwb⟩, θ, hθ, rfl⟩
  have hθ' : θ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hθ.1], hθ.2⟩
  have e : p + θ • (midpoint ℝ p p' - p + (w : E4)) = p + θ • ((midpoint ℝ p p' + (w : E4)) -
      p) := by
    congr 2
    abel
  rw [e]
  obtain ⟨k, x, hsm, hx0⟩ := a
  obtain ⟨k', x', hsm', hx0'⟩ := b
  refine ⟨?_, ?_⟩
  · have := cone_pieceFace (X := X) x hwa hθ'
    rwa [hx0] at this
  · have := cone_pieceFace (X := X) x' hwb hθ'
    rwa [hx0'] at this

/-- The midpoint of `pp'` lies in a face piece of some order `p, p', …`, from Lemma 2.2. -/
theorem exists_mid_mem (hsites : LemSites) (hX : PackingSet X) {p p' : E4} (hp : p ∈ X)
    (hp' : p' ∈ X)
    (hne : p' ≠ p) (hd : dist p p' < 2 * √2) :
    ∃ a : OrdAll X p, a.2.1 1 = p' ∧ midpoint ℝ p p' ∈ pieceFace X a.2.1 := by
  obtain ⟨u, hu1, hu2⟩ := exists_unit_orth (pr2 p p') (by norm_num)
  have hu0 : u ≠ 0 := fun h => by rw [h, norm_zero] at hu1; norm_num at hu1
  have huo : inner ℝ u (p' - p) = 0 := by
    have hv : p' - p ∈ vectorSpan ℝ (range (pr2 p p')) := by
      rw [range_pr2]
      exact vsub_mem_vectorSpan ℝ (mem_insert_of_mem _ rfl) (mem_insert _ _)
    exact hu2 _ hv
  obtain ⟨t, -, a, ha, hy⟩ := face_cover hsites hX hp hp' hne hd hu0 huo
  refine ⟨a, ha, ?_⟩
  obtain ⟨k, x, hsm, hx0⟩ := a
  have hk : 1 ≤ k := k_pos ⟨k, x, hsm, hx0⟩
  change x 1 = p' at ha
  change _ ∈ pieceFace X x at hy
  change midpoint ℝ p p' ∈ pieceFace X x
  have hm : ∀ b, midpoint ℝ p p' ∈ flagFace x b := fun b => by
    rw [← hx0, ← ha]
    exact mid_mem_flagFace x hk b
  unfold pieceFace at hy ⊢
  split_ifs at hy ⊢
  · exact hm 0
  · obtain ⟨e, he, -⟩ := mem_iUnion₂.1 hy
    exact mem_iUnion₂.2 ⟨e, he, hm _⟩

theorem faceSet_cover (hsites : LemSites) (hX : PackingSet X) {p p' : E4} (hp : p ∈ X)
    (hp' : p' ∈ X)
    (hne : p' ≠ p) (hd : dist p p' < 2 * √2) (w : perpSp (p' - p)) :
    ∃ a : {a : OrdAll X p // a.2.1 1 = p'}, w ∈ cone0 (faceSet p p' (pieceFace X a.1.2.1)) := by
  by_cases hw : w = 0
  · obtain ⟨a, ha, hm⟩ := exists_mid_mem hsites hX hp hp' hne hd
    refine ⟨⟨a, ha⟩, 1, one_pos, ?_⟩
    change midpoint ℝ p p' + (((1 : ℝ) • w : perpSp (p' - p)) : E4) ∈ pieceFace X a.2.1
    rw [hw, smul_zero, Submodule.coe_zero, add_zero]
    exact hm
  · have hw0 : (w : E4) ≠ 0 := fun h => hw (Subtype.ext h)
    have hwo : inner ℝ (w : E4) (p' - p) = 0 := by rw [real_inner_comm]; exact inner_perp w
    obtain ⟨t, ht, a, ha, hy⟩ := face_cover hsites hX hp hp' hne hd hw0 hwo
    refine ⟨⟨a, ha⟩, t, ht, ?_⟩
    change midpoint ℝ p p' + ((t • w : perpSp (p' - p)) : E4) ∈ pieceFace X a.2.1
    rw [Submodule.coe_smul]
    exact hy

theorem dirFracPerp_set_eq (p p' : E4) (K : Set E4) :
    {w : perpSp (p' - p) | ‖w‖ < 1 ∧ ∃ t : ℝ, 0 < t ∧ midpoint ℝ p p' + t • (w : E4) ∈ K} =
      cone0 (faceSet p p' K) ∩ ball 0 1 := by
  ext w
  simp only [mem_ofPred_eq, mem_inter_iff, mem_ball_zero_iff, cone0, faceSet, Submodule.coe_smul]
  tauto

/-- Clause 7 of `StatedOnly.PropPartition` (Proposition 2.9) for any packing set, from Lemma 2.2:
the fractions `Θ` of the pieces whose first edge is `pp'` sum to `1`. -/
theorem dirFracPerp_sum (hsites : LemSites) (hX : PackingSet X) {p p' : E4} (hp : p ∈ X)
    (hp' : p' ∈ X)
    (hne : p' ≠ p) (hd : dist p p' < 2 * √2) :
    ∑' a : {a : OrdAll X p // a.2.1 1 = p'},
      dirFracPerp (p' - p) (midpoint ℝ p p') (pieceFace X a.1.2.1) = 1 := by
  have := countable_OrdAll hX p
  set F := perpSp (p' - p)
  set C : {a : OrdAll X p // a.2.1 1 = p'} → Set F :=
    fun a => cone0 (faceSet p p' (pieceFace X a.1.2.1)) ∩ ball 0 1 with hC
  have hmC : ∀ a, MeasurableSet (C a) := fun a =>
    (measurableSet_cone0 (star_faceSet a.1 a.2) (measurableSet_faceSet p p'
      (isCompact_pieceFace X a.1.2.1).isClosed)).inter measurableSet_ball
  have hB : ball (0 : F) 1 = ⋃ a, C a := by
    apply Subset.antisymm
    · intro w hw
      obtain ⟨a, ha⟩ := faceSet_cover hsites hX hp hp' hne hd w
      exact mem_iUnion.2 ⟨a, ha, hw⟩
    · exact iUnion_subset fun a => inter_subset_right
  have hdC : Pairwise fun a b => AEDisjoint volume (C a) (C b) := by
    intro a b hab
    refine measure_mono_null (inter_subset_inter inter_subset_left inter_subset_left) ?_
    refine measure_cone0_inter_null volume (star_faceSet a.1 a.2) (star_faceSet b.1 b.2) ?_
    exact volume_faceSet_inter hsites hne a.1 b.1 a.2 b.2 fun h => hab (Subtype.ext h)
  have hsum : volume (ball (0 : F) 1) = ∑' a, volume (C a) := by
    rw [hB, measure_iUnion₀ hdC fun a => (hmC a).nullMeasurableSet]
  have hfin : ∀ a, volume (C a) ≠ ⊤ := fun a =>
    ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_right)
  have hBpos : (volume (ball (0 : F) 1)).toReal ≠ 0 :=
    (ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne).ne'
  unfold dirFracPerp
  simp only [dirFracPerp_set_eq, measureReal_def]
  rw [tsum_div_const, ← ENNReal.tsum_toReal_eq hfin, ← hsum, div_self hBpos]

/-- Clause 7 of `StatedOnly.PropPartition` (Proposition 2.9), from Lemma 2.2. -/
theorem prop_partition_clause_7 (hsites : LemSites) (D : PeriodicSet) (p : E4) (hp : p ∈ D.X) :
    ∀ p' ∈ D.X, p' ≠ p → dist p p' < 2 * √2 →
      ∑' a : {a : OrdAll D.X p // a.2.1 1 = p'},
        dirFracPerp (p' - p) (midpoint ℝ p p') (pieceFace D.X a.1.2.1) = 1 :=
  fun _ hp' hne hd => dirFracPerp_sum hsites D.sep hp hp' hne hd

end D4Packing.Voronoi
