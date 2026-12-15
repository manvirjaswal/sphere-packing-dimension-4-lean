/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Voronoi.PartitionPieces
import D4Packing.Voronoi.Cone

/-!
# Proposition 2.9: the fractions `Ω` at a site sum to `1`

Clause 6 of `StatedOnly.PropPartition`, from Lemma 2.2: the fraction of directions at `p` swept by
`U_p` and the fractions `Ω` of the pieces (the flags of the orders that begin at `p`) sum to `1`.

`U_p` and every piece are star-shaped from `p`, so the cone of directions of each is the union of
its dilates about `p` (`cone0_eq_iUnion`). The truncated cell `Z_p` contains the ball of radius `1`
about `p` and is covered by `U_p` and the pieces (`Zcell_subset_cover`), so the cones cover all
directions. Two cones meet inside the cone of the intersection of their sets, which is null because
the sets meet in a null set (clauses 4 and 5). The sets are compact, so the cones are measurable,
and the orders form a countable family; additivity of volume on the unit ball gives clause 6.
-/

namespace D4Packing.Voronoi

open MeasureTheory Metric Set Real D4Packing.CellBounds Pointwise D4Packing.PackingBounds

/-! ### Shifts, star-shapedness, compactness -/

/-- The set `K` seen from `c`: the vectors `v` with `c + v ∈ K`. -/
def shift (c : E4) (K : Set E4) : Set E4 := {v | c + v ∈ K}

theorem dirCone_eq (c : E4) (K : Set E4) : dirCone c K = cone0 (shift c K) := rfl

theorem shift_inter (c : E4) (K K' : Set E4) : shift c (K ∩ K') = shift c K ∩ shift c K' := rfl

theorem volume_shift (c : E4) (K : Set E4) : volume (shift c K) = volume K :=
  measure_preimage_add volume c K

theorem measurableSet_shift (c : E4) {K : Set E4} (hK : MeasurableSet K) :
    MeasurableSet (shift c K) :=
  measurable_const_add c hK

theorem star_shift_of_convex {c : E4} {K : Set E4} (hK : Convex ℝ K) (hc : c ∈ K) :
    Star0 (shift c K) := by
  intro v hv θ h0 h1
  show c + θ • v ∈ K
  have h := hK.add_smul_sub_mem hc hv ⟨h0.le, h1⟩
  simpa using h

variable {X : Set E4}

theorem x0_mem_flag {k : ℕ} (x : Fin (k + 1) → E4) (b : E4) : x 0 ∈ flag x b :=
  subset_convexHull ℝ _ (mem_insert _ _)

theorem star_piece {p : E4} (a : OrdAll X p) : Star0 (shift p (piece X a.2.1)) := by
  obtain ⟨k, x, hsm, hx0⟩ := a
  intro v hv θ h0 h1
  change p + v ∈ piece X x at hv
  change p + θ • v ∈ piece X x
  have key : ∀ b : E4, p + v ∈ flag x b → p + θ • v ∈ flag x b := fun b hb =>
    star_shift_of_convex (convex_flag x b) (by rw [← hx0]; exact x0_mem_flag x b) v hb θ h0 h1
  unfold piece at hv ⊢
  split_ifs at hv ⊢
  · exact key 0 hv
  · obtain ⟨e, he, h⟩ := mem_iUnion₂.1 hv
    exact mem_iUnion₂.2 ⟨e, he, key _ h⟩

theorem star_Uset (p : E4) : Star0 (shift p (Uset X p)) := by
  intro v hv θ h0 h1
  obtain ⟨u, hu, t, ht, hv⟩ := hv
  refine ⟨u, hu, θ * t, ⟨mul_nonneg h0.le ht.1, ?_⟩, ?_⟩
  · calc θ * t ≤ 1 * t := mul_le_mul_of_nonneg_right h1 ht.1
      _ = t := one_mul t
      _ ≤ √2 := ht.2
  · have e : v = t • u := add_left_cancel hv
    rw [e, smul_smul]

theorem isCompact_Udirs (X : Set E4) (p : E4) : IsCompact (Udirs X p) := by
  have e : Udirs X p = {u | ‖u‖ = 1} ∩ ((fun u => p + √2 • u) ⁻¹' voronoiCell X p) := rfl
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · rw [e]
    exact (isClosed_eq continuous_norm continuous_const).inter
      ((isClosed_voronoiCell X p).preimage (by fun_prop))
  · refine (isBounded_closedBall (x := (0 : E4)) (r := 1)).subset fun u hu => ?_
    rw [mem_closedBall, dist_zero_right]
    exact hu.1.le

theorem isCompact_Uset (X : Set E4) (p : E4) : IsCompact (Uset X p) := by
  have e : Uset X p = (fun z : E4 × ℝ => p + z.2 • z.1) '' (Udirs X p ×ˢ Icc 0 √2) := by
    ext y
    constructor
    · rintro ⟨u, hu, t, ht, rfl⟩
      exact ⟨(u, t), ⟨hu, ht⟩, rfl⟩
    · rintro ⟨⟨u, t⟩, ⟨hu, ht⟩, rfl⟩
      exact ⟨u, hu, t, ht, rfl⟩
  rw [e]
  exact ((isCompact_Udirs X p).prod isCompact_Icc).image (by fun_prop)

theorem isCompact_apexDirs {k : ℕ} (X : Set E4) (x : Fin (k + 1) → E4) :
    IsCompact (apexDirs X x) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_apexDirs X x) ?_
  refine (isBounded_closedBall (x := (0 : E4)) (r := 1)).subset fun u hu => ?_
  rw [mem_closedBall, dist_zero_right]
  exact hu.1.1.le

theorem continuous_qI {k : ℕ} (x : Fin (k + 1) → E4) (i : ℕ) : Continuous fun a => qI x a i := by
  unfold qI
  split_ifs
  · exact continuous_const
  · exact continuous_id

theorem continuous_apex {k : ℕ} (x : Fin (k + 1) → E4) : Continuous fun e => apex x e := by
  unfold apex
  fun_prop

theorem flag_eq_range {k : ℕ} (x : Fin (k + 1) → E4) (a : E4) :
    flag x a = convexHull ℝ (range fun i : Fin 5 => qI x a i) := by
  unfold flag
  congr 1
  ext y
  simp only [mem_range, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl)
    exacts [⟨0, qI_zero (x := x) a⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩]
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp [qI_zero]

theorem isCompact_piece {k : ℕ} (X : Set E4) (x : Fin (k + 1) → E4) : IsCompact (piece X x) := by
  unfold piece
  split_ifs
  · rw [flag_eq_range]
    exact (finite_range _).isCompact_convexHull ℝ
  · have e : (⋃ e ∈ apexDirs X x, flag x (apex x e)) =
        ⋃ e ∈ apexDirs X x, convexHull ℝ (range fun i : Fin 5 => qI x (apex x e) i) := by
      simp_rw [flag_eq_range]
    rw [e]
    exact isCompact_iUnion_convexHull (isCompact_apexDirs X x) _
      (continuous_pi fun i => (continuous_qI x i).comp (continuous_apex x))

/-! ### Countability of the orders -/

theorem countable_of_packing (hX : PackingSet X) : X.Countable := by
  have e : X = ⋃ n : ℕ, X ∩ closedBall 0 n := by
    ext y
    simp only [mem_iUnion, mem_inter_iff, mem_closedBall, dist_zero_right]
    constructor
    · intro hy
      obtain ⟨n, hn⟩ := exists_nat_ge ‖y‖
      exact ⟨n, hy, hn⟩
    · rintro ⟨n, hy, -⟩
      exact hy
  rw [e]
  exact countable_iUnion fun n =>
    (finite_inter_closedBall_of_sep (by norm_num : (0 : ℝ) < 2) hX 0 n).countable

theorem countable_OrdAll (hX : PackingSet X) (p : E4) : Countable (OrdAll X p) := by
  have hXc : Countable X := (countable_of_packing hX).to_subtype
  have h : ∀ k, Countable (Ord X p k) := fun k => by
    refine Function.Injective.countable
      (f := fun a : Ord X p k => fun i => (⟨a.1 i, a.2.1.mem i⟩ : X)) ?_
    intro a b hab
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val (congrFun hab i)
  infer_instance

/-! ### Clause 6 -/

theorem one_lt_sqrt_two' : (1 : ℝ) < √2 := by
  rw [show (1 : ℝ) = √1 by simp]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem mem_Zcell_near (hX : PackingSet X) {p y : E4} (hp : p ∈ X) (hy : ‖y - p‖ < 1) :
    y ∈ Zcell X p := by
  refine ⟨?_, ?_⟩
  · intro x hx
    show dist y p ≤ dist y x
    by_cases hxp : x = p
    · rw [hxp]
    · have h2 := hX x hx p hp hxp
      have h3 := dist_triangle x y p
      rw [dist_comm x y] at h3
      have h4 : dist y p < 1 := by rwa [dist_eq_norm]
      linarith
  · rw [mem_closedBall, dist_eq_norm]
    exact hy.le.trans one_lt_sqrt_two'.le

/-- Every direction at `p` enters `U_p` or a piece, since `Z_p` contains the ball of radius `1`
about `p`. -/
theorem dirCone_cover (hsites : LemSites) (hX : PackingSet X) {p : E4} (hp : p ∈ X) (u : E4) :
    u ∈ cone0 (shift p (Uset X p)) ∨ ∃ a : OrdAll X p, u ∈ cone0 (shift p (piece X a.2.1)) := by
  have hn : 0 ≤ ‖u‖ := norm_nonneg u
  have ht : 0 < 1 / (1 + ‖u‖) := by positivity
  have hy : ‖(p + (1 / (1 + ‖u‖)) • u) - p‖ < 1 := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le, div_mul_eq_mul_div, one_mul,
      div_lt_one (by positivity)]
    linarith
  rcases Zcell_subset_cover hsites hX hp (mem_Zcell_near hX hp hy) with h | h
  · exact Or.inl ⟨_, ht, h⟩
  · obtain ⟨a, ha⟩ := mem_iUnion.1 h
    exact Or.inr ⟨a, _, ht, ha⟩

/-- Clause 6 of `StatedOnly.PropPartition` (Proposition 2.9) for any packing set, from Lemma 2.2:
the fraction of directions at `p` swept by `U_p` and the fractions `Ω` of the pieces of the orders
that begin at `p` sum to `1`. -/
theorem dirFrac_sum (hsites : LemSites) (hX : PackingSet X) {p : E4} (hp : p ∈ X) :
    dirFrac p (Uset X p) + ∑' a : OrdAll X p, dirFrac p (piece X a.2.1) = 1 := by
  have := countable_OrdAll hX p
  have hmA : MeasurableSet (cone0 (shift p (Uset X p)) ∩ ball 0 1) :=
    (measurableSet_cone0 (star_Uset p) (measurableSet_shift p
      (isCompact_Uset X p).isClosed.measurableSet)).inter measurableSet_ball
  have hmC : ∀ a : OrdAll X p, MeasurableSet (cone0 (shift p (piece X a.2.1)) ∩ ball 0 1) :=
    fun a => (measurableSet_cone0 (star_piece a) (measurableSet_shift p
      (isCompact_piece X a.2.1).isClosed.measurableSet)).inter measurableSet_ball
  have hB : ball (0 : E4) 1 = (cone0 (shift p (Uset X p)) ∩ ball 0 1) ∪
      ⋃ a : OrdAll X p, (cone0 (shift p (piece X a.2.1)) ∩ ball 0 1) := by
    apply Subset.antisymm
    · intro u hu
      rcases dirCone_cover hsites hX hp u with h | ⟨a, h⟩
      · exact Or.inl ⟨h, hu⟩
      · exact Or.inr (mem_iUnion.2 ⟨a, h, hu⟩)
    · exact union_subset inter_subset_right (iUnion_subset fun a => inter_subset_right)
  have hdC : Pairwise fun a b : OrdAll X p => AEDisjoint volume
      (cone0 (shift p (piece X a.2.1)) ∩ ball 0 1) (cone0 (shift p (piece X b.2.1)) ∩ ball 0
          1) := by
    intro a b hab
    refine measure_mono_null (inter_subset_inter inter_subset_left inter_subset_left) ?_
    refine measure_cone0_inter_null volume (star_piece a) (star_piece b) ?_
    rw [← shift_inter, volume_shift]
    exact volume_piece_inter_piece hsites a b hab
  have hdA : AEDisjoint volume (cone0 (shift p (Uset X p)) ∩ ball 0 1)
      (⋃ a : OrdAll X p, (cone0 (shift p (piece X a.2.1)) ∩ ball 0 1)) := by
    refine AEDisjoint.iUnion_right_iff.2 fun a => ?_
    refine measure_mono_null (inter_subset_inter inter_subset_left inter_subset_left) ?_
    refine measure_cone0_inter_null volume (star_Uset p) (star_piece a) ?_
    rw [← shift_inter, volume_shift]
    exact volume_Uset_inter_piece hsites a
  have hsum : volume (ball (0 : E4) 1) = volume (cone0 (shift p (Uset X p)) ∩ ball 0 1) +
      ∑' a : OrdAll X p, volume (cone0 (shift p (piece X a.2.1)) ∩ ball 0 1) := by
    conv_lhs => rw [hB]
    rw [measure_union₀ (MeasurableSet.iUnion hmC).nullMeasurableSet hdA,
      measure_iUnion₀ hdC fun a => (hmC a).nullMeasurableSet]
  have hfin : ∀ s ⊆ ball (0 : E4) 1, volume s ≠ ⊤ := fun s hs =>
    ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono hs)
  have hBpos : (volume (ball (0 : E4) 1)).toReal ≠ 0 :=
    (ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne).ne'
  have htop : ∑' a : OrdAll X p, volume (cone0 (shift p (piece X a.2.1)) ∩ ball 0 1) ≠ ⊤ := by
    have h := measure_ball_lt_top (μ := volume) (x := (0 : E4)) (r := 1)
    rw [hsum] at h
    exact (lt_of_le_of_lt le_add_self h).ne
  unfold dirFrac
  simp only [dirCone_eq, measureReal_def]
  rw [tsum_div_const, ← add_div, ← ENNReal.tsum_toReal_eq fun a => hfin _ inter_subset_right,
    ← ENNReal.toReal_add (hfin _ inter_subset_right) htop, ← hsum, div_self hBpos]

/-- Clause 6 of `StatedOnly.PropPartition` (Proposition 2.9), from Lemma 2.2. -/
theorem prop_partition_clause_6 (hsites : LemSites) (D : PeriodicSet) (p : E4) (hp : p ∈ D.X) :
    dirFrac p (Uset D.X p) + ∑' a : OrdAll D.X p, dirFrac p (piece D.X a.2.1) = 1 :=
  dirFrac_sum hsites D.sep hp

end D4Packing.Voronoi
