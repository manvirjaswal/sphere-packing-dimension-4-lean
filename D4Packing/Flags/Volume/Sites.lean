/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Cells.Flags.Sites
import D4Packing.Voronoi.Circumcenter

/-!
# Lemma 2.2: sites on a small sphere

Lemma 2.2 (`lem_sites`), the statement `LemSites`, proved as in the paper. `core` proves (a), (b),
(c) and (e) for every nonempty finite family of sites on a sphere of radius less than `√2`, a single
site included; (d) applies (e) of `core` to the subfamily.
-/

namespace D4Packing.VolumeBound

open D4Packing.CellBounds Finset

/-- If `Σ_{i∈s} cᵢ uᵢ = 0` and the `uᵢ`, `i ∈ s`, have pairwise negative inner products, then the
`cᵢ` are all `≥ 0` or all `≤ 0`: the separation of signs in the proof of Lemma 2.2 (b) and (c). -/
theorem sign_lemma {κ : Type} (s : Finset κ) (u : κ → V4) (c : κ → ℝ)
    (hrel : ∑ i ∈ s, c i • u i = 0)
    (hneg : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → inner ℝ (u i) (u j) < 0) :
    (∀ i ∈ s, 0 ≤ c i) ∨ (∀ i ∈ s, c i ≤ 0) := by
  classical
  by_contra h
  push Not at h
  obtain ⟨⟨i0, hi0s, hi0⟩, ⟨j0, hj0s, hj0⟩⟩ := h
  set P := s.filter (fun i => 0 < c i) with hP
  set N := s.filter (fun i => c i < 0) with hN
  set ξ := ∑ i ∈ P, c i • u i with hξ
  set η := ∑ i ∈ N, (-c i) • u i with hη
  have hsplit : ∑ i ∈ s, c i • u i = ξ - η := by
    rw [hξ, hη, hP, hN, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h1 : 0 < c i
    · have h2 : ¬ c i < 0 := by linarith
      rw [ite_eq_left h1, ite_eq_right h2, sub_zero]
    · by_cases h2 : c i < 0
      · rw [ite_eq_right h1, ite_eq_left h2, zero_sub, neg_smul, neg_neg]
      · have h3 : c i = 0 := by linarith
        rw [ite_eq_right h1, ite_eq_right h2, h3, zero_smul, sub_zero]
  have hξη : ξ = η := by
    have := hrel
    rw [hsplit] at this
    exact sub_eq_zero.mp this
  have hinner : inner ℝ ξ η = ∑ i ∈ P, ∑ j ∈ N, c i * (-c j) * inner ℝ (u i) (u j) := by
    rw [hξ, hη, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  have hPne : P.Nonempty := ⟨j0, by rw [hP, Finset.mem_filter]; exact ⟨hj0s, hj0⟩⟩
  have hNne : N.Nonempty := ⟨i0, by rw [hN, Finset.mem_filter]; exact ⟨hi0s, hi0⟩⟩
  have hlt : ∑ i ∈ P, ∑ j ∈ N, c i * (-c j) * inner ℝ (u i) (u j) < ∑ i ∈ P, (0 : ℝ) := by
    refine Finset.sum_lt_sum_of_nonempty hPne fun i hi => ?_
    have hlt' : ∑ j ∈ N, c i * (-c j) * inner ℝ (u i) (u j) < ∑ j ∈ N, (0 : ℝ) := by
      refine Finset.sum_lt_sum_of_nonempty hNne fun j hj => ?_
      rw [hP, Finset.mem_filter] at hi
      rw [hN, Finset.mem_filter] at hj
      have hij : i ≠ j := by
        intro e
        rw [e] at hi
        linarith [hi.2, hj.2]
      have hc : 0 < c i * (-c j) := mul_pos hi.2 (by linarith [hj.2])
      exact mul_neg_of_pos_of_neg hc (hneg i hi.1 j hj.1 hij)
    simpa using hlt'
  have h0 : (0 : ℝ) ≤ inner ℝ ξ η := by
    rw [← hξη]
    exact real_inner_self_nonneg
  rw [hinner] at h0
  simp only [Finset.sum_const_zero] at hlt
  linarith

/-- A family of points with pairwise negative inner products about `o` is affinely independent (the
proof of Lemma 2.2 (b)). -/
theorem affineIndependent_of_neg {κ : Type} (u : κ → V4) (o : V4)
    (hneg : ∀ i j, i ≠ j → inner ℝ (u i - o) (u j - o) < 0) : AffineIndependent ℝ u := by
  unfold AffineIndependent
  intro s w hw0 hwv i hi
  have hrel : ∑ j ∈ s, w j • (u j - o) = 0 := by
    rw [s.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero w u hw0 o,
      s.weightedVSubOfPoint_apply] at hwv
    simpa [vsub_eq_sub] using hwv
  rcases sign_lemma s (fun j => u j - o) w hrel (fun a _ b _ h => hneg a b h) with h | h
  · exact (Finset.sum_eq_zero_iff_of_nonneg h).mp hw0 i hi
  · exact (Finset.sum_eq_zero_iff_of_nonpos h).mp hw0 i hi

/-- `IsCircum` in the squared-norm form `Voronoi.Circ`. -/
theorem circ_of_isCircum {κ : Type} {u : κ → V4} {q : V4} {ρ : ℝ} (h : IsCircum u q ρ) :
    D4Packing.Voronoi.Circ (Set.range u) q (ρ ^ 2) :=
  ⟨h.1, by rintro _ ⟨i, rfl⟩; rw [← dist_eq_norm, h.2 i]⟩

open EuclideanGeometry in
/-- Lemma 2.2 (a), (b) (affine independence), (c) and (e) for a nonempty finite family of sites of a
packing set on a sphere of radius `r < √2` about `o`, a single site allowed. -/
theorem core {κ : Type} [Fintype κ] [Nonempty κ] (X : Set V4) (u : κ → V4) (hX : PackingSet X)
    (hinj : Function.Injective u) (huX : ∀ i, u i ∈ X) (o : V4) (r : ℝ) (hr : r < √2)
    (hd : ∀ i, dist (u i) o = r) :
    (∀ i j, i ≠ j → inner ℝ (u i - o) (u j - o) ≤ r ^ 2 - 2) ∧ r ^ 2 - 2 < 0 ∧
    AffineIndependent ℝ u ∧
    ∃ q ρ, IsCircum u q ρ ∧
      (∀ w ∈ (affineSpan ℝ (Set.range u)).direction, inner ℝ (o - q) w = 0) ∧
      (∀ q' ρ', IsCircum u q' ρ' → q' = q) ∧
      (∀ i j, i ≠ j → inner ℝ (u i - q) (u j - q) < 0) ∧
      (∃ β : κ → ℝ, (∀ i, 0 < β i) ∧ ∑ i, β i = 1 ∧ ∑ i, β i • u i = q) ∧
      (∀ z ∈ X, z ∉ Set.range u → ρ < dist z q) := by
  classical
  obtain ⟨i0⟩ := ‹Nonempty κ›
  have hr0 : 0 ≤ r := by rw [← hd i0]; exact dist_nonneg
  have hr2 : r ^ 2 < 2 := by
    have : r ^ 2 < √2 ^ 2 := by gcongr
    rwa [Real.sq_sqrt (by norm_num)] at this
  have hnorm : ∀ i, ‖u i - o‖ = r := fun i => by rw [← dist_eq_norm]; exact hd i
  -- (a)
  have hI : ∀ i j, i ≠ j → inner ℝ (u i - o) (u j - o) ≤ r ^ 2 - 2 := by
    intro i j hij
    have h4 : 2 ≤ dist (u i) (u j) := hX _ (huX i) _ (huX j) (fun e => hij (hinj e))
    have h4' : 4 ≤ ‖u i - u j‖ ^ 2 := by rw [← dist_eq_norm]; nlinarith
    have e : u i - u j = (u i - o) - (u j - o) := by abel
    rw [e, norm_sub_sq_real, hnorm, hnorm] at h4'
    linarith
  have hneg_o : ∀ i j, i ≠ j → inner ℝ (u i - o) (u j - o) < 0 := fun i j h => by
    linarith [hI i j h]
  -- (b)
  have hind : AffineIndependent ℝ u := affineIndependent_of_neg u o hneg_o
  -- (c): `q` is the orthogonal projection of `o` on the affine span `A`
  set A := affineSpan ℝ (Set.range u) with hA
  have hmem : ∀ i, u i ∈ A := fun i => subset_affineSpan ℝ _ ⟨i, rfl⟩
  have : Nonempty A := ⟨⟨u i0, hmem i0⟩⟩
  set q : V4 := (EuclideanGeometry.orthogonalProjection A o : V4) with hq
  have hqA : q ∈ A := EuclideanGeometry.orthogonalProjection_mem o
  have hPy : ∀ i, dist (u i) q ^ 2 = r ^ 2 - dist o q ^ 2 := by
    intro i
    have := dist_sq_eq_dist_orthogonalProjection_sq_add_dist_orthogonalProjection_sq
      o (hmem i)
    change dist (u i) o * dist (u i) o = dist (u i) q * dist (u i) q + dist o q * dist o q at this
    rw [hd i] at this
    nlinarith
  set ρ := dist (u i0) q with hρ
  have hρd : ∀ i, dist (u i) q = ρ := by
    intro i
    have e : dist (u i) q ^ 2 = ρ ^ 2 := by rw [hρ, hPy i, hPy i0]
    exact le_antisymm ((sq_le_sq₀ dist_nonneg dist_nonneg).mp e.le)
      ((sq_le_sq₀ dist_nonneg dist_nonneg).mp e.ge)
  have hcirc : IsCircum u q ρ := ⟨hqA, hρd⟩
  have hρ2 : ρ ^ 2 < 2 := by
    have := hPy i0
    rw [← hρ] at this
    nlinarith [sq_nonneg (dist o q)]
  have hρ0 : 0 ≤ ρ := dist_nonneg
  -- `o − q` is orthogonal to the direction of `A`
  have horth : ∀ w ∈ A.direction, inner ℝ (o - q) w = 0 := by
    intro w hw
    rw [hA, direction_affineSpan] at hw
    have ho : ∀ x ∈ Set.range u, ‖x - o‖ ^ 2 = r ^ 2 := by
      rintro _ ⟨i, rfl⟩; rw [hnorm i]
    have h := D4Packing.Voronoi.inner_vectorSpan_sub_eq_zero ho (circ_of_isCircum hcirc).2 w hw
    rw [real_inner_comm]
    exact h
  -- the circumcenter in the span is unique
  have huniq : ∀ q' ρ', IsCircum u q' ρ' → q' = q := fun q' ρ' h =>
    (circ_of_isCircum h).eq_of_mem (circ_of_isCircum hcirc)
  -- negative products about `q`
  have hdir : ∀ i, u i - q ∈ A.direction := fun i => AffineSubspace.vsub_mem_direction (hmem i) hqA
  have hnegq : ∀ i j, i ≠ j → inner ℝ (u i - q) (u j - q) < 0 := by
    intro i j hij
    have key : inner ℝ (u i - o) (u j - o) = inner ℝ (u i - q) (u j - q) - inner ℝ (u i - q) (o - q)
        - inner ℝ (o - q) (u j - q) + inner ℝ (o - q) (o - q) := by
      simp only [inner_sub_left, inner_sub_right]; ring
    have h0 := hneg_o i j hij
    rw [key] at h0
    have a1 : inner ℝ (u i - q) (o - q) = 0 := by rw [real_inner_comm]; exact horth _ (hdir i)
    have a2 : inner ℝ (o - q) (u j - q) = 0 := horth _ (hdir j)
    have a3 : 0 ≤ inner ℝ (o - q) (o - q) := real_inner_self_nonneg
    linarith
  -- positive barycentric coordinates
  obtain ⟨β, hβ1, hβq'⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hqA
  have hβq : q = ∑ i, β i • u i := by rw [hβq', affineCombination_eq_linear_combination _ _ _ hβ1]
  have hrelq : ∑ i, β i • (u i - q) = 0 := by
    simp only [smul_sub, sum_sub_distrib, ← sum_smul, hβ1, one_smul, ← hβq, sub_self]
  have hge : ∀ i, 0 ≤ β i := by
    rcases sign_lemma univ (fun i => u i - q) β hrelq (fun i _ j _ h => hnegq i j h) with h | h
    · exact fun i => h i (mem_univ i)
    · exfalso
      have : ∑ i, β i ≤ 0 := Finset.sum_nonpos (fun i _ => h i (mem_univ i))
      linarith
  have hβpos : ∀ i, 0 < β i := by
    intro y
    rcases (hge y).lt_or_eq with h | h
    · exact h
    · exfalso
      have hsum : ∑ i, β i * inner ℝ (u i - q) (u y - q) = 0 := by
        have := congrArg (fun z => inner ℝ z (u y - q)) hrelq
        simpa [sum_inner, real_inner_smul_left] using this
      have hterm : ∀ i ∈ (univ : Finset κ), β i * inner ℝ (u i - q) (u y - q) ≤ 0 := by
        intro i _
        by_cases hiy : i = y
        · rw [hiy, ← h, zero_mul]
        · exact mul_nonpos_of_nonneg_of_nonpos (hge i) (hnegq i y hiy).le
      have hz := (Finset.sum_eq_zero_iff_of_nonpos hterm).mp hsum
      have hall : ∀ i, β i = 0 := by
        intro i
        by_cases hiy : i = y
        · rw [hiy, ← h]
        · rcases mul_eq_zero.mp (hz i (mem_univ i)) with h' | h'
          · exact h'
          · exact absurd h' (hnegq i y hiy).ne
      simp [hall] at hβ1
  -- (e)
  have hV : ∀ z ∈ X, z ∉ Set.range u → ρ < dist z q := by
    intro z hz hzr
    by_contra hle
    push Not at hle
    have hzq2 : dist z q ^ 2 ≤ ρ ^ 2 := by nlinarith [mul_le_mul hle hle dist_nonneg hρ0]
    have hneg_z : ∀ i, inner ℝ (z - q) (u i - q) < 0 := by
      intro i
      have hne : z ≠ u i := fun e => hzr ⟨i, e.symm⟩
      have h4 : 2 ≤ dist z (u i) := hX _ hz _ (huX i) hne
      have h4' : 4 ≤ ‖z - u i‖ ^ 2 := by rw [← dist_eq_norm]; nlinarith
      have e : z - u i = (z - q) - (u i - q) := by abel
      rw [e, norm_sub_sq_real, ← dist_eq_norm, ← dist_eq_norm, hρd i] at h4'
      nlinarith
    have hsum : ∑ i, β i * inner ℝ (z - q) (u i - q) = 0 := by
      have := congrArg (fun w => inner ℝ (z - q) w) hrelq
      simpa [inner_sum, real_inner_smul_right] using this
    have hlt : ∑ i, β i * inner ℝ (z - q) (u i - q) < ∑ i : κ, (0 : ℝ) :=
      Finset.sum_lt_sum_of_nonempty univ_nonempty fun i _ =>
        mul_neg_of_pos_of_neg (hβpos i) (hneg_z i)
    simp only [Finset.sum_const_zero] at hlt
    linarith
  exact ⟨hI, by linarith, hind, q, ρ, hcirc, horth, huniq, hnegq, ⟨β, hβpos, hβ1, hβq.symm⟩, hV⟩

/-- **Lemma 2.2**: the statement `LemSites` holds. -/
theorem lem_sites : LemSites := by
  unfold LemSites
  intro ι _ X v hX hinj hvX h2 o r hr hd
  classical
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i0⟩ := ‹Nonempty ι›
  obtain ⟨hI, hr2, hind, q, ρ, hcirc, horth, huniq, hnegq, hβ, hV⟩ := core X v hX hinj hvX o r hr hd
  -- every circumcenter of `v` is `(q, ρ)`
  have hsame : ∀ q₁ ρ₁, IsCircum v q₁ ρ₁ → q₁ = q ∧ ρ₁ = ρ := by
    intro q₁ ρ₁ h₁
    have e := huniq q₁ ρ₁ h₁
    refine ⟨e, ?_⟩
    rw [← h₁.2 i0, ← hcirc.2 i0, e]
  refine ⟨fun i j h => ⟨hI i j h, hr2⟩, ⟨hind, ?_⟩, ⟨q, ρ, hcirc, horth, huniq, hnegq, hβ⟩, ?_, ?_⟩
  · -- (b): `|S| ≤ 5`
    have hc : Fintype.card ι = (Fintype.card ι - 1) + 1 := by omega
    have h1 := hind.finrank_vectorSpan hc
    have h3 := Submodule.finrank_le (vectorSpan ℝ (Set.range v))
    have h4 : Module.finrank ℝ V4 = 4 := finrank_euclideanSpace_fin
    omega
  · -- (d)
    intro q₁ ρ₁ h₁ T hTne hTu q' ρ' h'
    obtain ⟨-, hρ₁⟩ := hsame q₁ ρ₁ h₁
    rw [hρ₁]
    have : Nonempty T := hTne.to_subtype
    have : Fintype T := Fintype.ofFinite T
    obtain ⟨t0, ht0⟩ := hTne
    have hj : ∃ j, j ∉ T := by
      by_contra hc
      push Not at hc
      exact hTu (Set.eq_univ_of_forall hc)
    obtain ⟨j, hjT⟩ := hj
    -- `ρ² = ρ'² + |q − q'|²`, by Pythagoras
    have hqT : ∀ x ∈ Set.range (fun i : T => v i), ‖x - q‖ ^ 2 = ρ ^ 2 := by
      rintro _ ⟨t, rfl⟩; rw [← dist_eq_norm, hcirc.2 t]
    have hPy := (circ_of_isCircum h').pythag hqT ⟨_, ⟨⟨t0, ht0⟩, rfl⟩⟩
    have hρ'0 : 0 ≤ ρ' := by rw [← h'.2 ⟨t0, ht0⟩]; exact dist_nonneg
    have hρ0 : 0 ≤ ρ := by rw [← hcirc.2 i0]; exact dist_nonneg
    by_contra hle
    push Not at hle
    have hqq : ‖q - q'‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖q - q'‖]
    have hqq' : q = q' := by
      have : ‖q - q'‖ = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hqq
      exact sub_eq_zero.mp (norm_eq_zero.mp this)
    -- (e) for the subfamily `v|T`, at the site `v j`
    obtain ⟨-, -, -, qT, ρT, hcT, -, huT, -, -, hVT⟩ :=
      core X (fun i : T => v i) hX (hinj.comp Subtype.val_injective) (fun i => hvX i) o r hr
        (fun i => hd i)
    have e1 : q' = qT := huT q' ρ' h'
    have e2 : ρ' = ρT := by rw [← h'.2 ⟨t0, ht0⟩, ← hcT.2 ⟨t0, ht0⟩, e1]
    have hjr : v j ∉ Set.range (fun i : T => v i) := by
      rintro ⟨t, ht⟩
      exact hjT (by rw [← hinj ht]; exact t.2)
    have := hVT (v j) (hvX j) hjr
    rw [← e1, ← e2, ← hqq', hcirc.2 j] at this
    linarith
  · -- (e)
    intro q₁ ρ₁ h₁ z hz hzr
    obtain ⟨hq₁, hρ₁⟩ := hsame q₁ ρ₁ h₁
    rw [hq₁, hρ₁]
    exact hV z hz hzr

end D4Packing.VolumeBound
