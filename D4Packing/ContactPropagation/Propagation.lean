/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Lattice.D4
import D4Packing.Rigidity.Roots

/-!
# Contact propagation

The step `R_y = R_x` of the proof of Corollary 1.3: if two centers `x, y` at distance 2 both have
frames as their sets `R_x`, `R_y` of contact displacements, then `R_x = R_y` (`propagate`). Unlike
the paper's proof, this uses no covolume comparison: every vector of `R_x` is obtained from
`y − x` and its neighbors at angle `π/3` by negation and by differences of norm 2, which stay in
the frame `R_y`. Here `R_0` is `shell` and `R_x` is `contacts X x`.
-/

noncomputable section

namespace D4Packing.ContactPropagation

open D4Packing.PackingBounds D4Packing.Rigidity

/-- The set `R_0` of the 24 vectors of norm `2` of `√2 D₄`. -/
def shell : Set E4 := {v ∈ D4set | ‖v‖ = 2}

/-- The doubled roots `2u_i`, the image of `R_0` under an orthogonal change of coordinates. -/
def doubled (i : Fin 24) : E4 := WithLp.toLp 2 (fun a => (U2 i a : ℝ))

/-- The set `R_x = {y − x : y ∈ X, |y − x| = 2}` of contact displacements at `x`. -/
def contacts (X : Set E4) (x : E4) : Set E4 := {v | x + v ∈ X ∧ ‖v‖ = 2}

/-- A frame (Section 7): a set `S R_0` with `S` orthogonal. -/
def IsFrame (R : Set E4) : Prop := ∃ T : E4 ≃ₗᵢ[ℝ] E4, R = T '' shell

private theorem shell_neg {v : E4} (hv : v ∈ shell) : -v ∈ shell := by
  unfold shell at *
  rw [D4set_eq] at *
  exact ⟨D4lat.neg_mem hv.1, (norm_neg _).trans hv.2⟩

theorem IsFrame.neg {R : Set E4} (h : IsFrame R) {v : E4} (hv : v ∈ R) :
    -v ∈ R := by
  obtain ⟨T, rfl⟩ := h
  obtain ⟨v, hv, rfl⟩ := hv
  exact ⟨-v, shell_neg hv, map_neg T _⟩

/-- A frame contains the differences of norm `2` of its vectors, as `√2 D₄` is closed under
differences. -/
private theorem IsFrame.sub {R : Set E4} (h : IsFrame R) {v w : E4}
    (hv : v ∈ R) (hw : w ∈ R) (hd : ‖v - w‖ = 2) : v - w ∈ R := by
  obtain ⟨T, rfl⟩ := h
  obtain ⟨v, hv, rfl⟩ := hv
  obtain ⟨w, hw, rfl⟩ := hw
  rw [← map_sub, T.norm_map] at hd
  refine ⟨v - w, ⟨?_, hd⟩, map_sub T _ _⟩
  have hv' := hv.1
  have hw' := hw.1
  rw [D4set_eq] at hv' hw' ⊢
  exact D4lat.sub_mem hv' hw'

/-- For every root `i`, each root `j` is `i`, `−i`, a neighbor of `i`, the opposite of a neighbor
of `i`, or `k − (k − j)` with `k` and `k − j` both neighbors of `i`. This replaces, in the proof
of Corollary 1.3, the fact that a root and its 8 neighbors generate the lattice. -/
private theorem neighbors_generate : ∀ i j : Fin 24,
    j = i ∨ j = negIdx i ∨ adjZ i j ∨ adjZ i (negIdx j) ∨
      ∃ k : Fin 24, adjZ i k ∧ adjZ j k ∧ adjZ i (Rigidity.sub k j) := by
  decide +kernel

private theorem doubled_neg (i : Fin 24) : doubled (negIdx i) = -doubled i := by
  ext a
  simp [doubled, U2_neg]

private theorem doubled_sub {i j : Fin 24} (h : adjZ i j) :
    doubled (Rigidity.sub j i) = doubled j - doubled i := by
  ext a
  simp [doubled, U2_sub i j h]

private theorem across {X : Set E4} {x y : E4} (hy : y ∈ X)
    (hd : dist x y = 2) : y - x ∈ contacts X x := by
  exact ⟨by simpa using hy, by rw [← dist_eq_norm, dist_comm, hd]⟩

private theorem propagate_subset {B : E4 ≃ₗᵢ[ℝ] E4} (hB : B '' shell = Set.range doubled)
    {X : Set E4} {x y : E4} (hx : x ∈ X) (hy : y ∈ X) (hd : dist x y = 2)
    (fx : IsFrame (contacts X x)) (fy : IsFrame (contacts X y)) :
    contacts X x ⊆ contacts X y := by
  obtain ⟨T, hT⟩ := fx
  let Q := B.symm.trans T
  let r (j : Fin 24) := Q (doubled j)
  have hr : contacts X x = Set.range r := by
    change contacts X x = Set.range (Q ∘ doubled)
    rw [Set.range_comp, ← hB, Set.image_image, hT]
    simp [Q]
  have mem (j : Fin 24) : r j ∈ contacts X x := hr.symm ▸ Set.mem_range_self j
  have neg (j : Fin 24) : r (negIdx j) = -r j := by
    unfold r
    rw [doubled_neg, map_neg]
  have dif {i j : Fin 24} (h : adjZ i j) : r (Rigidity.sub j i) = r j - r i := by
    unfold r
    rw [doubled_sub h, map_sub]
  have hp : y - x ∈ Set.range r := hr ▸ across hy hd
  obtain ⟨i, hi⟩ := hp
  have pole : r i ∈ contacts X y := by
    rw [hi, ← neg_sub x y]
    exact fy.neg (across hx (by rw [dist_comm, hd]))
  have neighbor (j : Fin 24) (h : adjZ i j) : r j ∈ contacts X y := by
    have diff : r j - r i ∈ contacts X y := by
      refine ⟨?_, by rw [← dif h]; exact (mem _).2⟩
      rw [hi, show y + (r j - (y - x)) = x + r j by abel]
      exact (mem j).1
    have he : r j - r i - -r i = r j := by abel
    exact he ▸ fy.sub diff (fy.neg pole) (by rw [he]; exact (mem j).2)
  intro v hv
  rw [hr] at hv
  obtain ⟨j, rfl⟩ := hv
  rcases neighbors_generate i j with h | h | h | h | ⟨k, hk, hj, hs⟩
  · exact h.symm ▸ pole
  · rw [h, neg]
    exact fy.neg pole
  · exact neighbor j h
  · have ht := fy.neg (neighbor _ h)
    rwa [neg, neg_neg] at ht
  · have he : r k - r (Rigidity.sub k j) = r j := by rw [dif hj]; abel
    exact he ▸ fy.sub (neighbor _ hk) (neighbor _ hs) (by rw [he]; exact (mem j).2)

/-- The step `R_y = R_x` of the proof of Corollary 1.3: two centers at distance `2` whose sets of
contact displacements are frames have the same contact displacements. -/
theorem propagate {B : E4 ≃ₗᵢ[ℝ] E4} (hB : B '' shell = Set.range doubled)
    {X : Set E4} {x y : E4} (hx : x ∈ X) (hy : y ∈ X) (hd : dist x y = 2)
    (fx : IsFrame (contacts X x)) (fy : IsFrame (contacts X y)) :
    contacts X x = contacts X y :=
  Set.Subset.antisymm (propagate_subset hB hx hy hd fx fy)
    (propagate_subset hB hy hx ((dist_comm y x).trans hd) fy fx)

end D4Packing.ContactPropagation
