/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Capture.Residuals

/-!
# Sums of squares are nonnegative when their blocks pass the test of positive definiteness

`symMat B n` is the symmetric `n × n` integer matrix stored in `B` by the rows of its upper
triangle. If it passes `DomTest` (an integer lower-triangular `U` with nonzero diagonal such that
`U M Uᵀ` is strictly diagonally dominant), every `sosQ B v` with `v` of length `n` is `≥ 0`, so a
`sosVal` with nonnegative weights is `≥ 0`.
-/

namespace D4Packing.Capture.Files

open SA Matrix

lemma ofRat_real (q : ℚ) : (ofRat q : ℝ) = (q : ℝ) := rfl

/-- A stored block as a rational symmetric matrix of size `n`. -/
def symMat (B : Array (Array Int)) (n : Nat) : Matrix (Fin n) (Fin n) ℚ :=
    fun i j => (symEntry B i j : ℚ)

lemma symEntry_comm (B : Array (Array Int)) (i j : Nat) : symEntry B i j = symEntry B j i := by
  unfold symEntry
  rcases lt_trichotomy i j with h | h | h
  · simp [h.le, not_le.mpr h]
  · subst h; rfl
  · simp [h.le, not_le.mpr h]

lemma symMat_symm (B : Array (Array Int)) (n : Nat) (i j : Fin n) :
    symMat B n i j = symMat B n j i := by
  unfold symMat; rw [symEntry_comm]

/-- The test of positive definiteness of a stored block of size `n`. -/
def BlockPD (B : Array (Array Int)) (n : Nat) : Prop := DomTest (symMat B n)

lemma foldl_add_range (f : Nat → ℝ) (a : ℝ) : ∀ n,
    (List.range n).foldl (fun s i => s + f i) a = a + ∑ i ∈ Finset.range n, f i
  | 0 => by simp
  | n + 1 => by
      rw [List.range_succ, List.foldl_append, foldl_add_range f a n, Finset.sum_range_succ]
      simp [add_assoc]

lemma sosQ_real (B : Array (Array Int)) (v : List ℝ) :
    sosQ B v = ∑ i ∈ Finset.range v.length, ∑ j ∈ Finset.range v.length,
      v.getD i 0 * (symEntry B i j : ℝ) * v.getD j 0 := by
  unfold sosQ
  simp only [List.size_toArray]
  have hg : ∀ i, v.toArray.getD i (ofRat 0 : ℝ) = v.getD i 0 := by
    intro i
    simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray,
      List.getD_eq_getElem?_getD, ofRat_real,
      Rat.cast_zero]
  simp only [hg]
  have inner : ∀ (s : ℝ) (i : Nat), (List.range v.length).foldl (fun s2 j =>
      s2 + v.getD i 0 * ofRat (symEntry B i j : ℚ) * v.getD j 0) s =
      s + ∑ j ∈ Finset.range v.length, v.getD i 0 * (symEntry B i j : ℝ) * v.getD j 0 := by
    intro s i
    rw [foldl_add_range (fun j => v.getD i 0 * ofRat (symEntry B i j : ℚ) * v.getD j 0)]
    rfl
  simp only [inner]
  rw [foldl_add_range
      (fun i => ∑ j ∈ Finset.range v.length, v.getD i 0 * (symEntry B i j : ℝ) * v.getD j 0)]
  rw [ofRat_real, Rat.cast_zero, zero_add]

lemma sosQ_nonneg (B : Array (Array Int)) (v : List ℝ) (h : BlockPD B v.length) : 0 ≤ sosQ B v := by
  have hpd := posDef_of_domTest (symMat B v.length) (symMat_symm B v.length) h
  have hq :=
      (posSemidef_iff_dotProduct_mulVec.mp hpd.posSemidef).2 (fun i : Fin v.length => v.getD i 0)
  rw [quad_eq_dot] at hq
  rw [sosQ_real]
  simp only [Matrix.map_apply, symMat] at hq
  rw [Finset.sum_range
      (fun i => ∑ j ∈ Finset.range v.length, v.getD i 0 * (symEntry B i j : ℝ) * v.getD j 0)]
  simp only [Finset.sum_range (fun j => v.getD _ 0 * (symEntry B _ j : ℝ) * v.getD j 0)]
  push_cast at hq
  exact hq

lemma foldl_nonneg {γ : Type*} (f : γ → ℝ) (l : List γ) (hf : ∀ x ∈ l, 0 ≤ f x) :
    ∀ a : ℝ, 0 ≤ a → 0 ≤ l.foldl (fun acc x => acc + f x) a := by
  induction l with
  | nil => intro a ha; exact ha
  | cons x l ih =>
      intro a ha
      simp only [List.foldl_cons]
      exact ih (fun y hy => hf y (List.mem_cons_of_mem _ hy)) _
        (add_nonneg ha (hf x (List.mem_cons_self)))

lemma den_pos (c : Cert) : 0 < c.den := by unfold Cert.den; positivity

lemma sosVal_nonneg (den : ℚ) (hden : 0 ≤ den) (B : Array (Array Int)) (parts : List (ℝ × List ℝ))
    (h : ∀ wv ∈ parts, 0 ≤ wv.1 ∧ BlockPD B wv.2.length) : 0 ≤ sosVal den B parts := by
  rw [sosVal_eq]
  refine mul_nonneg ?_ (by rw [ofRat_real]; exact_mod_cast hden)
  exact foldl_nonneg (fun wv : ℝ × List ℝ => wv.1 * sosQ B wv.2) parts
    (fun wv hwv => mul_nonneg (h wv hwv).1 (sosQ_nonneg B wv.2 (h wv hwv).2)) _
    (by rw [ofRat_real, Rat.cast_zero])

/-- The sum of squares of the multipliers of family `k` is `≥ 0` at a point `x` where every vector
has the length of its block, the block passes the test, and every weight is `≥ 0`. -/
lemma sosFam_nonneg (p : Prog) (c : Cert) (k : Nat) (x : List ℝ)
    (h : ∀ m ∈ p.mults, m.fam = k → ∀ wv ∈ m.parts,
      0 ≤ pev wv.1 x ∧ BlockPD (c.block m.name) wv.2.length) : 0 ≤ sosFam p c k x := by
  unfold sosFam
  refine foldl_nonneg _ _ (fun m hm => ?_) _ (by rw [ofRat_real, Rat.cast_zero])
  rw [List.mem_filter] at hm
  refine sosVal_nonneg _ (den_pos c).le _ _ (fun wv hwv => ?_)
  rw [List.mem_map] at hwv
  obtain ⟨wv', hwv', rfl⟩ := hwv
  have := h m hm.1 (by simpa using hm.2) wv' hwv'
  simpa using this

end D4Packing.Capture.Files
