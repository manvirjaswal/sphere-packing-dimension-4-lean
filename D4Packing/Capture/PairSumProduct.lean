/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Capture.Comb

/-!
# The product of two pair sums

`(Σ_{a<b} u_ab)(Σ_{c<d} v_cd)` splits by how the edges `{a,b}`, `{c,d}` meet: equal (pairs), sharing
one point (the six ordered pairs of distinct edges of a triple), disjoint (the six ordered pairs of
opposite edges of a quadruple). Used twice in the level-two summation: for `𝓕²` (`u = v = h`) and
for the column `Ω` (`u = p̃`, `v = ⟨·,·⟩`).
-/

open Finset

namespace D4Packing.Capture
namespace Comb

variable {n : ℕ}

/-- The pointwise split of the condition `a < b ∧ c < d` into its thirteen order types. -/
lemma pw4 (a b c d : Fin n) (X : ℝ) :
    (if a < b ∧ c < d then X else 0) =
      (if d = b ∧ c = a ∧ a < b then X else 0) +
      (if c = a ∧ a < b ∧ b < d then X else 0) + (if c = a ∧ a < d ∧ d < b then X else 0) +
      (if c = b ∧ a < b ∧ b < d then X else 0) + (if d = a ∧ c < a ∧ a < b then X else 0) +
      (if d = b ∧ a < c ∧ c < b then X else 0) + (if d = b ∧ c < a ∧ a < b then X else 0) +
      (if a < b ∧ b < c ∧ c < d then X else 0) + (if c < d ∧ d < a ∧ a < b then X else 0) +
      (if a < c ∧ c < b ∧ b < d then X else 0) + (if c < a ∧ a < d ∧ d < b then X else 0) +
      (if a < c ∧ c < d ∧ d < b then X else 0) + (if c < a ∧ a < b ∧ b < d then X else 0) := by
  simp only [Fin.lt_def, Fin.ext_iff]
  by_cases hA : a.val < b.val ∧ c.val < d.val
  · rcases lt_trichotomy a.val c.val with h1 | h1 | h1 <;>
    rcases lt_trichotomy b.val d.val with h2 | h2 | h2 <;>
    rcases lt_trichotomy b.val c.val with h3 | h3 | h3 <;>
    rcases lt_trichotomy a.val d.val with h4 | h4 | h4 <;>
    first | omega | simp (disch := omega) only [if_pos, if_neg, add_zero, zero_add]
  · simp (disch := omega) only [if_neg, add_zero]

lemma pD (u v : Fin n → Fin n → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, if d = b ∧ c = a ∧ a < b then u a b * v c d else 0) =
      s2 (fun a b => u a b * v a b) := by
  simp only [collapse]; rfl

lemma pJ1 (u v : Fin n → Fin n → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, if c = a ∧ a < b ∧ b < d then u a b * v c d else 0) =
      s3 (fun i j k => u i j * v i k) := by
  rw [c4_34]; simp only [collapse]; rfl

lemma pJ1' (u v : Fin n → Fin n → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, if c = a ∧ a < d ∧ d < b then u a b * v c d else 0) =
      s3 (fun i j k => u i k * v i j) := by
  rw [c4_34]; simp only [collapse]; rw [c3_23]; rfl

lemma pJ2 (u v : Fin n → Fin n → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, if c = b ∧ a < b ∧ b < d then u a b * v c d else 0) =
      s3 (fun i j k => u i j * v j k) := by
  rw [c4_34]; simp only [collapse]; rfl

lemma pJ2' (u v : Fin n → Fin n → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, if d = a ∧ c < a ∧ a < b then u a b * v c d else 0) =
      s3 (fun i j k => u j k * v i j) := by
  simp only [collapse]; rw [c3_23, c3_12]; rfl

lemma pJ3 (u v : Fin n → Fin n → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, if d = b ∧ a < c ∧ c < b then u a b * v c d else 0) =
      s3 (fun i j k => u i k * v j k) := by
  simp only [collapse]; rw [c3_23]; rfl

lemma pJ3' (u v : Fin n → Fin n → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, if d = b ∧ c < a ∧ a < b then u a b * v c d else 0) =
      s3 (fun i j k => u j k * v i k) := by
  simp only [collapse]; rw [c3_23, c3_12]; rfl

lemma pQ1 (u v : Fin n → Fin n → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, if a < b ∧ b < c ∧ c < d then u a b * v c d else 0) =
      s4 (fun i j k l => u i j * v k l) := rfl

lemma pQ1' (u v : Fin n → Fin n → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, if c < d ∧ d < a ∧ a < b then u a b * v c d else 0) =
      s4 (fun i j k l => u k l * v i j) := by
  rw [c4_23, c4_12, c4_34, c4_23]; rfl

lemma pQ2 (u v : Fin n → Fin n → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, if a < c ∧ c < b ∧ b < d then u a b * v c d else 0) =
      s4 (fun i j k l => u i k * v j l) := by
  rw [c4_23]; rfl

lemma pQ2' (u v : Fin n → Fin n → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, if c < a ∧ a < d ∧ d < b then u a b * v c d else 0) =
      s4 (fun i j k l => u j l * v i k) := by
  rw [c4_23, c4_12, c4_34]; rfl

lemma pQ3 (u v : Fin n → Fin n → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, if a < c ∧ c < d ∧ d < b then u a b * v c d else 0) =
      s4 (fun i j k l => u i l * v j k) := by
  rw [c4_23, c4_34]; rfl

lemma pQ3' (u v : Fin n → Fin n → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, if c < a ∧ a < b ∧ b < d then u a b * v c d else 0) =
      s4 (fun i j k l => u j k * v i l) := by
  rw [c4_23, c4_12]; rfl

/-- **The product of two pair sums.** -/
theorem s2_mul_s2 (u v : Fin n → Fin n → ℝ) :
    s2 u * s2 v = s2 (fun a b => u a b * v a b)
      + s3 (fun i j k => u i j * v i k + u i k * v i j + u i j * v j k + u j k * v i j
          + u i k * v j k + u j k * v i k)
      + s4 (fun i j k l => u i j * v k l + u k l * v i j + u i k * v j l + u j l * v i k
          + u i l * v j k + u j k * v i l) := by
  have h0 : s2 u * s2 v = ∑ a, ∑ b, ∑ c, ∑ d, if a < b ∧ c < d then u a b * v c d else 0 := by
    unfold s2
    simp only [Finset.sum_mul_sum]
    rw [c4_23]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    by_cases h1 : a < b <;> by_cases h2 : c < d <;>
      simp only [h1, h2, and_self, and_false, false_and, if_true, if_false, ite_true, ite_false,
        mul_zero, zero_mul]
  rw [h0]
  simp only [pw4 _ _ _ _ (u _ _ * v _ _), Finset.sum_add_distrib]
  rw [pD, pJ1, pJ1', pJ2, pJ2', pJ3, pJ3', pQ1, pQ1', pQ2, pQ2', pQ3, pQ3']
  rw [s3_add, s3_add, s3_add, s3_add, s3_add, s4_add, s4_add, s4_add, s4_add, s4_add]
  ring

end Comb
end D4Packing.Capture
