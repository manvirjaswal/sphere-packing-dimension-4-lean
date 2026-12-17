/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs

/-!
# Counting over increasing tuples

Sums over the subsets of size 2, 3, 4 of `{0, …, n−1}`, each subset taken once in increasing order
(`s2`, `s3`, `s4`), and the counting identities that the summation of the level-two certificate
identities uses (Section D.6):
* `s3_pairs`: each pair lies in `n − 2` triples;
* `s4_triples`: each triple lies in `n − 3` quadruples;
* `s2_mul_s2`: the product of two pair sums splits into equal pairs, pairs of edges sharing a point
  (triples) and disjoint edges (quadruples).
-/

open Finset

namespace D4Packing.Capture
namespace Comb

variable {n : ℕ}

/-- `Σ_{a<b} u a b`. -/
def s2 (u : Fin n → Fin n → ℝ) : ℝ := ∑ a, ∑ b, if a < b then u a b else 0

/-- `Σ_{a<b<c} f a b c`. -/
def s3 (f : Fin n → Fin n → Fin n → ℝ) : ℝ :=
  ∑ a, ∑ b, ∑ c, if a < b ∧ b < c then f a b c else 0

/-- `Σ_{a<b<c<d} f a b c d`. -/
def s4 (f : Fin n → Fin n → Fin n → Fin n → ℝ) : ℝ :=
  ∑ a, ∑ b, ∑ c, ∑ d, if a < b ∧ b < c ∧ c < d then f a b c d else 0

/-! ### Reordering nested sums -/

lemma c3_12 (f : Fin n → Fin n → Fin n → ℝ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ a, ∑ c, f a b c := Finset.sum_comm

lemma c3_23 (f : Fin n → Fin n → Fin n → ℝ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ a, ∑ c, ∑ b, f a b c :=
  Finset.sum_congr rfl fun _ _ => Finset.sum_comm

lemma c4_12 (f : Fin n → Fin n → Fin n → Fin n → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ b, ∑ a, ∑ c, ∑ d, f a b c d := Finset.sum_comm

lemma c4_23 (f : Fin n → Fin n → Fin n → Fin n → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d :=
  Finset.sum_congr rfl fun _ _ => Finset.sum_comm

lemma c4_34 (f : Fin n → Fin n → Fin n → Fin n → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ a, ∑ b, ∑ d, ∑ c, f a b c d :=
  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Summing out an index fixed by an equality. -/
lemma collapse (a : Fin n) (P : Prop) [Decidable P] (F : Fin n → ℝ) :
    ∑ c, (if c = a ∧ P then F c else 0) = if P then F a else 0 := by
  by_cases hP : P <;> simp [hP]

/-- The number of `c` different from two different `a`, `b`. -/
lemma count_ne2 (a b : Fin n) (hab : a ≠ b) :
    ∑ c : Fin n, (if c ≠ a ∧ c ≠ b then (1 : ℝ) else 0) = n - 2 := by
  have h : ∀ c : Fin n, (if c ≠ a ∧ c ≠ b then (1 : ℝ) else 0) =
      1 - (if c = a then 1 else 0) - (if c = b then 1 else 0) := by
    intro c
    by_cases h1 : c = a <;> by_cases h2 : c = b <;> simp_all
  simp only [h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, nsmul_eq_mul, mul_one]
  ring

/-- The number of `d` different from three different `a`, `b`, `c`. -/
lemma count_ne3 (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∑ d : Fin n, (if d ≠ a ∧ d ≠ b ∧ d ≠ c then (1 : ℝ) else 0) = n - 3 := by
  have h : ∀ d : Fin n, (if d ≠ a ∧ d ≠ b ∧ d ≠ c then (1 : ℝ) else 0) =
      1 - (if d = a then 1 else 0) - (if d = b then 1 else 0) - (if d = c then 1 else 0) := by
    intro d
    by_cases h1 : d = a <;> by_cases h2 : d = b <;> by_cases h3 : d = c <;> simp_all
  simp only [h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, nsmul_eq_mul, mul_one]
  ring

/-! ### Linearity and monotonicity -/

lemma s2_congr {u v : Fin n → Fin n → ℝ} (h : ∀ a b, a < b → u a b = v a b) : s2 u = s2 v := by
  unfold s2
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs with hab
  · exact h a b hab
  · rfl

lemma s3_congr {f g : Fin n → Fin n → Fin n → ℝ} (h : ∀ a b c, a < b → b < c → f a b c = g a b c) :
    s3 f = s3 g := by
  unfold s3
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  split_ifs with h1
  · exact h a b c h1.1 h1.2
  · rfl

lemma s4_congr {f g : Fin n → Fin n → Fin n → Fin n → ℝ}
    (h : ∀ a b c d, a < b → b < c → c < d → f a b c d = g a b c d) : s4 f = s4 g := by
  unfold s4
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  split_ifs with h1
  · exact h a b c d h1.1 h1.2.1 h1.2.2
  · rfl

lemma s2_add (u v : Fin n → Fin n → ℝ) : s2 (fun a b => u a b + v a b) = s2 u + s2 v := by
  unfold s2
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> ring

lemma s3_add (f g : Fin n → Fin n → Fin n → ℝ) :
    s3 (fun a b c => f a b c + g a b c) = s3 f + s3 g := by
  unfold s3
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  split_ifs <;> ring

lemma s4_add (f g : Fin n → Fin n → Fin n → Fin n → ℝ) :
    s4 (fun a b c d => f a b c d + g a b c d) = s4 f + s4 g := by
  unfold s4
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  split_ifs <;> ring

lemma s2_smul (k : ℝ) (u : Fin n → Fin n → ℝ) : s2 (fun a b => k * u a b) = k * s2 u := by
  unfold s2
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> ring

lemma s3_smul (k : ℝ) (f : Fin n → Fin n → Fin n → ℝ) :
    s3 (fun a b c => k * f a b c) = k * s3 f := by
  unfold s3
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  split_ifs <;> ring

lemma s4_smul (k : ℝ) (f : Fin n → Fin n → Fin n → Fin n → ℝ) :
    s4 (fun a b c d => k * f a b c d) = k * s4 f := by
  unfold s4
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  split_ifs <;> ring

lemma s2_mono {u v : Fin n → Fin n → ℝ} (h : ∀ a b, a < b → u a b ≤ v a b) : s2 u ≤ s2 v := by
  unfold s2
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  split_ifs with hab
  · exact h a b hab
  · exact le_rfl

lemma s3_mono {f g : Fin n → Fin n → Fin n → ℝ} (h : ∀ a b c, a < b → b < c → f a b c ≤ g a b c) :
    s3 f ≤ s3 g := by
  unfold s3
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
    Finset.sum_le_sum fun c _ => ?_
  split_ifs with h1
  · exact h a b c h1.1 h1.2
  · exact le_rfl

lemma s4_mono {f g : Fin n → Fin n → Fin n → Fin n → ℝ}
    (h : ∀ a b c d, a < b → b < c → c < d → f a b c d ≤ g a b c d) : s4 f ≤ s4 g := by
  unfold s4
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
    Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun d _ => ?_
  split_ifs with h1
  · exact h a b c d h1.1 h1.2.1 h1.2.2
  · exact le_rfl

/-! ### Each pair lies in `n − 2` triples -/

/-- `Σ_{i<j<k} (g_ij + g_ik + g_jk) = (n − 2) Σ_{a<b} g_ab`. -/
theorem s3_pairs (g : Fin n → Fin n → ℝ) :
    s3 (fun i j k => g i j + g i k + g j k) = (n - 2) * s2 g := by
  rw [s3_add, s3_add]
  have e2 : s3 (fun i _ k => g i k) = ∑ a, ∑ b, ∑ c, if a < c ∧ c < b then g a b else 0 := by
    unfold s3; exact c3_23 _
  have e3 : s3 (fun _ j k => g j k) = ∑ a, ∑ b, ∑ c, if c < a ∧ a < b then g a b else 0 := by
    unfold s3; rw [c3_12, c3_23]
  have e1 : s3 (fun i j _ => g i j) = ∑ a, ∑ b, ∑ c, if a < b ∧ b < c then g a b else 0 := rfl
  rw [e1, e2, e3]
  simp only [← Finset.sum_add_distrib]
  have pw : ∀ a b c : Fin n,
      ((if a < b ∧ b < c then g a b else 0) + (if a < c ∧ c < b then g a b else 0) +
      (if c < a ∧ a < b then g a b else 0)) =
      (if a < b then g a b else 0) * (if c ≠ a ∧ c ≠ b then 1 else 0) := by
    intro a b c
    simp only [Fin.lt_def, ne_eq, Fin.ext_iff]
    split_ifs <;> first | omega | ring
  simp only [pw, ← Finset.mul_sum]
  unfold s2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hab : a < b
  · rw [ite_eq_left hab, count_ne2 a b (ne_of_lt hab)]; ring
  · rw [ite_eq_right hab]; ring

/-! ### Each triple lies in `n − 3` quadruples -/

/-- `Σ_{i<j<k<l} (H_ijk + H_ijl + H_ikl + H_jkl) = (n − 3) Σ_{a<b<c} H_abc`. -/
theorem s4_triples (H : Fin n → Fin n → Fin n → ℝ) :
    s4 (fun i j k l => H i j k + H i j l + H i k l + H j k l) = (n - 3) * s3 H := by
  rw [s4_add, s4_add, s4_add]
  have e1 : s4 (fun i j k _ => H i j k) =
      ∑ a, ∑ b, ∑ c, ∑ d, if a < b ∧ b < c ∧ c < d then H a b c else 0 := rfl
  have e2 : s4 (fun i j _ l => H i j l) =
      ∑ a, ∑ b, ∑ c, ∑ d, if a < b ∧ b < d ∧ d < c then H a b c else 0 := by
    unfold s4; exact c4_34 _
  have e3 : s4 (fun i _ k l => H i k l) =
      ∑ a, ∑ b, ∑ c, ∑ d, if a < d ∧ d < b ∧ b < c then H a b c else 0 := by
    unfold s4; rw [c4_23, c4_34]
  have e4 : s4 (fun _ j k l => H j k l) =
      ∑ a, ∑ b, ∑ c, ∑ d, if d < a ∧ a < b ∧ b < c then H a b c else 0 := by
    unfold s4; rw [c4_12, c4_23, c4_34]
  rw [e1, e2, e3, e4]
  simp only [← Finset.sum_add_distrib]
  have pw : ∀ a b c d : Fin n,
      ((if a < b ∧ b < c ∧ c < d then H a b c else 0) +
        (if a < b ∧ b < d ∧ d < c then H a b c else 0) +
        (if a < d ∧ d < b ∧ b < c then H a b c else 0) +
            (if d < a ∧ a < b ∧ b < c then H a b c else 0)) =
      (if a < b ∧ b < c then H a b c else 0) * (if d ≠ a ∧ d ≠ b ∧ d ≠ c then 1 else 0) := by
    intro a b c d
    simp only [Fin.lt_def, ne_eq, Fin.ext_iff]
    split_ifs <;> first | omega | ring
  simp only [pw, ← Finset.mul_sum]
  unfold s3
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases h : a < b ∧ b < c
  · rw [ite_eq_left h, count_ne3 a b c (ne_of_lt h.1) (ne_of_lt (h.1.trans h.2)) (ne_of_lt h.2)]
    ring
  · rw [ite_eq_right h]; ring

end Comb
end D4Packing.Capture
