/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.SliceKernel.Certificates.Family
import D4Packing.Capture.PairSumProduct

/-!
# The double sum over a code, regrouped by unions

The double sum of a kernel over the index sets of a code, regrouped by the union of the two sets
(`index_expansion`), as in the display of the proof of Proposition 5.7 (Section D.6):
`K(∅,∅) + Σ_a k₁(a) + Σ_{a<b} k₂(a,b) + Σ_{a<b<c} k₃(a,b,c) + Σ_{a<b<c<d} k₄(a,b,c,d)`, where `k_j`
is the sum of the kernel over the ordered pairs of sets of at most two points whose union is the
given `j` points (each pair listed in increasing order of index). The sums over increasing tuples
are `s2`, `s3`, `s4` of `D4Packing.Capture.Comb`.
-/

namespace D4Packing.SlicePolynomials
open Finset D4Packing.SliceKernel D4Packing.Capture.Comb

noncomputable section

variable {n : ℕ}

/-! ### The unions of one, two, three, four points -/

/-- One point: `K(∅,{x}) + K({x},∅) + K({x},{x})`. -/
def k1p (K : Sub2 → Sub2 → ℝ) (x : R4) : ℝ :=
  K .empty (.single x) + K (.single x) .empty + K (.single x) (.single x)

/-- Two points `x, y` (the pair listed `x, y`). -/
def k2p (K : Sub2 → Sub2 → ℝ) (x y : R4) : ℝ :=
  K .empty (.pair x y) + K (.pair x y) .empty + K (.single x) (.single y)
    + K (.single y) (.single x)
    + K (.single x) (.pair x y) + K (.single y) (.pair x y) + K (.pair x y) (.single x)
    + K (.pair x y) (.single y) + K (.pair x y) (.pair x y)

/-- Three points `x, y, z` (pairs listed in this order). -/
def k3p (K : Sub2 → Sub2 → ℝ) (x y z : R4) : ℝ :=
  K (.single x) (.pair y z) + K (.single y) (.pair x z) + K (.single z) (.pair x y)
    + K (.pair y z) (.single x) + K (.pair x z) (.single y) + K (.pair x y) (.single z)
    + K (.pair x y) (.pair x z) + K (.pair x z) (.pair x y) + K (.pair x y) (.pair y z)
    + K (.pair y z) (.pair x y) + K (.pair x z) (.pair y z) + K (.pair y z) (.pair x z)

/-- Four points `x, y, z, w` (pairs listed in this order). -/
def k4p (K : Sub2 → Sub2 → ℝ) (x y z w : R4) : ℝ :=
  K (.pair x y) (.pair z w) + K (.pair z w) (.pair x y) + K (.pair x z) (.pair y w)
    + K (.pair y w) (.pair x z) + K (.pair x w) (.pair y z) + K (.pair y z) (.pair x w)

/-! ### Splitting sums by order type -/

theorem split2 (u : Fin n → Fin n → ℝ) :
    ∑ a, ∑ b, u a b = ∑ a, u a a + s2 (fun a b => u a b + u b a) := by
  have pw : ∀ a b : Fin n, u a b = (if a < b then u a b else 0) + (if b = a then u a b else 0) +
      (if b < a then u a b else 0) := by
    intro a b
    rcases lt_trichotomy a b with h | h | h
    · simp [h, h.ne', not_lt.mpr h.le]
    · subst h; simp
    · simp [h, h.ne, not_lt.mpr h.le]
  have e3 : (∑ a, ∑ b, if b < a then u a b else (0 : ℝ)) = s2 (fun a b => u b a) := by
    rw [Finset.sum_comm]; rfl
  rw [s2_add]
  calc ∑ a, ∑ b, u a b = ∑ a, ∑ b, ((if a < b then u a b else 0) + (if b = a then u a b else 0) +
        (if b < a then u a b else 0)) := by simp only [← pw]
    _ = s2 u + ∑ a, u a a + s2 (fun a b => u b a) := by
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, e3]; rfl
    _ = _ := by ring

/-- The pointwise split of `b < c` against a third index `a`. -/
theorem pw3 (G : Fin n → Fin n → Fin n → ℝ) (a b c : Fin n) :
    (if b < c then G a b c else 0) =
      (if a = b ∧ b < c then G a b c else 0) + (if a = c ∧ b < c then G a b c else 0) +
      (if a < b ∧ b < c then G a b c else 0) + (if b < a ∧ a < c then G a b c else 0) +
      (if b < c ∧ c < a then G a b c else 0) := by
  simp only [Fin.lt_def, Fin.ext_iff]
  by_cases hA : b.val < c.val
  · rcases lt_trichotomy a.val b.val with h1 | h1 | h1 <;>
    rcases lt_trichotomy a.val c.val with h2 | h2 | h2 <;>
    first | omega | simp (disch := omega) only [ite_eq_left, ite_eq_right, add_zero, zero_add]
  · simp (disch := omega) only [ite_eq_right, add_zero]

/-- `Σ_a Σ_{b<c} G a b c` split by the position of `a`. -/
theorem split3 (G : Fin n → Fin n → Fin n → ℝ) :
    ∑ a, ∑ b, ∑ c, (if b < c then G a b c else 0)
      = s2 (fun b c => G b b c + G c b c) + s3 (fun a b c => G a b c + G b a c + G c a b) := by
  simp only [pw3 G, Finset.sum_add_distrib]
  have q1 : (∑ a, ∑ b, ∑ c, if a = b ∧ b < c then G a b c else 0) = s2 (fun b c => G b b c) := by
    rw [c3_12, c3_23]; simp only [collapse]; rfl
  have q2 : (∑ a, ∑ b, ∑ c, if a = c ∧ b < c then G a b c else 0) = s2 (fun b c => G c b c) := by
    rw [c3_12, c3_23]; simp only [collapse]; rfl
  have q3 : (∑ a, ∑ b, ∑ c, if a < b ∧ b < c then G a b c else 0) = s3 G := rfl
  have q4 : (∑ a, ∑ b, ∑ c, if b < a ∧ a < c then G a b c else 0) = s3 (fun a b c => G b a c) := by
    rw [c3_12]; rfl
  have q5 : (∑ a, ∑ b, ∑ c, if b < c ∧ c < a then G a b c else 0) = s3 (fun a b c => G c a b) := by
    rw [c3_12, c3_23]; rfl
  rw [q1, q2, q3, q4, q5, s2_add, s3_add, s3_add]
  ring

/-- The pointwise split of `a < b ∧ c < d` into its thirteen order types (`pw4` for a general
summand). -/
theorem pw4g (G : Fin n → Fin n → Fin n → Fin n → ℝ) (a b c d : Fin n) :
    (if a < b ∧ c < d then G a b c d else 0) =
      (if d = b ∧ c = a ∧ a < b then G a b c d else 0) +
      (if c = a ∧ a < b ∧ b < d then G a b c d else 0) +
      (if c = a ∧ a < d ∧ d < b then G a b c d else 0) +
      (if c = b ∧ a < b ∧ b < d then G a b c d else 0) +
      (if d = a ∧ c < a ∧ a < b then G a b c d else 0) +
      (if d = b ∧ a < c ∧ c < b then G a b c d else 0) +
      (if d = b ∧ c < a ∧ a < b then G a b c d else 0) +
      (if a < b ∧ b < c ∧ c < d then G a b c d else 0) +
      (if c < d ∧ d < a ∧ a < b then G a b c d else 0) +
      (if a < c ∧ c < b ∧ b < d then G a b c d else 0) +
      (if c < a ∧ a < d ∧ d < b then G a b c d else 0) +
      (if a < c ∧ c < d ∧ d < b then G a b c d else 0) +
      (if c < a ∧ a < b ∧ b < d then G a b c d else 0) :=
  pw4 a b c d (G a b c d)

/-- `Σ_{a<b} Σ_{c<d} G a b c d` split by how the two pairs meet. -/
theorem split4 (G : Fin n → Fin n → Fin n → Fin n → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, (if a < b ∧ c < d then G a b c d else 0)
      = s2 (fun a b => G a b a b)
        + s3 (fun i j k => G i j i k + G i k i j + G i j j k + G j k i j + G i k j k + G j k i k)
        + s4 (fun i j k l =>
            G i j k l + G k l i j + G i k j l + G j l i k + G i l j k + G j k i l) := by
  simp only [pw4g G, Finset.sum_add_distrib]
  have hD : (∑ a, ∑ b, ∑ c, ∑ d, if d = b ∧ c = a ∧ a < b then G a b c d else 0) =
      s2 (fun a b => G a b a b) := by
    simp only [collapse]; rfl
  have hJ1 : (∑ a, ∑ b, ∑ c, ∑ d, if c = a ∧ a < b ∧ b < d then G a b c d else 0) =
      s3 (fun i j k => G i j i k) := by
    rw [c4_34]; simp only [collapse]; rfl
  have hJ1' : (∑ a, ∑ b, ∑ c, ∑ d, if c = a ∧ a < d ∧ d < b then G a b c d else 0) =
      s3 (fun i j k => G i k i j) := by
    rw [c4_34]; simp only [collapse]; rw [c3_23]; rfl
  have hJ2 : (∑ a, ∑ b, ∑ c, ∑ d, if c = b ∧ a < b ∧ b < d then G a b c d else 0) =
      s3 (fun i j k => G i j j k) := by
    rw [c4_34]; simp only [collapse]; rfl
  have hJ2' : (∑ a, ∑ b, ∑ c, ∑ d, if d = a ∧ c < a ∧ a < b then G a b c d else 0) =
      s3 (fun i j k => G j k i j) := by
    simp only [collapse]; rw [c3_23, c3_12]; rfl
  have hJ3 : (∑ a, ∑ b, ∑ c, ∑ d, if d = b ∧ a < c ∧ c < b then G a b c d else 0) =
      s3 (fun i j k => G i k j k) := by
    simp only [collapse]; rw [c3_23]; rfl
  have hJ3' : (∑ a, ∑ b, ∑ c, ∑ d, if d = b ∧ c < a ∧ a < b then G a b c d else 0) =
      s3 (fun i j k => G j k i k) := by
    simp only [collapse]; rw [c3_23, c3_12]; rfl
  have hQ1 : (∑ a, ∑ b, ∑ c, ∑ d, if a < b ∧ b < c ∧ c < d then G a b c d else 0) =
      s4 (fun i j k l => G i j k l) := rfl
  have hQ1' : (∑ a, ∑ b, ∑ c, ∑ d, if c < d ∧ d < a ∧ a < b then G a b c d else 0) =
      s4 (fun i j k l => G k l i j) := by
    rw [c4_23, c4_12, c4_34, c4_23]; rfl
  have hQ2 : (∑ a, ∑ b, ∑ c, ∑ d, if a < c ∧ c < b ∧ b < d then G a b c d else 0) =
      s4 (fun i j k l => G i k j l) := by
    rw [c4_23]; rfl
  have hQ2' : (∑ a, ∑ b, ∑ c, ∑ d, if c < a ∧ a < d ∧ d < b then G a b c d else 0) =
      s4 (fun i j k l => G j l i k) := by
    rw [c4_23, c4_12, c4_34]; rfl
  have hQ3 : (∑ a, ∑ b, ∑ c, ∑ d, if a < c ∧ c < d ∧ d < b then G a b c d else 0) =
      s4 (fun i j k l => G i l j k) := by
    rw [c4_23, c4_34]; rfl
  have hQ3' : (∑ a, ∑ b, ∑ c, ∑ d, if c < a ∧ a < b ∧ b < d then G a b c d else 0) =
      s4 (fun i j k l => G j k i l) := by
    rw [c4_23, c4_12]; rfl
  rw [hD, hJ1, hJ1', hJ2, hJ2', hJ3, hJ3', hQ1, hQ1', hQ2, hQ2', hQ3, hQ3']
  simp only [s3_add, s4_add]
  ring

/-! ### The expansion -/

theorem sum_w (f : Idx n → Idx n → ℝ) :
    ∑ i, ∑ i', wIdx i * wIdx i' * f i i' =
      f (.inl ()) (.inl ()) + ∑ a, f (.inl ()) (.inr (.inl a))
      + ∑ a, ∑ b, (if a < b then f (.inl ()) (.inr (.inr (a, b))) else 0)
      + ∑ a, f (.inr (.inl a)) (.inl ()) + ∑ a, ∑ a', f (.inr (.inl a)) (.inr (.inl a'))
      + ∑ a, ∑ b, ∑ c, (if b < c then f (.inr (.inl a)) (.inr (.inr (b, c))) else 0)
      + ∑ a, ∑ b, (if a < b then f (.inr (.inr (a, b))) (.inl ()) else 0)
      + ∑ a, ∑ b, ∑ c, (if a < b then f (.inr (.inr (a, b))) (.inr (.inl c)) else 0)
      + ∑ a, ∑ b, ∑ c, ∑ d, (if a < b ∧ c < d then
          f (.inr (.inr (a, b))) (.inr (.inr (c, d))) else 0) := by
  simp only [sum_Idx, wIdx, Finset.sum_add_distrib, ite_mul, mul_ite, one_mul, mul_one, zero_mul,
    mul_zero]
  have h4 : ∀ a b c d : Fin n,
      (if c < d then (if a < b then f (.inr (.inr (a, b))) (.inr (.inr (c, d))) else 0) else 0)
        = (if a < b ∧ c < d then f (.inr (.inr (a, b))) (.inr (.inr (c, d))) else 0) := by
    intro a b c d
    by_cases h1 : a < b <;> by_cases h2 : c < d <;> simp [h1, h2]
  simp only [h4]
  ring

/-- The double sum over the index sets of a code, regrouped by unions. -/
theorem index_expansion (K : Sub2 → Sub2 → ℝ) (W : Fin n → R4) :
    ∑ i, ∑ i', wIdx i * wIdx i' * K (setIdx W i) (setIdx W i')
      = K .empty .empty + ∑ a, k1p K (W a) + s2 (fun a b => k2p K (W a) (W b))
        + s3 (fun a b c => k3p K (W a) (W b) (W c)) + s4 (fun a b c d =>
            k4p K (W a) (W b) (W c) (W d)) := by
  rw [sum_w (fun i i' => K (setIdx W i) (setIdx W i'))]
  simp only [setIdx]
  rw [split2 (fun a a' => K (.single (W a)) (.single (W a'))),
    split3 (fun a b c => K (.single (W a)) (.pair (W b) (W c))),
    split4 (fun a b c d => K (.pair (W a) (W b)) (.pair (W c) (W d)))]
  have h8 : (∑ a, ∑ b, ∑ c, (if a < b then K (.pair (W a) (W b)) (.single (W c)) else 0))
      = s2 (fun a b => K (.pair (W a) (W b)) (.single (W a))
          + K (.pair (W a) (W b)) (.single (W b)))
        + s3 (fun a b c => K (.pair (W b) (W c)) (.single (W a))
            + K (.pair (W a) (W c)) (.single (W b))
            + K (.pair (W a) (W b)) (.single (W c))) := by
    rw [c3_23, c3_12]
    exact split3 (fun c a b => K (.pair (W a) (W b)) (.single (W c)))
  rw [h8]
  have e2 : ∀ u : Fin n → Fin n → ℝ, (∑ a, ∑ b, if a < b then u a b else 0) = s2 u := fun _ => rfl
  rw [e2 (fun a b => K .empty (.pair (W a) (W b))), e2 (fun a b => K (.pair (W a) (W b)) .empty)]
  simp only [k1p, k2p, k3p, k4p, s2_add, s3_add, s4_add, Finset.sum_add_distrib]
  ring

end

end D4Packing.SlicePolynomials
