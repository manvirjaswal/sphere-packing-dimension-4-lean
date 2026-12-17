/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Reduction.Basic
import D4Packing.Engine.Positivity

/-!
# Lemma 4.1 as the hypotheses `PosAHyp` and `PosBHyp`

`posA` and `posB` prove the forms of Lemma 4.1 (a) and (b) used in this folder from
`D4Packing.Engine.lem_positivity_a` and `D4Packing.Engine.lem_positivity_b`. Here `uᵗQv` is the
double sum `bil Q u v`, written `u ⬝ᵥ Q *ᵥ v` in `D4Packing.Engine` (`bil_eq`), and `U_k`, `Z_k`
and `H_k` are defined by the recurrences of Section 4.1, as are `D4Packing.TwoClass.Uk` and
`D4Packing.TwoClass.Hk` (`Uk_eq`, `Zk_eq`, `Hk_eq`, by induction). In `PosBHyp` the point `x_i`
of Lemma 4.1 (b) is any unit vector `r` and the other points are `x_j`, `j ∈ Fin n`; `posB`
applies `D4Packing.Engine.lem_positivity_b` to the `n + 1` points `r, x_1, …, x_n`, indexed by
`Option (Fin n)` with `r` at `none` and `e = 0`, and writes the sums over the other indices as
sums over `Fin n` (`sum_erase_none`).
-/

namespace D4Packing.Reduction

open Finset Matrix D4Packing.PackingBounds

theorem Uk_eq : ∀ (k : ℕ) (x : ℝ), Uk k x = D4Packing.TwoClass.Uk k x
  | 0, _ => by simp only [Uk, D4Packing.TwoClass.Uk]
  | 1, _ => by simp only [Uk, D4Packing.TwoClass.Uk]
  | k + 2, x => by simp only [Uk, D4Packing.TwoClass.Uk, Uk_eq (k + 1) x, Uk_eq k x]

theorem Zk_eq (k : ℕ) (x : ℝ) : Zk k x = D4Packing.Engine.Zk k x := by
  simp only [Zk, D4Packing.Engine.Zk, Uk_eq]

theorem Hk_eq : ∀ (k : ℕ) (x y z : ℝ), Hk k x y z = D4Packing.TwoClass.Hk k x y z
  | 0, _, _, _ => by simp only [Hk, D4Packing.TwoClass.Hk]
  | 1, _, _, _ => by simp only [Hk, D4Packing.TwoClass.Hk]
  | k + 2, x, y, z => by simp only [Hk, D4Packing.TwoClass.Hk, Hk_eq (k + 1) x y z, Hk_eq k x y z]

theorem bil_eq {α : Type*} [Fintype α] (Q : Matrix α α ℝ) (u v : α → ℝ) :
    bil Q u v = u ⬝ᵥ Q *ᵥ v := by
  simp only [bil, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

theorem sum_erase_none {α : Type*} [Fintype α] [DecidableEq (Option α)] (f : Option α → ℝ) :
    ∑ j ∈ (univ : Finset (Option α)).erase none, f j = ∑ j, f (some j) := by
  have h := Finset.add_sum_erase (univ : Finset (Option α)) f (Finset.mem_univ none)
  rw [Fintype.sum_option] at h
  linarith

/-- **Lemma 4.1 (a)**, first claim (`PosAHyp`), from `D4Packing.Engine.lem_positivity_a`. -/
theorem posA : PosAHyp := by
  intro ℓ Q hQ k hk n x p hx
  have h := D4Packing.Engine.lem_positivity_a x hx Q hQ p k hk
  have e : ∀ i j, bil Q (p i) (p j) * Zk k (inner ℝ (x i) (x j))
      = (p i ⬝ᵥ Q *ᵥ p j) * D4Packing.Engine.Zk k (inner ℝ (x i)
          (x j)) := fun i j => by rw [bil_eq, Zk_eq]
  simp only [e]
  exact h

/-- **Lemma 4.1 (b)** for `k ≥ 1` (`PosBHyp`), from `D4Packing.Engine.lem_positivity_b` applied to
the points `r, x_1, …, x_n`, with `r` as the point `x_i` of the lemma. -/
theorem posB : PosBHyp := by
  intro ℓ F hF k hk n r x q hr hx
  have hx' : ∀ o : Option (Fin n), ‖(fun o : Option (Fin n) => o.elim r x) o‖ = 1 := by
    intro o
    cases o with
    | none => exact hr
    | some j => exact hx j
  have h := D4Packing.Engine.lem_positivity_b (fun o : Option (Fin n) => o.elim r x) hx' none F hF
    (fun o : Option (Fin n) => o.elim 0 q) k 0 (fun _ => rfl)
  unfold D4Packing.Engine.formB at h
  simp only [sum_erase_none, zero_dotProduct, Finset.sum_const_zero, mul_zero, zero_add,
    Option.elim_none, Option.elim_some, D4Packing.Engine.Hk] at h
  have e : ∀ j l, bil F (q j) (q l) * Hk k (inner ℝ r (x j)) (inner ℝ r (x l)) (inner ℝ (x j) (x l))
      = (q j ⬝ᵥ F *ᵥ q l) * D4Packing.TwoClass.Hk k (inner ℝ r (x j)) (inner ℝ r
          (x l)) (inner ℝ (x j) (x l)) :=
    fun j l => by rw [bil_eq, Hk_eq]
  simp only [e]
  exact h

end D4Packing.Reduction
