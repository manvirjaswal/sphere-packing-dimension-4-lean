/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.Bern

/-!
# Polynomials in one variable with rational coefficients

Polynomials as lists of rational coefficients, lowest degree first, with sum, scaling, product,
power and scaling of the argument, each with its value lemma; and the sign test of Appendix A.5 with
rational coefficients (`chkQ`, sound by `chkQ_sound`), the integer test `chk1` read over `ℚ`.
-/

namespace D4Packing.Scalar

open Finset

/-- The addition of `ℚ`, as the addition of the generic list operations. -/
abbrev qadd : ℚ → ℚ → ℚ := (· + ·)
/-- The integer scaling of `ℚ`, as the scaling of the generic list operations. -/
abbrev qsmul : ℤ → ℚ → ℚ := fun k a => (k : ℚ) * a

/-- The real value of a rational polynomial. -/
def evq (p : List ℚ) (x : ℝ) : ℝ := pv (fun a : ℚ => (a : ℝ)) p x

theorem evq_nil (x : ℝ) : evq [] x = 0 := rfl
theorem evq_cons (a : ℚ) (l : List ℚ) (x : ℝ) : evq (a :: l) x = a + x * evq l x := rfl

/-- The sum of two rational polynomials. -/
def addQ (l m : List ℚ) : List ℚ := addL qadd l m

theorem evq_add (l m : List ℚ) (x : ℝ) : evq (addQ l m) x = evq l x + evq m x :=
  pv_addL (ev := fun a : ℚ => (a : ℝ)) (fun a b => by push_cast; ring) x l m

/-- A rational polynomial multiplied by the rational `a`. -/
def smulQ (a : ℚ) (l : List ℚ) : List ℚ := l.map (a * ·)

theorem evq_smul (a : ℚ) (x : ℝ) : ∀ l : List ℚ, evq (smulQ a l) x = a * evq l x
  | [] => by simp [smulQ, evq, pv]
  | b :: l => by
    have := evq_smul a x l
    simp only [smulQ, List.map_cons, evq_cons] at this ⊢
    rw [this]; push_cast; ring

/-- The product of two rational polynomials. -/
def mulQ : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | a :: l, m => addQ (smulQ a m) (0 :: mulQ l m)

theorem evq_mul (x : ℝ) (m : List ℚ) : ∀ l : List ℚ, evq (mulQ l m) x = evq l x * evq m x
  | [] => by simp [mulQ, evq, pv]
  | a :: l => by
    simp only [mulQ, evq_add, evq_smul, evq_cons, evq_mul x m l]
    push_cast; ring

/-- The `n`-th power of a rational polynomial. -/
def powQ (l : List ℚ) : ℕ → List ℚ
  | 0 => [1]
  | n + 1 => mulQ (powQ l n) l

theorem evq_pow (l : List ℚ) (x : ℝ) : ∀ n : ℕ, evq (powQ l n) x = evq l x ^ n
  | 0 => by simp [powQ, evq, pv]
  | n + 1 => by rw [powQ, evq_mul, evq_pow l x n, pow_succ]

/-- The polynomial `p(s x)`: the coefficient of `xᵏ` multiplied by `sᵏ`. -/
def sargQ (s : ℚ) : List ℚ → List ℚ
  | [] => []
  | a :: l => a :: smulQ s (sargQ s l)

theorem evq_sarg (s : ℚ) (x : ℝ) : ∀ l : List ℚ, evq (sargQ s l) x = evq l (s * x)
  | [] => rfl
  | a :: l => by
    simp only [sargQ, evq_cons, evq_smul, evq_sarg s x l]; ring

/-- The sign test of Appendix A.5 on `[0, 1]` with rational coefficients: the Bernstein coefficients
are nonnegative, or, with fuel left, both halves of the interval pass. -/
def chkQ : ℕ → List ℚ → Bool
  | 0, p => (toB qadd 0 p).all (fun c => decide (0 ≤ c))
  | f + 1, p => (toB qadd 0 p).all (fun c => decide (0 ≤ c)) ||
      (chkQ f (scl qsmul (p.length - 1) p) && chkQ f (tsh qadd 0 (scl qsmul (p.length - 1) p)))

theorem bern_nonnegQ (p : List ℚ) (h : (toB qadd 0 p).all (fun c => decide (0 ≤ c)) = true)
    (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ evq p x := by
  have e := hv_toB (ev := fun a : ℚ => (a : ℝ)) (add := qadd) (zero := 0)
    (fun a b => by push_cast; ring) (by simp) x p
  unfold evq; rw [← e]
  apply hv_nonneg h0 (by linarith)
  intro a ha
  have := List.all_eq_true.mp h a ha
  simp only [decide_eq_true_eq] at this
  exact_mod_cast this

theorem chkQ_sound : ∀ (f : ℕ) (p : List ℚ), chkQ f p = true →
    ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ evq p x
  | 0, p, h, x, h0, h1 => bern_nonnegQ p h x h0 h1
  | f + 1, p, h, x, h0, h1 => by
    simp only [chkQ, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨hl, hr⟩
    · exact bern_nonnegQ p h x h0 h1
    have hlen : p.length ≤ p.length - 1 + 1 := by omega
    have hs : ∀ y, evq (scl qsmul (p.length - 1) p) y = 2 ^ (p.length - 1) * evq p (y / 2) :=
      fun y => pv_scl (ev := fun a : ℚ => (a : ℝ)) (smul := qsmul) (fun k a =>
          by push_cast; ring) y _ p hlen
    have hpos : (0 : ℝ) < 2 ^ (p.length - 1) := by positivity
    rcases le_total x (1 / 2) with hx | hx
    · have := chkQ_sound f _ hl (2 * x) (by linarith) (by linarith)
      rw [hs, show 2 * x / 2 = x by ring] at this
      exact (mul_nonneg_iff_of_pos_left hpos).mp this
    · have := chkQ_sound f _ hr (2 * x - 1) (by linarith) (by linarith)
      have et : evq (tsh qadd 0 (scl qsmul (p.length - 1) p)) (2 * x - 1) =
          evq (scl qsmul (p.length - 1) p) (1 + (2 * x - 1)) :=
        pv_tsh (ev := fun a : ℚ => (a : ℝ)) (fun a b => by push_cast; ring) (by simp) _ _
      rw [et, hs, show (1 + (2 * x - 1)) / 2 = x by ring] at this
      exact (mul_nonneg_iff_of_pos_left hpos).mp this

end D4Packing.Scalar
