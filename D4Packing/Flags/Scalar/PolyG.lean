/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib.Tactic.LinearCombination
import D4Packing.Flags.Scalar.PolyL
import D4Packing.Flags.Scalar.Bern2

/-!
# Polynomials in two variables with rational coefficients

Products and powers of polynomials over any coefficient type with an additive and multiplicative
evaluation; polynomials in two variables with rational coefficients (`P2`, a list of rows, each a
polynomial in the inner variable); substitution in one variable; and the passage to integer
coefficients, so that the integer sign test `chk2` of Appendix A.5 applies (`chk2q_sound`).
-/

namespace D4Packing.Scalar

section Generic

variable {α : Type} (add : α → α → α) (mul : α → α → α) (zero one : α)

/-- The polynomial `l` multiplied by the constant `a`. -/
def smulG (a : α) (l : List α) : List α := l.map (mul a)

/-- The product of two polynomials. -/
def mulG : List α → List α → List α
  | [], _ => []
  | a :: l, m => addL add (smulG mul a m) (zero :: mulG l m)

/-- The `n`-th power of a polynomial. -/
def powG (l : List α) : ℕ → List α
  | 0 => [one]
  | n + 1 => mulG add mul zero (powG l n) l

variable {add mul zero one} {ev : α → ℝ}
  (hadd : ∀ a b, ev (add a b) = ev a + ev b) (hmul : ∀ a b, ev (mul a b) = ev a * ev b)
  (hzero : ev zero = 0) (hone : ev one = 1)

include hmul in
theorem pv_smulG (a : α) (x : ℝ) : ∀ l : List α, pv ev (smulG mul a l) x = ev a * pv ev l x
  | [] => by simp [smulG, pv]
  | b :: l => by
    have := pv_smulG a x l
    simp only [smulG, List.map_cons, pv] at this ⊢
    rw [this, hmul]; ring

include hadd hmul hzero in
theorem pv_mulG (x : ℝ) (m :
    List α) : ∀ l : List α, pv ev (mulG add mul zero l m) x = pv ev l x * pv ev m x
  | [] => by simp [mulG, pv]
  | a :: l => by
    rw [mulG, pv_addL hadd, pv_smulG hmul, pv, pv, hzero, pv_mulG x m l]; ring

include hadd hmul hzero hone in
theorem pv_powG (l : List α) (x : ℝ) : ∀ n : ℕ, pv ev (powG add mul zero one l n) x = pv ev l x ^ n
  | 0 => by simp [powG, pv, hone]
  | n + 1 => by rw [powG, pv_mulG hadd hmul hzero, pv_powG l x n, pow_succ]

end Generic

/-! ## Two variables, rational coefficients -/

/-- A polynomial in two variables `x`, `y` with rational coefficients: row `a` is the coefficient of
`xᵃ`, a polynomial in `y`. -/
abbrev P2 := List (List ℚ)

/-- The real value of `P` at `(x, y)`. -/
def ev2q (P : P2) (x y : ℝ) : ℝ := pv (fun r => evq r y) P x

/-- The sum of two polynomials in two variables. -/
def add2 (P R : P2) : P2 := addL addQ P R
/-- The product of two polynomials in two variables. -/
def mul2 (P R : P2) : P2 := mulG addQ mulQ [] P R
/-- The `n`-th power of a polynomial in two variables. -/
def pow2 (P : P2) (n : ℕ) : P2 := powG addQ mulQ [] [1] P n
/-- A polynomial in two variables multiplied by the rational `a`. -/
def smul2 (a : ℚ) (P : P2) : P2 := P.map (smulQ a)

theorem ev2q_add (P R : P2) (x y : ℝ) : ev2q (add2 P R) x y = ev2q P x y + ev2q R x y :=
  pv_addL (ev := fun r => evq r y) (fun a b => evq_add a b y) x P R

theorem ev2q_mul (P R : P2) (x y : ℝ) : ev2q (mul2 P R) x y = ev2q P x y * ev2q R x y :=
  pv_mulG (ev := fun r => evq r y) (fun a b => evq_add a b y) (fun a b =>
      evq_mul y b a) (evq_nil y) x R P

theorem ev2q_pow (P : P2) (x y : ℝ) (n : ℕ) : ev2q (pow2 P n) x y = ev2q P x y ^ n :=
  pv_powG (ev := fun r => evq r y) (fun a b => evq_add a b y) (fun a b => evq_mul y b a) (evq_nil y)
    (by simp [evq, pv]) P x n

theorem ev2q_smul (a : ℚ) (P : P2) (x y : ℝ) : ev2q (smul2 a P) x y = a * ev2q P x y := by
  unfold ev2q smul2
  rw [pv_map]
  induction P with
  | nil => simp [pv]
  | cons r P ih => simp only [pv, Function.comp, evq_smul, ih]; ring

/-- A polynomial in the outer variable only. -/
def liftX (p : List ℚ) : P2 := p.map (fun a => [a])
/-- A polynomial in the inner variable only. -/
def liftY (p : List ℚ) : P2 := [p]

theorem ev2q_liftX (p : List ℚ) (x y : ℝ) : ev2q (liftX p) x y = evq p x := by
  unfold ev2q liftX
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [List.map_cons, pv] at ih ⊢
    rw [ih, evq_cons, evq_cons, evq_nil]; ring

theorem ev2q_liftY (p : List ℚ) (x y : ℝ) : ev2q (liftY p) x y = evq p y := by
  simp [ev2q, liftY, pv]

/-- The quotient `(P(x, y) − P(x, 0))/y`, by dropping the constant term of each row. -/
def tailY (P : P2) : P2 := P.map List.tail

theorem ev2q_tailY (P : P2) (x y : ℝ) : ev2q P x y - ev2q P x 0 = y * ev2q (tailY P) x y := by
  unfold ev2q tailY
  rw [pv_map]
  induction P with
  | nil => simp [pv]
  | cons r P ih =>
    simp only [pv, Function.comp]
    have := evq_sub_zero' r y
    linear_combination this + x * ih
where
  evq_sub_zero' (p : List ℚ) (T : ℝ) : evq p T - evq p 0 = T * evq p.tail T := by
    cases p with
    | nil => simp [evq, pv]
    | cons a l => simp [evq_cons]

/-! ## Substitution in one variable -/

/-- The composition `p(q(x))`, by Horner's rule. -/
def compQ (q : List ℚ) : List ℚ → List ℚ
  | [] => []
  | a :: l => addQ [a] (mulQ q (compQ q l))

theorem evq_comp (q : List ℚ) (x : ℝ) : ∀ p : List ℚ, evq (compQ q p) x = evq p (evq q x)
  | [] => rfl
  | a :: l => by
    rw [compQ, evq_add, evq_mul, evq_comp q x l, evq_cons, evq_cons, evq_nil]; ring

/-! ## From rational to integer coefficients -/

/-- The least common multiple of the denominators of the coefficients of `P`. -/
def denL (P : P2) : ℕ := P.foldl (fun D r => r.foldl (fun D q => Nat.lcm D q.den) D) 1

/-- The numerators of the coefficients of `D · P`. -/
def toZ2 (D : ℕ) (P : P2) : List (List ℤ) := P.map (List.map (fun q : ℚ => (q * (D : ℚ)).num))

/-- The test that every coefficient of `D · P` is an integer. -/
def intOK (D : ℕ) (P : P2) : Bool := P.all (List.all · (fun q : ℚ => (q * (D : ℚ)).den == 1))

theorem ev1_toZ (D : ℕ) (y : ℝ) : ∀ r : List ℚ, r.all (fun q : ℚ => (q * (D : ℚ)).den == 1) = true →
    ev1 (r.map (fun q : ℚ => (q * (D : ℚ)).num)) y = D * evq r y
  | [], _ => by simp [ev1, evq, pv]
  | q :: r, h => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    have ih := ev1_toZ D y r h.2
    have e : ((q * D).num : ℚ) = q * D := Rat.coe_int_num_of_den_eq_one h.1
    have e' : (((q * D).num : ℤ) : ℝ) = (q : ℝ) * D := by exact_mod_cast e
    simp only [List.map_cons, ev1, pv] at ih ⊢
    rw [evq_cons]
    rw [ih, e']; ring

theorem ev2_toZ2 (D : ℕ) (P : P2) (h : intOK D P = true) (x y : ℝ) :
    ev2 (toZ2 D P) x y = D * ev2q P x y := by
  unfold intOK at h
  unfold ev2 ev2q toZ2
  induction P with
  | nil => simp [pv]
  | cons r P ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [List.map_cons, pv]
    rw [ih h.2, ev1_toZ D y r h.1]; ring

/-- The sign test `chk2` of Appendix A.5 for a rational polynomial in two variables, through its
integer multiple `denL P · P`. -/
def chk2q (f : ℕ) (P : P2) : Bool :=
  decide (0 < denL P) && intOK (denL P) P && chk2 f true (toZ2 (denL P) P)

theorem chk2q_sound (f : ℕ) (P : P2) (h : chk2q f P = true) (x y : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) : 0 ≤ ev2q P x y := by
  simp only [chk2q, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hD, hok⟩, hc⟩ := h
  have := chk2_sound f true _ hc x y hx0 hx1 hy0 hy1
  rw [ev2_toZ2 _ _ hok] at this
  have hD' : (0 : ℝ) < (denL P : ℝ) := by exact_mod_cast hD
  exact (mul_nonneg_iff_of_pos_left hD').mp this

end D4Packing.Scalar
