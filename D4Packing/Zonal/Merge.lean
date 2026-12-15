/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Zonal.Digits

/-!
# Exact cancellation of coded polynomials

`merge` adds two coded polynomials, `rounds` merges a list of them pairwise, and `vanishes` checks
that every coefficient of the result is zero; then the sum of their values is zero at any Gram data
and volume (`vanishes_sound`). This is the exact arithmetic in which the claims and blocks of the
zonal identity are checked.
-/
namespace D4Packing.Zonal

/-- Adds two coded polynomials by merging them; the coefficients of equal codes that meet are
added. The sum is right for any inputs; sorting the inputs by code makes equal codes meet. -/
def combine : ℕ → Poly → Poly → Poly
  | 0, p, q => p ++ q
  | _+1, [], q => q
  | _+1, p, [] => p
  | n+1, a::p, b::q =>
    if a.1 < b.1 then a :: combine n p (b::q)
    else if b.1 < a.1 then b :: combine n (a::p) q
    else (a.1,a.2+b.2) :: combine n p q

/-- The merge of two coded polynomials. -/
def merge (p q : Poly) := combine (p.length + q.length) p q

theorem combine_ev (g : Data) (t : ℂ) (n : ℕ) (p q : Poly) :
    ev g t (combine n p q) = ev g t p + ev g t q := by
  induction n generalizing p q with
  | zero => simp [combine]
  | succ n ih =>
    cases p with
    | nil => simp [combine]
    | cons a p =>
      cases q with
      | nil => simp [combine]
      | cons b q =>
        rw [combine]
        split
        · simp only [ev_cons, ih]
          ring
        split
        · simp only [ev_cons, ih]
          ring
        have e : a.1 = b.1 := by omega
        rw [ev_cons, ih, ev_cons, ev_cons, Int.cast_add, e]
        ring

/-- Merges consecutive pairs of a list of coded polynomials. -/
def pairs : List Poly → List Poly
  | a::b::rest => merge a b :: pairs rest
  | p => p
/-- `n` rounds of `pairs`. -/
def rounds : ℕ → List Poly → List Poly
  | 0, p => p
  | n+1, p => rounds n (pairs p)
/-- After seven rounds of merging, every coefficient is zero. -/
def vanishes (ps : List Poly) : Bool :=
  (rounds 7 ps).all (fun p => p.all fun a => a.2 == 0)

/-- The sum of the values of a list of coded polynomials. -/
noncomputable def total (g : Data) (t : ℂ) (ps : List Poly) :=
  (ps.map (ev g t)).sum

@[simp] theorem total_nil (g : Data) (t : ℂ) : total g t [] = 0 := rfl
@[simp] theorem total_cons (g : Data) (t : ℂ) (p : Poly) (ps : List Poly) :
    total g t (p::ps) = ev g t p + total g t ps := by simp [total]
@[simp] theorem total_append (g : Data) (t : ℂ) (ps qs : List Poly) :
    total g t (ps++qs) = total g t ps + total g t qs := by simp [total]

theorem pairs_ev (g : Data) (t : ℂ) (ps : List Poly) : total g t (pairs ps) = total g t ps := by
  induction ps using pairs.induct with
  | case1 a b ps ih => simp [pairs, ih, merge, combine_ev, add_assoc]
  | case2 ps h => rw [pairs] <;> exact h

theorem rounds_ev (g : Data) (t : ℂ) (n : ℕ) (ps : List Poly) :
    total g t (rounds n ps) = total g t ps := by
  induction n generalizing ps with
  | zero => rfl
  | succ n ih => rw [rounds, ih, pairs_ev]

theorem vanishes_sound (g : Data) (t : ℂ) {ps : List Poly} (h : vanishes ps) :
    total g t ps = 0 := by
  rw [← rounds_ev g t 7 ps]
  unfold vanishes at h
  generalize rounds 7 ps = l at *
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [total_cons, ih h.2, add_zero]
    have hz := h.1
    clear h ih
    induction p with
    | nil => rfl
    | cons a p ih =>
      simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hz
      rw [ev_cons, hz.1, Int.cast_zero, zero_mul, zero_add, ih hz.2]

end D4Packing.Zonal
