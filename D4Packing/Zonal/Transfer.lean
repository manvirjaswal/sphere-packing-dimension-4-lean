/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Zonal.Action

/-!
# Claims and the recursion on keys

A key `⟨n, h, i, j⟩` names the coefficient `value a b c d k` of `zʰ uⁱ vʲ` in the `n`-th moment
polynomial, and `Claim k p` says that it equals the coded polynomial `p` at the Gram data and the
volume of any two orthogonal pairs. The recurrence at a key reaches the keys `deps k ms` (one for
each move that applies, `live`, `down`), and `transfer` writes the coefficient of the recurrence at
`k` as the sum of the claimed polynomials of these keys, multiplied by their moves (`steps`).
-/

namespace D4Packing.Zonal
open D4Packing.SliceKernel MvPolynomial
set_option maxHeartbeats 1000000

/-- A coefficient of the moments: the exponent `n` of the moment and those of `z`, `u`, `v`. -/
structure Key where
  /-- The index `n` of the moment. -/
  n : ℕ
  /-- The exponent of `z`. -/
  h : ℕ
  /-- The exponent of `u`. -/
  i : ℕ
  /-- The exponent of `v`. -/
  j : ℕ
  deriving DecidableEq

/-- The key reached from `k` by the move `m`. -/
def down (k : Key) (m : Move) : Key := ⟨k.n-m.r, k.h-m.h, k.i-m.i, k.j-m.j⟩
/-- `h ≤ n` and `i, j ≤ n − h`: the coefficient can be nonzero. -/
def valid (k : Key) : Prop := k.h ≤ k.n ∧ k.i ≤ k.n-k.h ∧ k.j ≤ k.n-k.h
instance (k : Key) : Decidable (valid k) := by unfold valid; infer_instance

/-- The move `m` applies at `k` and reaches a valid key. -/
def live (k : Key) (m : Move) : Bool :=
  decide (m.r ≤ k.n ∧ m.h ≤ k.h ∧ m.i ≤ k.i ∧ m.j ≤ k.j ∧ valid (down k m))

/-- The coefficient of `zʰ uⁱ vʲ` in the `n`-th moment polynomial. -/
noncomputable def value (a b c d : R4) (k : Key) :=
  (moments a b c d k.n).coeff (idx k.h k.i k.j)

/-- At every two orthogonal pairs, the coefficient `value` at `k` is the value of `p` at their Gram
data and volume (and `p` fits the code). -/
def Claim (k : Key) (p : Poly) : Prop :=
  fits p ∧ ∀ a b c d : R4, dot a b = 0 → dot c d = 0 →
    value a b c d k = ev (gram a b c d) (vol a b c d) p

theorem claim_zero : Claim ⟨0,0,0,0⟩ [(0,1)] := by
  refine ⟨by decide +kernel, ?_⟩
  intro a b c d _ _
  simp [value, moments_coeff, entry, factor, gen, bar]

theorem idx_le (h i j t u v : ℕ) :
    idx h i j ≤ idx t u v ↔ h ≤ t ∧ i ≤ u ∧ j ≤ v := by
  rw [Finsupp.le_def]
  constructor
  · intro e
    exact ⟨e 0,e 1,e 2⟩
  · rintro ⟨h₁,h₂,h₃⟩ r
    fin_cases r
    · exact h₁
    · exact h₂
    · exact h₃

theorem idx_sub (h i j t u v : ℕ) :
    idx h i j - idx t u v = idx (h-t) (i-u) (j-v) := by
  apply Finsupp.ext
  intro r
  rw [Finsupp.tsub_apply]
  fin_cases r <;> rfl

theorem one_move (a b c d : R4) (k : Key) (m : Move) (w : ℂ) :
    (term m.h m.i m.j w * lag (moments a b c d) k.n m.r).coeff (idx k.h k.i k.j) =
      if live k m then w * value a b c d (down k m) else 0 := by
  simp only [term, coeff_monomial_mul', idx_le, idx_sub]
  unfold lag live value valid down
  simp only [decide_eq_true_eq]
  by_cases hr : m.r ≤ k.n
  · rw [ite_eq_left hr, moments_coeff]
    split_ifs <;> simp_all
  · simp [hr]

/-- The keys reached from `k` by the moves that apply. -/
def deps (k : Key) : List Move → List Key
  | [] => []
  | m::ms => if live k m then down k m :: deps k ms else deps k ms

/-- The polynomials `ps` of the keys `deps k ms`, each multiplied by the factor and the monomial of
its move. -/
def steps (k : Key) : List Move → List Poly → List Poly
  | [], _ => []
  | m::ms, ps =>
    if live k m then
      shift m.code (mult k.n m) (ps.headD []) :: steps k ms ps.tail
    else steps k ms ps

theorem transfer (a b c d : R4) (h : dot a b = 0) (l : dot c d = 0)
    (k : Key) (ms : List Move) (ps : List Poly) (hm : ms.all fun m => small m.code)
    (hh : List.Forall₂ Claim (deps k ms) ps) :
    (act (gram a b c d) (vol a b c d) (moments a b c d) k.n ms).coeff (idx k.h k.i k.j) =
    total (gram a b c d) (vol a b c d) (steps k ms ps) := by
  induction ms generalizing ps with
  | nil => simp [act, steps]
  | cons m ms ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hm
    rw [deps] at hh
    rw [steps]
    have e (g : Data) (t : ℂ) (H : ℕ → P3) :
        act g t H k.n (m::ms) =
        term m.h m.i m.j ((mult k.n m:ℂ)*power g t m.code) * lag H k.n m.r + act g t H k.n ms := by
      simp [act]
    rw [e, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, one_move]
    by_cases hv : live k m = true
    · rw [ite_eq_left hv] at hh
      cases hh with
      | @cons _ p _ ps hp hs =>
        simp only [hv, ↓reduceIte, List.headD_cons, List.tail_cons, total_cons]
        rw [ih ps hm.2 hs, ev_shift _ _ _ _ _ hm.1 hp.1, hp.2 a b c d h l]
    · rw [ite_eq_right hv] at hh
      rw [ite_eq_right hv, ite_eq_right hv, zero_add, ih ps hm.2 hh]

theorem all_moves_small : moves.all (fun m => small m.code) = true := by decide +kernel

end D4Packing.Zonal
