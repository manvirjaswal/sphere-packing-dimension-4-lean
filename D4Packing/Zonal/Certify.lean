/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Zonal.Transfer

/-!
# Certifying a claim

For a key `k` with `n > 0`, given polynomials `ps` claimed for the keys `deps k moves`, a coded
polynomial `p` and a multiplier `q`, the Boolean `test k p q ps` checks in exact arithmetic that
`2n · p`, the shifted claims `steps k moves ps` and `q · relation` add up to zero; since `relation`
vanishes at the volume (`correction_zero`), the recurrence then gives `Claim k p` (`certify`).
-/

namespace D4Packing.Zonal
open D4Packing.SliceKernel MvPolynomial
set_option maxHeartbeats 1200000

/-- The products of `q` with the terms of `relation`. -/
def corrections (q : Poly) := relation.map fun p => shift p.1 p.2 q

theorem correction_zero (g : Data) (t : ℂ) (ht : t^2 = g.volSq) (q : Poly) (hq : fits q) :
    total g t (corrections q) = 0 := by
  have e (l : Poly) (hl : fits l) :
      total g t (l.map fun p => shift p.1 p.2 q) = ev g t l * ev g t q := by
    induction l with
    | nil => simp
    | cons x l ih =>
      simp only [fits, List.all_cons, Bool.and_eq_true] at hl
      rw [List.map_cons, total_cons, ev_shift _ _ _ _ _ hl.1 hq, ih hl.2, ev_cons, add_mul]
  rw [corrections, e _ (by decide +kernel), ev_relation _ _ ht, zero_mul]

/-- `n > 0`, `p` and `q` fit the code, and `2n · p`, `steps k moves ps` and `q · relation` add up
to zero. -/
def test (k : Key) (p q : Poly) (ps : List Poly) : Bool :=
  decide (0 < k.n) && fits p && fits q &&
    vanishes (shift 0 (2*(k.n:ℤ)) p :: (steps k moves ps ++ corrections q))

theorem certify (k : Key) (p q : Poly) (ps : List Poly)
    (hh : List.Forall₂ Claim (deps k moves) ps)
    (ok : test k p q ps = true) : Claim k p := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hn,hp⟩,hq⟩,he⟩ := ok
  refine ⟨hp, ?_⟩
  intro a b c d h l
  have r := congrArg (fun f : P3 => f.coeff (idx k.h k.i k.j)) (action_eq h l hn)
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul,
    show (0:P3).coeff (idx k.h k.i k.j) = 0 by simp] at r
  rw [transfer a b c d h l k moves ps all_moves_small hh] at r
  have s := vanishes_sound (gram a b c d) (vol a b c d) he
  rw [total_cons, ev_shift _ _ _ _ _ (by decide +kernel) hp, pow0, mul_one,
      total_append, correction_zero _ _ (vol_sq h l) _ hq, add_zero] at s
  push_cast at s
  have hn' : 2*(k.n:ℂ) ≠ 0 := by exact_mod_cast (show 2*k.n ≠ 0 by omega)
  apply mul_left_cancel₀ hn'
  unfold value
  linear_combination r - s

end D4Packing.Zonal
