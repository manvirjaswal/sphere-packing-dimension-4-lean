/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.Ineq26Poly

/-! # Prefixes of the polynomial operations in (2.6) -/

namespace D4Packing.Scalar

/-- Horner evaluation of a prefix, with the value of the suffix supplied separately. -/
def hornPrefix (A suffix : P2) : List P2 → P2
  | [] => suffix
  | P :: L => add2 P (mul2 A (hornPrefix A suffix L))

theorem hornG_append (A : P2) (L R : List P2) :
    hornG A (L ++ R) = hornPrefix A (hornG A R) L := by
  induction L with
  | nil => rfl
  | cons P L h => simp only [List.cons_append, hornG, hornPrefix, h]

/-- The part of `G2` from index `c` through index 42, expressed by Horner evaluation. -/
def hornRange (c : ℕ) : P2 :=
  hornG gamP ((List.range' c (43 - c)).map (fun i => liftY (Uc i)))

theorem G2_eq_hornRange : G2 = hornRange 0 := by
  simp only [G2, hornRange, Nat.sub_zero, List.range_eq_range']

theorem hornRange_split (a n b : ℕ) (hb : a + n = b) (hle : b ≤ 43) :
    hornRange a = hornPrefix gamP (hornRange b) ((List.range' a n).map fun i => liftY (Uc i)) := by
  unfold hornRange
  have hn : 43 - a = n + (43 - b) := by omega
  rw [hn, ← List.range'_append_1, List.map_append, hb, hornG_append]

/-- The contribution of row `r` at index `b` in `homAux k`. -/
def homContribution (k b : ℕ) (r : List ℚ) : P2 :=
  mul2
    (liftX (mulQ (mulQ (compQ [-1 / 2, 1 / 2] r) (powQ [0, 2] b)) (powQ [4, 1] (k - b))))
    (liftY (powQ [0, 1] b))

/-- Substitution of a prefix of rows, with the contribution of the suffix supplied separately. -/
def homPrefix (k : ℕ) (suffix : P2) : ℕ → P2 → P2
  | _, [] => suffix
  | b, r :: P => add2 (homContribution k b r) (homPrefix k suffix (b + 1) P)

theorem homAux_append (k : ℕ) (P Q : P2) (a : ℕ) :
    homAux k a (P ++ Q) = homPrefix k (homAux k (a + P.length) Q) a P := by
  induction P generalizing a with
  | nil => simp [homPrefix]
  | cons r P h =>
    have ha : a + (P.length + 1) = a + 1 + P.length := by omega
    simp only [List.cons_append, homAux, homPrefix, homContribution, List.length_cons, ha, h]

theorem homAux_drop (k a n b : ℕ) (P : P2) (hb : a + n = b) (h : n ≤ (P.drop a).length) :
    homAux k a (P.drop a) =
      homPrefix k (homAux k b (P.drop b)) a ((P.drop a).take n) := by
  conv_lhs => rw [← List.take_append_drop n (P.drop a), homAux_append]
  rw [List.length_take, min_eq_left h, List.drop_drop, hb]

end D4Packing.Scalar
