/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.Bern

/-!
# The Bernstein sign test in two variables

The sign test of Appendix A.5 on `[0, 1]²`, in the tensor-product Bernstein basis. A polynomial is
a list of rows, row `a` holding the coefficients of `ξ^a η^b` (`b = 0, 1, …`). The generic list
operations of `Bern` act on the rows (coefficient type `List ℤ`) for the variable `ξ`, and on each
row for the variable `η`; a square that fails is halved, alternately in `ξ` and in `η`.
-/

namespace D4Packing.Scalar

/-- The sum of two rows, coefficientwise. -/
abbrev radd : List ℤ → List ℤ → List ℤ := addL zadd
/-- A row multiplied by the integer `k`. -/
abbrev rsmul (k : ℤ) (r : List ℤ) : List ℤ := r.map (k * ·)

/-- The real value at `(x, y)` of a polynomial in two variables. -/
def ev2 (P : List (List ℤ)) (x y : ℝ) : ℝ := pv (fun r => ev1 r y) P x

theorem ev1_addL (y : ℝ) (l m : List ℤ) : ev1 (radd l m) y = ev1 l y + ev1 m y :=
  pv_addL (ev := fun a : ℤ => (a : ℝ)) (fun a b => by simp) y l m

theorem ev1_nil (y : ℝ) : ev1 [] y = 0 := rfl

theorem ev1_smul (y : ℝ) (k : ℤ) : ∀ r : List ℤ, ev1 (rsmul k r) y = (k : ℝ) * ev1 r y
  | [] => by simp [ev1, pv]
  | a :: l => by
    have := ev1_smul y k l
    simp only [rsmul, List.map_cons, ev1, pv] at this ⊢
    rw [this]; push_cast; ring

/-- The largest length of a row. -/
def maxLen : List (List ℤ) → ℕ
  | [] => 0
  | r :: P => max r.length (maxLen P)

theorem le_maxLen : ∀ (P : List (List ℤ)), ∀ r ∈ P, r.length ≤ maxLen P
  | [], r, h => by simp at h
  | s :: P, r, h => by
    simp only [List.mem_cons] at h
    rcases h with rfl | h
    · exact le_max_left _ _
    · exact (le_maxLen P r h).trans (le_max_right _ _)

theorem pv_map {β : Type} (ev : β → ℝ) (f : β → β) (x : ℝ) :
    ∀ P : List β, pv ev (P.map f) x = pv (ev ∘ f) P x
  | [] => rfl
  | a :: P => by simp only [List.map_cons, pv, pv_map ev f x P, Function.comp]

/-- Whether all the Bernstein coefficients, in `ξ` and then in `η`, are nonnegative. -/
def bern2 (P : List (List ℤ)) : Bool :=
  (toB radd [] P).all (fun r => (toB zadd 0 r).all (fun c => decide (0 ≤ c)))

/-- The left half in `ξ`, rescaled to `[0, 1]` with integer coefficients. -/
def hxL (P : List (List ℤ)) : List (List ℤ) := scl rsmul (P.length - 1) P
/-- The right half in `ξ`, rescaled to `[0, 1]` with integer coefficients. -/
def hxR (P : List (List ℤ)) : List (List ℤ) := tsh radd [] (hxL P)
/-- The left half in `η`, rescaled to `[0, 1]` with integer coefficients. -/
def hyL (P : List (List ℤ)) : List (List ℤ) := P.map (scl zsmul (maxLen P - 1))
/-- The right half in `η`, rescaled to `[0, 1]` with integer coefficients. -/
def hyR (P : List (List ℤ)) : List (List ℤ) := P.map (fun r =>
    tsh zadd 0 (scl zsmul (maxLen P - 1) r))

/-- The sign test in two variables on `[0, 1]²`, halving alternately in `ξ` (`d = true`) and in
`η` while the depth lasts. -/
def chk2 : ℕ → Bool → List (List ℤ) → Bool
  | 0, _, P => bern2 P
  | f + 1, d, P => bern2 P ||
      (if d then chk2 f false (hxL P) && chk2 f false (hxR P)
       else chk2 f true (hyL P) && chk2 f true (hyR P))

section Lemmas

variable (y : ℝ)

theorem ev2_hxL (P : List (List ℤ)) (x :
    ℝ) : ev2 (hxL P) x y = 2 ^ (P.length - 1) * ev2 P (x / 2) y :=
  pv_scl (ev := fun r => ev1 r y) (smul := rsmul) (fun k a => ev1_smul y k a) x _ P (by omega)

theorem ev2_hxR (P : List (List ℤ)) (x : ℝ) :
    ev2 (hxR P) x y = 2 ^ (P.length - 1) * ev2 P ((1 + x) / 2) y := by
  have : ev2 (hxR P) x y = ev2 (hxL P) (1 + x) y :=
    pv_tsh (ev := fun r => ev1 r y) (add := radd) (zero := []) (fun a b =>
        ev1_addL y a b) (ev1_nil y) x _
  rw [this, ev2_hxL]

theorem ev2_hyL (P : List (List ℤ)) (x : ℝ) :
    ev2 (hyL P) x y = 2 ^ (maxLen P - 1) * ev2 P x (y / 2) := by
  unfold hyL ev2
  rw [pv_map]
  have key : ∀ Q : List (List ℤ), (∀ r ∈ Q, r.length ≤ maxLen P - 1 + 1) →
      pv ((fun r => ev1 r y) ∘ scl zsmul (maxLen P - 1)) Q x =
        2 ^ (maxLen P - 1) * pv (fun r => ev1 r (y / 2)) Q x := by
    intro Q
    induction Q with
    | nil => intro _; simp [pv]
    | cons r Q ih =>
      intro h
      simp only [pv, Function.comp]
      rw [ih (fun s hs => h s (by simp [hs]))]
      have := pv_scl (ev := fun a : ℤ => (a : ℝ)) (smul := zsmul) (fun k a => by simp) y _ r
        (h r (by simp))
      unfold ev1; rw [this]; ring
  exact key P (fun r hr => by have := le_maxLen P r hr; omega)

theorem ev2_hyR (P : List (List ℤ)) (x : ℝ) :
    ev2 (hyR P) x y = 2 ^ (maxLen P - 1) * ev2 P x ((1 + y) / 2) := by
  have : ev2 (hyR P) x y = ev2 (hyL P) x (1 + y) := by
    unfold hyR hyL ev2
    rw [pv_map, pv_map]
    congr 1
    funext r
    simp only [Function.comp]
    exact pv_tsh (ev := fun a : ℤ =>
        (a : ℝ)) (add := zadd) (zero := 0) (fun a b => by simp) (by simp) y _
  rw [this, ev2_hyL]

end Lemmas

theorem bern2_sound (P : List (List ℤ)) (h : bern2 P = true) (x y : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) : 0 ≤ ev2 P x y := by
  have e := hv_toB (ev := fun r => ev1 r y) (add := radd) (zero := []) (fun a b => ev1_addL y a b)
    (ev1_nil y) x P
  unfold ev2; rw [← e]
  apply hv_nonneg hx0 (by linarith)
  intro r hr
  have := List.all_eq_true.mp h r hr
  exact bern_nonneg1 r this y hy0 hy1

theorem chk2_sound : ∀ (f : ℕ) (d : Bool) (P : List (List ℤ)), chk2 f d P = true →
    ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → 0 ≤ ev2 P x y
  | 0, d, P, h, x, y, hx0, hx1, hy0, hy1 => bern2_sound P h x y hx0 hx1 hy0 hy1
  | f + 1, d, P, h, x, y, hx0, hx1, hy0, hy1 => by
    simp only [chk2, Bool.or_eq_true] at h
    rcases h with h | h
    · exact bern2_sound P h x y hx0 hx1 hy0 hy1
    cases d with
    | true =>
      simp only [ite_true, Bool.and_eq_true] at h
      have hpos : (0 : ℝ) < 2 ^ (P.length - 1) := by positivity
      rcases le_total x (1 / 2) with hx | hx
      · have := chk2_sound f false _ h.1 (2 * x) y (by linarith) (by linarith) hy0 hy1
        rw [ev2_hxL, show 2 * x / 2 = x by ring] at this
        exact (mul_nonneg_iff_of_pos_left hpos).mp this
      · have := chk2_sound f false _ h.2 (2 * x - 1) y (by linarith) (by linarith) hy0 hy1
        rw [ev2_hxR, show (1 + (2 * x - 1)) / 2 = x by ring] at this
        exact (mul_nonneg_iff_of_pos_left hpos).mp this
    | false =>
      simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true] at h
      have hpos : (0 : ℝ) < 2 ^ (maxLen P - 1) := by positivity
      rcases le_total y (1 / 2) with hy | hy
      · have := chk2_sound f true _ h.1 x (2 * y) hx0 hx1 (by linarith) (by linarith)
        rw [ev2_hyL, show 2 * y / 2 = y by ring] at this
        exact (mul_nonneg_iff_of_pos_left hpos).mp this
      · have := chk2_sound f true _ h.2 x (2 * y - 1) hx0 hx1 (by linarith) (by linarith)
        rw [ev2_hyR, show (1 + (2 * y - 1)) / 2 = y by ring] at this
        exact (mul_nonneg_iff_of_pos_left hpos).mp this

end D4Packing.Scalar
