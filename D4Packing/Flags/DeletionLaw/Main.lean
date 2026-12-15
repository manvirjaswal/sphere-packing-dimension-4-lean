/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.DeletionLaw.Vol
import D4Packing.Flags.DeletionLaw.Small

/-!
# Lemma 2.7

Lemma 2.7 (`lem_law`), the statement `LemLaw`. For an order listed by its deletions, the steps
`wᵢ √Wt(T) = √(s − sᵢ) √Wt(T ∖ vᵢ)` telescope down to the last edge, where `√Wt = 2h`. The constant
`K` is `√Wt(S)` for five sites, `√Wt(S) √(2 − s)` for four, `√Wt(S) (2 − s)` for three and
`4 √(2 − s)³ √s` for two, `s` being the squared circumradius of `S`.
-/

namespace D4Packing.CellBounds.DeletionLaw

open Real Finset

theorem Dfun_1 (a b c d : ℝ) : Dfun 1 a b c d = 2 * √(b - a) ^ 3 := by
  unfold Dfun; simp

theorem Dfun_2 (a b c d : ℝ) : Dfun 2 a b c d = √(b - a) * √(c - b) ^ 2 := by
  unfold Dfun; simp

theorem Dfun_3 (a b c d : ℝ) : Dfun 3 a b c d = √(b - a) * √(c - b) * √(d - c) := by
  unfold Dfun; simp

theorem Dfun_4 (a b c d : ℝ) : Dfun 4 a b c d = √(b - a) * √(c - b) * √(d - c) := by
  unfold Dfun; simp

/-- **Lemma 2.7**: the statement `LemLaw` holds. -/
theorem lem_law : LemLaw := by
  intro ι _ _ X v hS
  have hface := face_of_smallSet hS
  have hW := Wt_pos hface
  obtain ⟨q, hF⟩ := sOf_spec hface
  have hs2 : 0 < 2 - sOf v := by linarith [hF.lt2]
  have hcard : Fintype.card ι = 2 ∨ Fintype.card ι = 3 ∨ Fintype.card ι = 4 ∨
      Fintype.card ι = 5 := by
    have h1 := hS.card2
    have h2 := hS.card5
    omega
  rcases hcard with c | c | c | c
  · -- two sites
    have hs0 := sOf_edge_pos hface c
    refine ⟨4 * √(2 - sOf v) ^ 3 * √(sOf v),
      mul_pos (mul_pos (by norm_num) (pow_pos (Real.sqrt_pos.mpr hs2) 3)) (Real.sqrt_pos.mpr hs0),
      ?_, fun h => absurd (c.symm.trans h) (by norm_num), fun h => absurd (c.symm.trans
          h) (by norm_num),
      fun h => absurd (c.symm.trans h) (by norm_num)⟩
    intro _
    rw [Dfun_1]; ring
  · -- three sites
    refine ⟨√(Wt v) * (2 - sOf v), mul_pos (Real.sqrt_pos.mpr hW) hs2,
      fun h => absurd (c.symm.trans h) (by norm_num), ?_,
      fun h => absurd (c.symm.trans h) (by norm_num), fun h => absurd (c.symm.trans
          h) (by norm_num)⟩
    intro _ i
    have e1 := w_step hface (by omega) i
    have e2 := sqrt_Wt_edge (face_del' hface (by omega) i) (by simp [card_del, c])
    rw [Dfun_2, Real.sq_sqrt hs2.le]
    linear_combination (-((2 - sOf v) / 2)) * e1 -
      (√(sOf v - sOf (del v i)) * (2 - sOf v) / 2) * e2
  · -- four sites
    refine ⟨√(Wt v) * √(2 - sOf v), mul_pos (Real.sqrt_pos.mpr hW) (Real.sqrt_pos.mpr hs2),
      fun h =>
          absurd (c.symm.trans h) (by norm_num), fun h => absurd (c.symm.trans h) (by norm_num), ?_,
      fun h => absurd (c.symm.trans h) (by norm_num)⟩
    intro _ i j
    have hfi := face_del' hface (by omega) i
    have e1 := w_step hface (by omega) i
    have e2 := w_step hfi (by simp [card_del, c]) j
    have e3 := sqrt_Wt_edge (face_del' hfi (by simp [card_del, c]) j) (by simp [c])
    rw [Dfun_3]
    linear_combination (-(√(2 - sOf v) * wOf (del v i) j / 2)) * e1 -
      (√(2 - sOf v) * √(sOf v - sOf (del v i)) / 2) * e2 -
      (√(2 - sOf v) * √(sOf v - sOf (del v i)) * √(sOf (del v i) - sOf (del (del v i) j)) / 2) * e3
  · -- five sites
    refine ⟨√(Wt v), Real.sqrt_pos.mpr hW,
      fun h =>
          absurd (c.symm.trans h) (by norm_num), fun h => absurd (c.symm.trans h) (by norm_num),
      fun h => absurd (c.symm.trans h) (by norm_num), ?_⟩
    intro _ i j l
    have hfi := face_del' hface (by omega) i
    have hfj := face_del' hfi (by simp [c]) j
    have e1 := w_step hface (by omega) i
    have e2 := w_step hfi (by simp [c]) j
    have e3 := w_step hfj (by simp [c]) l
    have e4 := sqrt_Wt_edge (face_del' hfj (by simp [c]) l)
      (by simp [c])
    rw [Dfun_4]
    linear_combination (-(wOf (del v i) j * wOf (del (del v i) j) l / 2)) * e1 -
      (√(sOf v - sOf (del v i)) * wOf (del (del v i) j) l / 2) * e2 -
      (√(sOf v - sOf (del v i)) * √(sOf (del v i) - sOf (del (del v i) j)) / 2) * e3 -
      (√(sOf v - sOf (del v i)) * √(sOf (del v i) - sOf (del (del v i) j)) *
        √(sOf (del (del v i) j) - sOf (del (del (del v i) j) l)) / 2) * e4

end D4Packing.CellBounds.DeletionLaw
