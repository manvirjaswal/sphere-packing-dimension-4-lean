/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Capture.Distance

/-!
# Proposition 5.7 and the proof of Proposition 5.2

Proposition 5.7 at its printed constants from the exact values `V_CERT` of its certificates, and
the proof of Proposition 5.2 in Section 5.3 from Propositions 5.5 and 5.7 and Lemma 5.6.
-/

namespace D4Packing.Capture

/-- **Proposition 5.7.** Every `(4,24,1003/2000)` code satisfies `φ𝓕 − 𝓕² ≤ V` for each of the
three pairs `(φ, V) = (17/5, 2), (89/10, 25/2), (154/5, 150)`. -/
def PropSlices : Prop :=
  SliceStmt ⟨17 / 5, 2⟩ ∧ SliceStmt ⟨89 / 10, 25 / 2⟩ ∧ SliceStmt ⟨154 / 5, 150⟩

/-- The covering step of the proof of Proposition 5.2: by the three inequalities `F` lies outside
three open intervals that cover `[1, 24.7]`, here the subintervals `(0.757, 2.643)`,
`(1.748, 7.152)` and `(6.065, 24.735)`; with `F < 17.83` this gives `F < 1`. -/
lemma cover_page (F : ℝ) (hF : F < 1783 / 100)
    (h1 : (17 / 5 : ℝ) * F - F ^ 2 ≤ 2) (h2 : (89 / 10 : ℝ) * F - F ^ 2 ≤ 25 / 2)
    (h3 : (154 / 5 : ℝ) * F - F ^ 2 ≤ 150) : F < 1 := by
  by_contra hge
  push_neg at hge
  rcases lt_or_ge F (26 / 10) with hA | hA
  · have := quad_pos (φ := 17 / 5) (V := 2) (a := 757 / 1000) (b := 2643 / 1000) (x := F)
      (by norm_num) (by norm_num)
      (by linarith) (by linarith)
    linarith
  rcases lt_or_ge F 7 with hB | hB
  · have := quad_pos (φ := 89 / 10) (V := 25 / 2) (a := 1748 / 1000) (b := 7152 / 1000)
      (x := F) (by norm_num)
      (by norm_num) (by linarith) (by linarith)
    linarith
  · have := quad_pos (φ := 154 / 5) (V := 150) (a := 6065 / 1000) (b := 24735 / 1000)
      (x := F) (by norm_num)
      (by norm_num) (by linarith) (by linarith)
    linarith

/-- **Proposition 5.2**, from Proposition 5.5, the bound `𝓕 < 17.83` of Lemma 5.6 and Proposition
5.7, as in its proof in Section 5.3. -/
theorem thm_k5015_page (H58 : ThmBridgeAt 1) (H59 : LemFmaxUse) (H : PropSlices) : ThmK5015 := by
  intro W hW
  obtain ⟨Hlo, Hhi, Htop⟩ := H
  have h1 := Hlo W hW
  have h2 := Hhi W hW
  have h3 := Htop W hW
  push_cast at h1 h2 h3
  have key := cover_page (Fen W) (H59 W hW) h1 h2 h3
  have hW' : IsCode (318 / 625) W := ⟨hW.1, fun i j h => (hW.2 i j h).trans (by norm_num)⟩
  exact H58 W hW' key

end D4Packing.Capture
