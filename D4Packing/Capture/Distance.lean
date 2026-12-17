/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Capture.Statements

/-!
# The covering step of the proof of Proposition 5.2

In the proof of Proposition 5.2 (Section 5.3), Proposition 5.7 puts `𝓕(W)` outside three open
intervals `(φ/2 − √(φ²/4 − V), φ/2 + √(φ²/4 − V))`. Each is proved to contain a given interval:
`q(x) = φx − x² − V` is concave, so `q > 0` strictly inside an interval at whose ends `q ≥ 0`
(`quad_pos`), and the six end values are exact rational comparisons. Here `V` is the exact value
`V_CERT` of each certificate, and the intervals `(0.7472, 2.6528)`, `(1.7027, 7.1973)`,
`(5.9948, 24.8052)` cover `[0.7472, 24.8]`; so Proposition 5.5 with any constant `c > 0.7472` in
place of `1` gives Proposition 5.2 (`thm_k5015_c`).
-/

open scoped RealInnerProductSpace

namespace D4Packing.Capture

/-- The concavity step of the covering in the proof of Proposition 5.2. -/
lemma quad_pos {φ V a b x : ℝ} (ha : V ≤ φ * a - a ^ 2) (hb : V ≤ φ * b - b ^ 2)
    (hax : a < x) (hxb : x < b) : V < φ * x - x ^ 2 := by
  have h1 : 0 ≤ (b - x) * (φ * a - a ^ 2 - V) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ (x - a) * (φ * b - b ^ 2 - V) := mul_nonneg (by linarith) (by linarith)
  have hba : 0 < b - a := by linarith
  have h3 : 0 < (b - a) * (x - a) * (b - x) := by
    have : 0 < x - a := by linarith
    have : 0 < b - x := by linarith
    positivity
  have key : (b - a) * (φ * x - x ^ 2 - V) =
      (b - x) * (φ * a - a ^ 2 - V) + (x - a) * (φ * b - b ^ 2 - V) +
          (b - a) * (x - a) * (b - x) := by ring
  have hpos : 0 < (b - a) * (φ * x - x ^ 2 - V) := by rw [key]; linarith
  have := (pos_iff_pos_of_mul_pos hpos).mp hba
  linarith

lemma lo_ends : ((Vlo : ℚ) : ℝ) ≤ (17 / 5 : ℝ) * (7472 / 10000) - (7472 / 10000) ^ 2 ∧
    ((Vlo : ℚ) : ℝ) ≤ (17 / 5 : ℝ) * (26528 / 10000) - (26528 / 10000) ^ 2 := by
  constructor <;> (unfold Vlo; push_cast; norm_num)

lemma hi_ends : ((Vhi : ℚ) : ℝ) ≤ (89 / 10 : ℝ) * (17027 / 10000) - (17027 / 10000) ^ 2 ∧
    ((Vhi : ℚ) : ℝ) ≤ (89 / 10 : ℝ) * (71973 / 10000) - (71973 / 10000) ^ 2 := by
  constructor <;> (unfold Vhi; push_cast; norm_num)

lemma top_ends : ((Vtop : ℚ) : ℝ) ≤ (154 / 5 : ℝ) * (59948 / 10000) - (59948 / 10000) ^ 2 ∧
    ((Vtop : ℚ) : ℝ) ≤ (154 / 5 : ℝ) * (248052 / 10000) - (248052 / 10000) ^ 2 := by
  constructor <;> (unfold Vtop; push_cast; norm_num)

/-- The covering step of the proof of Proposition 5.2, with the exact values `V_CERT`: a number
`F < 17.83` with `φF − F² ≤ V_CERT` for the three pairs is less than any `c > 0.7472`. -/
lemma cover_c (c : ℝ) (hc : 7472 / 10000 < c) (F : ℝ) (hF : F < 1783 / 100)
    (h1 : (17 / 5 : ℝ) * F - F ^ 2 ≤ ((Vlo : ℚ) : ℝ))
    (h2 : (89 / 10 : ℝ) * F - F ^ 2 ≤ ((Vhi : ℚ) : ℝ))
    (h3 : (154 / 5 : ℝ) * F - F ^ 2 ≤ ((Vtop : ℚ) : ℝ)) :
    F < c := by
  by_contra hge
  push Not at hge
  rcases lt_or_ge F (26 / 10) with hA | hA
  · have := quad_pos lo_ends.1 lo_ends.2 (by linarith) (by linarith : F < 26528 / 10000)
    linarith
  rcases lt_or_ge F 7 with hB | hB
  · have := quad_pos hi_ends.1 hi_ends.2 (by linarith : (17027 / 10000 : ℝ) < F) (by linarith)
    linarith
  · have := quad_pos top_ends.1 top_ends.2 (by linarith : (59948 / 10000 : ℝ) < F) (by linarith)
    linarith

/-- Proposition 5.2, from Proposition 5.5 with any constant `c > 0.7472` in place of `1`, the bound
of Lemma 5.6 and Proposition 5.7 with the exact values `V_CERT`. -/
theorem thm_k5015_c (c : ℝ) (hc : 7472 / 10000 < c) (H58 : ThmBridgeAt c) (H59 : LemFmaxUse)
    (H510 : PropSlicesVcert) :
    ThmK5015 := by
  intro W hW
  obtain ⟨Hlo, Hhi, Htop⟩ := H510
  have h1 := Hlo W hW
  have h2 := Hhi W hW
  have h3 := Htop W hW
  simp only [sliceLo, sliceHi, sliceTop] at h1 h2 h3
  push_cast at h1 h2 h3
  have key := cover_c c hc (Fen W) (H59 W hW) h1 h2 h3
  have hW' : IsCode (318 / 625) W := ⟨hW.1, fun i j h => (hW.2 i j h).trans (by norm_num)⟩
  exact H58 W hW' key

end D4Packing.Capture
