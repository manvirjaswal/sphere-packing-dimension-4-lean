/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Bridge.RowM8
import D4Packing.Bridge.RowM12High
import D4Packing.Bridge.RowsM9To11

/-!
# Proposition 5.5 with its constant as a parameter

The case split of the proof of Proposition 5.5 by the rows of the table of Appendix D, with the
constant `1` replaced by any `c ≤ 1.0769207`. The rows `m ≤ 8` and `m = 12`, `Σ ≥ 3/10` are proved;
the rows `m = 9, 10, 11` rest on three finite checks of (D.3); the row `m = 12`, `Σ ≤ 3/10` is a
hypothesis.
-/

namespace D4Packing.Bridge
noncomputable section

/-- The case split of the proof of Proposition 5.5, for a constant `c`: a far `(4,24,318/625)` code
has `𝓕 ≥ c`, given a bound `≥ c` in each of the six cases `m ≤ 8`, `m = 9`, `m = 10`, `m = 11`,
(`m = 12`, `Σ ≥ 3/10`), (`m = 12`, `Σ ≤ 3/10`, every labeling sending the nearly antipodal pairs to
opposite roots has error `> 3/4` in every orientation). -/
theorem far_bound_param (c : ℝ) (hcap : PropCapture)
    (c8 : ∀ W : Fin 24 → E4, IsCode (318 / 625) W → mStrong W ≤ 8 → c ≤ Fen W)
    (c9 : ∀ W : Fin 24 → E4, IsCode (318 / 625) W → mStrong W = 9 → c ≤ Fen W)
    (c10 : ∀ W : Fin 24 → E4, IsCode (318 / 625) W → mStrong W = 10 → c ≤ Fen W)
    (c11 : ∀ W : Fin 24 → E4, IsCode (318 / 625) W → mStrong W = 11 → c ≤ Fen W)
    (cTop : ∀ W : Fin 24 → E4,
        IsCode (318 / 625) W → mStrong W = 12 → 3 / 10 ≤ SigmaW W → c ≤ Fen W)
    (cLow : ∀ W : Fin 24 → E4, IsCode (318 / 625) W → mStrong W = 12 → FarAt (3 / 4) W →
      SigmaW W ≤ 3 / 10 → c ≤ Fen W)
    (W : Fin 24 → E4) (hW : IsCode (318 / 625) W) (hfar : Far W) : c ≤ Fen W := by
  have hm := mStrong_le hW
  by_cases h8 : mStrong W ≤ 8
  · exact c8 W hW h8
  by_cases h9 : mStrong W = 9
  · exact c9 W hW h9
  by_cases h10 : mStrong W = 10
  · exact c10 W hW h10
  by_cases h11 : mStrong W = 11
  · exact c11 W hW h11
  have h12 : mStrong W = 12 := by omega
  by_cases s1 : 3 / 10 ≤ SigmaW W
  · exact cTop W hW h12 s1
  · exact cLow W hW h12 (farAt_of_far hcap hW hfar) (not_le.mp s1).le

/-- Proposition 5.5 with the constant `1` replaced by any `c ≤ 1.0769207`: every
`(4,24,318/625)` code with `𝓕 < c` has labeling distance at most `3/5`, given Proposition 5.3, the
three checks of (D.3) for `m = 9, 10, 11`, and `𝓕 ≥ c` for every code with `m = 12`, `Σ ≤ 3/10` that
satisfies the hypothesis of a gap at `R² = 3/4`. -/
theorem thm_bridge_param (c : ℝ) (hc : c ≤ 1.0769207) (hcap : PropCapture)
    (h9 : TriM9Check) (h10 : TriM10Check) (h11 : TriM11Check)
    (cLow : ∀ W : Fin 24 → E4, IsCode (318 / 625) W → mStrong W = 12 → FarAt (3 / 4) W →
      SigmaW W ≤ 3 / 10 → c ≤ Fen W)
    (W : Fin 24 → E4) (hW : IsCode (318 / 625) W) (hF : Fen W < c) : labDist W ≤ 3 / 5 := by
  by_contra hfar
  have hfar' : Far W := not_le.mp hfar
  have := far_bound_param c hcap
    (fun W hW h => by have := caseM8 W hW h; norm_num at this hc ⊢; linarith)
    (fun W hW h => by have := caseM9 h9 W hW h; norm_num at this hc ⊢; linarith)
    (fun W hW h => by have := caseM10 h10 W hW h; norm_num at this hc ⊢; linarith)
    (fun W hW h => by have := caseM11 h11 W hW h; norm_num at this hc ⊢; linarith)
    (fun W hW h s => by have := caseTop W hW h s; norm_num at this hc ⊢; linarith)
    cLow W hW hfar'
  linarith

end

end D4Packing.Bridge
