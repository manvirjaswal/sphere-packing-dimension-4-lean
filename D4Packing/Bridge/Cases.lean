/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Bridge.Count
import D4Packing.Bridge.FarError
import D4Packing.Bridge.Attain

/-!
# The cases of the proof of Proposition 5.5

The proof of Proposition 5.5 bounds `𝓕` from below by cases on the number `m` of nearly antipodal
pairs and, for `m = 12`, on the total defect `Σ` (the table of Appendix D). The bounds for `m ≤ 11`
and for `m = 12`, `Σ ≥ 3/10` are stated here with their constants, and a far code is shown to
satisfy the hypothesis of a gap at `R² = 3/4`.
-/

namespace D4Packing.Bridge
open Finset
noncomputable section

/-- The hypothesis of a gap at `R²` (Section D.4): every labeling sending the nearly antipodal pairs
to opposite roots has error greater than `R²` in every orientation. -/
def FarAt (R2 : ℝ) (W : Fin 24 → E4) : Prop :=
  ∀ σ : Equiv.Perm (Fin 24), (∀ i j, Strong W i j → Opposite (σ i) (σ j)) → ∀ Q : O4, R2 < err W σ Q

/-- Every `(4,24,318/625)` code with `m ≤ 8` has `𝓕 ≥ 2.4181989` (Section D.1; the paper prints
`2.41`). -/
def CaseM8 : Prop :=
    ∀ W : Fin 24 → E4, IsCode (318 / 625) W → mStrong W ≤ 8 → (2.4181989 : ℝ) ≤ Fen W

/-- Every `(4,24,318/625)` code with `m = 9` has `𝓕 ≥ 1.5991602` (Section D.2; the paper prints
`1.59`). -/
def CaseM9 : Prop :=
    ∀ W : Fin 24 → E4, IsCode (318 / 625) W → mStrong W = 9 → (1.5991602 : ℝ) ≤ Fen W

/-- Every `(4,24,318/625)` code with `m = 10` has `𝓕 ≥ 1.4082434` (Section D.2; the paper prints
`1.40`). -/
def CaseM10 : Prop :=
    ∀ W : Fin 24 → E4, IsCode (318 / 625) W → mStrong W = 10 → (1.4082434 : ℝ) ≤ Fen W

/-- Every `(4,24,318/625)` code with `m = 11` has `𝓕 ≥ 1.0769207` (Section D.2; the paper prints
`1.07`). -/
def CaseM11 : Prop :=
    ∀ W : Fin 24 → E4, IsCode (318 / 625) W → mStrong W = 11 → (1.0769207 : ℝ) ≤ Fen W

/-- Every `(4,24,318/625)` code with `m = 12` and `Σ ≥ 3/10` has `𝓕 ≥ 1.3868673` (item (a) of
Section D.5, where the paper prints `1.38`; the code need not be far). -/
def CaseTop : Prop := ∀ W : Fin 24 → E4, IsCode (318 / 625) W → mStrong W = 12 → 3 / 10 ≤ SigmaW W →
  (1.3868673 : ℝ) ≤ Fen W

/-- A far code satisfies the hypothesis of a gap at `R² = 3/4` (by Lemma D.3). -/
theorem farAt_of_far (hcap : PropCapture) {W : Fin 24 → E4} (hW : IsCode (318 / 625) W)
    (hfar : Far W) :
    FarAt (3 / 4) W := fun σ _ Q => lem_farerror hcap W hW hfar σ Q

end

end D4Packing.Bridge
