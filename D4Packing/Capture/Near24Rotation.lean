/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Capture.Pole
import D4Packing.Rigidity.Rotation

/-!
# Theorem 5.1 with a rotation, from the checks

Theorem 5.1 as the paper states it, with a rotation `Q` and a bijection `σ`, from the checks of
`thm_k5015_from_checks`: Propositions 5.2 and 5.3 discharged as in `thm_near24_from_checks`, then
`Rigidity.thm_near24_rotation`.
-/

open Matrix

namespace D4Packing.Capture.Files

/-- **Theorem 5.1**, with a rotation, from the checks of `thm_k5015_from_checks`: for
`0 ≤ ε ≤ 3/2000` and unit vectors `w_1, …, w_24` of `ℝ⁴` with `⟨w_i, w_j⟩ ≤ 1/2 + ε` for `i ≠ j`,
there are a bijection `σ` and a rotation `Q` (`Q ∈ O(4)`, `det Q = 1`) with
`Σ_i |w_i − Q u_{σ(i)}|² ≤ (27ε)²`. -/
theorem thm_near24_rotation_from_checks (hA : CapADataCheck) (hB : CapBDataCheck)
    (h26 : D4Packing.Bridge.C26CoverCheck) (h18 : D4Packing.Bridge.C18CoverCheck)
    (h9 : D4Packing.Bridge.TriM9Check) (h10 : D4Packing.Bridge.TriM10Check)
    (h11 : D4Packing.Bridge.TriM11Check)
    (hb : D4Packing.Bridge.BoxesCheck) (hl : D4Packing.Bridge.LineRowsCheck)
    (hx : D4Packing.Bridge.ExclChecks)
    (hZ : D4Packing.SlicePolynomials.ZonalIdentity)
    (hlo : SliceFileCoeff fileProg fileCertLo (17 / 5) 2)
    (hhi : SliceFileCoeff fileProg fileCertHi (89 / 10) (25 / 2))
    (htop : SliceFileCoeff fileProg fileCertTop (154 / 5) 150)
    (ε : ℝ) (w : Fin 24 → Fin 4 → ℝ) (hε0 : 0 ≤ ε) (hε : ε ≤ 3 / 2000)
    (hw : ∀ i, w i ⬝ᵥ w i = 1) (hW : ∀ i j, i ≠ j → w i ⬝ᵥ w j ≤ 1 / 2 + ε) :
    ∃ σ : Equiv.Perm (Fin 24), ∃ Q ∈ orthogonalGroup (Fin 4) ℝ,
      Q.det = 1 ∧ D4Packing.Rigidity.labErr w σ Q ≤ (27 * ε) ^ 2 :=
  D4Packing.Rigidity.thm_near24_rotation
    (D4Packing.Rigidity.ToCapture.thm_k5015_of
      (thm_k5015_from_checks hA hB h26 h18 h9 h10 h11 hb hl hx hZ hlo hhi htop))
    (D4Packing.Rigidity.ToCapture.prop_capture_of (prop_capture_of_data hA hB))
    ε w hε0 hε hw hW

end D4Packing.Capture.Files
