/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Bridge.Theorem
import D4Packing.Bridge.Fmax
import D4Packing.Bridge.Attain
import D4Packing.Capture.Defs

/-!
# From the definitions of `D4Packing.Bridge` to those of `D4Packing.Capture`

The two folders define codes, labelings and `𝓕` alike, on the same `ℝ⁴` and `O(4)`; they list the
roots in different orders, and `D4Packing.Capture` defines `d(W)` as the minimum over labelings of
`√t_σ`. This file matches the two and proves, in the terms of `D4Packing.Capture`, what the proof of
Proposition 5.2 takes from Lemma 5.6 (every `(4,24,1003/2000)` code has `𝓕 < 17.83`) and
Proposition 5.5; and it derives `PropCapture` from the statement of Proposition 5.3 in
`D4Packing.Capture`.
-/

namespace D4Packing.Bridge
open Finset
noncomputable section

/-- The doubled coordinates of the roots as `D4Packing.Capture.rootCoord` lists them. -/
def rootZC (r : Fin 24) (k : Fin 4) : ℤ :=
  if r.val < 8 then
    (if k.val = r.val / 2 then (if r.val % 2 = 0 then 2 else -2) else 0)
  else
    (if (r.val - 8) % 2 = 0 then 1 else -1) *
      (if k.val = 0 then 1 else if Nat.testBit ((r.val - 8) / 2) (k.val - 1) then -1 else 1)

theorem rootCoordC_eq (r : Fin 24) (k : Fin 4) :
    D4Packing.Capture.rootCoord r k = (rootZC r k : ℝ) / 2 := by
  simp only [D4Packing.Capture.rootCoord, rootZC]
  split_ifs <;> push_cast <;> ring

theorem tauC_ex :
    ∀ r : Fin 24, ∃ j : Fin 24, ∀ k : Fin 4, rootZC j k = root2 r k := by decide +kernel

/-- The index in `D4Packing.Capture.rootCoord` of the root `r` of `D4Packing.Bridge.root`. -/
def tauC (r : Fin 24) : Fin 24 := (tauC_ex r).choose

theorem tauC_spec (r : Fin 24) (k : Fin 4) : rootZC (tauC r) k = root2 r k :=
    (tauC_ex r).choose_spec k

theorem tauC_inj : Function.Injective tauC := fun r r' h =>
  root2_inj r r' (fun k => by rw [← tauC_spec, ← tauC_spec, h])

/-- `tauC` as a permutation. -/
def tauCE : Equiv.Perm (Fin 24) :=
    Equiv.ofBijective tauC (Finite.injective_iff_bijective.mp tauC_inj)

theorem root_tauC (r : Fin 24) : D4Packing.Capture.root (tauCE r) = root r := by
  have h : D4Packing.Capture.rootCoord (tauC r) = fun c => (root2 r c : ℝ) / 2 := by
    funext k
    rw [rootCoordC_eq, tauC_spec]
  show WithLp.toLp 2 (D4Packing.Capture.rootCoord (tauC r)) =
      WithLp.toLp 2 fun c => (root2 r c : ℝ) / 2
  rw [h]

theorem err_eqC (W : Fin 24 → E4) (σ : Equiv.Perm (Fin 24)) (Q : O4) :
    err W σ Q = D4Packing.Capture.errQ W (σ.trans tauCE) Q := by
  unfold err D4Packing.Capture.errQ
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Equiv.trans_apply, root_tauC]

theorem tsig_eqC (W : Fin 24 → E4) (σ : Equiv.Perm (Fin 24)) :
    tsig W σ = D4Packing.Capture.tsig W (σ.trans tauCE) := by
  unfold tsig D4Packing.Capture.tsig
  exact iInf_congr fun Q => err_eqC W σ Q

theorem adjacent_iffC (r s : Fin 24) :
    D4Packing.Capture.Adjacent (tauCE r) (tauCE s) ↔ Adjacent r s := by
  unfold D4Packing.Capture.Adjacent Adjacent
  rw [root_tauC, root_tauC]

theorem fen_eqC (W : Fin 24 → E4) : D4Packing.Capture.Fen W = Fen W := rfl

theorem isCode_ofC {a : ℝ} {W : Fin 24 → E4} (h : D4Packing.Capture.IsCode a W) :
    IsCode a W := ⟨h.1, h.2⟩

/-- What the proof of Proposition 5.2 takes from Lemma 5.6: every `(4,24,1003/2000)` code has
`𝓕 < 17.83` (`D4Packing.Capture.LemFmaxUse`, written out). -/
theorem lem_fmax_use_C : ∀ W : Fin 24 → D4Packing.Capture.E4,
    D4Packing.Capture.IsCode (1003 / 2000) W →
    D4Packing.Capture.Fen W < 1783 / 100 := by
  intro W hW
  rw [fen_eqC]
  have h := lem_fmax W (isCode_ofC hW)
  norm_num at h ⊢
  exact h

theorem labDist_le_C {W : Fin 24 → E4} (h : labDist W ≤ 3 / 5) :
    D4Packing.Capture.labDist W ≤ 3 / 5 := by
  obtain ⟨σ, Q, hQ⟩ := (labDist_le_iff W (by norm_num)).mp h
  unfold D4Packing.Capture.labDist
  refine (ciInf_le (Set.finite_range _).bddBelow (σ.trans tauCE)).trans ?_
  have h1 : D4Packing.Capture.tsig W (σ.trans tauCE) ≤ (3 / 5 : ℝ) ^ 2 := by
    rw [← tsig_eqC]
    exact (tsig_le_err W σ Q).trans hQ
  calc Real.sqrt (D4Packing.Capture.tsig W (σ.trans tauCE))
        ≤ Real.sqrt ((3 / 5 : ℝ) ^ 2) := Real.sqrt_le_sqrt h1
    _ = 3 / 5 := Real.sqrt_sq (by norm_num)

/-- **Proposition 5.5.** Every `(4,24,318/625)` code with `𝓕 < 1` has labeling distance at most
`3/5`. (In the definitions of `D4Packing.Capture`, as `D4Packing.Capture.ThmBridgeAt 1` written out,
with the hypotheses of `thm_bridge_of_lemC26`.) -/
theorem thm_bridge_at_one_C (hcap : PropCapture) (hC : LemC26)
    (h9 : TriM9Check) (h10 : TriM10Check) (h11 : TriM11Check) (hB : BoxesCheck) (hL : LineRowsCheck)
    (hX : ExclChecks) : ∀ W : Fin 24 → D4Packing.Capture.E4,
    D4Packing.Capture.IsCode (318 / 625) W → D4Packing.Capture.Fen W < 1 →
    D4Packing.Capture.labDist W ≤ 3 / 5 := by
  intro W hW hF
  rw [fen_eqC] at hF
  exact labDist_le_C (thm_bridge_of_lemC26 hcap hC h9 h10 h11 hB hL hX W (isCode_ofC hW) hF)

/-- `PropCapture` from the statement of Proposition 5.3 in the definitions of `D4Packing.Capture`
(`D4Packing.Capture.PropCapture`, with `D4Packing.Capture.CaptureHyp` written out). -/
theorem propCapture_of_C
    (h : ∀ (W : Fin 24 → D4Packing.Capture.E4) (σ : Equiv.Perm (Fin 24)),
      ((∀ i, ‖W i‖ = 1) ∧ ∀ i j,
          D4Packing.Capture.Adjacent (σ i) (σ j) → inner ℝ (W i) (W j) ≤ (318 / 625 : ℝ)) →
      D4Packing.Capture.tsig W σ ≤ 3 / 4 →
          D4Packing.Capture.tsig W σ < 598 / 10000) : PropCapture := by
  intro W σ hW hadj ht
  rw [tsig_eqC] at ht ⊢
  have := h W (σ.trans tauCE) ⟨hW, fun i j hij => hadj i j (by
    rw [Equiv.trans_apply, Equiv.trans_apply] at hij
    exact (adjacent_iffC _ _).mp hij)⟩ ht
  norm_num at this ⊢
  exact this

end

end D4Packing.Bridge
