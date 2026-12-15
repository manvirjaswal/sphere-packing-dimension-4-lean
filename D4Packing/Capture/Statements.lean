/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Capture.Defs

/-!
# The statements of Section 5

Theorem 5.1, Proposition 5.2, Proposition 5.3, Proposition 5.5 with its constant as a parameter,
the consequence of Lemma 5.6 that the proof of Proposition 5.2 uses, Proposition 5.7 for one pair
`(φ, V)` and Lemma 5.8, each as a `Prop`, with the exact values `V_CERT` of the three certificates
of Proposition 5.7.
-/

open scoped RealInnerProductSpace
open Finset

namespace D4Packing.Capture

/-- **Proposition 5.2.** Every `(4,24,1003/2000)` code has labeling distance at most `3/5`. -/
def ThmK5015 : Prop := ∀ W : Fin 24 → E4, IsCode (1003 / 2000) W → labDist W ≤ 3 / 5

/-- The hypotheses of Proposition 5.3: `W` is 24 unit vectors of `ℝ⁴` and `σ` a labeling with
`⟨w_i, w_j⟩ ≤ 318/625` whenever `u_{σ(i)}` and `u_{σ(j)}` are adjacent. -/
def CaptureHyp (W : Fin 24 → E4) (σ : Equiv.Perm (Fin 24)) : Prop :=
  (∀ i, ‖W i‖ = 1) ∧ ∀ i j, Adjacent (σ i) (σ j) → ⟪W i, W j⟫ ≤ 318 / 625

/-- **Proposition 5.3.** Let `W` be 24 unit vectors of `ℝ⁴` and `σ` a labeling with
`⟨w_i, w_j⟩ ≤ 318/625` whenever `u_{σ(i)}` and `u_{σ(j)}` are adjacent. If `t_σ(W) ≤ 3/4`, then
`t_σ(W) < 0.0598`. -/
def PropCapture : Prop :=
  ∀ W σ, CaptureHyp W σ → tsig W σ ≤ 3 / 4 → tsig W σ < 598 / 10000

/-- The defect `1 + ⟨w_i, w_{i'}⟩` of the `m`-th pair `{i, i'}` that `σ` sends to opposite roots
(`i = σ⁻¹(2m)`, `i' = σ⁻¹(2m+1)`). -/
noncomputable def pairDefect (W : Fin 24 → E4) (σ : Equiv.Perm (Fin 24)) (m : Fin 12) : ℝ :=
  1 + ⟪W (σ.symm (oppA m)), W (σ.symm (oppB m))⟫

/-- For `W`, `σ` as in Proposition 5.3, with defects `ε_i = 1 + ⟨w_i, w_{i'}⟩` on the 12 pairs
`{i, i'}` sent to opposite roots: if every `ε_i ≤ 13/100` and `7/100 ≤ Σ ε_i ≤ 1/5`, then
`t_σ(W) > 1`. -/
def PropPartner : Prop :=
  ∀ W σ, CaptureHyp W σ → (∀ m, pairDefect W σ m ≤ 13 / 100) →
    7 / 100 ≤ ∑ m, pairDefect W σ m → ∑ m, pairDefect W σ m ≤ 1 / 5 → 1 < tsig W σ

/-- A pair `(φ, V)` of Proposition 5.7. -/
structure SliceBound where
  /-- The slope `φ`. -/
  phi : ℚ
  /-- The bound `V`. -/
  V : ℚ

/-- **Proposition 5.7** for one pair `(φ, V)`: every `(4,24,1003/2000)` code satisfies
`φ𝓕 − 𝓕² ≤ V`. -/
def SliceStmt (c : SliceBound) : Prop :=
  ∀ W : Fin 24 → E4, IsCode (1003 / 2000) W → (c.phi : ℝ) * Fen W - Fen W ^ 2 ≤ c.V

/-! ### Further statements of Section 5 -/

/-- Every `(4,24,318/625)` code with `𝓕 < c` has labeling distance at most `3/5`; for `c = 1` this
is Proposition 5.5. -/
def ThmBridgeAt (c : ℝ) : Prop :=
  ∀ W : Fin 24 → E4, IsCode (318 / 625) W → Fen W < c → labDist W ≤ 3 / 5

/-- What the proof of Proposition 5.2 takes from Lemma 5.6, its first part applied to the numbers
of its second part: every `(4,24,1003/2000)` code has `𝓕 ≤ 552c₀ + 24Σ c_k < 17.83`. -/
def LemFmaxUse : Prop :=
  ∀ W : Fin 24 → E4, IsCode (1003 / 2000) W → Fen W < 1783 / 100

/-- **Theorem 5.1.** Let `0 ≤ ε ≤ 3/2000`. Every `(4,24,1/2 + ε)` code has labeling distance at
most `27ε`. (This is the second of the three statements of the theorem.) -/
def ThmNear24 : Prop :=
  ∀ (ε : ℝ) (W : Fin 24 → E4), 0 ≤ ε → ε ≤ 3 / 2000 → IsCode (1 / 2 + ε) W → labDist W ≤ 27 * ε

/-- **Lemma 5.8.** Let 24 points of `ℝ⁴` have norms `s_1, …, s_24 ≥ 2` and one more point have norm
`s_25 ∈ [2, 2.64]`, all at mutual distances at least `2`. Then `Σ_{i≤24} (s_i − 2) > S_*`. (Here
`S_* = 9/500` is written out.) -/
def LemStabpole : Prop :=
  ∀ (p : Fin 24 → E4) (q : E4),
    (∀ i, 2 ≤ ‖p i‖) → (2 ≤ ‖q‖ ∧ ‖q‖ ≤ 264 / 100) →
    (∀ i j, i ≠ j → 2 ≤ dist (p i) (p j)) → (∀ i, 2 ≤ dist (p i) q) →
    (9 / 500 : ℝ) < ∑ i, (‖p i‖ - 2)

end D4Packing.Capture

namespace D4Packing.Capture

/-- The exact value `V_CERT = 1.98197…` of the certificate of Proposition 5.7 for `φ = 17/5`. -/
def Vlo : ℚ :=
  72097763193147020397196791605101743198146247219125303752129571343208097273060223082541518913592645790577021207218964268502143388661 /
  36376697721819392204589048644316126765690489566150991270114039200249381493054224816390561460509461322561375698944000000000000000000

/-- The exact value `V_CERT = 12.25473…` of the certificate of Proposition 5.7 for `φ = 89/10`. -/
def Vhi : ℚ :=
  556825242485287410120852207474780865008699619763609587302928238594699276209178862388901842198621357902089525716818227846133307674661 /
  45437560158023489896574599222387542956411930190686769315417169843534941718430368726700298381075920553089483931648000000000000000000

/-- The exact value `V_CERT = 148.70194…` of the certificate of Proposition 5.7 for `φ = 154/5`. -/
def Vtop : ℚ :=
  230570799677376488473079351275818658405602670303688580000487266577681849437876864137744415879871628509406761001718781271635376577162053 /
  1550556740392551592720608198463974903387557117757186002888610920910629886141436332798647682254215788874178639167488000000000000000000

/-- The pair `(17/5, V_CERT)` of the first certificate of Proposition 5.7. -/
def sliceLo : SliceBound := ⟨17 / 5, Vlo⟩
/-- The pair `(89/10, V_CERT)` of the second certificate of Proposition 5.7. -/
def sliceHi : SliceBound := ⟨89 / 10, Vhi⟩
/-- The pair `(154/5, V_CERT)` of the third certificate of Proposition 5.7. -/
def sliceTop : SliceBound := ⟨154 / 5, Vtop⟩

/-- Proposition 5.7 with the exact values `V_CERT` of the three certificates in place of `2`,
`25/2` and `150`. -/
def PropSlicesVcert : Prop := SliceStmt sliceLo ∧ SliceStmt sliceHi ∧ SliceStmt sliceTop

end D4Packing.Capture
