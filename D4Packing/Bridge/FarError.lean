/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Bridge.Roots
import D4Packing.Bridge.Matching
import D4Packing.Bridge.Inputs

/-!
# Lemma D.3: far codes have large error

Lemma D.3, from Proposition 5.3 (taken as the hypothesis `PropCapture`), and the total defect `Σ` of
a code with `m = 12` as a sum over the points (`sigma_eq_half_sum`).
-/

namespace D4Packing.Bridge
open Finset

/-- **Lemma D.3.** If `W` is far, then for every labeling `σ` and every `Q ∈ O(4)`,
`Σ_i |w_i − Q u_σ(i)|² > 3/4`. (With Proposition 5.3 as a hypothesis; `W` is a
`(4,24,318/625)` code, as throughout Appendix D.) -/
theorem lem_farerror (hcap : PropCapture) (W : Fin 24 → E4) (hW : IsCode (318 / 625) W)
    (hfar : Far W) (σ : Equiv.Perm (Fin 24)) (Q : O4) : 3 / 4 < err W σ Q := by
  by_contra h
  push Not at h
  have h1 : tsig W σ ≤ 3 / 4 := (tsig_le_err W σ Q).trans h
  have h2 := hcap W σ hW.unit
    (fun i j hadj => hW.cap i j (fun e => hadj.ne (by rw [e]))) h1
  have h3 := hfar.tsig_gt σ
  norm_num at h2
  linarith

/-- For a code in which every point lies in a nearly antipodal pair, the total defect `Σ` is half
the sum over the points of `1 + x_{i π(i)}`, `π` any map sending each point to its partner. -/
theorem sigma_eq_half_sum {W : Fin 24 → E4} (hW : IsCode (318 / 625) W) (π : Fin 24 → Fin 24)
    (hπ : ∀ i, Strong W i (π i)) :
    SigmaW W = (1 / 2) * ∑ i, (1 + inner ℝ (W i) (W (π i))) := by
  classical
  set f : Fin 24 → Fin 24 → ℝ := fun i j =>
    if inner ℝ (W i) (W j) < -(87 / 100 : ℝ) then 1 + inner ℝ (W i) (W j) else 0 with hf
  have hsym : ∀ i j, f i j = f j i := fun i j => by
    simp only [hf]; rw [real_inner_comm]
  have hdiag : ∀ i, f i i = 0 := fun i => by
    simp only [hf]
    rw [inner_self_of_unit (hW.unit i)]
    norm_num
  have h := sum_sum_eq_two_psum f hsym
  have hrow : ∀ i, ∑ j, f i j = 1 + inner ℝ (W i) (W (π i)) := fun i => by
    rw [Finset.sum_eq_single (π i)]
    · simp only [hf]
      exact ite_eq_left (hπ i)
    · intro j _ hj
      simp only [hf]
      exact ite_eq_right (fun hs => hj (strong_unique hW hs (hπ i)))
    · intro hn; exact absurd (Finset.mem_univ _) hn
  rw [Finset.sum_congr rfl fun i _ => hrow i, Finset.sum_congr rfl fun i _ => hdiag i] at h
  simp only [Finset.sum_const_zero, add_zero] at h
  unfold SigmaW
  linarith

end D4Packing.Bridge
