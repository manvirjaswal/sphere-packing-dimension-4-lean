/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Bridge.Matched
import D4Packing.Bridge.PairSum

/-!
# The triangles at a nearly antipodal pair (Section D.2)

The four sets of pairs of Section D.2 (𝖠, the `m` nearly antipodal pairs; 𝖡, two points of distinct
nearly antipodal pairs; 𝖢, a point of a nearly antipodal pair and an unmatched point; 𝖣, two
unmatched points), the bound `(y − px)² ≤ (1 − p²)(1 − x²)` from the Gram matrix of three points,
and the counting step of (D.3):
`Σ_𝖷 Σ_{pairs in 𝖷} r_𝖷 ≥ m min_p [r_𝖠(p) + (m − 1) Θ_𝖡(p) + n Θ_𝖢(p)] + n(n − 1)/2 · min r_𝖣`, with
`n = 24 − 2m`.
-/

namespace D4Packing.Bridge
open Finset
noncomputable section
open Classical

/-- The step of Section D.2 that bounds the triangles: the Gram matrix of three unit vectors is
positive semidefinite, so `(y − px)² ≤ (1 − p²)(1 − x²)` for `p = ⟨a, b⟩`, `x = ⟨a, d⟩`,
`y = ⟨b, d⟩`. -/
theorem tri_gram {a b d : E4} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hd : ‖d‖ = 1) :
    (inner ℝ b d - inner ℝ a b * inner ℝ a d) ^ 2 ≤
      (1 - inner ℝ a b ^ 2) * (1 - inner ℝ a d ^ 2) := by
  have h := D4Packing.TwoClass.gram3 a b d ha hb hd
  have e : (1 - inner ℝ a b ^ 2) * (1 - inner ℝ a d ^ 2)
      - (inner ℝ b d - inner ℝ a b * inner ℝ a d) ^ 2
      = 1 + 2 * inner ℝ a b * inner ℝ a d * inner ℝ b d - inner ℝ a b ^ 2 - inner ℝ a d ^ 2
        - inner ℝ b d ^ 2 := by ring
  linarith

/-- The residual of the pair `{i, j}` by its set: `r_𝖠` on a nearly antipodal pair, `r_𝖡` on two
points of distinct nearly antipodal pairs, `r_𝖢` on a point of a nearly antipodal pair and an
unmatched point, `r_𝖣` on two unmatched points. -/
def typed (W : Fin 24 → E4) (rA rB rC rD : ℝ → ℝ) (i j : Fin 24) : ℝ :=
  if Strong W i j then rA (inner ℝ (W i) (W j))
  else if Matched W i ∧ Matched W j then rB (inner ℝ (W i) (W j))
  else if Matched W i ∨ Matched W j then rC (inner ℝ (W i) (W j))
  else rD (inner ℝ (W i) (W j))

/-- The term `r_𝖠(x_ij)` of the ordered pair `(i, j)` when `i` is matched and `j` is its partner,
and `0` otherwise. -/
def pA (W : Fin 24 → E4) (rA : ℝ → ℝ) (i j : Fin 24) : ℝ :=
  iM W i * iE (partner W i) j * rA (inner ℝ (W i) (W j))
/-- The term `r_𝖡(x_ij)` of the ordered pair `(i, j)` when `i` is matched and `j` is a matched
point outside the nearly antipodal pair of `i`, and `0` otherwise. -/
def pB (W : Fin 24 → E4) (rB : ℝ → ℝ) (i j : Fin 24) : ℝ :=
  iM W i * iB W i j * rB (inner ℝ (W i) (W j))
/-- The term `r_𝖢(x_ij)` of the ordered pair `(i, j)` when `i` is matched and `j` is unmatched, and
`0` otherwise. -/
def pC (W : Fin 24 → E4) (rC : ℝ → ℝ) (i j : Fin 24) : ℝ :=
  iM W i * iU W j * rC (inner ℝ (W i) (W j))
/-- The term `r_𝖣(x_ij)` of the ordered pair `(i, j)` when `i` and `j` are distinct unmatched
points, and `0` otherwise. -/
def pD (W : Fin 24 → E4) (rD : ℝ → ℝ) (i j : Fin 24) : ℝ :=
  iU W i * (iU W j - iE i j) * rD (inner ℝ (W i) (W j))

/-- Every ordered pair `i ≠ j` is counted once: in 𝖠, in 𝖡, in 𝖢 from its matched point, or
in 𝖣. -/
theorem typed_decomp {W : Fin 24 → E4} (hW : IsCode (318 / 625) W) (rA rB rC rD : ℝ → ℝ)
    (i j : Fin 24) :
    (if i = j then 0 else typed W rA rB rC rD i j)
      = pA W rA i j + pB W rB i j + pC W rC i j + pC W rC j i + pD W rD i j := by
  by_cases hij : i = j
  · subst hij
    by_cases hi : Matched W i
    · have hne : i ≠ partner W i := fun e => partner_ne hW hi e.symm
      simp [pA, pB, pC, pD, iB, iE, iM_pos hi, iU_neg hi, hne]
    · simp [pA, pB, pC, pD, iB, iE, iM_neg hi, iU_pos hi]
  · have hji : j ≠ i := fun e => hij e.symm
    by_cases hi : Matched W i
    · by_cases hj : Matched W j
      · by_cases hp : j = partner W i
        · have hS : Strong W i j := (strong_iff hW i j).mpr ⟨hi, hp⟩
          simp [typed, pA, pB, pC, pD, iB, iE, iM_pos hi, iM_pos hj, iU_neg hi, iU_neg hj, hij, hji,
            hS, ← hp]
        · have hS : ¬ Strong W i j := fun h => hp ((strong_iff hW i j).mp h).2
          simp [typed, pA, pB, pC, pD, iB, iE, iM_pos hi, iM_pos hj, iU_neg hi, iU_neg hj, hij, hji,
            hS, hp, hi, hj]
      · have hS : ¬ Strong W i j := fun h => hj ⟨i, h.symm⟩
        have hp : j ≠ partner W i := fun e => hj (e ▸ matched_partner hi)
        simp [typed, pA, pB, pC, pD, iB, iE, iM_pos hi, iM_neg hj, iU_neg hi, iU_pos hj, hij, hji,
          hS, hp, hi, hj]
    · by_cases hj : Matched W j
      · have hS : ¬ Strong W i j := fun h => hi ⟨j, h⟩
        simp [typed, pA, pB, pC, pD, iB, iE, iM_neg hi, iM_pos hj, iU_pos hi, iU_neg hj, hij, hji,
          hS, hi, hj, real_inner_comm (W i) (W j)]
      · have hS : ¬ Strong W i j := fun h => hi ⟨j, h⟩
        simp [typed, pA, pB, pC, pD, iB, iE, iM_neg hi, iM_neg hj, iU_pos hi, iU_pos hj, hij, hji,
          hS, hi, hj]

theorem typed_symm (W : Fin 24 → E4) (rA rB rC rD : ℝ → ℝ) (i j : Fin 24) :
    typed W rA rB rC rD i j = typed W rA rB rC rD j i := by
  unfold typed
  rw [real_inner_comm (W i) (W j)]
  have h1 : Strong W i j ↔ Strong W j i := ⟨Strong.symm, Strong.symm⟩
  simp only [h1, and_comm, or_comm]

theorem dsum (f g : Fin 24 → ℝ) (c : ℝ) :
    c * (∑ i, f i) * (∑ j, g j) = ∑ i, ∑ j, c * f i * g j := by
  rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The counting step of (D.3), for `2 ≤ m ≤ 11`: a pair of 𝖡 is seen from each of its two nearly
antipodal pairs and a pair of 𝖢 from one, so if `ν ≤ r_𝖣` on `[−c_*, a]` and
`μ ≤ r_𝖠(p) + (m − 1)(r_𝖡(x) + r_𝖡(y)) + n(r_𝖢(x′) + r_𝖢(y′))` for all `p ∈ [−1, −c_*]` and
`x, y, x′, y′ ∈ [−c_*, a]` with `(y − px)² ≤ (1 − p²)(1 − x²)` and
`(y′ − px′)² ≤ (1 − p²)(1 − x′²)`, then `Σ_𝖷 Σ_{pairs in 𝖷} r_𝖷 ≥ m μ + n(n − 1)/2 · ν`. -/
theorem triangle_bound {W : Fin 24 → E4} (hW : IsCode (318 / 625) W) (rA rB rC rD : ℝ → ℝ) (μ ν : ℝ)
    (hm1 : 2 ≤ mStrong W) (hm2 : mStrong W ≤ 11)
    (hT : ∀ p x1 y1 x2 y2 : ℝ, -1 ≤ p → p ≤ -(87 / 100 : ℝ) →
      -(87 / 100 : ℝ) ≤ x1 → x1 ≤ 318 / 625 → -(87 / 100 : ℝ) ≤ y1 → y1 ≤ 318 / 625 →
      -(87 / 100 : ℝ) ≤ x2 → x2 ≤ 318 / 625 → -(87 / 100 : ℝ) ≤ y2 → y2 ≤ 318 / 625 →
      (y1 - p * x1) ^ 2 ≤ (1 - p ^ 2) * (1 - x1 ^ 2) →
      (y2 - p * x2) ^ 2 ≤ (1 - p ^ 2) * (1 - x2 ^ 2) →
      μ ≤ rA p + ((mStrong W : ℝ) - 1) * (rB x1 + rB y1)
        + (24 - 2 * (mStrong W : ℝ)) * (rC x2 + rC y2))
    (hD : ∀ x : ℝ, -(87 / 100 : ℝ) ≤ x → x ≤ 318 / 625 → ν ≤ rD x) :
    (mStrong W : ℝ) * μ + (24 - 2 * (mStrong W : ℝ)) * (23 - 2 * (mStrong W : ℝ)) / 2 * ν
      ≤ psum (typed W rA rB rC rD) := by
  have hm1' : (2 : ℝ) ≤ (mStrong W : ℝ) := by exact_mod_cast hm1
  have hm2' : (mStrong W : ℝ) ≤ 11 := by exact_mod_cast hm2
  have sM := sum_iM hW
  have sU := sum_iU hW
  have sB := fun i => sum_iB hW i
  generalize hmR : (mStrong W : ℝ) = m at *
  have hsym : ∀ i j, (if i = j then 0 else typed W rA rB rC rD i j)
      = (if j = i then 0 else typed W rA rB rC rD j i) := fun i j => by
    rw [typed_symm W rA rB rC rD i j]
    by_cases h : i = j
    · simp [h]
    · rw [ite_eq_right h, ite_eq_right (fun e : j = i => h e.symm)]
  have h2 := sum_sum_eq_two_psum (fun i j => if i = j then 0 else typed W rA rB rC rD i j) hsym
  have hdiag : ∑ i : Fin 24, (if i = i then (0 : ℝ) else typed W rA rB rC rD i i) = 0 := by simp
  have hpsum : psum (fun i j => if i = j then 0 else typed W rA rB rC rD i j)
      = psum (typed W rA rB rC rD) := by
    unfold psum
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i < j
    · simp [h, h.ne]
    · simp [h]
  have hc : ∑ i, ∑ j, pC W rC j i = ∑ i, ∑ j, pC W rC i j := Finset.sum_comm
  have hdec : ∑ i, ∑ j, (if i = j then 0 else typed W rA rB rC rD i j)
      = (∑ i, ∑ j, pA W rA i j) + (∑ i, ∑ j, pB W rB i j) + 2 * (∑ i, ∑ j, pC W rC i j)
        + ∑ i, ∑ j, pD W rD i j := by
    simp only [typed_decomp hW, Finset.sum_add_distrib]
    rw [hc]
    ring
  -- the set 𝖣: its `n(n − 1)/2` pairs, each at least `min r_𝖣`
  have hDsum : (24 - 2 * m) * (23 - 2 * m) * ν ≤ ∑ i, ∑ j, pD W rD i j := by
    have hpt : ∀ i j, iU W i * (iU W j - iE i j) * ν ≤ pD W rD i j := by
      intro i j
      unfold pD
      by_cases hi : Matched W i
      · rw [iU_neg hi]; simp
      by_cases hj : Matched W j
      · have hne : j ≠ i := fun e => hi (e ▸ hj)
        rw [iU_neg hj]; simp [iE, hne]
      by_cases hji : j = i
      · subst hji; simp [iE, iU_pos hi]
      · have hx := hD (inner ℝ (W i) (W j)) (not_lt.mp (fun hs => hi ⟨j, hs⟩))
          (hW.cap i j (Ne.symm hji))
        rw [iU_pos hi, iU_pos hj]
        simp only [iE, hji, ite_false]
        linarith
    have hrowsum : ∀ i, ∑ j, iU W i * (iU W j - iE i j) * ν = iU W i * ((24 - 2 * m) - 1) * ν := by
      intro i
      rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_sub_distrib, sU, sum_iE]
    calc (24 - 2 * m) * (23 - 2 * m) * ν = ∑ i, ∑ j, iU W i * (iU W j - iE i j) * ν := by
          rw [Finset.sum_congr rfl fun i _ => hrowsum i, ← Finset.sum_mul, ← Finset.sum_mul, sU]
          ring
      _ ≤ _ := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
  -- the sets 𝖠, 𝖡, 𝖢: the triangles at each nearly antipodal pair
  have hrow : ∀ i, iM W i * μ ≤ iM W i * (rA (inner ℝ (W i) (W (partner W i)))
      + 1 / 2 * ∑ j, iB W i j * (rB (inner ℝ (W i) (W j)) + rB (inner ℝ (W (partner W i)) (W j)))
      + ∑ j, iU W j * (rC (inner ℝ (W i) (W j)) + rC (inner ℝ (W (partner W i)) (W j)))) := by
    intro i
    by_cases hi : Matched W i
    swap
    · rw [iM_neg hi]; simp
    rw [iM_pos hi, one_mul, one_mul]
    have hs := strong_partner hi
    have hpi := matched_partner hi
    have hpne := partner_ne hW hi
    have hpt : ∀ j1 j2, μ * iB W i j1 * iU W j2
        ≤ rA (inner ℝ (W i) (W (partner W i))) * iB W i j1 * iU W j2
          + (m - 1) *
            (iB W i j1 * (rB (inner ℝ (W i) (W j1)) + rB (inner ℝ (W (partner W i)) (W j1))))
            * iU W j2
          + (24 - 2 * m) * iB W i j1
            * (iU W j2 * (rC (inner ℝ (W i) (W j2)) + rC (inner ℝ (W (partner W i)) (W j2)))) := by
      intro j1 j2
      by_cases h2 : Matched W j2
      · rw [iU_neg h2]; simp
      rw [iU_pos h2, iB_eq hW hi j1]
      by_cases h1 : Matched W j1 ∧ j1 ≠ i ∧ j1 ≠ partner W i
      · rw [ite_eq_left h1]
        obtain ⟨h1m, h1i, h1p⟩ := h1
        have ns1 : ¬ Strong W i j1 := fun h => h1p ((strong_iff hW i j1).mp h).2
        have ns2 : ¬ Strong W (partner W i) j1 := fun h =>
          h1i (by have := ((strong_iff hW _ j1).mp h).2; rwa [partner_partner hW] at this)
        have ns3 : ¬ Strong W i j2 := fun h => h2 ⟨i, h.symm⟩
        have ns4 : ¬ Strong W (partner W i) j2 := fun h => h2 ⟨_, h.symm⟩
        have j2i : i ≠ j2 := fun e => h2 (e ▸ hi)
        have j2p : partner W i ≠ j2 := fun e => h2 (e ▸ hpi)
        have g1 := tri_gram (hW.unit i) (hW.unit (partner W i)) (hW.unit j1)
        have g2 := tri_gram (hW.unit i) (hW.unit (partner W i)) (hW.unit j2)
        have := hT (inner ℝ (W i) (W (partner W i))) (inner ℝ (W i) (W j1))
          (inner ℝ (W (partner W i)) (W j1)) (inner ℝ (W i) (W j2))
              (inner ℝ (W (partner W i)) (W j2))
          (neg_one_le_inner (hW.unit _) (hW.unit _)) hs.le
          (not_lt.mp ns1) (hW.cap i j1 (Ne.symm h1i)) (not_lt.mp ns2) (hW.cap _ j1 (Ne.symm h1p))
          (not_lt.mp ns3) (hW.cap i j2 j2i) (not_lt.mp ns4) (hW.cap _ j2 j2p) g1 g2
        linarith
      · rw [ite_eq_right h1]; simp
    have hsum := Finset.sum_le_sum fun j1 (_ : j1 ∈ Finset.univ) =>
      Finset.sum_le_sum fun j2 (_ : j2 ∈ Finset.univ) => hpt j1 j2
    have eL := dsum (iB W i) (iU W) μ
    have eR : rA (inner ℝ (W i) (W (partner W i))) * (∑ j, iB W i j) * (∑ j, iU W j)
        + (m - 1) * (∑ j,
          iB W i j * (rB (inner ℝ (W i) (W j)) + rB (inner ℝ (W (partner W i)) (W j))))
          * (∑ j, iU W j)
        + (24 - 2 * m) * (∑ j, iB W i j)
          * (∑ j, iU W j * (rC (inner ℝ (W i) (W j)) + rC (inner ℝ (W (partner W i)) (W j))))
        = ∑ j1, ∑ j2, (rA (inner ℝ (W i) (W (partner W i))) * iB W i j1 * iU W j2
          + (m - 1) *
            (iB W i j1 * (rB (inner ℝ (W i) (W j1)) + rB (inner ℝ (W (partner W i)) (W j1))))
            * iU W j2
          + (24 - 2 * m) * iB W i j1
            * (iU W j2 * (rC (inner ℝ (W i) (W j2)) + rC (inner ℝ (W (partner W i)) (W j2))))) := by
      rw [dsum (iB W i) (iU W) (rA (inner ℝ (W i) (W (partner W i)))),
        dsum (fun j => iB W i j * (rB (inner ℝ (W i) (W j)) + rB (inner ℝ (W (partner W i)) (W j))))
          (iU W) (m - 1),
        dsum (iB W i)
          (fun j => iU W j * (rC (inner ℝ (W i) (W j)) + rC (inner ℝ (W (partner W i)) (W j))))
          (24 - 2 * m),
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j1 _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hprod := eL.le.trans (hsum.trans eR.symm.le)
    rw [sB i, sU] at hprod
    have hpos : 0 < (2 * m - 2) * (24 - 2 * m) := mul_pos (by linarith) (by linarith)
    refine le_of_mul_le_mul_left ?_ hpos
    nlinarith [hprod]
  have hsumi := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hrow i
  rw [← Finset.sum_mul, sM] at hsumi
  have eA : ∀ i, ∑ j, pA W rA i j = iM W i * rA (inner ℝ (W i) (W (partner W i))) := by
    intro i
    rw [Finset.sum_eq_single (partner W i)]
    · simp [pA, iE]
    · intro j _ hj
      simp [pA, iE, hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  have eB1 : ∀ i, ∑ j, pB W rB i j = iM W i * ∑ j, iB W i j * rB (inner ℝ (W i) (W j)) := by
    intro i
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold pB; ring
  have eC1 : ∀ i, ∑ j, pC W rC i j = iM W i * ∑ j, iU W j * rC (inner ℝ (W i) (W j)) := by
    intro i
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold pC; ring
  have eB2 : ∑ i, iM W i * ∑ j, iB W i j * rB (inner ℝ (W (partner W i)) (W j))
      = ∑ i, ∑ j, pB W rB i j := by
    have : ∀ i, iM W i * ∑ j, iB W i j * rB (inner ℝ (W (partner W i)) (W j))
        = ∑ j, pB W rB (partnerPerm W hW i) j := fun i => by
      rw [Finset.mul_sum, partnerPerm_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold pB
      rw [iM_partner, iB_partner hW]; ring
    rw [Finset.sum_congr rfl fun i _ => this i]
    exact Equiv.sum_comp (partnerPerm W hW) (fun i => ∑ j, pB W rB i j)
  have eC2 : ∑ i, iM W i * ∑ j, iU W j * rC (inner ℝ (W (partner W i)) (W j))
      = ∑ i, ∑ j, pC W rC i j := by
    have : ∀ i, iM W i * ∑ j, iU W j * rC (inner ℝ (W (partner W i)) (W j))
        = ∑ j, pC W rC (partnerPerm W hW i) j := fun i => by
      rw [Finset.mul_sum, partnerPerm_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold pC
      rw [iM_partner]; ring
    rw [Finset.sum_congr rfl fun i _ => this i]
    exact Equiv.sum_comp (partnerPerm W hW) (fun i => ∑ j, pC W rC i j)
  have hexp : ∀ i, iM W i * (rA (inner ℝ (W i) (W (partner W i)))
      + 1 / 2 * ∑ j, iB W i j * (rB (inner ℝ (W i) (W j)) + rB (inner ℝ (W (partner W i)) (W j)))
      + ∑ j, iU W j * (rC (inner ℝ (W i) (W j)) + rC (inner ℝ (W (partner W i)) (W j))))
      = (∑ j, pA W rA i j)
        + 1 / 2 * ((∑ j, pB W rB i j) + iM W i * ∑ j,
            iB W i j * rB (inner ℝ (W (partner W i)) (W j)))
        + ((∑ j, pC W rC i j) + iM W i * ∑ j, iU W j * rC (inner ℝ (W (partner W i)) (W j))) := by
    intro i
    rw [eA, eB1, eC1]
    simp only [mul_add, Finset.sum_add_distrib]
    ring
  rw [Finset.sum_congr rfl fun i _ => hexp i] at hsumi
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsumi
  rw [eB2, eC2] at hsumi
  rw [hpsum, hdiag, hdec] at h2
  linarith

end

end D4Packing.Bridge
