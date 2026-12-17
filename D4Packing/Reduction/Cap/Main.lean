/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Marked.TwoClass.SmallForms
import D4Packing.Positivity.Zonal.Final
import D4Packing.Reduction.Cap.Count
import D4Packing.Reduction.Cap.Constraint
import D4Packing.Reduction.Cap.Checks

/-!
# Lemma 3.2

`LemCap` is Lemma 3.2, for Musin's polynomial `f_M` (`fM`) and `g_M(t) = f_M(−t)`. The proof
follows Appendix B: by fact (i), `g_M ≤ 0` on `[0, r₀]` with `r₀ = 607/1000`, so only the vectors
with `⟨e, x_i⟩ > r₀` count; at most eight of them remain unless one of them is `e`; and the branch
and bound, whose trees pass `CapTreeCheck`, bounds their sum (`sorted_bound`). `lem_cap_of` takes
the positivity `ZonalPSD` as a hypothesis, and `lem_cap` supplies it. Here `E` denotes `ℝ⁴`.
-/

namespace D4Packing.CapLemma

open Finset

local notation "E" => EuclideanSpace ℝ (Fin 4)

/-- Musin's polynomial `f_M`, as printed before Lemma 3.2:
`500 f_M(t) = 26880t⁹ − 53760t⁷ + 35280t⁵ + 8192t⁴ − 4916t³ − 2064t² − 217t − 8`. -/
noncomputable def fM (t : ℝ) : ℝ :=
  (26880 * t ^ 9 - 53760 * t ^ 7 + 35280 * t ^ 5 + 8192 * t ^ 4 - 4916 * t ^ 3 - 2064 * t ^ 2
      - 217 * t - 8) / 500

/-- The polynomial `gM` of the sign tests is the `g_M(t) = f_M(−t)` defined before Lemma 3.2. -/
theorem gM_eq_fM_neg (t : ℝ) : gM t = fM (-t) := by simp only [gM, fM]; ring

/-- **Lemma 3.2.** If unit vectors `x_1, …, x_m` of `ℝ⁴` have pairwise inner products at most
`1/2` and `e` is a unit vector, then `Σ_{i : ⟨e, x_i⟩ ≥ 0} max{g_M(⟨e, x_i⟩), 0} ≤ 6.1`. -/
def LemCap : Prop :=
  ∀ (m : ℕ) (x : Fin m → E), (∀ i, ‖x i‖ = 1) → (∀ i j, i ≠ j → inner ℝ (x i) (x j) ≤ 1 / 2) →
    ∀ e : E, ‖e‖ = 1 →
      ∑ i ∈ univ.filter (fun i => 0 ≤ inner ℝ e (x i)), max (gM (inner ℝ e (x i))) 0 ≤ 61 / 10

/-- The branch and bound of the proof of Lemma 3.2, on `ν ≤ 9` vectors in decreasing order of
`⟨e, z_i⟩ ∈ (607/1000, 1]`, through `check_sound` at `ϖ_i = E⟨e, z_i⟩`. -/
theorem sorted_bound (hC : CapTreeCheck) (ν : ℕ) (hν1 : 1 ≤ ν) (hν9 : ν ≤ 9) (z : ℕ → E)
    (hu : ∀ i < ν, ‖z i‖ = 1) (hp : ∀ i < ν, ∀ j < ν, i ≠ j → inner ℝ (z i) (z j) ≤ 1 / 2)
    (e : E) (he : ‖e‖ = 1) (ht : ∀ i < ν, 607 / 1000 < inner ℝ e (z i) ∧ inner ℝ e (z i) ≤ 1)
    (hdec : ∀ i j, i ≤ j → j < ν → inner ℝ e (z j) ≤ inner ℝ e (z i)) :
    ∑ i ∈ range ν, gM (inner ℝ e (z i)) ≤ 61 / 10 := by
  have hB : (0 : ℝ) < Bg := by rw [Bg_real]; positivity
  have hT : (0 : ℝ) < Tg := by rw [Tg_real]; positivity
  have key := check_sound ν (capTree ν) (fun _ => Lg) (fun _ => Bg) (hC ν hν1 hν9)
    (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun i => (Bg : ℝ) * inner ℝ e (z i))
    (feas_of_vectors ν z hu hp e he)
    (fun i j hij hj => mul_le_mul_of_nonneg_left (hdec i j hij hj) hB.le)
    (by
      intro i hi
      obtain ⟨h1, h2⟩ := ht i hi
      refine ⟨?_, ?_⟩
      · show ((Lg : ℤ) : ℝ) ≤ (Bg : ℝ) * inner ℝ e (z i)
        rw [Lg_real, Bg_real]; norm_num; linarith
      · show (Bg : ℝ) * inner ℝ e (z i) ≤ (Bg : ℝ)
        have := mul_le_mul_of_nonneg_left h2 hB.le; linarith)
  have hPR : ∀ i, PR ((Bg : ℝ) * inner ℝ e (z i)) = Tg * gM (inner ℝ e (z i)) := by
    intro i; unfold PR; congr 2; field_simp
  simp only [hPR, ← Finset.mul_sum] at key
  nlinarith

/-- **Lemma 3.2**, from the finite check `CapTreeCheck` (with the positivity `ZonalPSD` of the
Chebyshev polynomials `U_k` of inner products on the unit sphere of `ℝ⁴` as a hypothesis). -/
theorem lem_cap_of (hZ : D4Packing.TwoClass.ZonalPSD) (hC : CapTreeCheck) : LemCap := by
  intro m x hx hxx e he
  set t : Fin m → ℝ := fun i => inner ℝ e (x i) with htdef
  have ht1 : ∀ i, t i ≤ 1 := by
    intro i; have := real_inner_le_norm e (x i); rw [he, hx i, one_mul] at this; exact this
  set F := univ.filter (fun i => 0 ≤ t i) with hF
  set I := F.filter (fun i => 0 < gM (t i)) with hIdef
  have hsum : ∑ i ∈ F, max (gM (t i)) 0 = ∑ i ∈ I, gM (t i) := by
    rw [hIdef, Finset.sum_filter (s := F)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    split_ifs with h
    · exact max_eq_left h.le
    · exact max_eq_right (not_lt.mp h)
  show ∑ i ∈ F, max (gM (t i)) 0 ≤ 61 / 10
  rw [hsum]
  have hI : ∀ i ∈ I, 607 / 1000 < t i ∧ t i ≤ 1 := by
    intro i hi
    simp only [hIdef, hF, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine ⟨?_, ht1 i⟩
    by_contra h
    push Not at h
    have := fact_i (t i) hi.1 h
    linarith [hi.2]
  by_cases h1 : ∃ i ∈ I, t i = 1
  · obtain ⟨i, hiI, hti⟩ := h1
    have hxe : x i = e := by
      have h0 : ‖x i - e‖ ^ 2 = 0 := by
        rw [@norm_sub_sq_real, hx i, he, real_inner_comm]
        have : inner ℝ e (x i) = 1 := hti
        rw [this]; norm_num
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h0
      exact sub_eq_zero.mp (norm_eq_zero.mp this)
    have hIi : I = {i} := by
      ext j
      constructor
      · intro hj
        rw [Finset.mem_singleton]
        by_contra hne
        have h12 := hxx i j (Ne.symm hne)
        rw [hxe] at h12
        have := (hI j hj).1
        have htj : t j = inner ℝ e (x j) := rfl
        linarith
      · intro hj; rw [Finset.mem_singleton] at hj; rw [hj]; exact hiI
    rw [hIi, Finset.sum_singleton, hti]
    norm_num [gM]
  · push Not at h1
    have hcap : ∀ i ∈ I, 607 / 1000 ≤ inner ℝ e (x i) ∧ inner ℝ e (x i) < 1 :=
      fun i hi => ⟨(hI i hi).1.le, lt_of_le_of_ne (hI i hi).2 (h1 i hi)⟩
    have hcard : I.card ≤ 8 := card_le_eight_of_cap hZ x hx hxx e he I hcap
    set ν := I.card with hν
    rcases Nat.eq_zero_or_pos ν with h0 | hpos
    · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]; norm_num
    -- order the vectors of `I` by decreasing `⟨e, x_i⟩`
    set y : Fin ν → ℝ := fun k => t (I.equivFin.symm k) with hy
    set σ := Tuple.sort (fun k => -y k) with hσ
    have hmono := Tuple.monotone_sort (fun k => -y k)
    set τ : Fin ν → Fin m := fun k => (I.equivFin.symm (σ k) : Fin m) with hτ
    have hτI : ∀ k, τ k ∈ I := fun k => (I.equivFin.symm (σ k)).2
    have hτinj : Function.Injective τ := by
      intro a b hab
      exact σ.injective (I.equivFin.symm.injective (Subtype.ext hab))
    set z : ℕ → E := fun k => if h : k < ν then x (τ ⟨k, h⟩) else e with hz
    have hzk : ∀ k (h : k < ν), z k = x (τ ⟨k, h⟩) := fun k h => by simp only [hz, dite_eq_left h]
    have hb := sorted_bound hC ν hpos (by omega) z
      (fun i hi => by rw [hzk i hi]; exact hx _)
      (fun i hi j hj hij => by
        rw [hzk i hi, hzk j hj]
        apply hxx
        intro h; exact hij (by have := hτinj h; simpa using congrArg Fin.val this))
      e he
      (fun i hi => by rw [hzk i hi]; exact hI _ (hτI _))
      (fun i j hij hj => by
        rw [hzk i (lt_of_le_of_lt hij hj), hzk j hj]
        have := hmono (show (⟨i, lt_of_le_of_lt hij hj⟩ : Fin ν) ≤ ⟨j, hj⟩ from hij)
        simp only [Function.comp, hy] at this
        show t (τ ⟨j, hj⟩) ≤ t (τ ⟨i, lt_of_le_of_lt hij hj⟩)
        simp only [hτ]; linarith)
    have hre : ∑ k ∈ range ν, gM (inner ℝ e (z k)) = ∑ i ∈ I, gM (t i) := by
      rw [Finset.sum_range (fun k => gM (inner ℝ e (z k)))]
      have h2 : ∀ k : Fin ν, gM (inner ℝ e (z k)) = gM (y (σ k)) := by
        intro k; rw [hzk k k.2]
      rw [Finset.sum_congr rfl (fun k _ => h2 k)]
      rw [Equiv.sum_comp σ (fun k => gM (y k))]
      simp only [hy]
      rw [Equiv.sum_comp I.equivFin.symm (fun a => gM (t a))]
      exact Finset.sum_coe_sort I (fun i => gM (t i))
    rw [← hre]; exact hb

/-- **Lemma 3.2**, from the finite check `CapTreeCheck` (the positivity `ZonalPSD` is
`D4Packing.KernelPSD.zonalPSD`). -/
theorem lem_cap (hC : CapTreeCheck) : LemCap := lem_cap_of D4Packing.KernelPSD.zonalPSD hC

end D4Packing.CapLemma
