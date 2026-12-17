/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Main

namespace D4Packing

open PackingBounds PeriodicEquality Real
open scoped Topology

/-- Repeat a finite packing on the cubic lattice of side `L + 2`.
Uses the repetition and representative lemmas in `D4Packing.Density.CountBound`. -/
private noncomputable def boxPeriod {L : ℝ} (hL : 0 < L) (P : Finset E4)
    (hsep : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 2 ≤ dist p q)
    (hbox : ∀ p ∈ P, ∀ q ∈ P, ∀ i, |p i - q i| ≤ L) : PeriodicSet where
  X := repeatSet P (cubeLat (L + 2) (by linarith))
  sep := repeat_sep hL hsep hbox
  Λ := cubeLat (L + 2) (by linarith)
  disc := inferInstance
  zlat := inferInstance
  inv := by
    rintro x ⟨p, hp, hx⟩ v hv
    refine ⟨p, hp, ?_⟩
    rw [show x + v - p = (x - p) + v by abel]
    exact Submodule.add_mem _ hx hv
  P := P
  P_sub := fun p hp => ⟨p, hp, by simp⟩
  P_rep := by
    rintro x ⟨p, hp, hx⟩
    refine ⟨p, ⟨hp, hx⟩, ?_⟩
    rintro q ⟨hq, hxq⟩
    apply rep_unique hL hbox hq hp
    rw [show q - p = (x - p) - (x - q) by abel]
    exact Submodule.sub_mem _ hx hxq

/-- If `S ⊂ {0, …, mn}⁴` has pairwise distances at least `2m`, then `8|S| ≤ (n + 2)⁴`.
This is the dimension-four analogue of Statement 2.1 of Hales's *Linchpin Theorems*
(hexagon:2610.00289v1). -/
theorem integer_box_packing_four
    (a : Hypotheses.CertificateChecks) (b : Radial.TammesValues)
    (m n : ℕ) (hm : 1 ≤ m) (S : Finset (Fin 4 → ℤ))
    (hbox : ∀ x ∈ S, ∀ i, 0 ≤ x i ∧ x i ≤ (m : ℤ) * n)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      4 * (m : ℤ) ^ 2 ≤ (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 +
        (x 2 - y 2) ^ 2 + (x 3 - y 3) ^ 2) :
    8 * S.card ≤ (n + 2) ^ 4 := by
  classical
  by_cases hn : n = 0
  · subst n
    have hz (x : Fin 4 → ℤ) (hx : x ∈ S) : x = 0 := by
      funext i
      obtain ⟨h₀, h₁⟩ := hbox x hx i
      simpa using le_antisymm (by simpa using h₁ : x i ≤ 0) h₀
    have hc : S.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy =>
      (hz x hx).trans (hz y hy).symm
    omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  -- Scale by m to obtain a unit-ball packing in the real box [0, n]⁴.
  let f (x : Fin 4 → ℤ) : E4 := WithLp.toLp 2 (fun i => (x i : ℝ) / m)
  have hf : Function.Injective f := by
    intro x y h
    funext i
    have hi : (x i : ℝ) / m = (y i : ℝ) / m := congrArg (fun p : E4 => p i) h
    exact_mod_cast (div_left_inj' hmR.ne').mp hi
  let P := S.map ⟨f, hf⟩
  have hcoord (p : E4) (hp : p ∈ P) (i : Fin 4) : 0 ≤ p i ∧ p i ≤ (n : ℝ) := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨hlo, hhi⟩ := hbox x hx i
    have hloR : (0 : ℝ) ≤ (x i : ℝ) := by exact_mod_cast hlo
    have hhiR : (x i : ℝ) ≤ (m : ℝ) * n := by exact_mod_cast hhi
    change 0 ≤ (x i : ℝ) / m ∧ (x i : ℝ) / m ≤ (n : ℝ)
    exact ⟨div_nonneg hloR hmR.le, (div_le_iff₀ hmR).2 (by simpa [mul_comm] using hhiR)⟩
  have hPbox : ∀ p ∈ P, ∀ q ∈ P, ∀ i, |p i - q i| ≤ (n : ℝ) := by
    intro p hp q hq i
    obtain ⟨hp₀, hp₁⟩ := hcoord p hp i
    obtain ⟨hq₀, hq₁⟩ := hcoord q hq i
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hPsep : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 2 ≤ dist p q := by
    intro p hp q hq hpq
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hq
    have hxy : x ≠ y := fun h => hpq (congrArg f h)
    have hR : 4 * (m : ℝ) ^ 2 ≤ ((x 0 : ℝ) - y 0) ^ 2 + ((x 1 : ℝ) - y 1) ^ 2 +
        ((x 2 : ℝ) - y 2) ^ 2 + ((x 3 : ℝ) - y 3) ^ 2 := by
      exact_mod_cast hsep x hx y hy hxy
    change 2 ≤ dist (f x) (f y)
    rw [PiLp.dist_eq_of_L2, Real.le_sqrt (by norm_num) (by positivity)]
    simp only [Real.dist_eq, sq_abs, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change (2 : ℝ) ^ 2 ≤ ((x 0 : ℝ) / m - (y 0 : ℝ) / m) ^ 2 +
      (((x 1 : ℝ) / m - (y 1 : ℝ) / m) ^ 2 + (((x 2 : ℝ) / m - (y 2 : ℝ) / m) ^ 2 +
        ((x 3 : ℝ) / m - (y 3 : ℝ) / m) ^ 2))
    simp only [← sub_div, div_pow, ← add_div]
    apply (le_div_iff₀ (by positivity : 0 < (m : ℝ) ^ 2)).2
    linarith
  -- Repeat the finite packing with period n + 2 and compare its density.
  let D := boxPeriod hnR P hPsep hPbox
  let W : SpherePacking 4 :=
    { centers := D.X
      separation := 2
      centers_dist := fun x y h => D.sep x x.property y y.property (Subtype.val_injective.ne h) }
  have hV : D.V = ((n : ℝ) + 2) ^ 4 := covolume_cubeLat (by positivity)
  have hcard : D.P.card = S.card := Finset.card_map _
  have hd : ENNReal.ofReal ((D.P.card : ℝ) * κ4 / D.V) ≤ ENNReal.ofReal (π ^ 2 / 16) := by
    rw [← (periodic_density_limit D W rfl rfl).limsup_eq]
    exact (theorem_1_1 a b).1 W rfl
  rw [hV, hcard, show π ^ 2 / 16 = κ4 / 8 by rw [κ4_eq]; ring] at hd
  have hr := (ENNReal.ofReal_le_ofReal_iff (div_nonneg κ4_pos.le (by norm_num))).mp hd
  have h := (div_le_div_iff₀ (by positivity : 0 < ((n : ℝ) + 2) ^ 4)
    (by norm_num : 0 < (8 : ℝ))).mp hr
  have hbound : 8 * (S.card : ℝ) ≤ ((n : ℝ) + 2) ^ 4 := by
    apply le_of_mul_le_mul_right ?_ κ4_pos
    calc
      (8 * (S.card : ℝ)) * κ4 = (S.card : ℝ) * κ4 * 8 := by ring
      _ ≤ κ4 * ((n : ℝ) + 2) ^ 4 := h
      _ = ((n : ℝ) + 2) ^ 4 * κ4 := mul_comm _ _
  exact_mod_cast hbound

end D4Packing

namespace D4Packing.Comparison

open D4Packing PackingBounds Real

/-- Theorem 1.1 of *The sphere packing problem in dimension 4*. -/
theorem theorem_1_1 (a : Hypotheses.CertificateChecks) (b : Radial.TammesValues) :
    (∀ S : SpherePacking 4, S.separation = 2 → S.density ≤ ENNReal.ofReal (π ^ 2 / 16)) ∧
      ∃ S : SpherePacking 4, S.centers = D4set ∧ S.separation = 2 ∧
        S.density = ENNReal.ofReal (π ^ 2 / 16) := by
  exact D4Packing.theorem_1_1 a b

/-- Theorem 1.1 in the form of the sphere packing constant of Sphere-Packing-Lean. -/
theorem spherePackingConstant_four (a : Hypotheses.CertificateChecks) (b : Radial.TammesValues) :
    SpherePackingConstant 4 = ENNReal.ofReal (π ^ 2 / 16) := by
  exact D4Packing.spherePackingConstant_four a b

/-- Theorem 1.2 of *The sphere packing problem in dimension 4*. -/
theorem theorem_1_2 (a : Hypotheses.CertificateChecks) (b : Radial.TammesValues) :
    ∀ S : PeriodicSpherePacking 4, S.separation = 2 →
      S.density = ENNReal.ofReal (π ^ 2 / 16) →
      ∃ (C : E4) (T : E4 ≃ₗᵢ[ℝ] E4), LinearMap.det T.toLinearEquiv.toLinearMap = 1 ∧
        S.centers = (fun v => C + T v) '' D4set := by
  exact D4Packing.theorem_1_2 a b

/-- Corollary 1.3 of *The sphere packing problem in dimension 4*. -/
theorem corollary_1_3 (a : Hypotheses.CertificateChecks) :
    ∀ X : Set E4, X.Nonempty → (∀ x ∈ X, ∀ y ∈ X, x ≠ y → 2 ≤ dist x y) →
      (∀ p ∈ X, {y ∈ X | dist p y = 2}.ncard = 24) →
      ∃ (C : E4) (T : E4 ≃ₗᵢ[ℝ] E4), LinearMap.det T.toLinearEquiv.toLinearMap = 1 ∧
        X = (fun v => C + T v) '' D4set := by
  exact D4Packing.corollary_1_3 a

/-- Theorem 1.4 of *The sphere packing problem in dimension 4*. -/
theorem theorem_1_4 (a : Hypotheses.CertificateChecks) (b : Radial.TammesValues) :
    (∀ Y : Set E4, (∀ y ∈ Y, 2 ≤ ‖y‖) → (∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → 2 ≤ dist x y) →
      (Function.support (fun y : Y => K1 ‖(y : E4)‖)).Finite ∧ ∑' y : Y, K1 ‖(y : E4)‖ ≤ 24) ∧
    ((∀ x ∈ D4set, x ≠ 0 → 2 ≤ ‖x‖) ∧ {x ∈ D4set | ‖x‖ = 2}.ncard = 24 ∧
      (∀ x ∈ {x ∈ D4set | ‖x‖ = 2}, ∀ y ∈ {x ∈ D4set | ‖x‖ = 2}, x ≠ y → 2 ≤ dist x y) ∧
      ∑' y : {x ∈ D4set | ‖x‖ = 2}, K1 ‖(y : E4)‖ = 24) ∧
    (∀ Y : Set E4, (∀ y ∈ Y, 2 ≤ ‖y‖) → (∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → 2 ≤ dist x y) →
      ∑' y : Y, K1 ‖(y : E4)‖ = 24 → {y ∈ Y | ‖y‖ = 2}.ncard = 24 ∧ ∀ y ∈ Y, ‖y‖ ≠ 2 → ζ ≤ ‖y‖) := by
  exact D4Packing.theorem_1_4 a b

/-- Corollary 2.10 of *The sphere packing problem in dimension 4*. -/
theorem cor_union (a : Hypotheses.CertificateChecks) (b : Radial.TammesValues) (Y : Finset E4)
    (hsep : ∀ p ∈ Y, ∀ p' ∈ Y, p ≠ p' → 2 ≤ dist p p') :
    8 * (Y.card : ℝ) ≤ MeasureTheory.volume.real (⋃ p ∈ Y, Metric.ball p √2) ∧
      8 * (Y.card : ℝ) + 379 / 2400 * ∑ p ∈ Y, (24 - ∑ p' ∈ Y.erase p, K1 (dist p p')) ≤
        MeasureTheory.volume.real (⋃ p ∈ Y, Metric.ball p √2) ∧
      ∀ p ∈ Y, 0 ≤ 24 - ∑ p' ∈ Y.erase p, K1 (dist p p') := by
  exact D4Packing.cor_union a b Y hsep

/-- If `S ⊂ {0, …, mn}⁴` has pairwise distances at least `2m`, then `8|S| ≤ (n + 2)⁴`.
This is the dimension-four analogue of Statement 2.1 of Hales's *Linchpin Theorems*
(hexagon:2610.00289v1). -/
theorem integer_box_packing_four
    (a : Hypotheses.CertificateChecks) (b : Radial.TammesValues)
    (m n : ℕ) (hm : 1 ≤ m) (S : Finset (Fin 4 → ℤ))
    (hbox : ∀ x ∈ S, ∀ i, 0 ≤ x i ∧ x i ≤ (m : ℤ) * n)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      4 * (m : ℤ) ^ 2 ≤ (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 +
        (x 2 - y 2) ^ 2 + (x 3 - y 3) ^ 2) :
    8 * S.card ≤ (n + 2) ^ 4 := by
  exact D4Packing.integer_box_packing_four a b m n hm S hbox hsep

end D4Packing.Comparison
