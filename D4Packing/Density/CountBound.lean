/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Density.CubeLattice
import D4Packing.Counts.Count

/-!
# The periodic repetition of a finite set

A finite set `P` of centers at mutual distances at least `2`, with all coordinate differences at
most `L`, is repeated by the lattice `(L + 2)ℤ⁴`; the result is a periodic packing set with period
`P` and a fundamental domain of volume `(L + 2)⁴`, as in the proof of Corollary 2.10. The weighted
count at a center of a packing set is at most `24` by Theorem 1.4, and with (1.2) this gives
`8|P| ≤ (L + 2)⁴`.
-/

namespace D4Packing.PackingBounds

open Finset

theorem coord_le_dist (x y : E4) (j : Fin 4) : |x j - y j| ≤ dist x y := by
  have := PiLp.dist_apply_le x y j
  rwa [Real.dist_eq] at this

/-- The repetition `P + Λ` of `P` by a lattice `Λ`. -/
def repeatSet (P : Finset E4) (Λ : Submodule ℤ E4) : Set E4 := {x | ∃ p ∈ P, x - p ∈ Λ}

section

variable {L : ℝ} (hL : 0 < L)

include hL in
theorem lat_coord {v : E4} (hv : v ∈ cubeLat (L + 2) (by linarith)) (j : Fin 4)
    (hsmall : |v j| < L + 2) : v j = 0 := by
  obtain ⟨n, hn⟩ := mem_cubeLat.mp hv
  rw [hn j] at hsmall ⊢
  rcases eq_or_ne (n j) 0 with h | h
  · simp [h]
  · exfalso
    have h1 : (1 : ℝ) ≤ |(n j : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < L + 2)] at hsmall
    nlinarith

include hL in
theorem lat_big {v : E4} (hv : v ∈ cubeLat (L + 2) (by linarith)) (hv0 : v ≠ 0) :
    ∃ j, L + 2 ≤ |v j| := by
  by_contra h
  push Not at h
  apply hv0
  ext j
  exact lat_coord hL hv j (h j)

variable {P : Finset E4} (hsep : ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → 2 ≤ dist p p')
  (hbox : ∀ p ∈ P, ∀ p' ∈ P, ∀ j, |p j - p' j| ≤ L)

include hL hbox in
theorem rep_unique {p p' : E4} (hp : p ∈ P) (hp' : p' ∈ P)
    (h : p - p' ∈ cubeLat (L + 2) (by linarith)) : p = p' := by
  have : p - p' = 0 := by
    ext j
    have := lat_coord hL h j (by
      have := hbox p hp p' hp' j
      simp only [WithLp.ofLp_sub, Pi.sub_apply]; linarith)
    simpa using this
  exact sub_eq_zero.mp this

include hL hsep hbox in
theorem repeat_sep : ∀ x ∈ repeatSet P (cubeLat (L + 2) (by linarith)),
    ∀ y ∈ repeatSet P (cubeLat (L + 2) (by linarith)), x ≠ y → 2 ≤ dist x y := by
  rintro x ⟨p, hp, hx⟩ y ⟨p', hp', hy⟩ hxy
  set μ := (x - p) - (y - p')
  have hμ : μ ∈ cubeLat (L + 2) (by linarith) := Submodule.sub_mem _ hx hy
  have hxy' : x - y = (p - p') + μ := by simp only [μ]; abel
  by_cases h0 : μ = 0
  · have hpp : p ≠ p' := by
      intro e; apply hxy; rw [← sub_eq_zero, hxy', e, h0]; simp
    have : x - y = p - p' := by rw [hxy', h0, add_zero]
    rw [dist_eq_norm, this, ← dist_eq_norm]
    exact hsep p hp p' hp' hpp
  · obtain ⟨j, hj⟩ := lat_big hL hμ h0
    have hb := hbox p hp p' hp' j
    have hc := coord_le_dist x y j
    have e : x j - y j = (p j - p' j) + μ j := by
      have := congrArg (fun v : E4 => v j) hxy'
      simpa using this
    have : 2 ≤ |x j - y j| := by
      rw [e]
      have := abs_sub_abs_le_abs_sub (μ j) (-(p j - p' j))
      rw [abs_neg] at this
      have e2 : μ j - -(p j - p' j) = (p j - p' j) + μ j := by ring
      rw [e2] at this
      linarith
    linarith

end

/-- The weighted count of a center of a packing set is at most `24`, by Theorem 1.4 applied to the
vectors `y − p`. -/
theorem Wcount_le (h14 : ThmCount) {X : Set E4}
    (hsep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 2 ≤ dist x y) {p : E4} (hp : p ∈ X) :
    Wcount X p ≤ 24 := by
  set f : E4 → E4 := fun y => y - p
  have hf : Function.Injective f := fun a b h => by simpa [f] using h
  set Y := f '' (X \ {p})
  have hY1 : ∀ y ∈ Y, 2 ≤ ‖y‖ := by
    rintro _ ⟨y, ⟨hy, hyp⟩, rfl⟩
    simp only [f]; rw [← dist_eq_norm]
    exact hsep y hy p hp hyp
  have hY2 : ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → 2 ≤ dist y y' := by
    rintro _ ⟨y, ⟨hy, -⟩, rfl⟩ _ ⟨y', ⟨hy', -⟩, rfl⟩ hne
    simp only [f, dist_sub_right] at hne ⊢
    exact hsep y hy y' hy' (fun e => hne (by rw [e]))
  have h := (h14 Y hY1 hY2).2
  let e : (X \ {p} : Set E4) ≃ Y := Equiv.Set.image f (X \ {p}) hf
  have : Wcount X p = ∑' y : Y, K1 ‖(y : E4)‖ := by
    rw [Wcount, ← e.tsum_eq]
    apply tsum_congr; intro y
    rw [dist_comm, dist_eq_norm]
    rfl
  rw [this]; exact h

/-- Given (1.2) and Theorem 1.4, a finite set of centers at mutual distances at least `2` with
coordinate differences at most `L` has at most `(L + 2)⁴/8` points. -/
theorem count_bound (h12 : EqVolume) (h14 : ThmCount) {L : ℝ} (hL : 0 < L) (P : Finset E4)
    (hsep : ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → 2 ≤ dist p p')
    (hbox : ∀ p ∈ P, ∀ p' ∈ P, ∀ j, |p j - p' j| ≤ L) :
    8 * (P.card : ℝ) ≤ (L + 2) ^ 4 := by
  have hc : (0 : ℝ) < L + 2 := by linarith
  set Λ := cubeLat (L + 2) hc.ne'
  set X := repeatSet P Λ
  have hXsep := repeat_sep hL hsep hbox
  let D : PeriodicSet :=
    { X := X
      sep := hXsep
      Λ := Λ
      disc := inferInstance
      zlat := inferInstance
      inv := by
        rintro x ⟨p, hp, hx⟩ v hv
        refine ⟨p, hp, ?_⟩
        have : x + v - p = (x - p) + v := by abel
        rw [this]; exact Submodule.add_mem _ hx hv
      P := P
      P_sub := fun p hp => ⟨p, hp, by simp⟩
      P_rep := by
        rintro x ⟨p, hp, hx⟩
        refine ⟨p, ⟨hp, hx⟩, ?_⟩
        rintro p' ⟨hp', hx'⟩
        apply rep_unique hL hbox hp' hp
        have : p' - p = (x - p) - (x - p') := by abel
        rw [this]; exact Submodule.sub_mem _ hx hx' }
  have hV : D.V = (L + 2) ^ 4 := covolume_cubeLat hc
  have hW : ∀ p ∈ P, Wcount X p ≤ 24 := fun p hp => Wcount_le h14 hXsep (D.P_sub p hp)
  have h := h12 D
  rw [hV] at h
  have hsum : ∑ p ∈ P, Wcount X p ≤ 24 * P.card := by
    calc ∑ p ∈ P, Wcount X p ≤ ∑ _p ∈ P, (24 : ℝ) := sum_le_sum hW
      _ = 24 * P.card := by rw [sum_const, nsmul_eq_mul]; ring
  change (1179 / 100 : ℝ) * P.card - 379 / 2400 * ∑ p ∈ P, Wcount X p ≤ (L + 2) ^ 4 at h
  linarith

end D4Packing.PackingBounds
