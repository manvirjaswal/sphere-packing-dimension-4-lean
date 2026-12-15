/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.PeriodicEquality.Density

/-!
# The deficit of a period

For a periodic packing set with `m` centers in a fundamental domain of volume `V`, (1.2) and
Theorem 1.4 give `Σ_p (24 − W_X(p)) ≤ (2400/379)(V − 8m)` with nonnegative terms. When the density
is `π²/16`, `V = 8m`, so every center has weighted count `24`: the first step of the proof of
Theorem 1.2.
-/

namespace D4Packing.PeriodicEquality
open D4Packing.PackingBounds Finset Real

/-- For a periodic packing with `m` centers in a fundamental domain of volume `V`, (1.2) and
Theorem 1.4 give `Σ_p (24 − W_X(p)) ≤ (2400/379)(V − 8m)`, with nonnegative terms (the first step
of the proof of Theorem 1.2; here multiplied by `379/2400`, with (1.2) and Theorem 1.4 as
hypotheses). -/
theorem period_deficit_bound (hV : EqVolume) (hC : ThmCount) (D : PeriodicSet) :
    (∀ x ∈ D.X, 0 ≤ 24 - Wcount D.X x) ∧
    (379 / 2400 : ℝ) * ∑ p ∈ D.P, (24 - Wcount D.X p) ≤ D.V - 8 * D.P.card := by
  refine ⟨fun _ hx => sub_nonneg.mpr (Wcount_le hC D.sep hx), ?_⟩
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  linarith [hV D]

theorem Wcount_add_period (D : PeriodicSet) (x v : E4) (hv : v ∈ D.Λ) :
    Wcount D.X (x + v) = Wcount D.X x := by
  let e : (D.X \ {x} : Set E4) ≃ (D.X \ {x + v} : Set E4) :=
    { toFun := fun y => ⟨y.val + v, D.inv _ y.property.1 _ hv,
        fun h => y.property.2 (add_right_cancel (show y.val + v = x + v from h))⟩
      invFun := fun y => ⟨y.val - v, by
          rw [sub_eq_add_neg]
          exact D.inv _ y.property.1 _ (D.Λ.neg_mem hv),
        fun h => y.property.2 (sub_eq_iff_eq_add.mp (show y.val - v = x from h))⟩
      left_inv := fun y => Subtype.ext (add_sub_cancel_right y.val v)
      right_inv := fun y => Subtype.ext (sub_add_cancel y.val v) }
  rw [Wcount, Wcount, ← e.tsum_eq]
  apply tsum_congr
  intro y
  change K1 (dist (x + v) (y.val + v)) = K1 (dist x y.val)
  rw [dist_add_right]

/-- If `V = 8m`, the terms of `period_deficit_bound` vanish, so every center, not only those of the
period, has weighted count `24`. -/
theorem full_weight_of_volume (hV : EqVolume) (hC : ThmCount) (D : PeriodicSet)
    (he : D.V = 8 * (D.P.card : ℝ)) : ∀ x ∈ D.X, Wcount D.X x = 24 := by
  obtain ⟨hn, hb⟩ := period_deficit_bound hV hC D
  have hp : ∀ p ∈ D.P, 0 ≤ 24 - Wcount D.X p := fun p h => hn p (D.P_sub p h)
  have hz : ∑ p ∈ D.P, (24 - Wcount D.X p) = 0 :=
    le_antisymm (by linarith) (sum_nonneg hp)
  intro x hx
  obtain ⟨p, ⟨hpP, hv⟩, _⟩ := D.P_rep x hx
  have hw := (sum_eq_zero_iff_of_nonneg hp).mp hz p hpP
  calc Wcount D.X x = Wcount D.X (p + (x - p)) := by rw [show p + (x - p) = x by abel]
    _ = Wcount D.X p := Wcount_add_period D p _ hv
    _ = 24 := (sub_eq_zero.mp hw).symm

theorem periodic_nonempty (S : PeriodicSpherePacking 4) (h₂ : S.separation = 2)
    (hd : S.density = ENNReal.ofReal (π ^ 2 / 16)) : S.centers.Nonempty := by
  obtain ⟨D, hX, _⟩ := periodic_representatives S h₂
  have he := period_volume_eq D S.toSpherePacking h₂ hX hd
  have hp : D.P.Nonempty := by
    apply card_pos.mp
    by_contra! h
    have hz : D.P.card = 0 := Nat.eq_zero_of_le_zero h
    rw [hz, Nat.cast_zero, mul_zero] at he
    exact (period_volume_pos D).ne' he
  obtain ⟨x, hx⟩ := hp
  rw [← hX]
  exact ⟨x, D.P_sub x hx⟩

/-- The first step of the proof of Theorem 1.2: given (1.2) and Theorem 1.4, every center of a
periodic packing of density `π²/16` has weighted count `24`. -/
theorem period_deficit (hV : EqVolume) (hC : ThmCount) (S : PeriodicSpherePacking 4)
    (h₂ : S.separation = 2) (hd : S.density = ENNReal.ofReal (π ^ 2 / 16)) :
    ∀ x ∈ S.centers, Wcount S.centers x = 24 := by
  obtain ⟨D, hX, _⟩ := periodic_representatives S h₂
  have he := period_volume_eq D S.toSpherePacking h₂ hX hd
  rw [← hX]
  exact full_weight_of_volume hV hC D he

end D4Packing.PeriodicEquality
