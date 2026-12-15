/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Density.PeriodicSets

/-!
# The lattice `cℤ⁴`

The lattice `cℤ⁴ ⊂ ℝ⁴` for `c > 0`, its membership by coordinates, and its covolume `c⁴`; it is the
period lattice `Lℤ⁴` of the periodic repetition in the proof of Corollary 2.10.
-/

namespace D4Packing.PackingBounds

open MeasureTheory Module

/-- The basis `c e₁, …, c e₄` of `ℝ⁴`. -/
noncomputable def cubeBasis (c : ℝ) (hc : c ≠ 0) : Basis (Fin 4) ℝ E4 :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.unitsSMul (fun _ => Units.mk0 c hc)

theorem cubeBasis_apply (c : ℝ) (hc : c ≠ 0) (j : Fin 4) :
    cubeBasis c hc j = c • EuclideanSpace.single j (1 : ℝ) := by
  simp [cubeBasis, Basis.unitsSMul_apply, Units.smul_def]

theorem cubeBasis_coord (c : ℝ) (hc : c ≠ 0) (n : Fin 4 → ℤ) (j : Fin 4) :
    (∑ i, n i • cubeBasis c hc i) j = c * n j := by
  simp only [cubeBasis_apply, WithLp.ofLp_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single j]
  · simp [PiLp.single_apply]; ring
  · intro i _ hij; simp [PiLp.single_apply, Ne.symm hij]
  · simp

/-- The lattice `cℤ⁴`. -/
noncomputable def cubeLat (c : ℝ) (hc : c ≠ 0) : Submodule ℤ E4 :=
  Submodule.span ℤ (Set.range (cubeBasis c hc))

theorem mem_cubeLat {c : ℝ} {hc : c ≠ 0} {v : E4} :
    v ∈ cubeLat c hc ↔ ∃ n : Fin 4 → ℤ, ∀ j, v j = c * n j := by
  unfold cubeLat
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨n, cubeBasis_coord c hc n⟩
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    ext j
    rw [cubeBasis_coord, hn]

instance (c : ℝ) (hc : c ≠ 0) : DiscreteTopology (cubeLat c hc) := by
  unfold cubeLat; infer_instance

instance (c : ℝ) (hc : c ≠ 0) : IsZLattice ℝ (cubeLat c hc) := by
  unfold cubeLat; infer_instance

theorem volume_fd_basisFun :
    volume (ZSpan.fundamentalDomain (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis) = 1 := by
  have e : ZSpan.fundamentalDomain (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis =
      (WithLp.ofLp) ⁻¹' (Set.pi Set.univ (fun _ : Fin 4 => Set.Ico (0 : ℝ) 1)) := by
    ext m; simp [ZSpan.mem_fundamentalDomain]
  rw [e, (PiLp.volume_preserving_ofLp (Fin 4)).measure_preimage
    (MeasurableSet.univ_pi (fun _ => measurableSet_Ico)).nullMeasurableSet, Real.volume_pi_Ico]
  simp

theorem covolume_cubeLat {c : ℝ} (hc : 0 < c) : ZLattice.covolume (cubeLat c hc.ne') = c ^ 4 := by
  rw [ZLattice.covolume_eq_measure_fundamentalDomain (cubeLat c hc.ne') volume
    (ZSpan.isAddFundamentalDomain (cubeBasis c hc.ne') volume)]
  rw [measureReal_def, ZSpan.measure_fundamentalDomain (cubeBasis c hc.ne') volume
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis, volume_fd_basisFun, mul_one]
  unfold cubeBasis
  rw [Basis.det_unitsSMul_self]
  simp only [Units.val_mk0, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (by positivity)]

end D4Packing.PackingBounds
