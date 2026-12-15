/-
Copyright (c) 2024 Sidharth Hariharan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sidharth Hariharan, Gareth Ma
-/
import Mathlib

/-!
# Sphere packings and their density

Definitions transcribed from Sphere-Packing-Lean
(https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean, commit
9cc76ab7daf2fb673bdd8b27802f570042aaa890, file `SpherePacking/Basic/SpherePacking.lean`, lines
37–108 and 243–251, file md5 139f2f812734ee94825947e10625faba), under the Apache License 2.0 (see
`LICENSE`). Changes: the module-system keywords (`module`, `public import`,
`@[expose] public section`) and the import of the project's own `ForMathlib.VolumeOfBalls` are left
out, and the docstrings of the definitions are ours. The definitions themselves are unchanged.
-/

open BigOperators MeasureTheory Metric
open scoped ENNReal
open BigOperators Pointwise Filter Module

section Definitions

/-- A sphere packing in `ℝ^d`: a set of centres at mutual distances at least `separation > 0`.
Its balls have radius `separation / 2`. -/
structure SpherePacking (d : ℕ) where
  centers : Set (EuclideanSpace ℝ (Fin d))
  separation : ℝ
  separation_pos : 0 < separation := by positivity
  centers_dist : Pairwise (separation ≤ dist · · : centers → centers → Prop)

/-- A sphere packing whose set of centres is invariant under translation by a lattice of `ℝ^d` (a
discrete subgroup of full rank). -/
structure PeriodicSpherePacking (d : ℕ) extends SpherePacking d where
  lattice : Submodule ℤ (EuclideanSpace ℝ (Fin d))
  lattice_action : ∀ ⦃x y⦄, x ∈ lattice → y ∈ centers → x + y ∈ centers
  lattice_discrete : DiscreteTopology lattice := by infer_instance
  lattice_isZLattice : IsZLattice ℝ lattice := by infer_instance

variable {d : ℕ}

/-- The union of the open balls of radius `separation / 2` about the centres. -/
noncomputable abbrev SpherePacking.balls (S : SpherePacking d) : Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ x : S.centers, ball (x : EuclideanSpace ℝ (Fin d)) (S.separation / 2)

/-- The fraction of the open ball `B(0, R)` covered by the balls of the packing. -/
noncomputable def SpherePacking.finiteDensity (S : SpherePacking d) (R : ℝ) : ℝ≥0∞ :=
  volume (S.balls ∩ ball 0 R) / (volume (ball (0 : EuclideanSpace ℝ (Fin d)) R))

/-- The density of a packing, `limsup_{R → ∞}` of its finite density: the upper density of the
paper. -/
noncomputable def SpherePacking.density (S : SpherePacking d) : ℝ≥0∞ :=
  limsup S.finiteDensity atTop

end Definitions

noncomputable section Density

/-- The `PeriodicSpherePackingConstant` in dimension d is the supremum of the density of all
periodic packings. -/
def PeriodicSpherePackingConstant (d : ℕ) : ℝ≥0∞ :=
  ⨆ S : PeriodicSpherePacking d, S.density

/-- The `SpherePackingConstant` in dimension d is the supremum of the density of all packings. -/
def SpherePackingConstant (d : ℕ) : ℝ≥0∞ :=
  ⨆ S : SpherePacking d, S.density

end Density

/-- The coordinatewise cast `(ι → ℤ) → (ι → R)` as a `ℤ`-linear map. Transcribed from
`SpherePacking/Basic/E8.lean` (same commit, lines 50–60). -/
@[simps]
def LinearMap.intCast {ι : Type*} (R : Type*) [Ring R] : (ι → ℤ) →ₗ[ℤ] (ι → R) where
  toFun f := fun i ↦ Int.cast (f i)
  map_add' f g := by ext i; simp
  map_smul' c f := by ext i; simp

/-- `Submodule.evenLatticeInt n = {v ∈ ℤⁿ : Σ vᵢ even}`, transcribed from
`SpherePacking/Basic/E8.lean` (same commit, lines 62–78, file md5 bfa5f4b3416a11845db0df21fcfe82bd);
the proofs of the closure fields are our own. -/
def Submodule.evenLatticeInt (n : ℕ) : Submodule ℤ (Fin n → ℤ) where
  carrier := {v | ∑ i, v i ≡ 0 [PMOD 2]}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Finset.sum_add_distrib] at *
    simpa using ha.add hb
  zero_mem' := by simp
  smul_mem' := by
    intro c a ha
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at *
    have := (ha.zsmul (z := c)).of_zsmul
    simpa [Finset.mul_sum] using this

/-- The vectors of `ℤⁿ` with even coordinate sum, as vectors with entries in `R`. -/
def Submodule.evenLattice (R : Type*) (n : ℕ) [Ring R] : Submodule ℤ (Fin n → R) :=
  (evenLatticeInt n).map (LinearMap.intCast R)
