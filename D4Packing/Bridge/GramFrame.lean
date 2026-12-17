/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Bridge.Inputs
import D4Packing.Rigidity.GramFrame

/-!
# Lemma D.4

Lemma D.4 is proved as `D4Packing.Rigidity.lem_gramframe_labeling`, for vectors given by their
coordinates, the roots in another order, and `O(4)` as the orthogonal matrices. This file matches
the two root tables and the two forms of `O(4)` and proves `LemGramframe`, which the lemmas of
Appendix D take as a hypothesis.
-/

namespace D4Packing.Bridge
open Finset Matrix
noncomputable section

theorem inner_ofLp (x y : E4) : inner ℝ x y = x.ofLp ⬝ᵥ y.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Pi.star_apply, star_trivial]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem norm_sq_ofLp (x : E4) : ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
  rw [← real_inner_self_eq_norm_sq, inner_ofLp]

/-! ### The two root tables -/

theorem tauA_ex : ∀ r : Fin 24, ∃ j : Fin 24, ∀ k : Fin 4, D4Packing.Rigidity.U2 j k =
    root2 r k := by decide +kernel

theorem root2_inj :
    ∀ r r' : Fin 24, (∀ k : Fin 4, root2 r k = root2 r' k) → r = r' := by decide +kernel

/-- The index in `D4Packing.Rigidity.U2` of the root `r` of `D4Packing.Bridge.root`. -/
def tauA (r : Fin 24) : Fin 24 := (tauA_ex r).choose

theorem tauA_spec (r : Fin 24) (k : Fin 4) : D4Packing.Rigidity.U2 (tauA r) k = root2 r k :=
    (tauA_ex r).choose_spec k

theorem tauA_inj : Function.Injective tauA := fun r r' h =>
  root2_inj r r' (fun k => by rw [← tauA_spec, ← tauA_spec, h])

/-- `tauA` as a permutation. -/
def tauAE : Equiv.Perm (Fin 24) :=
    Equiv.ofBijective tauA (Finite.injective_iff_bijective.mp tauA_inj)

theorem u_tauA (r : Fin 24) : D4Packing.Rigidity.u (tauAE r) = (root r).ofLp := by
  funext k
  show ((D4Packing.Rigidity.U2 (tauA r) k : ℤ) : ℝ) / 2 = ((root2 r k : ℤ) : ℝ) / 2
  rw [tauA_spec]

/-! ### The linear isometry of an orthogonal matrix -/

/-- The linear isometry `x ↦ Ax` of an orthogonal matrix `A`. -/
def isoOfA (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : A ∈ orthogonalGroup (Fin 4) ℝ) : O4 :=
  let L : E4 →ₗ[ℝ] E4 :=
    (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.toLinearMap ∘ₗ Matrix.toLin' A ∘ₗ
      (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).toLinearMap
  let li : E4 →ₗᵢ[ℝ] E4 := ⟨L, fun x => by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_ofLp, norm_sq_ofLp]
    show (A *ᵥ x.ofLp) ⬝ᵥ (A *ᵥ x.ofLp) = x.ofLp ⬝ᵥ x.ofLp
    exact D4Packing.Rigidity.orth_dot A hA _ _⟩
  li.toLinearIsometryEquiv rfl

/-- **Lemma D.4.** Let `W` and `Û` be `24 × 4` matrices, the rows of `W` unit vectors and those of
`Û` the roots of `D₄` in some order. If `Γ = ‖WWᵗ − ÛÛᵗ‖_F² ≤ 36`, then
`min_{Q ∈ O(4)} ‖W − ÛQ‖_F² ≤ 6 − √(36 − Γ)`. (As `LemGramframe`; from
`D4Packing.Rigidity.lem_gramframe_labeling`.) -/
theorem lemGramframe : LemGramframe := by
  intro W σ hW hΓ
  set w : Fin 24 → Fin 4 → ℝ := fun i => (W i).ofLp with hw
  have hdot : ∀ i j, w i ⬝ᵥ w j = inner ℝ (W i) (W j) := fun i j => (inner_ofLp _ _).symm
  have hu : ∀ i j,
      D4Packing.Rigidity.u ((σ.trans tauAE) i) ⬝ᵥ D4Packing.Rigidity.u ((σ.trans tauAE) j)
      = inner ℝ (root (σ i)) (root (σ j)) := by
    intro i j
    rw [Equiv.trans_apply, Equiv.trans_apply, u_tauA, u_tauA, inner_ofLp]
  have hΓe : ∑ i, ∑ j, (w i ⬝ᵥ w j -
      D4Packing.Rigidity.u ((σ.trans tauAE) i) ⬝ᵥ D4Packing.Rigidity.u ((σ.trans tauAE) j)) ^ 2
      = ∑ i, ∑ j, (inner ℝ (W i) (W j) - inner ℝ (root (σ i)) (root (σ j))) ^ 2 :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hdot, hu]
  have hunit : ∀ i, w i ⬝ᵥ w i = 1 := fun i => by rw [hdot, inner_self_of_unit (hW i)]
  have h :=
      D4Packing.Rigidity.lem_gramframe_labeling w (σ.trans tauAE) hunit (by rw [hΓe]; exact hΓ)
  rw [hΓe] at h
  obtain ⟨A, hA, hbest, -⟩ := D4Packing.Rigidity.exists_best w (σ.trans tauAE)
  refine le_trans ?_ h
  rw [hbest]
  refine le_trans (tsig_le_err W σ (isoOfA A hA)) (le_of_eq ?_)
  unfold err D4Packing.Rigidity.labErr
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (W i - isoOfA A hA (root (σ i))).ofLp =
      w i - A *ᵥ D4Packing.Rigidity.u ((σ.trans tauAE) i) := by
    rw [Equiv.trans_apply, u_tauA]
    rfl
  rw [norm_sq_ofLp, e]

end

end D4Packing.Bridge
