/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Capture.Statements
import D4Packing.Rigidity.Pole
import D4Packing.Rigidity.Labeling

/-!
# Theorem 5.1 and Lemma 5.8 from Proposition 5.2 and Proposition 5.3

The analytic steps of Section 5: Proposition 5.2 and Proposition 5.3 give Theorem 5.1
(`thm_near24_of`) and Lemma 5.8 (`lem_stabpole_of`). They are proved in coordinates in
`D4Packing.Rigidity`; this file translates the statements. The two orders of the roots differ by
the permutation `tauE`, and linear isometries of `ℝ⁴` and orthogonal matrices give the same errors,
so the squared error and the labeling distance agree in the two forms.

In Lemma 5.8 only the last point has an upper bound on its norm.
-/

open Matrix Finset
open scoped RealInnerProductSpace

namespace D4Packing.Rigidity.ToCapture

/-! ### The two root tables -/

/-- Twice the coordinates of the roots, in the order of `D4Packing.Capture.root`. -/
def rootZ (r : Fin 24) (k : Fin 4) : ℤ :=
  if r.val < 8 then
    (if k.val = r.val / 2 then (if r.val % 2 = 0 then 2 else -2) else 0)
  else
    (if (r.val - 8) % 2 = 0 then 1 else -1) *
      (if k.val = 0 then 1 else if Nat.testBit ((r.val - 8) / 2) (k.val - 1) then -1 else 1)

lemma rootCoord_eq (r : Fin 24) (k : Fin 4) :
    D4Packing.Capture.rootCoord r k = (rootZ r k : ℝ) / 2 := by
  simp only [D4Packing.Capture.rootCoord, rootZ]
  split_ifs <;> push_cast <;> ring

theorem tau_ex : ∀ r : Fin 24, ∃ j : Fin 24, ∀ k : Fin 4, U2 j k = rootZ r k := by decide +kernel

theorem rootZ_inj : ∀ r r' : Fin 24, (∀ k : Fin 4, rootZ r k = rootZ r' k) → r = r' := by
  decide +kernel

/-- The index in the table of `D4Packing.Rigidity` of the root `r` of `D4Packing.Capture.root`. -/
noncomputable def tau (r : Fin 24) : Fin 24 := (tau_ex r).choose

lemma tau_spec (r : Fin 24) (k : Fin 4) : U2 (tau r) k = rootZ r k := (tau_ex r).choose_spec k

lemma tau_inj : Function.Injective tau := fun r r' h =>
  rootZ_inj r r' (fun k => by rw [← tau_spec, ← tau_spec, h])

/-- `tau` as a permutation. -/
noncomputable def tauE : Equiv.Perm (Fin 24) :=
  Equiv.ofBijective tau (Finite.injective_iff_bijective.mp tau_inj)

lemma u_tau (r : Fin 24) : u (tauE r) = (D4Packing.Capture.root r).ofLp := by
  have h : (D4Packing.Capture.root r).ofLp = D4Packing.Capture.rootCoord r := rfl
  rw [h]
  funext k
  show u (tau r) k = _
  rw [rootCoord_eq, ← tau_spec]
  rfl

/-! ### Linear isometries and orthogonal matrices -/

/-- A linear isometry of `ℝ⁴`, on coordinates. -/
noncomputable def linOf (Q : D4Packing.Capture.O4) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).toLinearMap ∘ₗ Q.toLinearEquiv.toLinearMap ∘ₗ
    (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.toLinearMap

/-- The matrix of a linear isometry of `ℝ⁴`. -/
noncomputable def matOf (Q : D4Packing.Capture.O4) : Matrix (Fin 4) (Fin 4) ℝ :=
    LinearMap.toMatrix' (linOf Q)

lemma matOf_mulVec (Q : D4Packing.Capture.O4) (v : Fin 4 → ℝ) :
    matOf Q *ᵥ v = (Q (WithLp.toLp 2 v)).ofLp := by
  rw [matOf, LinearMap.toMatrix'_mulVec]
  rfl

lemma orth_of_dot (A : Matrix (Fin 4) (Fin 4) ℝ)
    (h : ∀ v w : Fin 4 → ℝ, (A *ᵥ v) ⬝ᵥ (A *ᵥ w) = v ⬝ᵥ w) : A ∈ orthogonalGroup (Fin 4) ℝ := by
  rw [mem_orthogonalGroup_iff']
  show Aᵀ * A = 1
  ext a b
  have h1 := h (Pi.single a 1) (Pi.single b 1)
  rw [mulVec_dot, mulVec_mulVec] at h1
  have h2 : (Aᵀ * A) a b = if b = a then 1 else 0 := by
    simpa [mulVec, dotProduct, Pi.single_apply] using h1
  rw [h2, Matrix.one_apply]
  by_cases hab : a = b
  · subst hab
    simp
  · have hba : ¬ b = a := fun h => hab h.symm
    simp [hab, hba]

lemma matOf_orth (Q : D4Packing.Capture.O4) : matOf Q ∈ orthogonalGroup (Fin 4) ℝ := by
  apply orth_of_dot
  intro v w
  rw [matOf_mulVec, matOf_mulVec, ← inner_eq, LinearIsometryEquiv.inner_map_map, inner_eq]

/-- The linear isometry of an orthogonal matrix. -/
noncomputable def isoOf (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : A ∈ orthogonalGroup (Fin 4) ℝ) :
    D4Packing.Capture.O4 :=
  let L : D4Packing.Capture.E4 →ₗ[ℝ] D4Packing.Capture.E4 :=
    (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.toLinearMap ∘ₗ Matrix.toLin' A ∘ₗ
      (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).toLinearMap
  let li : D4Packing.Capture.E4 →ₗᵢ[ℝ] D4Packing.Capture.E4 := ⟨L, fun x => by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq, norm_sq_eq]
    show (A *ᵥ x.ofLp) ⬝ᵥ (A *ᵥ x.ofLp) = x.ofLp ⬝ᵥ x.ofLp
    exact orth_dot A hA _ _⟩
  li.toLinearIsometryEquiv rfl

/-! ### The errors, `t_σ` and the labeling distance -/

/-- The coordinates of a list of vectors. -/
def coords (W : Fin 24 → D4Packing.Capture.E4) : Fin 24 → Fin 4 → ℝ := fun i => (W i).ofLp

lemma errQ_eq (W : Fin 24 → D4Packing.Capture.E4) (σ : Equiv.Perm (Fin 24))
    (Q : D4Packing.Capture.O4) :
    D4Packing.Capture.errQ W σ Q = labErr (coords W) (σ.trans tauE) (matOf Q) := by
  unfold D4Packing.Capture.errQ labErr
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (W i - Q (D4Packing.Capture.root (σ i))).ofLp
      = coords W i - matOf Q *ᵥ u ((σ.trans tauE) i) := by
    rw [Equiv.trans_apply, u_tau, matOf_mulVec]
    rfl
  rw [norm_sq_eq, e]

lemma errQ_isoOf (W : Fin 24 → D4Packing.Capture.E4) (σ : Equiv.Perm (Fin 24))
    (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : A ∈ orthogonalGroup (Fin 4) ℝ) :
    D4Packing.Capture.errQ W σ (isoOf A hA) = labErr (coords W) (σ.trans tauE) A := by
  unfold D4Packing.Capture.errQ labErr
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (W i - isoOf A hA (D4Packing.Capture.root (σ i))).ofLp
      = coords W i - A *ᵥ u ((σ.trans tauE) i) := by
    rw [Equiv.trans_apply, u_tau]
    rfl
  rw [norm_sq_eq, e]

theorem tsig_eq (W : Fin 24 → D4Packing.Capture.E4) (σ : Equiv.Perm (Fin 24)) :
    D4Packing.Capture.tsig W σ = tsig (coords W) (σ.trans tauE) := by
  apply le_antisymm
  · obtain ⟨A, hA, hbest, -⟩ := exists_best (coords W) (σ.trans tauE)
    rw [hbest, ← errQ_isoOf W σ A hA]
    exact D4Packing.Capture.tsig_le W σ _
  · apply D4Packing.Capture.le_tsig
    intro Q
    rw [errQ_eq]
    exact tsig_le _ _ _ (matOf_orth Q)

theorem labDist_eq (W : Fin 24 → D4Packing.Capture.E4) :
    D4Packing.Capture.labDist W = labDist (coords W) := by
  unfold D4Packing.Capture.labDist labDist
  apply le_antisymm
  · obtain ⟨σ', hσ'⟩ := exists_label (coords W)
    have hσ : (σ'.trans tauE.symm).trans tauE = σ' := by
      ext i
      simp
    have h1 : D4Packing.Capture.tsig W (σ'.trans tauE.symm) = dsq (coords W) := by
      rw [tsig_eq, hσ, hσ']
    rw [← h1]
    exact ciInf_le (Set.finite_range _).bddBelow (σ'.trans tauE.symm)
  · apply le_ciInf
    intro σ
    rw [tsig_eq]
    exact Real.sqrt_le_sqrt (dsq_le _ _)

/-! ### Translating Proposition 5.2 and Proposition 5.3 to coordinates -/

/-- The vectors with given coordinates. -/
def ofCoords (w : Fin 24 → Fin 4 → ℝ) : Fin 24 → D4Packing.Capture.E4 :=
    fun i => WithLp.toLp 2 (w i)

lemma coords_ofCoords (w : Fin 24 → Fin 4 → ℝ) : coords (ofCoords w) = w := rfl

theorem thm_k5015_of (h : D4Packing.Capture.ThmK5015) : ThmK5015 := by
  intro w hw hx
  have hcode : D4Packing.Capture.IsCode (1003 / 2000) (ofCoords w) := by
    unfold D4Packing.Capture.IsCode
    exact ⟨fun i => (norm_one_iff _).mpr (hw i), fun i j hij => by rw [inner_eq]; exact hx i j hij⟩
  have h1 := h (ofCoords w) hcode
  rw [labDist_eq, coords_ofCoords] at h1
  exact h1

theorem prop_capture_of (h : D4Packing.Capture.PropCapture) : PropCapture := by
  intro w σ' hw hcap ht
  have hσ : (σ'.trans tauE.symm).trans tauE = σ' := by
    ext i
    simp
  have key : D4Packing.Capture.tsig (ofCoords w) (σ'.trans tauE.symm) = tsig w σ' := by
    rw [tsig_eq, hσ, coords_ofCoords]
  have hcap' : D4Packing.Capture.CaptureHyp (ofCoords w) (σ'.trans tauE.symm) := by
    unfold D4Packing.Capture.CaptureHyp
    refine ⟨fun i => (norm_one_iff _).mpr (hw i), fun i j hadj => ?_⟩
    rw [inner_eq]
    apply hcap i j
    unfold D4Packing.Capture.Adjacent at hadj
    rw [inner_eq, ← u_tau, ← u_tau] at hadj
    simpa using hadj
  have h1 := h (ofCoords w) (σ'.trans tauE.symm) hcap' (by rw [key]; exact ht)
  rw [key] at h1
  norm_num at h1 ⊢
  exact h1

/-! ### The two analytic implications -/

/-- Theorem 5.1, in the form `ThmNear24`, from Proposition 5.2 and Proposition 5.3. -/
theorem thm_near24_of (h52 : D4Packing.Capture.ThmK5015) (h53 : D4Packing.Capture.PropCapture) :
    D4Packing.Capture.ThmNear24 := by
  intro ε W hε0 hε hW
  unfold D4Packing.Capture.IsCode at hW
  rw [labDist_eq]
  exact thm_near24 (thm_k5015_of h52) (prop_capture_of h53) ε (coords W) hε0 hε
    (fun i => (norm_one_iff _).mp (hW.1 i))
    (fun i j hij => by
      have := hW.2 i j hij
      rw [inner_eq] at this
      exact this)

/-- Lemma 5.8 from Proposition 5.2 and Proposition 5.3. -/
theorem lem_stabpole_of (h52 : D4Packing.Capture.ThmK5015) (h53 : D4Packing.Capture.PropCapture) :
    D4Packing.Capture.LemStabpole := by
  intro p q hs hq hd hdq
  exact lem_stabpole_euclidean (thm_k5015_of h52) (prop_capture_of h53) p q
    hs ⟨hq.1, hq.2.trans (by norm_num)⟩ hd hdq

end D4Packing.Rigidity.ToCapture
