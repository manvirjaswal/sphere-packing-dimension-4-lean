/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Engine.Radial.Basic
import D4Packing.Marked.Discount

/-!
# Lemma C.1 in the class form

Lemma C.1 for points with classes `cls` and caps `h`, derived from the general form
`D4Packing.Marked.lem_discount_a` and `D4Packing.Marked.lem_discount_b` (`Marked/Discount.lean`) by
instantiating its `System` with these classes and caps. This file holds no proof of Lemma C.1 of its
own: only the class-form objects and a bridge (`sysOf`, `gam_eq`, `hmax_eq`, `lab_val`, `Grand_eq`,
`Gdisc_eq`).
-/

namespace D4Packing.Radial
open Finset Matrix D4Packing.PackingBounds Real

/-- The numbers `γ_k` of Lemma C.1: `γ₁ = 0.93`, `γ₂ = (4·0.93² − 1)/3`, and
`γ_k = 1/(0.3675(k+1))` for `k ≥ 3`. -/
noncomputable def gam (k : ℕ) : ℝ :=
  if k = 1 then 0.93 else if k = 2 then (4 * 0.93 ^ 2 - 1) / 3 else 1 / (0.3675 * ((k : ℝ) + 1))

variable {ι κ : Type} [Fintype ι]
  [DecidableEq ι]
  [Fintype κ]
  [Nonempty κ]

/-- `max_s h_s`. -/
noncomputable def hmax (h : κ → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty h

/-- The hypothesis (S3): `x_ij ≤ 1 − 2/2.64²` for `i ≠ j`. -/
def S3 (x : ι → E4) : Prop := ∀ i j, i ≠ j → inner ℝ (x i) (x j) ≤ 1 - 2 / 2.64 ^ 2

/-- Labels: `(r, false)` is the plain label `r`, `(r, true)` the marked label `r'`. -/
abbrev Lab (κ : Type) := κ × Bool

/-- The label of point `i` in the outcome `M`: marked if `i = M`. -/
def labOf (cls : ι → κ) (M i : ι) : Lab κ := (cls i, decide (i = M))

/-- `G_k^rand = Σ_M u_M Σ_{i,j} Q[ℓ^M_i, ℓ^M_j] Z_k(x_ij)`, `M` over the points of classes with
`h_r > 0`. -/
noncomputable def Grand (x : ι → E4) (cls : ι → κ) (h : κ → ℝ) (u : ι → ℝ)
    (Q : Matrix (Lab κ) (Lab κ) ℝ) (k : ℕ) : ℝ :=
  ∑ M ∈ univ.filter (fun M => 0 < h (cls M)),
    u M * ∑ i, ∑ j, Q (labOf cls M i) (labOf cls M j) * Zk k (inner ℝ (x i) (x j))

/-- `V_k(r, s) = Q[r', s'] − Q[r', s] − Q[r, s'] + Q[r, s]` ((C.2)). -/
def Vk (Q : Matrix (Lab κ) (Lab κ) ℝ) (r s : κ) : ℝ :=
  Q (r, true) (s, true) - Q (r, true) (s, false) - Q (r, false) (s, true) + Q (r, false) (s, false)

/-! ## The bridge to the general form -/

/-- The system of `D4Packing.Marked` with classes `cls` and caps `h`; its mark set and caps `β` are
not used by Lemma C.1 and are set to `univ` and `0`. -/
def sysOf (cls : ι → κ) (h : κ → ℝ) : D4Packing.Marked.System κ ι :=
  ⟨cls, h, Set.univ, fun _ _ _ _ => 0⟩

/-- The numbers `gam k` are the `γ_k` of `D4Packing.Marked`. -/
theorem gam_eq (k : ℕ) : gam k = D4Packing.Marked.System.γ k := by
  unfold gam D4Packing.Marked.System.γ; rfl

omit [Fintype ι] [DecidableEq ι] in
/-- `hmax h` is the `max_s h_s` of the system `sysOf cls h`. -/
theorem hmax_eq (cls : ι → κ) (h : κ → ℝ) : hmax h = (sysOf cls h).hmax := by
  unfold hmax D4Packing.Marked.System.hmax
  rw [dite_eq_left Finset.univ_nonempty]; rfl

omit [Fintype ι] [Fintype κ] [Nonempty κ] in
/-- The labels of `D4Packing.Marked` (a subtype of `κ × Bool`: a marked label only for `h_r > 0`)
carry the same pair as `labOf`. -/
theorem lab_val (cls : ι → κ) (h : κ → ℝ) (M : ι) (hM : 0 < h (cls M)) (i : ι) :
    ((sysOf cls h).lab M hM i).val = labOf cls M i := by
  unfold D4Packing.Marked.System.lab labOf
  by_cases hiM : i = M
  · subst hiM; simp [D4Packing.Marked.System.marked, sysOf]
  · simp [hiM, D4Packing.Marked.System.plain, sysOf]

omit [Fintype κ] [Nonempty κ] in
/-- `G^rand` of `D4Packing.Marked` for the restriction of `Q` to its labels equals the class-form
`G^rand`. -/
theorem Grand_eq (x : ι → E4) (cls : ι → κ) (h : κ → ℝ) (u : ι → ℝ) (Q : Matrix (Lab κ) (Lab κ) ℝ)
    (k : ℕ) :
    (sysOf cls h).Grand k (Q.submatrix Subtype.val Subtype.val) x u = Grand x cls h u Q k := by
  unfold D4Packing.Marked.System.Grand Grand
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro M _
  by_cases hM : 0 < h (cls M)
  · have hM' : 0 < (sysOf cls h).h ((sysOf cls h).cls M) := hM
    rw [dite_eq_left hM', ite_eq_left hM]
    congr 1
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    show Q ((sysOf cls h).lab M hM' i).val ((sysOf cls h).lab M hM' j).val
        * D4Packing.Engine.Zk k (inner ℝ (x i) (x j)) = _
    rw [show ((sysOf cls h).lab M hM' i).val = labOf cls M i from lab_val cls h M hM i,
      show ((sysOf cls h).lab M hM' j).val = labOf cls M j from lab_val cls h M hM j]
    try rfl
  · have hM' : ¬ 0 < (sysOf cls h).h ((sysOf cls h).cls M) := hM
    rw [dite_eq_right hM', ite_eq_right hM]

omit [Fintype κ] [Nonempty κ] in
/-- The discount form of `D4Packing.Marked` for the restriction of `Q` equals the class-form
discount form. -/
theorem Gdisc_eq (x : ι → E4) (cls : ι → κ) (h : κ → ℝ) (u : ι → ℝ) (Q : Matrix (Lab κ) (Lab κ) ℝ)
    (k : ℕ) (δ : κ → ℝ) :
    (sysOf cls h).Gdisc k (Q.submatrix Subtype.val Subtype.val) δ x u =
      Grand x cls h u Q k
        - ∑ i ∈ univ.filter (fun i => 0 < h (cls i)),
            u i * δ (cls i) * Vk Q (cls i) (cls i) := by
  unfold D4Packing.Marked.System.Gdisc
  rw [Grand_eq, Finset.sum_filter]
  congr 1

/-! ## Lemma C.1, class form -/

omit [DecidableEq ι] in
/-- **Lemma C.1 (a).** Under (S3), with marks `0 ≤ u_i ≤ h_{r_i}` of sum 1, for every point `i` and
every `k ≥ 1`, `Σ_j u_j |Z_k(x_ij)| ≤ 1 − (1 − γ_k)(1 − h_{r_i} − max_s h_s)₊`, the sum over all
`j`, `j = i` included. Derived from `D4Packing.Marked.lem_discount_a`. -/
theorem lem_discount_a (x : ι → E4) (hx : ∀ i, ‖x i‖ = 1) (cls : ι → κ) (h : κ → ℝ) (u : ι → ℝ)
    (hS3 : S3 x) (hu0 : ∀ i, 0 ≤ u i) (huh : ∀ i, u i ≤ h (cls i)) (hsum : ∑ i, u i = 1)
    (i : ι) (k : ℕ) (hk : 1 ≤ k) :
    ∑ j, u j * |Zk k (inner ℝ (x i) (x j))|
      ≤ 1 - (1 - gam k) * max (1 - h (cls i) - hmax h) 0 := by
  have H := D4Packing.Marked.lem_discount_a (sysOf cls h) k hk x hx hS3 u
    (fun i => ⟨hu0 i, huh i⟩) hsum i
  rw [gam_eq, hmax_eq cls h, max_comm]
  exact H

/-- **Lemma C.1 (b).** Under (S3), with marks `0 ≤ u_i ≤ h_{r_i}` of sum 1, `k ≥ 1`, `Q` positive
semidefinite indexed by the labels, and `0 ≤ δ_r ≤ (1 − h_r − max_s h_s)₊(1 − γ_k)` for each class
with `h_r > 0`, the discount form `G_k^rand − Σ_i u_i δ_{r_i} V_k(r_i, r_i)` (sum over the points of
classes with `h_r > 0`) is nonnegative. Derived from `D4Packing.Marked.lem_discount_b`, applied to
the restriction of `Q` to its labels (positive semidefinite as a principal submatrix). -/
theorem lem_discount_b (x : ι → E4) (hx : ∀ i, ‖x i‖ = 1) (cls : ι → κ)
    (h : κ → ℝ) (u : ι → ℝ) (hS3 : S3 x) (hu0 : ∀ i, 0 ≤ u i) (huh : ∀ i, u i ≤ h (cls i))
    (hsum : ∑ i, u i = 1) (k : ℕ) (hk : 1 ≤ k) (Q : Matrix (Lab κ) (Lab κ) ℝ)
    (hQ : Q.PosSemidef) (δ : κ → ℝ)
    (hδ : ∀ r, 0 < h r → 0 ≤ δ r ∧ δ r ≤ max (1 - h r - hmax h) 0 * (1 - gam k)) :
    0 ≤ Grand x cls h u Q k
      - ∑ i ∈ univ.filter (fun i => 0 < h (cls i)),
          u i * δ (cls i) * Vk Q (cls i) (cls i) := by
  have hδ' : (sysOf cls h).DiscountOK k δ := by
    intro r hr
    have := hδ r hr
    rw [gam_eq, hmax_eq cls h, max_comm] at this
    exact this
  rw [← Gdisc_eq]
  exact D4Packing.Marked.lem_discount_b (sysOf cls h) k hk (Q.submatrix Subtype.val Subtype.val)
    (hQ.submatrix _) δ hδ' x u hx hS3 (fun i => ⟨hu0 i, huh i⟩) hsum

end D4Packing.Radial
