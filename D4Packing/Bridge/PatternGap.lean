/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Bridge.LemmaD5Statement
import D4Packing.Bridge.Gap

/-!
# A gap from the patterns

The step of Section D.4 after Lemma D.6: to prove a gap it suffices to show, for each pattern `L`,
that no Gram matrix `G` of a transversal with entries in the cells of `L` has `Λ = ½‖G − L‖_F² ≤ e`
(`gap_of_classes`).
-/

namespace D4Packing.Bridge
open Finset
noncomputable section
open Classical

theorem perm_lt_sum (g : Fin 12 → Fin 12 → ℝ) (hg : ∀ k l, g k l = g l k)
    (π : Equiv.Perm (Fin 12)) :
    ∑ k, ∑ l, (if k < l then g (π k) (π l) else 0) = ∑ k, ∑ l, if k < l then g k l else 0 := by
  have h1 := sum_sum_eq_two_lt (fun k l => g (π k) (π l)) (fun k l => hg _ _)
  have h2 := sum_sum_eq_two_lt g hg
  have e1 : ∑ k, ∑ l, g (π k) (π l) = ∑ k, ∑ l, g k l := by
    have : ∀ k, ∑ l, g (π k) (π l) = ∑ l, g (π k) l :=
        fun k => Equiv.sum_comp π (fun l => g (π k) l)
    rw [Finset.sum_congr rfl fun k _ => this k]
    exact Equiv.sum_comp π (fun k => ∑ l, g k l)
  have e2 : ∑ k, g (π k) (π k) = ∑ k, g k k := Equiv.sum_comp π (fun k => g k k)
  linarith

theorem dist3sq_sg (a b : Bool) (x : ℝ) : dist3sq (sg a * sg b * x) = dist3sq x := by
  cases a <;> cases b <;> simp [sg, dist3sq_neg]

/-- The reduction of a gap to the patterns (Section D.4): given the conclusion of Lemma D.6 for the
family `Ls` at the bound `bd ≥ e`, if for each pattern no transversal, written with signs, of a code
as in the definition of a gap has its Gram matrix in the cells of the pattern and `Λ ≤ e`, then `e`
is a gap at `(Σ̄, R²)`. -/
theorem gap_of_classes {ι : Type} {Ls : ι → Matrix (Fin 12) (Fin 12) ℝ} {bd : ℝ}
    (hc26 : RoundCover Ls bd) {e Sb R2 : ℝ} (he : e ≤ bd)
    (h : ∀ (c : ι) (W : Fin 24 → E4), IsCode (318 / 625) W → mStrong W = 12 → SigmaW W ≤ Sb →
      FarAt R2 W → ∀ t, IsTransversal W t → ∀ η : Fin 12 → Bool,
        (∀ i j, i ≠ j →
          InCell (Ls c i j) (inner ℝ (sg (η i) • W (t i)) (sg (η j) • W (t j)))) →
        e < ∑ k, ∑ l,
          if k < l then dist3sq (inner ℝ (sg (η k) • W (t k)) (sg (η l) • W (t l))) else 0) :
    IsGap e Sb R2 := by
  intro W hW hm hS hfar t ht
  by_contra hle
  have hle' : LamT W t ≤ e := not_lt.mp hle
  have hdist : ∀ i j, i ≠ j → t i ≠ t j ∧ ¬ Strong W (t i) (t j) := by
    intro i j hij
    refine ⟨fun e0 => hij ((ht (t i)).unique (Or.inl rfl) (Or.inl e0.symm)), fun hs => ?_⟩
    exact hij ((ht (t i)).unique (Or.inl rfl) (Or.inr (partner_eq hW hs).symm))
  have habs : ∀ i j, i ≠ j → |inner ℝ (W (t i)) (W (t j))| ≤ 3564 / 4096 := by
    intro i j hij
    obtain ⟨h1, h2⟩ := hdist i j hij
    have h3 := hW.cap (t i) (t j) h1
    have h4 : -(87 / 100 : ℝ) ≤ inner ℝ (W (t i)) (W (t j)) := not_lt.mp h2
    rw [abs_le]
    constructor <;> norm_num <;> linarith
  have hsum : (∑ i, ∑ j, if i < j then dist2abs (inner ℝ (W (t i)) (W (t j))) else 0) ≤ bd := by
    have : (∑ i, ∑ j, if i < j then dist2abs (inner ℝ (W (t i)) (W (t j))) else 0) = LamT W t := by
      unfold LamT
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [dist2abs_eq]
    rw [this]
    linarith
  obtain ⟨c, π, η, hcell⟩ := hc26 (fun k => W (t k)) (fun k => hW.unit _) habs hsum
  have ht' : IsTransversal W (fun k => t (π k)) := by
    intro i
    obtain ⟨k0, hk0, huniq⟩ := ht i
    refine ⟨π.symm k0, by simpa using hk0, fun k hk => ?_⟩
    have := huniq (π k) hk
    rw [← this]
    simp
  have hin : ∀ i j, inner ℝ (sg (η i) • W (t (π i))) (sg (η j) • W (t (π j)))
      = sg (η i) * sg (η j) * inner ℝ (W (t (π i))) (W (t (π j))) := by
    intro i j
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  have hlam := h c W hW hm hS hfar (fun k => t (π k)) ht' η
    (fun i j hij => by rw [hin]; exact hcell i j hij)
  have heq : (∑ k, ∑ l,
      if k < l then dist3sq (inner ℝ (sg (η k) • W (t (π k))) (sg (η l) • W (t (π l)))) else 0)
      = LamT W t := by
    unfold LamT
    rw [← perm_lt_sum (fun k l => dist3sq (inner ℝ (W (t k)) (W (t l))))
      (fun k l => by rw [real_inner_comm]) π]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [hin, dist3sq_sg]
  rw [heq] at hlam
  linarith

end

end D4Packing.Bridge
