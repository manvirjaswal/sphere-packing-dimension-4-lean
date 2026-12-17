/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Bridge.PairSum
import D4Packing.Bridge.Matched
import D4Packing.Bridge.HalfFrame
import D4Packing.Bridge.Cases

/-!
# Transversals, the line energy and gaps

Sections D.3 and D.4 for a `(4,24,a)` code with `a = 318/625` with `m = 12` nearly antipodal pairs:
transversals, their line energy `Λ`, the mean line energy `E` over the `2^12` transversals, so that
some transversal has `Λ ≤ E` (`exists_transversal_le`), and the definition of a gap `e` at
`(Σ̄, R²)` (`IsGap`), which then gives `E > e` (`gap_E`).
-/

namespace D4Packing.Bridge
open Finset
noncomputable section
open Classical

/-- A numbering of the 12 nearly antipodal pairs of a code with a perfect matching: `e (k, false)`
and `e (k, true)` are the two points of the `k`-th nearly antipodal pair. -/
structure Pairing (W : Fin 24 → E4) where
  /-- The point `e (k, s)`, `s` choosing one of the two points of the `k`-th nearly antipodal pair.
  -/
  e : Fin 12 × Bool ≃ Fin 24
  /-- The two points of each numbered pair form a nearly antipodal pair. -/
  strong : ∀ k, Strong W (e (k, false)) (e (k, true))

theorem Pairing.strong' {W : Fin 24 → E4} (P : Pairing W) (k : Fin 12) (s : Bool) :
    Strong W (P.e (k, s)) (P.e (k, !s)) := by
  cases s
  · exact P.strong k
  · exact (P.strong k).symm

theorem exists_pairing {W : Fin 24 → E4} (hW : IsCode (318 / 625) W) (hm : mStrong W = 12) :
    Nonempty (Pairing W) := by
  have hc : (strongPairs W).card = 12 := by rw [← mStrong_eq]; exact hm
  let q : {x // x ∈ strongPairs W} ≃ Fin 12 := Finset.equivFinOfCardEq hc
  let f : Fin 12 × Bool → Fin 24 :=
      fun x => endpt (((q.symm x.1 : {x // x ∈ strongPairs W}) : Fin 24 × Fin 24), x.2)
  have hinj : Function.Injective f := by
    rintro ⟨k, a⟩ ⟨l, b⟩ h
    have h0 := endpt_injOn hW
      (Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨(q.symm k).2, Finset.mem_univ a⟩))
      (Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨(q.symm l).2, Finset.mem_univ b⟩)) h
    simp only [Prod.mk.injEq] at h0
    obtain ⟨h1, h2⟩ := h0
    have h3 : q.symm k = q.symm l := Subtype.ext h1
    rw [q.symm.injective h3, h2]
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp⟩
  refine ⟨⟨Equiv.ofBijective f hbij, fun k => ?_⟩⟩
  exact (mem_strongPairs.mp (q.symm k).2).2

/-- A transversal: 12 points, one from each nearly antipodal pair. -/
def IsTransversal (W : Fin 24 → E4) (t : Fin 12 → Fin 24) : Prop :=
  ∀ i : Fin 24, ∃! k, t k = i ∨ t k = partner W i

/-- The line energy `Λ = Σ dist(x_ij, {−½, 0, ½})²` over the 66 pairs of 12 points. -/
def LamT (W : Fin 24 → E4) (t : Fin 12 → Fin 24) : ℝ :=
  ∑ k, ∑ l, if k < l then dist3sq (inner ℝ (W (t k)) (W (t l))) else 0

/-- The transversal that picks the point `s k` of the `k`-th nearly antipodal pair. -/
def Pairing.tr {W : Fin 24 → E4} (P : Pairing W) (s : Fin 12 → Bool) : Fin 12 → Fin 24 :=
  fun k => P.e (k, s k)

theorem Pairing.isTransversal {W : Fin 24 → E4} (hW : IsCode (318 / 625) W) (P : Pairing W)
    (s : Fin 12 → Bool) : IsTransversal W (P.tr s) := by
  intro i
  obtain ⟨⟨k0, a⟩, rfl⟩ := P.e.surjective i
  have hp : partner W (P.e (k0, a)) = P.e (k0, !a) := partner_eq hW (P.strong' k0 a)
  refine ⟨k0, ?_, ?_⟩
  · show P.e (k0, s k0) = P.e (k0, a) ∨ P.e (k0, s k0) = partner W (P.e (k0, a))
    rw [hp]
    by_cases h : s k0 = a
    · left; rw [h]
    · right
      have : s k0 = !a := by cases a <;> cases hs : s k0 <;> simp_all
      rw [this]
  · intro k hk
    rw [hp] at hk
    rcases hk with h | h
    · exact congrArg Prod.fst (P.e.injective h)
    · exact congrArg Prod.fst (P.e.injective h)

/-- `e` is a gap at `(Σ̄, R²)` (Section D.4): every `(4,24,a)` code with `m = 12` and `Σ ≤ Σ̄` has
`Λ > e` for every transversal, unless some labeling sending the nearly antipodal pairs to opposite
roots has error at most `R²` in some orientation. (`FarAt R2 W` says that no such labeling exists;
the conditions `Σ̄ > 0` and `0 ≤ e ≤ 13/50` of Section D.4 are not part of the definition.) -/
def IsGap (e Sb R2 : ℝ) : Prop :=
  ∀ W : Fin 24 → E4, IsCode (318 / 625) W → mStrong W = 12 → SigmaW W ≤ Sb → FarAt R2 W →
    ∀ t, IsTransversal W t → e < LamT W t

/-- Each pair of coordinates of a sign vector takes each of its four values on a quarter of the
vectors. -/
theorem sum_flip (n : ℕ) (k l : Fin n) (hkl : k ≠ l) (g : Bool → Bool → ℝ) :
    4 * ∑ s : Fin n → Bool, g (s k) (s l) = 2 ^ n * ∑ a, ∑ b, g a b := by
  have inv :
      ∀ i : Fin n, Function.Involutive fun s : Fin n → Bool => Function.update s i (!s i) := by
    intro i s
    funext j
    by_cases h : j = i
    · subst h; simp
    · simp [Function.update_of_ne h]
  have E1 : ∀ g' : Bool → Bool → ℝ,
      ∑ s : Fin n → Bool, g' (s k) (s l) = ∑ s : Fin n → Bool, g' (!s k) (s l) := by
    intro g'
    rw [← Equiv.sum_comp (Function.Involutive.toPerm _ (inv k))]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp [Function.Involutive.toPerm, Function.update_of_ne hkl.symm]
  have E2 : ∀ g' : Bool → Bool → ℝ,
      ∑ s : Fin n → Bool, g' (s k) (s l) = ∑ s : Fin n → Bool, g' (s k) (!s l) := by
    intro g'
    rw [← Equiv.sum_comp (Function.Involutive.toPerm _ (inv l))]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp [Function.Involutive.toPerm, Function.update_of_ne hkl]
  have e4 : ∀ x y : Bool, g x y + g (!x) y + g x (!y) + g (!x) (!y) = ∑ a, ∑ b, g a b := by
    intro x y
    cases x <;> cases y <;> simp [] <;> ring
  have e1 := E1 g
  have e2 := E2 g
  have e3 := E1 fun a b => g a (!b)
  have hsum : ∑ s : Fin n → Bool,
      (g (s k) (s l) + g (!s k) (s l) + g (s k) (!s l) + g (!s k) (!s l))
      = 4 * ∑ s : Fin n → Bool, g (s k) (s l) := by
    simp only [Finset.sum_add_distrib]
    linarith
  rw [← hsum, Finset.sum_congr rfl fun s _ => e4 (s k) (s l)]
  simp [Finset.sum_const, Finset.card_univ]
  ring

/-- The sum defining `E`, written over the cross pairs in a numbering of the nearly antipodal pairs.
-/
theorem cross_sum {W : Fin 24 → E4} (hW : IsCode (318 / 625) W) (P : Pairing W) :
    pairSum (fun t => if t < -(87 / 100 : ℝ) then 0 else dist3sq t) W
      = ∑ k, ∑ l, if k < l then
          ∑ a, ∑ b, dist3sq (inner ℝ (W (P.e (k, a))) (W (P.e (l, b)))) else 0 := by
  set crs : ℝ → ℝ := fun t => if t < -(87 / 100 : ℝ) then 0 else dist3sq t with hcrs
  set F : Fin 24 → Fin 24 → ℝ := fun i j => if i = j then 0 else crs (inner ℝ (W i) (W j)) with hF
  have hFs : ∀ i j, F i j = F j i := by
    intro i j
    simp only [hF]
    by_cases h : i = j
    · simp [h]
    · rw [ite_eq_right h, ite_eq_right (fun e : j = i => h e.symm), real_inner_comm]
  have hps : pairSum crs W = psum F := by
    unfold pairSum psum
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i < j
    · simp [hF, h, h.ne]
    · simp [h]
  have h2 := sum_sum_eq_two_psum F hFs
  have hd : ∑ i, F i i = 0 := by simp [hF]
  set H : Fin 12 → Fin 12 → ℝ := fun k l => ∑ a, ∑ b, F (P.e (k, a)) (P.e (l, b)) with hH
  have hre : ∑ i, ∑ j, F i j = ∑ k, ∑ l, H k l := by
    rw [← Equiv.sum_comp P.e (fun i => ∑ j, F i j), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : ∀ a : Bool, ∑ j, F (P.e (k, a)) j = ∑ l, ∑ b, F (P.e (k, a)) (P.e (l, b)) := by
      intro a
      rw [← Equiv.sum_comp P.e (fun j => F (P.e (k, a)) j), Fintype.sum_prod_type]
    rw [Finset.sum_congr rfl fun a _ => this a, Finset.sum_comm]
  have hHs : ∀ k l, H k l = H l k := by
    intro k l
    simp only [hH]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => hFs _ _
  have hHd : ∀ k, H k k = 0 := by
    intro k
    simp only [hH]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    simp only [hF]
    by_cases hab : a = b
    · simp [hab]
    · have hb : b = !a := by cases a <;> cases b <;> simp_all
      have hs := P.strong' k a
      rw [← hb] at hs
      have hne : P.e (k, a) ≠ P.e (k, b) := hs.ne hW.unit
      rw [ite_eq_right hne]
      simp only [hcrs]
      exact ite_eq_left hs
  have hHc : ∀ k l, k ≠ l →
      H k l = ∑ a, ∑ b, dist3sq (inner ℝ (W (P.e (k, a))) (W (P.e (l, b)))) := by
    intro k l hkl
    simp only [hH]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [hF]
    have hne : P.e (k, a) ≠ P.e (l, b) := fun e => hkl (congrArg Prod.fst (P.e.injective e))
    have hns : ¬ Strong W (P.e (k, a)) (P.e (l, b)) := by
      intro hs
      have h1 := partner_eq hW hs
      have h3 := partner_eq hW (P.strong' k a)
      rw [h1] at h3
      exact hkl (congrArg Prod.fst (P.e.injective h3)).symm
    rw [ite_eq_right hne]
    simp only [hcrs]
    exact ite_eq_right hns
  have h3 := sum_sum_eq_two_lt H hHs
  have hd2 : ∑ k, H k k = 0 := Finset.sum_eq_zero fun k _ => hHd k
  have h4 : ∑ k, ∑ l, (if k < l then H k l else 0)
      = ∑ k, ∑ l, if k < l then
          ∑ a, ∑ b, dist3sq (inner ℝ (W (P.e (k, a))) (W (P.e (l, b)))) else 0 := by
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    by_cases h : k < l
    · rw [ite_eq_left h, ite_eq_left h, hHc k l h.ne]
    · rw [ite_eq_right h, ite_eq_right h]
  rw [hps]
  rw [hre, h3, hd2, h4] at h2
  rw [hd] at h2
  linarith

/-- The mean line energy (Section D.3): each cross pair lies in a quarter of the `2^12`
transversals, so the line energies of the transversals add up to `2^12 E`. -/
theorem sum_LamT {W : Fin 24 → E4} (hW : IsCode (318 / 625) W) (P : Pairing W) :
    ∑ s : Fin 12 → Bool, LamT W (P.tr s) = 4096 * Emean W := by
  unfold Emean
  rw [cross_sum hW P]
  unfold LamT Pairing.tr
  rw [Finset.sum_comm]
  have h1 : ∀ k : Fin 12, ∑ s : Fin 12 → Bool,
      ∑ l, (if k < l then dist3sq (inner ℝ (W (P.e (k, s k))) (W (P.e (l, s l)))) else 0)
      = ∑ l, if k < l then
          1024 * ∑ a, ∑ b, dist3sq (inner ℝ (W (P.e (k, a))) (W (P.e (l, b)))) else 0 := by
    intro k
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases h : k < l
    · simp only [ite_eq_left h]
      have := sum_flip 12 k l h.ne
        (fun a b => dist3sq (inner ℝ (W (P.e (k, a))) (W (P.e (l, b)))))
      norm_num at this ⊢
      linarith
    · simp [h]
  rw [Finset.sum_congr rfl fun k _ => h1 k]
  have h2 : ∀ k l : Fin 12, (if k < l then
      1024 * ∑ a, ∑ b, dist3sq (inner ℝ (W (P.e (k, a))) (W (P.e (l, b)))) else 0)
      = 1024 * (if k < l then
          ∑ a, ∑ b, dist3sq (inner ℝ (W (P.e (k, a))) (W (P.e (l, b)))) else 0) := by
    intro k l
    by_cases h : k < l
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  simp only [h2, ← Finset.mul_sum]
  ring

/-- Some transversal has `Λ ≤ E` (Section D.3). -/
theorem exists_transversal_le {W : Fin 24 → E4} (hW : IsCode (318 / 625) W) (hm : mStrong W = 12) :
    ∃ t, IsTransversal W t ∧ LamT W t ≤ Emean W := by
  obtain ⟨P⟩ := exists_pairing hW hm
  by_contra h
  push Not at h
  have hlt := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Fin 12 → Bool)))
    Finset.univ_nonempty (fun s _ => h (P.tr s) (P.isTransversal hW s))
  rw [sum_LamT hW P] at hlt
  simp [Finset.sum_const, Finset.card_univ] at hlt

/-- A gap `e` at `(Σ̄, R²)` gives `E > e` for every code as in its definition, as `E` is the mean of
`Λ` over the transversals (Section D.4). -/
theorem gap_E {e Sb R2 : ℝ} (hgap : IsGap e Sb R2) {W : Fin 24 → E4} (hW : IsCode (318 / 625) W)
    (hm : mStrong W = 12) (hS : SigmaW W ≤ Sb) (hfar : FarAt R2 W) : e < Emean W := by
  obtain ⟨t, ht, hle⟩ := exists_transversal_le hW hm
  exact lt_of_lt_of_le (hgap W hW hm hS hfar t ht) hle

end

end D4Packing.Bridge
