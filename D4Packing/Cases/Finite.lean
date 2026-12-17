/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib.Analysis.Convex.Continuous
import D4Packing.Cases.Common

/-!
# Lemma 6.4: a sum of convex functions on a box with a cut

Lemma 6.4 (`lem_finite`): a sum `Σ_i ω_i(t_i)` of nonincreasing functions, convex inside their
intervals, is bounded on the part `Σ_i t_i ≥ 1` of a box by its values at finitely many points
(`Vert`). The proof moves two entries at a time (`move`, `reduce`); the conditions at the ends of
the intervals are read as upper semicontinuity from inside (`USCR`, `USCL`).
-/

namespace D4Packing.Cases

open Real Finset Filter Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The box `∏_i [l_i, c_i]`. -/
def InBox (l c t : ι → ℝ) : Prop := ∀ i, l i ≤ t i ∧ t i ≤ c i

/-- The indices `i` with `t_i` inside `(l_i, c_i)`. -/
noncomputable def innerIdx (l c t : ι → ℝ) : Finset ι :=
  univ.filter (fun i => l i < t i ∧ t i < c i)

/-- The points of `∏_i [l_i, c_i]` with `Σ t_i = 1` at which at most one `t_i` lies in
`(l_i, c_i)`. -/
def Vert (l c : ι → ℝ) : Set (ι → ℝ) :=
  {t | InBox l c t ∧ ∑ i, t i = 1 ∧ (innerIdx l c t).card ≤ 1}

theorem vert_finite (l c : ι → ℝ) : (Vert l c).Finite := by
  classical
  let F : (ι → Fin 3) → (ι → ℝ) := fun p i =>
    if p i = 0 then l i else if p i = 1 then c i
    else 1 - ∑ j ∈ univ.erase i, (if p j = 0 then l j else c j)
  refine (Set.finite_range F).subset ?_
  rintro t ⟨hbox, hsum, hcard⟩
  let p : ι → Fin 3 := fun i => if t i = l i then 0 else if t i = c i then 1 else 2
  have p0 : ∀ i, t i = l i → p i = 0 := fun i h => by simp only [p, ite_eq_left h]
  have p1 : ∀ i, ¬ t i = l i → t i = c i → p i = 1 := fun i h h' => by
      simp only [p, ite_eq_right h, ite_eq_left h']
  have p2 : ∀ i, ¬ t i = l i → ¬ t i = c i → p i = 2 := fun i h h' => by
      simp only [p, ite_eq_right h, ite_eq_right h']
  have F0 : ∀ i, p i = 0 → F p i = l i := fun i h => by simp only [F, h, ite_eq_left]
  have F1 : ∀ i, p i = 1 → F p i = c i := fun i h => by
    simp only [F, h, show (1 : Fin 3) ≠ 0 by decide, ite_false, ite_eq_left]
  have F2 : ∀ i, p i = 2 →
      F p i = 1 - ∑ j ∈ univ.erase i, (if p j = 0 then l j else c j) := fun i h => by
    simp only [F, h, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ite_false]
  refine ⟨p, funext fun i => ?_⟩
  by_cases h1 : t i = l i
  · rw [F0 i (p0 i h1), h1]
  by_cases h2 : t i = c i
  · rw [F1 i (p1 i h1 h2), h2]
  have hi : i ∈ innerIdx l c t := by
    simp only [innerIdx, mem_filter, mem_univ, true_and]
    exact ⟨lt_of_le_of_ne (hbox i).1 (Ne.symm h1), lt_of_le_of_ne (hbox i).2 h2⟩
  have hoff : ∀ j ∈ univ.erase i, (if p j = 0 then l j else c j) = t j := by
    intro j hj
    have hji : j ≠ i := ne_of_mem_erase hj
    have hjn : j ∉ innerIdx l c t := fun hj' => hji (Finset.card_le_one.1 hcard j hj' i hi)
    simp only [innerIdx, mem_filter, mem_univ, true_and, not_and_or, not_lt] at hjn
    by_cases e1 : t j = l j
    · rw [ite_eq_left (p0 j e1), e1]
    · have e2 : t j = c j := by
        rcases hjn with h | h
        · exact absurd (le_antisymm h (hbox j).1) e1
        · exact le_antisymm (hbox j).2 h
      rw [p1 j e1 e2, ite_eq_right (by decide), e2]
  have hrest : ∑ j ∈ univ.erase i, t j = 1 - t i := by
    rw [← hsum, ← Finset.add_sum_erase univ t (mem_univ i)]; ring
  rw [F2 i (p2 i h1 h2), Finset.sum_congr rfl hoff, hrest]
  ring

/-- Upper semicontinuity from the right at `p`. -/
def USCR (f : ℝ → ℝ) (p : ℝ) : Prop := ∀ η > 0, ∃ δ > 0, ∀ x, p < x → x < p + δ → f x ≤ f p + η
/-- Upper semicontinuity from the left at `p`. -/
def USCL (f : ℝ → ℝ) (p : ℝ) : Prop := ∀ η > 0, ∃ δ > 0, ∀ x, p - δ < x → x < p → f x ≤ f p + η

theorem usc_of_continuousAt {f : ℝ → ℝ} {p : ℝ} (hf : ContinuousAt f p) : USCR f p ∧ USCL f p := by
  rw [Metric.continuousAt_iff] at hf
  constructor
  · intro η hη
    obtain ⟨δ, hδ, h⟩ := hf η hη
    refine ⟨δ, hδ, fun x hx1 hx2 => ?_⟩
    have := h (show dist x p < δ by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    rw [Real.dist_eq, abs_lt] at this; linarith
  · intro η hη
    obtain ⟨δ, hδ, h⟩ := hf η hη
    refine ⟨δ, hδ, fun x hx1 hx2 => ?_⟩
    have := h (show dist x p < δ by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    rw [Real.dist_eq, abs_lt] at this; linarith

/-- A function nonincreasing on `[l, c]` and at `c` at least its limit from inside is upper
semicontinuous from the left at `c`. -/
theorem uscl_end {ω : ℝ → ℝ} {l c : ℝ} (hlc : l < c) (hanti : AntitoneOn ω (Set.Icc l c))
    (hend : ∀ L, Tendsto ω (𝓝[<] c) (𝓝 L) → L ≤ ω c) : USCL ω c := by
  set m := (l + c) / 2 with hm
  have hlm : l < m := by rw [hm]; linarith
  have hmc : m < c := by rw [hm]; linarith
  set g : ℝ → ℝ := fun x => ω (max x m) with hg
  have gmem : ∀ x, x < c → max x m ∈ Set.Icc l c := fun x hx =>
    ⟨le_trans hlm.le (le_max_right _ _), max_le hx.le hmc.le⟩
  have ganti : AntitoneOn g (Set.Iio c) := by
    intro x hx x' hx' hxx'
    exact hanti (gmem x hx) (gmem x' hx') (max_le_max hxx' le_rfl)
  have gbdd : BddBelow (g '' Set.Iio c) := by
    refine ⟨ω c, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hanti (gmem x hx) ⟨hlc.le, le_rfl⟩ (max_le (le_of_lt hx) hmc.le)
  have hT := ganti.tendsto_nhdsLT gbdd
  set L := sInf (g '' Set.Iio c)
  have hev : g =ᶠ[𝓝[<] c] ω := by
    filter_upwards [Ioo_mem_nhdsLT hmc] with x hx
    simp only [hg, max_eq_left hx.1.le]
  have hT' : Tendsto ω (𝓝[<] c) (𝓝 L) := hT.congr' hev
  have hLc := hend L hT'
  intro η hη
  have hev2 : ∀ᶠ x in 𝓝[<] c, ω x < L + η := hT'.eventually (gt_mem_nhds (by linarith))
  obtain ⟨b, hb, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).1 hev2
  refine ⟨c - b, by simp only [Set.mem_Iio] at hb; linarith, fun x hx1 hx2 => ?_⟩
  have : x ∈ Set.Ioo b c := ⟨by linarith, hx2⟩
  have := hsub this
  simp only [Set.mem_ofPred_eq] at this
  linarith

/-- On `[l, c)`, a function nonincreasing on `[l, c]` and convex on `(l, c)` is upper semicontinuous
from the right. -/
theorem uscr_box {ω : ℝ → ℝ} {l c p : ℝ} (hanti : AntitoneOn ω (Set.Icc l c))
    (hconv : ConvexOn ℝ (Set.Ioo l c) ω) (hp1 : l ≤ p) (hp2 : p < c) : USCR ω p := by
  rcases eq_or_lt_of_le hp1 with h | h
  · subst h
    intro η hη
    refine ⟨c - l, by linarith, fun x hx1 hx2 => ?_⟩
    have := hanti ⟨le_rfl, le_of_lt (by linarith)⟩ ⟨hx1.le, by linarith⟩ hx1.le
    linarith
  · have hc := hconv.continuousOn_interior
    rw [interior_Ioo] at hc
    exact (usc_of_continuousAt (hc.continuousAt (isOpen_Ioo.mem_nhds ⟨h, hp2⟩))).1

/-- On `(l, c]`, upper semicontinuity from the left, given the condition at `c`. -/
theorem uscl_box {ω : ℝ → ℝ} {l c p : ℝ} (hlc : l < c) (hanti : AntitoneOn ω (Set.Icc l c))
    (hconv : ConvexOn ℝ (Set.Ioo l c) ω) (hend : ∀ L, Tendsto ω (𝓝[<] c) (𝓝 L) → L ≤ ω c)
    (hp1 : l < p) (hp2 : p ≤ c) : USCL ω p := by
  rcases eq_or_lt_of_le hp2 with h | h
  · subst h; exact uscl_end hlc hanti hend
  · have hc := hconv.continuousOn_interior
    rw [interior_Ioo] at hc
    exact (usc_of_continuousAt (hc.continuousAt (isOpen_Ioo.mem_nhds ⟨hp1, h⟩))).2

/-- The one-variable step: a function whose value at `0` is at most the larger of its values at any
two points on either side, and which is upper semicontinuous from inside at the ends `α < 0 < β`,
has `φ(0) ≤ max{φ(α), φ(β)}`. -/
theorem le_max_ends {φ : ℝ → ℝ} {α β : ℝ}
    (H1 : ∀ e₁ e₂, α < e₁ → e₁ < 0 → 0 < e₂ → e₂ < β → φ 0 ≤ max (φ e₁) (φ e₂))
    (Hα : ∀ η > 0, ∃ e, α < e ∧ e < 0 ∧ φ e ≤ φ α + η)
    (Hβ : ∀ η > 0, ∃ e, 0 < e ∧ e < β ∧ φ e ≤ φ β + η) : φ 0 ≤ max (φ α) (φ β) := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨e₁, h1, h2, h3⟩ := Hα η hη
  obtain ⟨e₂, h4, h5, h6⟩ := Hβ η hη
  refine le_trans (H1 e₁ e₂ h1 h2 h4 h5) (max_le ?_ ?_)
  · linarith [le_max_left (φ α) (φ β)]
  · linarith [le_max_right (φ α) (φ β)]

/-- The point `t` with `t_i` moved by `+e` and `t_j` by `−e`. -/
def shift (t : ι → ℝ) (i j : ι) (e : ℝ) : ι → ℝ :=
  Function.update (Function.update t i (t i + e)) j (t j - e)

omit [Fintype ι] in
theorem shift_i {t : ι → ℝ} {i j : ι} (hij : i ≠ j) (e : ℝ) : shift t i j e i = t i + e := by
  simp [shift, Function.update_of_ne hij]
omit [Fintype ι] in
theorem shift_j (t : ι → ℝ) (i j : ι) (e : ℝ) : shift t i j e j = t j - e := by
  simp [shift]
omit [Fintype ι] in
theorem shift_k {t : ι → ℝ} {i j k : ι} (hki : k ≠ i) (hkj : k ≠ j) (e : ℝ) :
    shift t i j e k = t k := by
  simp [shift, Function.update_of_ne hki, Function.update_of_ne hkj]

theorem sum_split (g : ι → ℝ → ℝ) (t s : ι → ℝ) {i j : ι} (hij : i ≠ j)
    (hs : ∀ k, k ≠ i → k ≠ j → s k = t k) :
    ∑ k, g k (s k) = g i (s i) + g j (s j) + ∑ k ∈ (univ.erase i).erase j, g k (t k) := by
  rw [← Finset.add_sum_erase univ _ (mem_univ i),
    ← Finset.add_sum_erase (univ.erase i) _ (mem_erase.2 ⟨Ne.symm hij, mem_univ j⟩)]
  rw [Finset.sum_congr rfl (fun k hk => by
    rw [hs k (ne_of_mem_erase (mem_of_mem_erase hk)) (ne_of_mem_erase hk)])]
  ring

/-- The move of the proof of Lemma 6.4: if two entries `t_i`, `t_j` lie inside their intervals,
there is a point of the box with the same sum, fewer entries inside their intervals, and `Σ ω_k` no
smaller. -/
theorem move (l c t : ι → ℝ) (hlc : ∀ i, l i < c i) (ω : ι → ℝ → ℝ)
    (hanti : ∀ i, AntitoneOn (ω i) (Set.Icc (l i) (c i)))
    (hconv : ∀ i, ConvexOn ℝ (Set.Ioo (l i) (c i)) (ω i))
    (hcend : ∀ i L, Tendsto (ω i) (𝓝[<] (c i)) (𝓝 L) → L ≤ ω i (c i))
    (hbox : InBox l c t) {i j : ι} (hij : i ≠ j) (hi : i ∈ innerIdx l c t)
        (hj : j ∈ innerIdx l c t) :
    ∃ t', InBox l c t' ∧ ∑ k, t' k = ∑ k, t k ∧ (innerIdx l c t').card < (innerIdx l c t).card ∧
      ∑ k, ω k (t k) ≤ ∑ k, ω k (t' k) := by
  simp only [innerIdx, mem_filter, mem_univ, true_and] at hi hj
  set α := max (l i - t i) (t j - c j) with hα
  set β := min (c i - t i) (t j - l j) with hβ
  have hα0 : α < 0 := max_lt (by linarith [hi.1]) (by linarith [hj.2])
  have hβ0 : 0 < β := lt_min (by linarith [hi.2]) (by linarith [hj.1])
  have hαi : l i - t i ≤ α := le_max_left _ _
  have hαj : t j - c j ≤ α := le_max_right _ _
  have hβi : β ≤ c i - t i := min_le_left _ _
  have hβj : β ≤ t j - l j := min_le_right _ _
  have hoff : ∀ e k, k ≠ i → k ≠ j → shift t i j e k = t k := fun e k hki hkj => shift_k hki hkj e
  -- the shifted points for `e ∈ [α, β]` lie in the box, with the same sum and no further entries
  -- inside
  have sbox : ∀ e, α ≤ e → e ≤ β → InBox l c (shift t i j e) := by
    intro e h1 h2 k
    by_cases hki : k = i
    · subst hki; rw [shift_i hij]; constructor <;> linarith
    by_cases hkj : k = j
    · subst hkj; rw [shift_j]; constructor <;> linarith
    rw [shift_k hki hkj]; exact hbox k
  have ssum : ∀ e, ∑ k, shift t i j e k = ∑ k, t k := by
    intro e
    rw [sum_split (fun _ x => x) t _ hij (hoff e),
        sum_split (fun _ x => x) t t hij (fun _ _ _ => rfl),
      shift_i hij, shift_j]
    ring
  have ssub : ∀ e, innerIdx l c (shift t i j e) ⊆ innerIdx l c t := by
    intro e k hk
    simp only [innerIdx, mem_filter, mem_univ, true_and] at hk ⊢
    by_cases hki : k = i
    · subst hki; exact hi
    by_cases hkj : k = j
    · subst hkj; exact hj
    rwa [shift_k hki hkj] at hk
  have hilt : ∀ e, (i ∉ innerIdx l c (shift t i j e) ∨ j ∉ innerIdx l c (shift t i j e)) →
      (innerIdx l c (shift t i j e)).card < (innerIdx l c t).card := by
    intro e h
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset (ssub e)]
    rcases h with h | h
    · exact ⟨i, by simp only [innerIdx, mem_filter, mem_univ, true_and]; exact hi, h⟩
    · exact ⟨j, by simp only [innerIdx, mem_filter, mem_univ, true_and]; exact hj, h⟩
  have cα : (innerIdx l c (shift t i j α)).card < (innerIdx l c t).card := by
    apply hilt
    simp only [innerIdx, mem_filter, mem_univ, true_and, shift_i hij, shift_j, not_and_or, not_lt]
    rcases max_choice (l i - t i) (t j - c j) with h | h
    · left; left; rw [hα, h]; linarith
    · right; right; rw [hα, h]; linarith
  have cβ : (innerIdx l c (shift t i j β)).card < (innerIdx l c t).card := by
    apply hilt
    simp only [innerIdx, mem_filter, mem_univ, true_and, shift_i hij, shift_j, not_and_or, not_lt]
    rcases min_choice (c i - t i) (t j - l j) with h | h
    · left; right; rw [hβ, h]; linarith
    · right; left; rw [hβ, h]; linarith
  -- the sum of the ω along the move
  set φ : ℝ → ℝ := fun e => ω i (t i + e) + ω j (t j - e) with hφ
  set C := ∑ k ∈ (univ.erase i).erase j, ω k (t k)
  have hsplit : ∀ e, ∑ k, ω k (shift t i j e k) = φ e + C := by
    intro e; rw [sum_split ω t _ hij (hoff e), shift_i hij, shift_j]
  have hsplit0 : ∑ k, ω k (t k) = φ 0 + C := by
    rw [sum_split ω t t hij (fun _ _ _ => rfl)]; simp only [hφ, C, add_zero, sub_zero]
  have H1 : ∀ e₁ e₂, α < e₁ → e₁ < 0 → 0 < e₂ → e₂ < β → φ 0 ≤ max (φ e₁) (φ e₂) := by
    intro e₁ e₂ h1 h2 h3 h4
    set lam := e₂ / (e₂ - e₁) with hlam
    have hd : 0 < e₂ - e₁ := by linarith
    have hl0 : 0 ≤ lam := div_nonneg h3.le hd.le
    have hl1 : 0 ≤ 1 - lam := by rw [hlam, sub_nonneg, div_le_one hd]; linarith
    have ci := (hconv i).2 (x := t i + e₁) (y := t i + e₂) ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ hl0 hl1 (by ring)
    have cj := (hconv j).2 (x := t j - e₁) (y := t j - e₂) ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ hl0 hl1 (by ring)
    have ei : lam • (t i + e₁) + (1 - lam) • (t i + e₂) = t i := by
      simp only [smul_eq_mul]; rw [hlam]; field_simp; ring
    have ej : lam • (t j - e₁) + (1 - lam) • (t j - e₂) = t j := by
      simp only [smul_eq_mul]; rw [hlam]; field_simp; ring
    rw [ei] at ci; rw [ej] at cj
    simp only [smul_eq_mul] at ci cj
    have hφ0 : φ 0 = ω i (t i) + ω j (t j) := by simp [hφ]
    have hcomb : φ 0 ≤ lam * φ e₁ + (1 - lam) * φ e₂ := by rw [hφ0]; simp only [hφ]; linarith
    have hm1 := le_max_left (φ e₁) (φ e₂)
    have hm2 := le_max_right (φ e₁) (φ e₂)
    nlinarith
  have Hα : ∀ η > 0, ∃ e, α < e ∧ e < 0 ∧ φ e ≤ φ α + η := by
    intro η hη
    obtain ⟨δ₁, hδ₁, h₁⟩ := uscr_box (p := t i + α) (hanti i) (hconv i) (by linarith)
        (by linarith [hi.2])
      (η / 2) (by linarith)
    obtain ⟨δ₂, hδ₂, h₂⟩ := uscl_box (p := t j - α) (hlc j) (hanti j) (hconv j) (hcend j)
      (by linarith [hj.1]) (by linarith) (η / 2) (by linarith)
    set m := min (min δ₁ δ₂) (-α) with hm
    have hm0 : 0 < m := lt_min (lt_min hδ₁ hδ₂) (by linarith)
    have hm1 : m ≤ δ₁ := le_trans (min_le_left _ _) (min_le_left _ _)
    have hm2 : m ≤ δ₂ := le_trans (min_le_left _ _) (min_le_right _ _)
    have hm3 : m ≤ -α := min_le_right _ _
    refine ⟨α + m / 2, by linarith, by linarith, ?_⟩
    have a1 := h₁ (t i + (α + m / 2)) (by linarith) (by linarith)
    have a2 := h₂ (t j - (α + m / 2)) (by linarith) (by linarith)
    simp only [hφ]; linarith
  have Hβ : ∀ η > 0, ∃ e, 0 < e ∧ e < β ∧ φ e ≤ φ β + η := by
    intro η hη
    obtain ⟨δ₁, hδ₁, h₁⟩ := uscl_box (p := t i + β) (hlc i) (hanti i) (hconv i) (hcend i)
      (by linarith [hi.1]) (by linarith) (η / 2) (by linarith)
    obtain ⟨δ₂, hδ₂, h₂⟩ := uscr_box (p := t j - β) (hanti j) (hconv j) (by linarith)
        (by linarith [hj.2])
      (η / 2) (by linarith)
    set m := min (min δ₁ δ₂) β with hm
    have hm0 : 0 < m := lt_min (lt_min hδ₁ hδ₂) hβ0
    have hm1 : m ≤ δ₁ := le_trans (min_le_left _ _) (min_le_left _ _)
    have hm2 : m ≤ δ₂ := le_trans (min_le_left _ _) (min_le_right _ _)
    have hm3 : m ≤ β := min_le_right _ _
    refine ⟨β - m / 2, by linarith, by linarith, ?_⟩
    have a1 := h₁ (t i + (β - m / 2)) (by linarith) (by linarith)
    have a2 := h₂ (t j - (β - m / 2)) (by linarith) (by linarith)
    simp only [hφ]; linarith
  have key := le_max_ends H1 Hα Hβ
  rcases le_total (φ α) (φ β) with h | h
  · refine ⟨shift t i j β, sbox β (by linarith) le_rfl, ssum β, cβ, ?_⟩
    rw [hsplit0, hsplit β]; rw [max_eq_right h] at key; linarith
  · refine ⟨shift t i j α, sbox α le_rfl (by linarith), ssum α, cα, ?_⟩
    rw [hsplit0, hsplit α]; rw [max_eq_left h] at key; linarith

/-- The induction of the proof of Lemma 6.4: from a point of the box with `Σ t_i = 1`, finitely many
moves reach a point of `Vert l c` with `Σ ω_k` no smaller. -/
theorem reduce (l c : ι → ℝ) (hlc : ∀ i, l i < c i) (ω : ι → ℝ → ℝ)
    (hanti : ∀ i, AntitoneOn (ω i) (Set.Icc (l i) (c i)))
    (hconv : ∀ i, ConvexOn ℝ (Set.Ioo (l i) (c i)) (ω i))
    (hcend : ∀ i L, Tendsto (ω i) (𝓝[<] (c i)) (𝓝 L) → L ≤ ω i (c i)) :
    ∀ n : ℕ, ∀ t, InBox l c t → ∑ k, t k = 1 → (innerIdx l c t).card ≤ n + 1 →
      ∃ t' ∈ Vert l c, ∑ k, ω k (t k) ≤ ∑ k, ω k (t' k) := by
  intro n
  induction n with
  | zero => intro t hb hs hc; exact ⟨t, ⟨hb, hs, hc⟩, le_rfl⟩
  | succ n ih =>
    intro t hb hs hc
    by_cases hle : (innerIdx l c t).card ≤ n + 1
    · exact ih t hb hs hle
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 (by omega : 1 < (innerIdx l c t).card)
    obtain ⟨t', hb', hs', hc', hω⟩ := move l c t hlc ω hanti hconv hcend hb hij hi hj
    obtain ⟨t'', hv, hω'⟩ := ih t' hb' (by rw [hs', hs]) (by omega)
    exact ⟨t'', hv, le_trans hω hω'⟩

/-- **Lemma 6.4.** Let `0 ≤ l_i < c_i` for each `i` in a finite set, with `Σ_i l_i ≤ 1`, and let
`ω_i` be a nonincreasing function on `[l_i, c_i]` that is convex on `(l_i, c_i)` and at each end of
`[l_i, c_i]` at least its limit from inside. Then on the set of `t ∈ ∏_i [l_i, c_i]` with
`Σ_i t_i ≥ 1`, the sum `Σ_i ω_i(t_i)` is at most its largest value at the finitely many points of
`∏_i [l_i, c_i]` with `Σ_i t_i = 1` at which at most one `t_i` lies in `(l_i, c_i)`. (Those points
form the finite set `Vert l c`, and each `t` gets a point of it with a sum no smaller; the condition
at the ends is upper semicontinuity from inside, at `c_i` only, as the one at `l_i` follows from
monotonicity; `l_i ≥ 0` is not used.) -/
theorem lem_finite (l c : ι → ℝ) (_hl0 : ∀ i, 0 ≤ l i) (hlc : ∀ i, l i < c i) (hsum : ∑ i, l i ≤ 1)
    (ω : ι → ℝ → ℝ) (hanti : ∀ i, AntitoneOn (ω i) (Set.Icc (l i) (c i)))
    (hconv : ∀ i, ConvexOn ℝ (Set.Ioo (l i) (c i)) (ω i))
    (_hlend : ∀ i L, Tendsto (ω i) (𝓝[>] (l i)) (𝓝 L) → L ≤ ω i (l i))
    (hcend : ∀ i L, Tendsto (ω i) (𝓝[<] (c i)) (𝓝 L) → L ≤ ω i (c i)) :
    (Vert l c).Finite ∧
      ∀ t, InBox l c t → 1 ≤ ∑ i, t i → ∃ t' ∈ Vert l c, ∑ i, ω i (t i) ≤ ∑ i, ω i (t' i) := by
  refine ⟨vert_finite l c, fun t hb ht => ?_⟩
  -- lower the entries until they add up to 1
  obtain ⟨t₁, h₁, hs₁⟩ := raise l t (fun i => (hb i).1) hsum ht
  have hb₁ : InBox l c t₁ := fun i => ⟨(h₁ i).1, le_trans (h₁ i).2 (hb i).2⟩
  have hω₁ : ∑ i, ω i (t i) ≤ ∑ i, ω i (t₁ i) :=
    Finset.sum_le_sum fun i _ => hanti i ⟨(hb₁ i).1, (hb₁ i).2⟩ ⟨(hb i).1, (hb i).2⟩ (h₁ i).2
  obtain ⟨t', hv, hω'⟩ := reduce l c hlc ω hanti hconv hcend (innerIdx l c t₁).card t₁ hb₁ hs₁
      (by omega)
  exact ⟨t', hv, le_trans hω₁ hω'⟩

/-- The conditions at the ends in Lemma 6.4 hold for a function continuous on `[l, c]`, such as
`ω_i(t) = w(a + dt)` in the use after Lemma 6.3. -/
theorem ends_of_continuousOn {ω : ℝ → ℝ} {l c : ℝ} (hlc : l < c)
    (hω : ContinuousOn ω (Set.Icc l c)) :
    (∀ L, Tendsto ω (𝓝[>] l) (𝓝 L) → L ≤ ω l) ∧ (∀ L, Tendsto ω (𝓝[<] c) (𝓝 L) → L ≤ ω c) := by
  constructor
  · intro L hL
    have h1 : Tendsto ω (𝓝[>] l) (𝓝 (ω l)) := by
      have := (hω l ⟨le_rfl, hlc.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT hlc)
      exact this
    exact le_of_eq (tendsto_nhds_unique hL h1)
  · intro L hL
    have h1 : Tendsto ω (𝓝[<] c) (𝓝 (ω c)) := by
      have := (hω c ⟨hlc.le, le_rfl⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsLT hlc)
      exact this
    exact le_of_eq (tendsto_nhds_unique hL h1)

end D4Packing.Cases
