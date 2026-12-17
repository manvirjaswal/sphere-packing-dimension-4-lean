/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib.Data.List.GetD
import D4Packing.Cases.Pairs.LemmaE1c.Rungs

/-!
# Lemma E.1 (c): the extreme points of a polyhedron, by a finite check

The vertex comparison of the proof of Lemma E.1 (c) made finite: every extreme point of a polyhedron
`{x | b_i ≤ a_i · x}` with integer rows in `ℝ × (Fin m → ℝ)` lies on at least `m + 1` tight rows
(`extreme_card`), so given, for every set `N` of at most `#rows − (m + 1)` rows, a certificate (a
nonzero kernel vector of the rows outside `N`, multipliers showing them inconsistent as equations,
or the point solving them, which then violates a row or is listed), every extreme point is in the
list (`band_sound`).
-/

namespace D4Packing.CasePairs
namespace V23

open D4Packing.PackingBounds Real Finset

/-! ### Integer dot products and linear forms -/

/-- The integer dot product of two lists, truncated to the shorter one. -/
def dotZ : List ℤ → List ℤ → ℤ
  | a :: as, x :: xs => a * x + dotZ as xs
  | _, _ => 0

theorem dotZ_eq_sum : ∀ (n : ℕ) (a x : List ℤ), x.length = n →
    dotZ a x = ∑ j : Fin n, a.getD j 0 * x.getD j 0
  | 0, a, x, h => by
      rw [List.length_eq_zero_iff] at h; subst h; cases a <;> simp [dotZ]
  | n + 1, a, x, h => by
      obtain ⟨x0, xs, rfl⟩ : ∃ x0 xs, x = x0 :: xs := by
        cases x with
        | nil => simp at h
        | cons x0 xs => exact ⟨x0, xs, rfl⟩
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      rw [Fin.sum_univ_succ]
      cases a with
      | nil => simp [dotZ]
      | cons a0 as => simp [dotZ, dotZ_eq_sum n as xs h]

/-- The linear form with integer coefficients `a` at `x = (X, y)`: `a₀ X + Σ_t a_{t+1} y_t`. -/
noncomputable def lf {m : ℕ} (a : List ℤ) (x : ℝ × (Fin m → ℝ)) : ℝ :=
  (a.getD 0 0 : ℝ) * x.1 + ∑ t : Fin m, (a.getD (t.val + 1) 0 : ℝ) * x.2 t

theorem lf_add_smul {m : ℕ} (a : List ℤ) (x v : ℝ × (Fin m → ℝ)) (c : ℝ) :
    lf a (x + c • v) = lf a x + c * lf a v := by
  unfold lf
  have h : ∀ t : Fin m, (a.getD (t.val + 1) 0 : ℝ) * (x + c • v).2 t =
      (a.getD (t.val + 1) 0 : ℝ) * x.2 t + c * ((a.getD (t.val + 1) 0 : ℝ) * v.2 t) := fun t => by
    simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [sum_congr rfl (fun t _ => h t), sum_add_distrib, ← mul_sum]
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring

theorem lf_sub {m : ℕ} (a : List ℤ) (x y : ℝ × (Fin m → ℝ)) : lf a (x - y) = lf a x - lf a y := by
  have := lf_add_smul a x y (-1)
  rw [neg_one_smul, ← sub_eq_add_neg] at this; rw [this]; ring

theorem lf_add {m : ℕ} (a : List ℤ) (x y : ℝ × (Fin m → ℝ)) : lf a (x + y) = lf a x + lf a y := by
  have := lf_add_smul a x y 1; rw [one_smul, one_mul] at this; exact this

theorem lf_smul {m : ℕ} (a : List ℤ) (c : ℝ) (y : ℝ × (Fin m → ℝ)) : lf a (c • y) = c * lf a y := by
  have := lf_add_smul a 0 y c; rw [zero_add] at this; rw [this]
  simp [lf]

/-- The linear form `lf a` as a linear map. -/
noncomputable def lfL (m : ℕ) (a : List ℤ) : (ℝ × (Fin m → ℝ)) →ₗ[ℝ] ℝ where
  toFun := lf a
  map_add' := lf_add a
  map_smul' := fun c y => by rw [lf_smul]; rfl

theorem lf_eq_sum {m : ℕ} (a : List ℤ) (x : ℝ × (Fin m → ℝ)) :
    lf a x = ∑ j : Fin (m + 1), (a.getD j 0 : ℝ) * (Fin.cons x.1 x.2 : Fin (m + 1) → ℝ) j := by
  rw [Fin.sum_univ_succ]; simp [lf]

/-- The point `num/den`, with `num = (X, y_1, …, y_m)` as integers. -/
noncomputable def pt (m : ℕ) (num : List ℤ) (den : ℕ) : ℝ × (Fin m → ℝ) :=
  ((num.getD 0 0 : ℝ) / den, fun t => (num.getD (t.val + 1) 0 : ℝ) / den)

theorem lf_pt {m : ℕ} (a num : List ℤ) (den : ℕ) (h : num.length = m + 1) :
    lf a (pt m num den) = (dotZ a num : ℝ) / den := by
  rw [dotZ_eq_sum (m + 1) a num h, Fin.sum_univ_succ]
  push_cast
  rw [add_div, sum_div]
  simp only [lf, pt, Fin.val_zero, Fin.val_succ, mul_div_assoc]

/-! ### Extreme points and tight rows -/

/-- The polyhedron of a list of integer rows `(a, b)`: `b ≤ a · x`. -/
def poly (m : ℕ) (rows : List (List ℤ × ℤ)) : Set (ℝ × (Fin m → ℝ)) :=
  {x | ∀ r ∈ rows, (r.2 : ℝ) ≤ lf r.1 x}

theorem eps_exists : ∀ (l : List (ℝ × ℝ)), (∀ p ∈ l, 0 < p.1) → ∃ ε > 0, ∀ p ∈ l, ε * |p.2| < p.1
  | [], _ => ⟨1, one_pos, fun p hp => by simp at hp⟩
  | q :: l, h => by
      obtain ⟨ε, hε, hl⟩ := eps_exists l (fun p hp => h p (List.mem_cons_of_mem _ hp))
      have hq : 0 < q.1 := h q List.mem_cons_self
      have hd : 0 < |q.2| + 1 := by positivity
      refine ⟨min ε (q.1 / (|q.2| + 1)), lt_min hε (div_pos hq hd), fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hp
      · calc min ε (p.1 / (|p.2| + 1)) * |p.2| ≤ p.1 / (|p.2| + 1) * |p.2| :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)
          _ < p.1 := by
              rw [div_mul_eq_mul_div, div_lt_iff₀ hd]; nlinarith [abs_nonneg p.2]
      · calc min ε (q.1 / (|q.2| + 1)) * |p.2| ≤ ε * |p.2| :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)
          _ < p.1 := hl p hp

/-- The tight rows at an extreme point: a vector on which every row tight at the extreme point `z`
vanishes is `0`, since otherwise `z ± εv` lie in the polyhedron. -/
theorem extreme_ker {m : ℕ} (rows : List (List ℤ × ℤ)) (z : ℝ × (Fin m → ℝ))
    (hz : z ∈ (poly m rows).extremePoints ℝ) (v : ℝ × (Fin m → ℝ))
    (hv : ∀ r ∈ rows, lf r.1 z = r.2 → lf r.1 v = 0) : v = 0 := by
  rw [mem_extremePoints] at hz
  obtain ⟨hzP, hext⟩ := hz
  classical
  obtain ⟨ε, hε, hεl⟩ := eps_exists ((rows.filter (fun r => decide (lf r.1 z ≠ r.2))).map
    (fun r => (lf r.1 z - r.2, lf r.1 v))) (by
      intro p hp
      simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hp
      obtain ⟨r, ⟨hr, hne⟩, rfl⟩ := hp
      have := hzP r hr
      exact sub_pos.mpr (lt_of_le_of_ne this (Ne.symm hne)))
  have hmem : ∀ c : ℝ, |c| ≤ ε → z + c • v ∈ poly m rows := by
    intro c hc r hr
    rw [lf_add_smul]
    by_cases ht : lf r.1 z = r.2
    · rw [hv r hr ht, ht]; simp
    · have h1 := hεl (lf r.1 z - r.2, lf r.1 v) (by
        simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]; exact ⟨r, ⟨hr, ht⟩, rfl⟩)
      have h2 : |c * lf r.1 v| ≤ ε * |lf r.1 v| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hc (abs_nonneg _)
      simp only at h1
      linarith [neg_abs_le (c * lf r.1 v)]
  have h1 := hmem ε (by rw [abs_of_pos hε])
  have h2 := hmem (-ε) (by rw [abs_neg, abs_of_pos hε])
  have hseg : z ∈ openSegment ℝ (z + (-ε) • v) (z + ε • v) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
  obtain ⟨-, h⟩ := hext _ h2 _ h1 hseg
  have : ε • v = 0 := by
    have := congrArg (· - z) h; simpa using this
  exact (smul_eq_zero.mp this).resolve_left hε.ne'

/-- The row with index `i`, and `([], 0)` past the end. -/
def rowAt (rows : List (List ℤ × ℤ)) (i : ℕ) : List ℤ × ℤ := rows.getD i ([], 0)

theorem rowAt_mem {rows : List (List ℤ × ℤ)} {i : ℕ} (h : i < rows.length) :
    rowAt rows i ∈ rows := by
  unfold rowAt; rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h

theorem exists_rowAt {rows : List (List ℤ × ℤ)} {r : List ℤ × ℤ} (h : r ∈ rows) :
    ∃ i, i < rows.length ∧ rowAt rows i = r := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
  exact ⟨i, hi, by unfold rowAt; rw [List.getD_eq_getElem _ _ hi]⟩

/-- The indices of the rows tight at `z`. -/
noncomputable def tightIdx {m : ℕ} (rows : List (List ℤ × ℤ)) (z : ℝ × (Fin m → ℝ)) : List ℕ := by
  classical
  exact (List.range rows.length).filter (fun i => decide (lf (rowAt rows i).1 z = (rowAt rows i).2))

/-- The indices of the rows not tight at `z`. -/
noncomputable def slackIdx {m : ℕ} (rows : List (List ℤ × ℤ)) (z : ℝ × (Fin m → ℝ)) : List ℕ := by
  classical
  exact (List.range rows.length).filter
      (fun i => !decide (lf (rowAt rows i).1 z = (rowAt rows i).2))

theorem mem_slackIdx {m : ℕ} {rows : List (List ℤ × ℤ)} {z : ℝ × (Fin m → ℝ)} {i : ℕ} :
    i ∈ slackIdx rows z ↔ i < rows.length ∧ lf (rowAt rows i).1 z ≠ (rowAt rows i).2 := by
  classical
  unfold slackIdx; simp [List.mem_filter, List.mem_range]

theorem mem_tightIdx {m : ℕ} {rows : List (List ℤ × ℤ)} {z : ℝ × (Fin m → ℝ)} {i : ℕ} :
    i ∈ tightIdx rows z ↔ i < rows.length ∧ lf (rowAt rows i).1 z = (rowAt rows i).2 := by
  classical
  unfold tightIdx; simp [List.mem_filter, List.mem_range]

/-- At least `m + 1` rows are tight at an extreme point, as `v ↦ (a_i · v)_{i tight}` is
injective. -/
theorem extreme_card {m : ℕ} (rows : List (List ℤ × ℤ)) (z : ℝ × (Fin m → ℝ))
    (hz : z ∈ (poly m rows).extremePoints ℝ) : m + 1 ≤ (tightIdx rows z).length := by
  set T := tightIdx rows z with hT
  let Φ : (ℝ × (Fin m → ℝ)) →ₗ[ℝ] (Fin T.length → ℝ) :=
    LinearMap.pi (fun s => lfL m (rowAt rows (T.get s)).1)
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    apply extreme_ker rows z hz v
    intro r hr ht
    obtain ⟨i, hi, rfl⟩ := exists_rowAt hr
    have hiT : i ∈ T := mem_tightIdx.mpr ⟨hi, ht⟩
    obtain ⟨s, hs⟩ := List.get_of_mem hiT
    have := congrFun hv s
    simp only [Φ, LinearMap.pi_apply, Pi.zero_apply] at this
    rw [hs] at this; exact this
  have := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun,
      Module.finrank_self] at this
  omega

theorem slack_tight_length {m : ℕ} (rows : List (List ℤ × ℤ)) (z : ℝ × (Fin m → ℝ)) :
    (tightIdx rows z).length + (slackIdx rows z).length = rows.length := by
  classical
  unfold tightIdx slackIdx
  rw [← List.length_eq_length_filter_add, List.length_range]

/-! ### Subsets and certificates -/

/-- The sublists of `l` with at most `s` elements, in the fixed order of the data files. -/
def subs : ℕ → List ℕ → List (List ℕ)
  | _, [] => [[]]
  | 0, _ :: _ => [[]]
  | s + 1, x :: xs => subs (s + 1) xs ++ (subs s xs).map (x :: ·)

theorem mem_subs : ∀ (s : ℕ) (l N : List ℕ), N.Sublist l → N.length ≤ s → N ∈ subs s l
  | _, [], N, h, _ => by rw [List.sublist_nil.mp h]; simp [subs]
  | 0, _ :: _, N, _, hs => by rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp hs)]; simp [subs]
  | s + 1, x :: xs, N, h, hs => by
      rw [List.sublist_cons_iff] at h
      simp only [subs, List.mem_append, List.mem_map]
      rcases h with h | ⟨r, rfl, hr⟩
      · exact Or.inl (mem_subs (s + 1) xs N h hs)
      · exact Or.inr ⟨r, mem_subs s xs r hr (by simpa using hs), rfl⟩

/-- A certificate for one set `N` of rows, whose complement is the candidate set of tight rows. -/
inductive Cert
  /-- A nonzero integer vector on which every row outside `N` vanishes. -/
  | kern (v : List ℤ)
  /-- Multipliers, zero on `N`, combining the rows to `0 · x = c` with `c ≠ 0`. -/
  | incons (lam : List ℤ)
  /-- The point `num/den`, meeting every row outside `N` with equality. -/
  | pt (num : List ℤ) (den : ℕ)

/-- The check of one certificate. -/
def valid (m : ℕ) (rows : List (List ℤ × ℤ)) (verts : List (List ℤ × ℕ)) (N : List ℕ) : Cert → Bool
  | .kern v => decide (v.length = m + 1) && v.any (fun x => decide (x ≠ 0)) &&
      (List.range rows.length).all (fun i => N.contains i || decide (dotZ (rowAt rows i).1 v = 0))
  | .incons lam => N.all (fun i => decide (lam.getD i 0 = 0)) &&
      (List.range (m + 1)).all
          (fun j => decide (dotZ lam (rows.map (fun r => r.1.getD j 0)) = 0)) &&
      decide (dotZ lam (rows.map (fun r => r.2)) ≠ 0)
  | .pt num den => decide (0 < den) && decide (num.length = m + 1) &&
      (List.range rows.length).all (fun i => N.contains i ||
        decide (dotZ (rowAt rows i).1 num = (rowAt rows i).2 * den)) &&
      ((List.range rows.length).any
          (fun i => decide (dotZ (rowAt rows i).1 num < (rowAt rows i).2 * den)) ||
        verts.contains (num, den))

/-- The check of a band: the certificates are listed for exactly the sets
`subs (#rows − (m + 1)) [0, #rows)`, in that order, and each passes `valid`. -/
def checkBand (m : ℕ) (rows : List (List ℤ × ℤ)) (certs : List (List ℕ × Cert))
    (verts : List (List ℤ × ℕ)) :
    Bool :=
  decide (certs.map Prod.fst = subs (rows.length - (m + 1)) (List.range rows.length)) &&
    certs.all (fun c => valid m rows verts c.1 c.2)

theorem getD_map_row (rows : List (List ℤ × ℤ)) (f : List ℤ × ℤ → ℤ) (hf : f ([], 0) = 0) (i : ℕ) :
    (rows.map f).getD i 0 = f (rowAt rows i) := by
  unfold rowAt; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases rows[i]? <;>
      simp [hf]

/-- Every extreme point of the polyhedron of a band is listed, given certificates that pass
`checkBand`. -/
theorem band_sound (m : ℕ) (rows : List (List ℤ × ℤ)) (certs : List (List ℕ × Cert))
    (verts : List (List ℤ × ℕ)) (hc : checkBand m rows certs verts = true)
    (z : ℝ × (Fin m → ℝ)) (hz : z ∈ (poly m rows).extremePoints ℝ) :
    ∃ p ∈ verts, z = pt m p.1 p.2 := by
  unfold checkBand at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨hN, hval⟩ := hc
  have hzP : z ∈ poly m rows := (extremePoints_subset hz)
  have hlen := extreme_card rows z hz
  have hsum := slack_tight_length rows z
  set N := slackIdx rows z with hNdef
  have hNs : N ∈ subs (rows.length - (m + 1)) (List.range rows.length) := by
    apply mem_subs
    · classical
      unfold N slackIdx; exact List.filter_sublist
    · omega
  rw [← hN] at hNs
  obtain ⟨⟨N', c⟩, hcmem, hN'⟩ := List.mem_map.mp hNs
  simp only at hN'; subst hN'
  have hv := hval _ hcmem
  simp only at hv
  -- rows outside `N` are exactly the tight ones
  have htight : ∀ i, i < rows.length → N.contains i = false → lf (rowAt rows i).1 z =
      (rowAt rows i).2 := by
    intro i hi hni
    by_contra hne
    have : i ∈ N := mem_slackIdx.mpr ⟨hi, hne⟩
    have h2 : N.contains i = true := by simpa using this
    rw [hni] at h2; exact Bool.false_ne_true h2
  cases c with
  | kern v =>
      simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.all_eq_true,
        List.mem_range, Bool.or_eq_true] at hv
      obtain ⟨⟨hvl, x, hx, hx0⟩, hrows⟩ := hv
      have hzero : pt m v 1 = 0 := by
        apply extreme_ker rows z hz
        intro r hr ht
        obtain ⟨i, hi, rfl⟩ := exists_rowAt hr
        rw [lf_pt _ _ _ hvl]
        rcases hrows i hi with h | h
        · exfalso
          have : i ∈ N := by simpa using h
          exact (mem_slackIdx.mp this).2 ht
        · rw [h]; simp
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
      rw [hvl] at hj
      cases j with
      | zero =>
          have := congrArg Prod.fst hzero
          simp only [pt, Nat.cast_one, div_one, Prod.fst_zero] at this
          rw [List.getD_eq_getElem _ _ (by omega)] at this
          exact (hx0 (by exact_mod_cast this)).elim
      | succ t =>
          have := congrFun (congrArg Prod.snd hzero) ⟨t, by omega⟩
          simp only [pt, Nat.cast_one, div_one, Prod.snd_zero, Pi.zero_apply] at this
          rw [List.getD_eq_getElem _ _ (by omega)] at this
          exact (hx0 (by exact_mod_cast this)).elim
  | incons lam =>
      simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hv
      obtain ⟨⟨hlN, hcol⟩, hb⟩ := hv
      exfalso; apply hb
      have key : ∀ i : Fin rows.length, (lam.getD i 0 : ℝ) * lf (rowAt rows i).1 z =
          (lam.getD i 0 : ℝ) * ((rowAt rows i).2 : ℝ) := by
        intro i
        by_cases hi : (i : ℕ) ∈ N
        · rw [hlN i hi]; simp
        · rw [htight i i.isLt (by simpa using hi)]
      have e1 : (dotZ lam (rows.map (fun r => r.2)) : ℝ) =
          ∑ i : Fin rows.length, (lam.getD i 0 : ℝ) * lf (rowAt rows i).1 z := by
        rw [dotZ_eq_sum rows.length _ _ (by simp)]; push_cast
        refine sum_congr rfl (fun i _ => ?_)
        rw [key i, getD_map_row rows (fun r => r.2) rfl]
      have e2 : ∑ i : Fin rows.length, (lam.getD i 0 : ℝ) * lf (rowAt rows i).1 z =
          ∑ j : Fin (m + 1), (dotZ lam (rows.map (fun r => r.1.getD j 0)) : ℝ) *
            (Fin.cons z.1 z.2 : Fin (m + 1) → ℝ) j := by
        simp only [lf_eq_sum, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl (fun j _ => ?_)
        rw [dotZ_eq_sum rows.length _ _ (by simp)]; push_cast
        rw [sum_mul]
        refine sum_congr rfl (fun i _ => ?_)
        rw [getD_map_row rows (fun r => r.1.getD j 0) (by simp)]
        ring
      have e3 : ∑ j : Fin (m + 1), (dotZ lam (rows.map (fun r => r.1.getD j 0)) : ℝ) *
          (Fin.cons z.1 z.2 : Fin (m + 1) → ℝ) j = 0 := by
        refine sum_eq_zero (fun j _ => ?_)
        rw [hcol j j.isLt]; simp
      exact_mod_cast e1.trans (e2.trans e3)
  | pt num den =>
      simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.all_eq_true,
        List.mem_range, Bool.or_eq_true] at hv
      obtain ⟨⟨⟨hden, hnl⟩, heq⟩, hfin⟩ := hv
      have hdR : (0 : ℝ) < den := by exact_mod_cast hden
      have hz' : z = pt m num den := by
        have := extreme_ker rows z hz (z - pt m num den) (by
          intro r hr ht
          obtain ⟨i, hi, rfl⟩ := exists_rowAt hr
          rw [lf_sub, lf_pt _ _ _ hnl, ht]
          rcases heq i hi with h | h
          · exfalso
            have : i ∈ N := by simpa using h
            exact (mem_slackIdx.mp this).2 ht
          · rw [h]; push_cast; field_simp; ring)
        exact sub_eq_zero.mp this
      rcases hfin with ⟨i, hi, hlt⟩ | hmem
      · exfalso
        have h1 := hzP _ (rowAt_mem hi)
        rw [hz', lf_pt _ _ _ hnl, le_div_iff₀ hdR] at h1
        have : ((dotZ (rowAt rows i).1 num : ℤ) : ℝ) < ((rowAt rows i).2 * den : ℤ) := by
            exact_mod_cast hlt
        push_cast at this; linarith
      · exact ⟨(num, den), by simpa using hmem, hz'⟩

end V23
end D4Packing.CasePairs
