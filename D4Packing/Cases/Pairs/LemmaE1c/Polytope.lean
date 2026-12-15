/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Cases.Pairs.LemmaE1c.ExtremePoints

/-!
# Lemma E.1 (c): the polytope as integer rows

The polytope `Poly23` of the proof of Lemma E.1 (c) as a system of integer rows (`rows23`,
`poly23_eq`), `F23` at a rational point as a rational number (`Fq`), and one band in finite form
(`band_of`).
-/

namespace D4Packing.CasePairs
namespace V23

open D4Packing.PackingBounds Real Finset D4Packing.Cases

/-- The row `y_{t+1} − y_t ≥ 0`, in the coordinates `(X, y_0, …, y_{m−1})`. -/
def chainRow (m t : ℕ) : List ℤ :=
  List.ofFn (fun i : Fin (m + 1) => if i.val = t + 1 then -1 else if i.val = t + 2 then 1 else 0)

/-- The left side `−10⁶ y_{m−1}` of the row bounding the largest outer norm. -/
def topRow (m : ℕ) : List ℤ := List.ofFn (fun i : Fin (m + 1) => if i.val = m then -1000000 else 0)

/-- The rows of `Poly23 k R d j` with `m = k + 2`, `R = Rn/1000` and `d = dn/10⁶`, scaled to
integers: `4000X ≥ 461j` and `−4000X ≥ −461(j + 1)` (`δ̄ = 461/4000`), `y_0 ≥ 0`,
`y_{t+1} − y_t ≥ 0`, `−10⁶ y_{m−1} ≥ 2115246 − 1000 Rn`, the inequality of Lemma 6.6 times
`0.12162 · 0.159 · 10¹¹`, and `10⁶ X + 560000 Σ y ≥ dn`. -/
def rows23 (m Rn dn j : ℕ) : List (List ℤ × ℤ) :=
  [(4000 :: List.replicate m 0, 461 * (j : ℤ)),
      (-4000 :: List.replicate m 0, -(461 * ((j : ℤ) + 1))),
    (0 :: 1 :: List.replicate (m - 1) 0, 0)] ++
  (List.range (m - 1)).map (fun t => (chainRow m t, 0)) ++
  [(topRow m, 2115246 - 1000 * (Rn : ℤ)),
    (15900000000 :: 12162000000 :: 12162000000 :: List.replicate (m - 2) 0, 1927774296),
    (1000000 :: List.replicate m 560000, (dn : ℤ))]

theorem lf_ofFn {m : ℕ} (g : Fin (m + 1) → ℤ) (x : ℝ × (Fin m → ℝ)) :
    lf (List.ofFn g) x = g 0 * x.1 + ∑ t : Fin m, (g t.succ : ℝ) * x.2 t := by
  unfold lf
  congr 1
  · simp [List.getD_eq_getElem?_getD]
  · refine sum_congr rfl (fun t _ => ?_)
    simp [List.getD_eq_getElem?_getD, Fin.succ]

theorem getD_rep (m t : ℕ) (c : ℤ) (h : t < m) : (List.replicate m c).getD t 0 = c := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_replicate, h]

theorem getD_rep0 (m t : ℕ) : (List.replicate m (0 : ℤ)).getD t 0 = 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl

theorem lf_X {m : ℕ} (c : ℤ) (x : ℝ × (Fin m → ℝ)) : lf (c :: List.replicate m 0) x = c * x.1 := by
  simp [lf, getD_rep0]

theorem lf_y0 {k : ℕ} (x : ℝ × (Fin (k + 2) → ℝ)) :
    lf (0 :: 1 :: List.replicate (k + 1) 0) x = x.2 0 := by
  simp only [lf, List.getD_cons_zero, Int.cast_zero, zero_mul, zero_add]
  rw [Fin.sum_univ_succ]
  simp [getD_rep0]

theorem lf_chain {k : ℕ} (t : ℕ) (ht : t < k + 1) (x : ℝ × (Fin (k + 2) → ℝ)) :
    lf (chainRow (k + 2) t) x = x.2 ⟨t + 1, by omega⟩ - x.2 ⟨t, by omega⟩ := by
  rw [chainRow, lf_ofFn]
  simp only [Fin.val_zero, Fin.val_succ, Nat.add_right_cancel_iff, Nat.zero_ne_add_one, ↓reduceIte,
    Int.cast_zero, zero_mul, zero_add]
  rw [Fintype.sum_eq_add (⟨t, by omega⟩ : Fin (k + 2)) ⟨t + 1, by omega⟩ (by simp [Fin.ext_iff])]
  · simp; ring
  · intro c hc
    have h1 : c.val ≠ t := fun h => hc.1 (Fin.ext h)
    have h2 : c.val ≠ t + 1 := fun h => hc.2 (Fin.ext (by simp; omega))
    simp [h1, h2]

theorem lf_top {k : ℕ} (x : ℝ × (Fin (k + 2) → ℝ)) :
    lf (topRow (k + 2)) x = -1000000 * x.2 (Fin.last (k + 1)) := by
  rw [topRow, lf_ofFn]
  simp only [Fin.val_zero, Fin.val_succ]
  rw [Fintype.sum_eq_single (Fin.last (k + 1))]
  · simp
  · intro c hc
    have : c.val ≠ k + 1 := fun h => hc (Fin.ext (by simp; omega))
    simp [this]

theorem lf_F {k : ℕ} (x : ℝ × (Fin (k + 2) → ℝ)) :
    lf (15900000000 :: 12162000000 :: 12162000000 :: List.replicate k 0) x =
      15900000000 * x.1 + 12162000000 * (x.2 0 + x.2 1) := by
  simp only [lf, List.getD_cons_zero]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [getD_rep0]; ring

theorem lf_G {m : ℕ} (x : ℝ × (Fin m → ℝ)) :
    lf (1000000 :: List.replicate m 560000) x = 1000000 * x.1 + 560000 * ∑ t, x.2 t := by
  simp only [lf, List.getD_cons_zero, List.getD_cons_succ]
  rw [mul_sum]; push_cast
  congr 1
  refine sum_congr rfl (fun t _ => ?_)
  rw [getD_rep m t _ t.isLt]; push_cast; ring

/-- `Poly23` is the polyhedron of `rows23`. -/
theorem poly23_eq (k Rn dn j : ℕ) :
    Poly23 k ((Rn : ℝ) / 1000) ((dn : ℝ) / 1000000) j = poly (k + 2) (rows23 (k + 2) Rn dn j) := by
  ext x
  simp only [Poly23, poly, rows23, Set.mem_setOf_eq, List.forall_mem_append, List.forall_mem_cons,
    List.forall_mem_map, List.mem_range, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        and_true,
    show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega]
  rw [lf_X, lf_X, lf_y0, lf_top, lf_F, lf_G]
  have hch : (∀ t : Fin (k + 1), x.2 t.castSucc ≤ x.2 t.succ) ↔
      ∀ t, t < k + 1 → (((chainRow (k + 2) t, (0 : ℤ)).2 : ℤ) : ℝ) ≤
          lf (chainRow (k + 2) t, (0 : ℤ)).1 x := by
    constructor
    · intro h t ht
      simp only [Int.cast_zero]
      rw [lf_chain t ht]
      have := h ⟨t, ht⟩; simp only [Fin.castSucc_mk, Fin.succ_mk] at this; linarith
    · intro h t
      have := h t.val t.isLt
      simp only [Int.cast_zero] at this
      rw [lf_chain t.val t.isLt] at this
      have e1 : t.castSucc = ⟨t.val, by omega⟩ := rfl
      have e2 : t.succ = ⟨t.val + 1, by omega⟩ := rfl
      rw [e1, e2]; linarith
  rw [← hch]
  push_cast
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨⟨⟨by linarith, by linarith, h3 0⟩, h4⟩, by linarith [h5 (Fin.last (k + 1))], ?_,
        by linarith⟩
    have := h6
    rw [div_add_div _ _ (by norm_num) (by norm_num), le_div_iff₀ (by norm_num)] at this
    linarith
  · rintro ⟨⟨⟨h1, h2, h3⟩, h4⟩, h5, h6, h7⟩
    have hmono : Monotone x.2 := Fin.monotone_iff_le_succ.mpr h4
    refine ⟨by linarith, by linarith, fun t => le_trans h3 (hmono (Fin.zero_le t)),
      h4, fun t => by linarith [hmono (Fin.le_last t)], ?_, by linarith⟩
    rw [div_add_div _ _ (by norm_num) (by norm_num), le_div_iff₀ (by norm_num)]
    linarith

/-! ### `F23` at a rational point -/

/-- The polynomial `P` of Lemma 2.1 over `ℚ`, in Horner form. -/
def Pq (x : ℚ) : ℚ :=
  1 + x * (-922107 / 250000 + x * (664149 / 160000 + x * (-72161 / 51200 + x * (4985 / 8192 +
    x * (-609375 / 524288 + x * (3046875 / 4194304 + x * (-25390625 / 134217728)))))))

theorem Pq_cast (x : ℚ) : ((Pq x : ℚ) : ℝ) = P (x : ℝ) := by
  simp only [Pq, P]; push_cast; ring

/-- `F23` at the point `num/den` of band `j`, for `m` outer points, as a rational number. -/
def Fq (m j : ℕ) (num : List ℤ) (den : ℕ) : ℚ :=
  j * (1 - Pq (461 / 4000)) + (1 - Pq ((num.getD 0 0 : ℚ) / den - j * (461 / 4000))) +
    ((List.range m).map (fun t =>
        Pq (57623 / 500000) - Pq (57623 / 500000 + (num.getD (t + 1) 0 : ℚ) / den))).sum

/-- The check of the listed points of a band: `F23 > m K₁(2.115246) − 1 + η` at each. -/
def checkF (m j : ℕ) (eta : ℚ) (verts : List (List ℤ × ℕ)) : Bool :=
  verts.all (fun p => decide ((m : ℚ) * Pq (57623 / 500000) - 1 + eta < Fq m j p.1 p.2))

theorem sum_range_cast (n : ℕ) (f : ℕ → ℚ) :
    ((((List.range n).map f).sum : ℚ) : ℝ) = ∑ t : Fin n, (f t : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, Rat.cast_add, ih,
          Fin.sum_univ_castSucc]
      simp

theorem F23_pt (k j : ℕ) (R d : ℝ) (hR : R ≤ 2.572729) (num : List ℤ) (den : ℕ)
    (hP : pt (k + 2) num den ∈ Poly23 k R d j) :
    F23 k j (pt (k + 2) num den) = (Fq (k + 2) j num den : ℝ) := by
  obtain ⟨h1, h2, h3, -, h5, -, -⟩ := hP
  unfold F23 Fq
  have eI : K1 2.11525 = P ((461 / 4000 : ℚ) : ℝ) := by
      rw [K1_P' (by norm_num) (by norm_num)]; norm_num
  have eL : K1 2.115246 = P ((57623 / 500000 : ℚ) : ℝ) := by
      rw [K1_P' (by norm_num) (by norm_num)]; norm_num
  have eX : K1 (2 + ((pt (k + 2) num den).1 - (j : ℝ) * 0.11525)) =
      P (((num.getD 0 0 : ℚ) / den - j * (461 / 4000) : ℚ) : ℝ) := by
    rw [K1_P' (by linarith) (by nlinarith)]; push_cast; simp only [pt]; ring_nf
  have eY : ∀ t : Fin (k + 2), K1 (2.115246 + (pt (k + 2) num den).2 t) =
      P ((57623 / 500000 + (num.getD (t.val + 1) 0 : ℚ) / den : ℚ) : ℝ) := by
    intro t
    have := h3 t; have := h5 t
    rw [K1_P' (by linarith) (by linarith)]; push_cast; simp only [pt]; ring_nf
  rw [eI, eL, eX, sum_congr rfl (fun t _ => by rw [eY t])]
  rw [Rat.cast_add, sum_range_cast]
  simp only [Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_one, Rat.cast_natCast, Pq_cast]

/-- One band of Lemma E.1 (c) in finite form: if the certificates of the band pass `checkBand` and
its listed points pass `checkF`, then `F23 > (k + 2)K₁(2.115246) − 1 + η` at every extreme point of
`Poly23` of the band. -/
theorem band_of (k Rn dn j : ℕ) (eta : ℚ) (certs : List (List ℕ × Cert)) (verts : List (List ℤ × ℕ))
    (hR : Rn ≤ 2572) (hc : checkBand (k + 2) (rows23 (k + 2) Rn dn j) certs verts = true)
    (hf : checkF (k + 2) j eta verts = true) :
    ∀ x ∈ (Poly23 k ((Rn : ℝ) / 1000) ((dn : ℝ) / 1000000) j).extremePoints ℝ,
      ((k : ℝ) + 2) * K1 2.115246 - 1 + (eta : ℝ) < F23 k j x := by
  intro x hx
  have hxP : x ∈ Poly23 k ((Rn : ℝ) / 1000) ((dn : ℝ) / 1000000) j := extremePoints_subset hx
  rw [poly23_eq] at hx
  obtain ⟨p, hp, rfl⟩ := band_sound (k + 2) _ certs verts hc x hx
  have hR' : (Rn : ℝ) / 1000 ≤ 2.572729 := by
    have : (Rn : ℝ) ≤ 2572 := by exact_mod_cast hR
    linarith
  rw [F23_pt k j _ _ hR' p.1 p.2 hxP]
  unfold checkF at hf
  rw [List.all_eq_true] at hf
  have := of_decide_eq_true (hf p hp)
  have hL : K1 2.115246 = ((Pq (57623 / 500000) : ℚ) : ℝ) := by
    rw [Pq_cast, K1_P' (by norm_num) (by norm_num)]; norm_num
  rw [hL]
  have h' : (((k + 2 : ℕ) : ℚ) * Pq (57623 / 500000) - 1 + eta : ℚ) < Fq (k + 2) j p.1 p.2 := this
  have h'' := (Rat.cast_lt (K := ℝ)).mpr h'
  push_cast at h''
  linarith

end V23
end D4Packing.CasePairs
