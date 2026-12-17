/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.LemmaA2Defs
import D4Packing.Cells.Flags.Average
import D4Packing.Basic.Weight

/-!
# Lemma A.2

For `0 ≤ a ≤ 1`, `w(√(1+a)) ≥ √(1+a) (1−a)^(7/2) P_w(a)`, where `w(h) = K₁(2h)` and `P_w = 𝓑_co`;
moreover `P_w(0) = 1` and `P_w(a) ≥ 1 − a` for `0 ≤ a ≤ 1/4`. The proof is the one of Appendix A.2:
`P_w ≤ 0` on `[1856/2500, 1]`; on `[0, 1856/2500]`, with `h = √(1+a) = 1 + ξ` and `0 ≤ ξ ≤ 8/25`, on
each interval of a subdivision either `P_w(a) ≤ 0`, or `P(2ξ) ≥ 0` and `P(2ξ)² ≥ h²(1−a)⁷P_w(a)²`.
The sign tests are decided by kernel reduction.
-/

namespace D4Packing.Scalar

open Real D4Packing.CellBounds D4Packing.PackingBounds

theorem evq_single (a : ℚ) (x : ℝ) : evq [a] x = a := by rw [evq_cons, evq_nil]; ring

theorem evq_compP (q : List ℚ) (x : ℝ) : ∀ p : List ℚ, evq (compP p q) x = evq p (evq q x)
  | [] => by simp [compP, evq_nil]
  | a :: l => by rw [compP, evq_add, evq_mul, evq_compP q x l, evq_single, evq_cons]

theorem evq_aff (lo len : ℚ) (t : ℝ) : evq [lo, len] t = lo + len * t := by
  rw [evq_cons, evq_single]; ring

/-- The monomial form `pwLit` has the value `P_w(a) = 𝓑_co(a)`. -/
theorem evq_pwLit (a : ℝ) : evq pwLit a = bern coW a := by
  simp only [pwLit, evq_cons, evq_nil, bern, coW, List.length_cons, List.length_nil]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.choose]
  ring

/-! ## The polynomials in `ξ` -/

/-- `a = 2ξ + ξ²`, so that `√(1+a) = 1 + ξ`. -/
def aQ : List ℚ := [0, 2, 1]
/-- `P_w(2ξ + ξ²)`. -/
def PwA : List ℚ := compP pwLit aQ
/-- `P(2ξ)`, so that `w(1 + ξ) = max{0, P(2ξ)}`. -/
def Ptwo : List ℚ := compP PQ [0, 2]
/-- `P(2ξ)² − (1+ξ)²(1−a)⁷P_w(a)²` with `a = 2ξ + ξ²`. -/
def GapQ : List ℚ :=
  addQ (mulQ Ptwo Ptwo) (smulQ (-1)
      (mulQ (mulQ (powQ [1, 1] 2) (powQ [1, -2, -1] 7)) (mulQ PwA PwA)))

theorem evq_PQ (x : ℝ) : evq PQ x = P x := by
  simp only [PQ, evq_cons, evq_nil, P]; push_cast; ring

theorem evq_PwA (ξ : ℝ) : evq PwA ξ = bern coW (2 * ξ + ξ ^ 2) := by
  rw [PwA, evq_compP, evq_pwLit]; congr 1; simp only [aQ, evq_cons, evq_nil]; push_cast; ring

theorem evq_Ptwo (ξ : ℝ) : evq Ptwo ξ = P (2 * ξ) := by
  rw [Ptwo, evq_compP, evq_PQ, evq_aff]; push_cast; ring_nf

theorem evq_GapQ (ξ : ℝ) : evq GapQ ξ =
    P (2 * ξ) ^ 2 - (1 + ξ) ^ 2 * (1 - (2 * ξ + ξ ^ 2)) ^ 7 * bern coW (2 * ξ + ξ ^ 2) ^ 2 := by
  rw [GapQ, evq_add, evq_smul, evq_mul, evq_mul, evq_mul, evq_mul, evq_pow, evq_pow, evq_Ptwo,
      evq_PwA]
  have e1 : evq [1, 1] ξ = 1 + ξ := by rw [evq_aff]; push_cast; ring
  have e2 : evq [1, -2, -1] ξ = 1 - (2 * ξ + ξ ^ 2) := by
    simp only [evq_cons, evq_nil]; push_cast; ring
  rw [e1, e2]; push_cast; ring

/-! ## The subdivision test and its soundness -/

/-- The test of a leaf `[lo, lo + len]` of the subdivision, for the alternative named by `tag`
(`true`: `P_w(a) ≤ 0`; `false`: `P(2ξ) ≥ 0` and `GapQ ≥ 0`). -/
def leafAlt (lo len : ℚ) (tag : Bool) : Bool :=
  if tag then chkQ 0 (smulQ (-1) (compP PwA [lo, len]))
  else chkQ 0 (compP Ptwo [lo, len]) && chkQ 0 (compP GapQ [lo, len])

/-- The test that the leaves cover `[x, e]` in order and that each passes. -/
def coverOK : ℚ → List (ℚ × ℚ × Bool) → ℚ → Bool
  | x, [], e => x == e
  | x, (lo, len,
      tag) :: rest, e => (lo == x) && decide (0 < len) && leafAlt lo len tag && coverOK (lo +
      len) rest e

/-- The subdivision of `[0, 8/25]` in `ξ` of the proof of Lemma A.2: 18 leaves, each with its
alternative. -/
def pwCert : List (ℚ × ℚ × Bool) := [(0, 4 / 25, false), (4 / 25, 2 / 25, false),
    (6 / 25, 1 / 25, false),
  (7 / 25, 1 / 200, false), (57 / 200, 1 / 800, false), (229 / 800, 1 / 12800, false),
      (733 / 2560, 1 / 51200, false),
  (14661 / 51200, 1 / 102400, false), (29323 / 102400, 1 / 409600, false),
      (117293 / 409600, 1 / 409600, true),
  (58647 / 204800, 1 / 204800, true), (7331 / 25600, 1 / 25600, true),
      (1833 / 6400, 1 / 6400, true),
  (917 / 3200, 1 / 3200, true), (459 / 1600, 1 / 1600, true), (23 / 80, 1 / 400, true),
      (29 / 100, 1 / 100, true),
  (3 / 10, 1 / 50, true)]

/-- The alternative of the proof of Lemma A.2 at `ξ`: `P_w(a) ≤ 0`, or `P(2ξ) ≥ 0` and
`P(2ξ)² ≥ h²(1−a)⁷P_w(a)²`. -/
def PwAlt (ξ : ℝ) : Prop := evq PwA ξ ≤ 0 ∨ (0 ≤ evq Ptwo ξ ∧ 0 ≤ evq GapQ ξ)

theorem chkQ_aff {f : ℕ} {p : List ℚ} {lo len : ℚ} (h : chkQ f (compP p [lo, len]) =
    true) (hl : (0 : ℝ) < len)
    {ξ : ℝ} (h0 : (lo : ℝ) ≤ ξ) (h1 : ξ ≤ lo + len) : 0 ≤ evq p ξ := by
  have ht := chkQ_sound f _ h ((ξ - lo) / len) (div_nonneg (by linarith) hl.le)
    (by rw [div_le_one hl]; linarith)
  rw [evq_compP, evq_aff] at ht
  have e : (lo : ℝ) + len * ((ξ - lo) / len) = ξ := by field_simp; ring
  rwa [e] at ht

theorem leafAlt_sound {lo len : ℚ} {tag : Bool} (h : leafAlt lo len tag = true) (hl : (0 : ℝ) < len)
    {ξ : ℝ} (h0 : (lo : ℝ) ≤ ξ) (h1 : ξ ≤ lo + len) : PwAlt ξ := by
  unfold leafAlt at h
  cases tag
  · simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true] at h
    exact Or.inr ⟨chkQ_aff h.1 hl h0 h1, chkQ_aff h.2 hl h0 h1⟩
  · simp only [ite_true] at h
    left
    have ht := chkQ_sound 0 _ h ((ξ - lo) / len) (div_nonneg (by linarith) hl.le)
      (by rw [div_le_one hl]; linarith)
    rw [evq_smul, evq_compP, evq_aff] at ht
    have e : (lo : ℝ) + len * ((ξ - lo) / len) = ξ := by field_simp; ring
    rw [e] at ht
    push_cast at ht; linarith

theorem coverOK_sound : ∀ (cert : List (ℚ × ℚ × Bool)) (x e : ℚ), coverOK x cert e = true →
    ∀ ξ : ℝ, (x : ℝ) ≤ ξ → ξ ≤ e → (x : ℝ) < e → PwAlt ξ
  | [], x, e, h, ξ, _, _, hxe => by
    simp only [coverOK, beq_iff_eq] at h; subst h; exact absurd hxe (lt_irrefl _)
  | (lo, len, tag) :: rest, x, e, h, ξ, h0, h1, hxe => by
    simp only [coverOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hlo, hlen⟩, hleaf⟩, hrest⟩ := h
    subst hlo
    have hl : (0 : ℝ) < len := by exact_mod_cast hlen
    rcases le_total ξ (lo + len) with hx | hx
    · exact leafAlt_sound hleaf hl h0 hx
    · rcases eq_or_lt_of_le hx with heq | hlt
      · exact leafAlt_sound hleaf hl h0 heq.symm.le
      · exact coverOK_sound rest (lo + len) e hrest ξ (by push_cast; exact hlt.le) h1
          (by push_cast; linarith)

/-! ## The tests on `a` -/

/-- The sign test, with up to `f` halvings, that `P_w ≤ 0` on `[1856/2500, 1]`. -/
def pwNegTest (f : ℕ) : Bool := chkQ f (smulQ (-1) (compP pwLit [1856 / 2500, 644 / 2500]))

/-- The sign test, with up to `f` halvings, that `P_w(a) ≥ 1 − a` on `[0, 1/4]`. -/
def pwLowTest (f : ℕ) : Bool := chkQ f (addQ (compP pwLit [0, 1 / 4]) [-1, 1 / 4])

/-! ## The kernel's decisions -/

theorem pwNeg_ok : pwNegTest 7 = true := by decide +kernel
theorem pwLow_ok : pwLowTest 0 = true := by decide +kernel
private theorem pwLeaf0_ok : leafAlt (0) (4 / 25) false = true := by
  decide +kernel

private theorem pwLeaf1_ok : leafAlt (4 / 25) (2 / 25) false = true := by
  decide +kernel

private theorem pwLeaf2_ok : leafAlt (6 / 25) (1 / 25) false = true := by
  decide +kernel

private theorem pwLeaf3_ok : leafAlt (7 / 25) (1 / 200) false = true := by
  decide +kernel

private theorem pwLeaf4_ok : leafAlt (57 / 200) (1 / 800) false = true := by
  decide +kernel

private theorem pwLeaf5_ok : leafAlt (229 / 800) (1 / 12800) false = true := by
  decide +kernel

private theorem pwLeaf6_ok : leafAlt (733 / 2560) (1 / 51200) false = true := by
  decide +kernel

private theorem pwLeaf7_ok : leafAlt (14661 / 51200) (1 / 102400) false = true := by
  decide +kernel

private theorem pwLeaf8_ok : leafAlt (29323 / 102400) (1 / 409600) false = true := by
  decide +kernel

private theorem pwLeaf9_ok : leafAlt (117293 / 409600) (1 / 409600) true = true := by
  decide +kernel

private theorem pwLeaf10_ok : leafAlt (58647 / 204800) (1 / 204800) true = true := by
  decide +kernel

private theorem pwLeaf11_ok : leafAlt (7331 / 25600) (1 / 25600) true = true := by
  decide +kernel

private theorem pwLeaf12_ok : leafAlt (1833 / 6400) (1 / 6400) true = true := by
  decide +kernel

private theorem pwLeaf13_ok : leafAlt (917 / 3200) (1 / 3200) true = true := by
  decide +kernel

private theorem pwLeaf14_ok : leafAlt (459 / 1600) (1 / 1600) true = true := by
  decide +kernel

private theorem pwLeaf15_ok : leafAlt (23 / 80) (1 / 400) true = true := by
  decide +kernel

private theorem pwLeaf16_ok : leafAlt (29 / 100) (1 / 100) true = true := by
  decide +kernel

private theorem pwLeaf17_ok : leafAlt (3 / 10) (1 / 50) true = true := by
  decide +kernel

theorem pwCert_ok : coverOK 0 pwCert (8 / 25) = true := by
  simp only [pwCert, coverOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    pwLeaf0_ok, pwLeaf1_ok, pwLeaf2_ok, pwLeaf3_ok, pwLeaf4_ok, pwLeaf5_ok,
    pwLeaf6_ok, pwLeaf7_ok, pwLeaf8_ok, pwLeaf9_ok, pwLeaf10_ok, pwLeaf11_ok,
    pwLeaf12_ok, pwLeaf13_ok, pwLeaf14_ok, pwLeaf15_ok, pwLeaf16_ok, pwLeaf17_ok]
  norm_num

/-! ## Lemma A.2 -/

/-- **Lemma A.2**, second part: `P_w(0) = 1`. -/
theorem Pw_zero : bern coW 0 = 1 := by
  rw [← evq_pwLit]; simp [pwLit, evq_cons, evq_nil]

/-- `P_w ≤ 0` on `[1856/2500, 1]`, the first step of the proof of Lemma A.2. -/
theorem Pw_nonpos {a : ℝ} (h0 : 1856 / 2500 ≤ a) (h1 : a ≤ 1) : bern coW a ≤ 0 := by
  have := chkQ_sound 7 _ pwNeg_ok ((a - 1856 / 2500) /
      (644 / 2500)) (by apply div_nonneg <;> linarith)
    (by rw [div_le_one (by norm_num)]; linarith)
  rw [evq_smul, evq_compP, evq_aff, evq_pwLit] at this
  have e : ((1856 / 2500 : ℚ) : ℝ) + ((644 / 2500 : ℚ) : ℝ) * ((a - 1856 / 2500) /
      (644 / 2500)) = a := by
    push_cast; field_simp; ring
  rw [e] at this; push_cast at this; linarith

/-- **Lemma A.2**, third part: `P_w(a) ≥ 1 − a` for `0 ≤ a ≤ 1/4`. -/
theorem Pw_low {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1 / 4) : 1 - a ≤ bern coW a := by
  have := chkQ_sound 0 _ pwLow_ok (4 * a) (by linarith) (by linarith)
  rw [evq_add, evq_compP, evq_aff, evq_pwLit, evq_aff] at this
  have e : ((0 : ℚ) : ℝ) + ((1 / 4 : ℚ) : ℝ) * (4 * a) = a := by push_cast; ring
  rw [e] at this; push_cast at this; linarith

/-- **Lemma A.2**: for `0 ≤ a ≤ 1`, `w(√(1+a)) ≥ √(1+a) (1−a)^(7/2) P_w(a)`. (Here `w(h)` is written
`K₁(2h)`.) -/
theorem lemPw {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    √(1 + a) * (1 - a) ^ (7 / 2 : ℝ) * bern coW a ≤ K1 (2 * √(1 + a)) := by
  have hK := K1_nonneg (2 * √(1 + a))
  have hs : 0 ≤ √(1 + a) := Real.sqrt_nonneg _
  have hr : 0 ≤ (1 - a) ^ (7 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
  rcases le_total (1856 / 2500) a with ha | ha
  · have h2 := Pw_nonpos ha h1
    have : √(1 + a) * (1 - a) ^ (7 / 2 : ℝ) * bern coW a ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hs hr) h2
    linarith
  have hsq : √(1 + a) ^ 2 = 1 + a := Real.sq_sqrt (by linarith)
  have hs1 : 1 ≤ √(1 + a) := by nlinarith
  have hs2 : √(1 + a) ≤ 33 / 25 := by nlinarith
  set ξ := √(1 + a) - 1 with hξ
  have hsξ : √(1 + a) = 1 + ξ := by rw [hξ]; ring
  have ha_eq : 2 * ξ + ξ ^ 2 = a := by
    have : 2 * ξ + ξ ^ 2 = √(1 + a) ^ 2 - 1 := by rw [hξ]; ring
    rw [this, hsq]; ring
  have hK1 : K1 (2 * √(1 + a)) = max 0 (P (2 * ξ)) := by
    rw [K1_eq_P (by linarith) (by linarith)]; congr 2; rw [hξ]; ring
  have alt := coverOK_sound pwCert 0 (8 /
      25) pwCert_ok ξ (by push_cast; linarith) (by push_cast; linarith)
    (by norm_num)
  rcases alt with hneg | ⟨hP, hG⟩
  · rw [evq_PwA, ha_eq] at hneg
    have : √(1 + a) * (1 - a) ^ (7 / 2 : ℝ) * bern coW a ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hs hr) hneg
    linarith
  · rw [evq_Ptwo] at hP
    rw [evq_GapQ, ha_eq] at hG
    rw [hK1]
    apply le_max_of_le_right
    have hr2 : ((1 - a) ^ (7 / 2 : ℝ)) ^ 2 = (1 - a) ^ 7 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    have hL2 : (√(1 + a) * (1 - a) ^ (7 / 2 : ℝ) * bern coW a) ^ 2
        = (1 + ξ) ^ 2 * (1 - a) ^ 7 * bern coW a ^ 2 := by
      rw [mul_pow, mul_pow, hr2, hsξ]
    exact (abs_le_of_sq_le_sq' (by rw [hL2]; linarith) hP).2

end D4Packing.Scalar
