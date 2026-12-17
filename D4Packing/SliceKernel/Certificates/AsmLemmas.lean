/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.SliceKernel.Bridge
import D4Packing.SliceKernel.Certificates.Rule

/-!
# Lemmas for the assembly of a certificate

Lemmas for identifying the assembly `ruleK` of a level-two certificate with the kernel of the zonal
matrices: the properties of the index tuples (`tupL_facts`, from a kernel computation over the 694
tuples), the zonal matrices at non-empty sets through the frame kernel (`Z_nonempty`), the
homogeneity of the frame kernel (`Zfr_smul1`, `Zfr_smul3`), and the vectors `σ`, `π` of the
evaluation rule at the points of two sets (`sigU_pts`, `piU_pts`).
-/

namespace D4Packing.SlicePolynomials
open D4Packing.SliceKernel MvPolynomial

noncomputable section

/-! ### The index tuples -/

/-- The properties of a tuple `t` of the block `l` that the identification uses. -/
def tupOK (l : ℕ × ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
  decide (l.2 ≤ l.1) && decide (l.1 + l.2 ≤ 14) && decide (t.2.2 ≤ l.1 - l.2) &&
    ((l.2 + t.2.2) % 2 == 0) && (t.1 != 0 || (l.1 == 0 && l.2 == 0)) &&
    (t.1 != 1 || (l.2 == 0 && t.2.2 == 0)) && decide (t.1 ≤ 2)

/-- Every tuple of every block has these properties (a kernel computation over the 694 tuples). -/
theorem tupOK_all : lamList.all (fun l => (tupsRule l.1 l.2).all (tupOK l)) = true := by
  decide +kernel

/-- The properties of an index tuple `t = (i, j, k)` of the signature `(l1, l2)`. -/
structure TupFacts (l1 l2 : ℕ) (t : Tup) : Prop where
  /-- `l2 ≤ l1`. -/
  h21 : l2 ≤ l1
  /-- `l1 + l2 ≤ 14`. -/
  h14 : l1 + l2 ≤ 14
  /-- `k ≤ l1 − l2`. -/
  hk : t.k ≤ l1 - l2
  /-- `l2 + k` is even. -/
  he : Even (l2 + t.k)
  /-- The tuple of the empty set occurs only in the trivial block. -/
  h0 : t.i = 0 → l1 = 0 ∧ l2 = 0
  /-- The tuple of the singletons occurs only for `l2 = 0`, with `k = 0`. -/
  h1 : t.i = 1 → l2 = 0 ∧ t.k = 0

theorem tupL_facts (l : ℕ × ℕ) (hl : l ∈ lamS) (r : Fin (lenL l)) :
    TupFacts l.1 l.2 (tupL l r) := by
  have hl' : l ∈ lamList := List.mem_toFinset.1 (Finset.mem_of_mem_erase hl)
  have hr : (tupsRule l.1 l.2).get r ∈ tupsRule l.1 l.2 := List.get_mem _ _
  have h := List.all_eq_true.1 (List.all_eq_true.1 tupOK_all l hl') _ hr
  simp only [tupOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.or_eq_true, bne_iff_ne,
    ne_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, _⟩ := h
  refine ⟨a1, a2, a3, Nat.even_iff.2 a4, fun hi => ?_, fun hi => ?_⟩
  · rcases a5 with a5 | a5
    · exact absurd hi a5
    · exact a5
  · rcases a6 with a6 | a6
    · exact absurd hi a6
    · exact a6

/-! ### The kernel at sets of given size -/

/-- The size of a set of at most two points. -/
def sz : Sub2 → ℕ
  | .empty => 0
  | .single _ => 1
  | .pair _ _ => 2

/-- The first column of the frame of a non-empty set in `psi`: `x` for `{x}`, `x + y` for
`{x, y}`. -/
def colA : Sub2 → R4
  | .empty => 0
  | .single x => x
  | .pair x y => x + y

/-- The second column: `0` for `{x}`, `x − y` for `{x, y}`. -/
def colB : Sub2 → R4
  | .empty => 0
  | .single _ => 0
  | .pair x y => x - y

/-- The scalar factor of `psi`: `⟨x, y⟩^j` at a pair, `1` otherwise. -/
def jp (t : Tup) : Sub2 → ℝ
  | .pair x y => dot x y ^ t.j
  | _ => 1

theorem sz_kap (J : Sub2) : sz J.kap = sz J := by cases J <;> rfl

theorem psi_ne_sz (l1 l2 : ℕ) (t : Tup) (J : Sub2) (h : t.i ≠ sz J) : psi l1 l2 t J = 0 := by
  cases J with
  | empty =>
    simp only [sz] at h
    simp [psi, h]
  | single x =>
    simp only [sz] at h
    simp [psi, h]
  | pair x y =>
    simp only [sz] at h
    simp [psi, h]

theorem hermRe_zero_left' (r m : ℕ) (g : P4) : hermRe r m 0 g = 0 := by simp [hermRe]

theorem hermRe_zero_right (r m : ℕ) (f : P4) : hermRe r m f 0 = 0 := by simp [hermRe]

theorem Z_ne_sz_left (l1 l2 : ℕ) (t t' : Tup) (J J' : Sub2) (h : t.i ≠ sz J) :
    Z l1 l2 t t' J J' = 0 := by
  have h1 := psi_ne_sz l1 l2 t J h
  have h2 := psi_ne_sz l1 l2 t J.kap (by rwa [sz_kap])
  simp [Z, h1, h2, hermRe_zero_left']

theorem Z_ne_sz_right (l1 l2 : ℕ) (t t' : Tup) (J J' : Sub2) (h : t'.i ≠ sz J') :
    Z l1 l2 t t' J J' = 0 := by
  have h1 := psi_ne_sz l1 l2 t' J' h
  have h2 := psi_ne_sz l1 l2 t' J'.kap (by rwa [sz_kap])
  simp [Z, h1, h2, hermRe_zero_right]

theorem psi_nonempty (l1 l2 : ℕ) (t : Tup) (J : Sub2) (hJ : J ≠ .empty) (h : t.i = sz J) :
    psi l1 l2 t J = C ((jp t J : ℝ) : ℂ) * gen l2 (l1 - l2) t.k (colA J) (colB J) := by
  cases J with
  | empty => exact absurd rfl hJ
  | single x =>
    simp only [sz] at h
    simp [psi, h, jp, colA, colB]
  | pair x y =>
    simp only [sz] at h
    simp [psi, h, jp, colA, colB]

theorem colA_kap (J : Sub2) : colA J.kap = kapPt (colA J) := by
  cases J <;> simp [Sub2.kap, colA, kapPt_add, kapPt_zero]

theorem colB_kap (J : Sub2) : colB J.kap = kapPt (colB J) := by
  cases J <;> simp [Sub2.kap, colB, kapPt_sub, kapPt_zero]

theorem jp_kap (t : Tup) (J : Sub2) : jp t J.kap = jp t J := by
  cases J <;> simp [Sub2.kap, jp, dot_kap]

theorem kap_ne_empty (J : Sub2) (hJ : J ≠ .empty) : J.kap ≠ .empty := by
  cases J <;> simp_all [Sub2.kap]

theorem hermRe_smul_left (r m : ℕ) (c : ℝ) (f g : P4) :
    hermRe r m (C (c : ℂ) * f) g = c * hermRe r m f g := by
  have h := hermRe_smul r m c 1 f g
  simpa using h

theorem hermRe_smul_right (r m : ℕ) (c : ℝ) (f g : P4) :
    hermRe r m f (C (c : ℂ) * g) = c * hermRe r m f g := by
  rw [hermRe_symm, hermRe_smul_left, hermRe_symm]

/-- The kernel at two non-empty sets of the sizes of the tuples is the product of the scalar
factors and the frame kernel at the columns of the two sets. -/
theorem Z_nonempty (l1 l2 : ℕ) (t t' : Tup) (J J' : Sub2) (hJ : J ≠ .empty) (hJ' : J' ≠ .empty)
    (h : t.i = sz J) (h' : t'.i = sz J') :
    Z l1 l2 t t' J J' =
        jp t J * jp t' J' * Zfr l1 l2 t.k t'.k (colA J) (colB J) (colA J') (colB J') := by
  unfold Z Zfr
  rw [psi_nonempty l1 l2 t J hJ h, psi_nonempty l1 l2 t' J' hJ' h',
    psi_nonempty l1 l2 t J.kap (kap_ne_empty J hJ) (by rw [sz_kap]; exact h),
    psi_nonempty l1 l2 t' J'.kap (kap_ne_empty J' hJ') (by rw [sz_kap]; exact h'),
    colA_kap, colB_kap, colA_kap, colB_kap, jp_kap, jp_kap,
    hermRe_smul, hermRe_smul]
  ring

/-! ### Homogeneity of the frame kernel -/

theorem al_smul (c : ℝ) (x : R4) : al (c • x) = (c : ℂ) * al x := by
  simp only [al, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  ring

theorem be_smul (c : ℝ) (x : R4) : be (c • x) = (c : ℂ) * be x := by
  simp only [be, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  ring

theorem T1_smul (c : ℝ) (x : R4) : T1 (c • x) = C (c : ℂ) * T1 x := by
  simp only [T1, al_smul, be_smul, map_mul, Complex.conj_ofReal]
  ring

theorem T2_smul (c : ℝ) (x : R4) : T2 (c • x) = C (c : ℂ) * T2 x := by
  simp only [T2, al_smul, be_smul, map_mul, Complex.conj_ofReal]
  ring

theorem gen_smul_left (l2 m k : ℕ) (c : ℝ) (a b : R4) :
    gen l2 m k (c • a) b = C ((c : ℂ) ^ (l2 + (m - k))) * gen l2 m k a b := by
  unfold gen
  rw [T1_smul, T2_smul]
  have h1 : C (c : ℂ) * T1 a * T2 b - T1 b * (C (c : ℂ) * T2 a)
      = C (c : ℂ) * (T1 a * T2 b - T1 b * T2 a) := by
    ring
  have h2 : C (c : ℂ) * T1 a * (X 2 : P4) + C (c : ℂ) * T2 a * (X 3 : P4)
      = C (c : ℂ) * (T1 a * (X 2 : P4) + T2 a * (X 3 : P4)) := by
    ring
  rw [h1, h2, mul_pow, mul_pow, map_pow, pow_add]
  ring

theorem kapPt_smul (c : ℝ) (x : R4) : kapPt (c • x) = c • kapPt x := by
  funext s
  fin_cases s <;> simp [kapPt]

/-- The frame kernel is homogeneous of degree `λ₂ + (m − k)` in the first column of the first
frame. -/
theorem Zfr_smul1 (l1 l2 k k' : ℕ) (c : ℝ) (a b a' b' : R4) :
    Zfr l1 l2 k k' (c • a) b a' b' = c ^ (l2 + (l1 - l2 - k)) * Zfr l1 l2 k k' a b a' b' := by
  unfold Zfr
  rw [kapPt_smul, gen_smul_left, gen_smul_left, ← Complex.ofReal_pow, hermRe_smul_left,
      hermRe_smul_left]
  ring

/-- The same in the first column of the second frame. -/
theorem Zfr_smul3 (l1 l2 k k' : ℕ) (c : ℝ) (a b a' b' : R4) :
    Zfr l1 l2 k k' a b (c • a') b' = c ^ (l2 + (l1 - l2 - k')) * Zfr l1 l2 k k' a b a' b' := by
  unfold Zfr
  rw [kapPt_smul, gen_smul_left, gen_smul_left, ← Complex.ofReal_pow, hermRe_smul_right,
      hermRe_smul_right]
  ring

/-! ### Inner products -/

theorem dot_add_left (x y z : R4) : dot (x + y) z = dot x z + dot y z := by
  simp only [dot, Fin.sum_univ_four, Pi.add_apply]; ring

theorem dot_sub_left (x y z : R4) : dot (x - y) z = dot x z - dot y z := by
  simp only [dot, Fin.sum_univ_four, Pi.sub_apply]; ring

theorem dot_add_right (x y z : R4) : dot z (x + y) = dot z x + dot z y := by
  simp only [dot, Fin.sum_univ_four, Pi.add_apply]; ring

theorem dot_sub_right (x y z : R4) : dot z (x - y) = dot z x - dot z y := by
  simp only [dot, Fin.sum_univ_four, Pi.sub_apply]; ring

/-- `σ` of the evaluation rule at the points `x, y` (first set) and `x', y'` (second set). -/
theorem sigU_pts (x y x' y' : R4) :
    sigU ![dot x y, dot x' y', dot x x', dot x y', dot y x', dot y y']
      = ![dot (x + y) (x' + y'), dot (x - y) (x' + y'), dot (x + y) (x' - y'),
          dot (x - y) (x' - y')] := by
  funext s
  fin_cases s <;>
    simp [sigU, dot_add_left, dot_add_right, dot_sub_left, dot_sub_right] <;> ring

/-- `π` of the evaluation rule at unit vectors. -/
theorem piU_pts (x y x' y' : R4) (hx : dot x x = 1) (hy : dot y y = 1) (hx' : dot x' x' = 1)
    (hy' : dot y' y' = 1) :
    piU ![dot x y, dot x' y', dot x x', dot x y', dot y x', dot y y']
      = ![dot (x + y) (x + y), dot (x - y) (x - y), dot (x' + y') (x' + y'),
          dot (x' - y') (x' - y')] := by
  funext s
  fin_cases s <;>
    simp [piU, dot_add_left, dot_add_right, dot_sub_left, dot_sub_right, hx, hy, hx', hy',
      dot_comm y x, dot_comm y' x'] <;> ring

theorem swapU_pts (x y x' y' : R4) :
    swapU ![dot x y, dot x' y', dot x x', dot x y', dot y x', dot y y']
      = ![dot x' y', dot x y, dot x' x, dot x' y, dot y' x, dot y' y] := by
  funext s
  fin_cases s <;> simp [swapU, dot_comm]

end

end D4Packing.SlicePolynomials
