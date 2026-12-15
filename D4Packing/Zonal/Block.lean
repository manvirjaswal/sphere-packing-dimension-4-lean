/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Zonal.FileEval

/-!
# The blocks

`Block k` is the zonal identity at the block `k` of the zonal table: the deposit's polynomial by the
evaluation rule equals the frame kernel `Zfr` at every two orthogonal pairs. It follows from a
claim at `k` and the test `fileTest` (`block`): the real part of `value` at `k` is `2 · amp k` times
a Hermitian product of `Model` (`component`), and the claim at the pairs and at their images under
`kapPt`, where the volume changes sign, gives the two terms of `Zfr`.
-/

namespace D4Packing.Zonal
open D4Packing.SliceKernel D4Packing.SlicePolynomials
set_option maxHeartbeats 1200000

/-- The zonal identity at the block `k`. -/
def Block (k : Key) : Prop :=
  ∀ a b c d : R4, dot a b = 0 → dot c d = 0 →
    pFile k.n k.h k.i k.j (sigma a b c d) (nu a b c d) =
      Zfr k.n k.h k.i k.j a b c d

theorem factor_pos (n h i : ℕ) (hh : h ≤ n) (hi : i ≤ n-h) : 0 < factor n h i := by
  have a := Nat.choose_pos hh
  have b := Nat.choose_pos hi
  unfold factor
  positivity

theorem scale_pos (r m : ℕ) : 0 < scale r m := by
  unfold scale
  positivity

theorem component (a b c d : R4) (k : Key) (validk : valid k) :
    (value a b c d k).re =
      (2 * (amp k:ℝ)) *
        hermRe (k.n+k.h) (k.n-k.h) (gen k.h (k.n-k.h) k.i a b) (gen k.h (k.n-k.h) k.j c d) := by
  obtain ⟨hh,hi,hj⟩ := validk
  have hf : Bi (k.n+k.h) (k.n-k.h) (gen k.h (k.n-k.h) k.i a b) := by
    have h := bi_gen k.h (k.n-k.h) k.i hi a b
    rwa [show k.n-k.h+2*k.h = k.n+k.h by omega] at h
  rw [value, moments_coeff, ite_eq_left ⟨hh,hi,hj⟩, entry, ← Complex.ofReal_mul,
    Complex.re_ofReal_mul, herm_eq hf, amp_real]
  have hn := (scale_pos (k.n+k.h) (k.n-k.h)).ne'
  field_simp

theorem block (k : Key) (p : Poly) (hp : Claim k p) (ok : fileTest k p) : Block k := by
  intro a b c d h l
  have hv : valid k := by
    simp only [fileTest, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ok.1.1.1
  have hk := hp.2 (kapPt a) (kapPt b) (kapPt c) (kapPt d) (by rw [dot_kap,h]) (by rw [dot_kap,l])
  rw [gram_kap,vol_kap] at hk
  have e := file_link a b c d k p ok
  rw [← hp.2 _ _ _ _ h l, ← hk] at e
  have er := congrArg Complex.re e
  simp only [Complex.add_re, component _ _ _ _ k hv, ← Complex.ofReal_ofNat,
    Complex.re_ofReal_mul, Complex.ofReal_re] at er
  have pos : 0 < (amp k:ℝ) := by
    rw [amp_real]
    exact div_pos (mul_pos (factor_pos _ _ _ hv.1 hv.2.1) (factor_pos _ _ _ hv.1 hv.2.2))
      (mul_pos (by norm_num) (scale_pos _ _))
  apply mul_left_cancel₀ (show 2 * (amp k:ℝ) ≠ 0 by positivity)
  unfold Zfr
  linear_combination -er

end D4Packing.Zonal
