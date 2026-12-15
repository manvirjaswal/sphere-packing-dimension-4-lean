/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Zonal.Certify
import D4Packing.SliceKernel.Certificates.ZonalIdentity

/-!
# The deposit's polynomial at a key

At a key `k = ⟨n, h, i, j⟩` (the block `(n, h, i, j)` of the zonal table), the rational number
`amp k` is `factor n h i · factor n h j / (2 · scale (n+h) (n−h))` (`amp_real`). The
monomials of the deposit's polynomial `zonalOf` at `k`, scaled by `−amp k`, are coded in the Gram
data by the evaluation rule (`litNeg`), and `fileTest k p` checks in exact arithmetic that the part
of `p` of degree 0 in the volume cancels them; then `p(t) + p(−t) = 2 · amp k · pFile` at the Gram
data and volume of any two orthogonal pairs (`file_link`).
-/

namespace D4Packing.Zonal
open D4Packing.SliceKernel D4Packing.SlicePolynomials
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

/-- `factor n h i` as a rational number. -/
def facQ (n h i : ℕ) : ℚ := (n.choose h : ℚ) * (n-h).choose i / n.factorial
/-- `scale r m` as a rational number. -/
def scaleQ (r m : ℕ) : ℚ :=
  2^m / (2 * ((m:ℚ)+1) * (m.factorial:ℚ) * ((r+1).factorial:ℚ))
/-- `factor n h i · factor n h j / (2 · scale (n+h) (n−h))`. -/
def amp (k : Key) : ℚ :=
  facQ k.n k.h k.i * facQ k.n k.h k.j / (2 * scaleQ (k.n+k.h) (k.n-k.h))

theorem amp_real (k : Key) : (amp k : ℝ) =
    factor k.n k.h k.i * factor k.n k.h k.j / (2 * scale (k.n+k.h) (k.n-k.h)) := by
  simp [amp, facQ, factor, scaleQ, scale]

/-- The exponent of `A = ν₀` given to the monomial `m` at `k` by the evaluation rule. -/
def eA (k : Key) (m : Mono) := (k.n - k.i - m.2.1 - m.2.2.2.1)/2
/-- The exponent of `B = ν₁`. -/
def eB (k : Key) (m : Mono) := (k.h + k.i - m.2.2.1 - m.2.2.2.2)/2
/-- The exponent of `C = ν₂`. -/
def eC (k : Key) (m : Mono) := (k.n - k.j - m.2.1 - m.2.2.1)/2
/-- The exponent of `D = ν₃`. -/
def eD (k : Key) (m : Mono) := (k.h + k.j - m.2.2.2.1 - m.2.2.2.2)/2

/-- The code of the monomial `m` at `k`: the exponents of `σ` as those of `x, y, z, w`, and `eA`,
`eB`, `eC`, `eD`. -/
def pack (k : Key) (m : Mono) :=
  m.2.1 + 32 * (m.2.2.1 + 32 * (m.2.2.2.1 + 32 * (m.2.2.2.2 +
    32 * (eA k m + 32 * (eB k m + 32 * (eC k m + 32 * eD k m))))))

/-- `amp k` times the coefficient of `m` is an integer, and the code `pack k m` has degree 0 in the
volume and recovers the eight exponents. -/
def litGood (k : Key) (m : Mono) : Bool :=
  let x := pack k m
  let c := amp k * m.1
  decide (c = (c.num:ℚ)) && (x / 1099511627776 == 0) &&
    (digit x 0 == m.2.1) && (digit x 1 == m.2.2.1) &&
    (digit x 2 == m.2.2.2.1) && (digit x 3 == m.2.2.2.2) &&
    (digit x 4 == eA k m) && (digit x 5 == eB k m) &&
    (digit x 6 == eC k m) && (digit x 7 == eD k m)

/-- The monomial `m` at `k`, scaled by `−amp k`, as a coded polynomial. -/
def litNeg (k : Key) (m : Mono) : Poly := [(pack k m, -(amp k * m.1).num)]
/-- The deposit's polynomial at `k`. -/
def fileList (k : Key) := zonalOf k.n k.h k.i k.j

/-- `σ = (⟨a,c⟩, ⟨b,c⟩, ⟨a,d⟩, ⟨b,d⟩)`. -/
noncomputable def sigma (a b c d : R4) := ![dot a c, dot b c, dot a d, dot b d]
/-- `ν = (|a|², |b|², |c|², |d|²)`. -/
noncomputable def nu (a b c d : R4) := ![dot a a, dot b b, dot c c, dot d d]
/-- The value of one monomial at `k` by the evaluation rule, at `σ` and `ν`. -/
noncomputable def litRule (a b c d : R4) (k : Key) :=
  ruleMono k.n k.h k.i k.j (sigma a b c d) (nu a b c d)

theorem lit_eval (a b c d : R4) (k : Key) (m : Mono) (h : litGood k m) :
    ev (gram a b c d) 0 (litNeg k m) = -((amp k * litRule a b c d k m : ℝ) : ℂ) := by
  simp only [litGood, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hc,h0⟩,hx⟩,hy⟩,hz⟩,hw⟩,hA⟩,hB⟩,hC⟩,hD⟩ := h
  have he : ((amp k * m.1).num : ℂ) = (amp k:ℂ) * (m.1:ℂ) := by
    exact_mod_cast hc.symm
  simp only [litNeg, ev_cons, ev_nil, add_zero, Int.cast_neg, he, power, h0, hx, hy, hz, hw,
    hA, hB, hC, hD, pow_zero, mul_one]
  simp [gram, litRule, ruleMono, sigma, nu, eA, eB, eC, eD]
  ring

theorem file_total (a b c d : R4) (k : Key) (ms : List Mono) (h : ms.all (litGood k)) :
    total (gram a b c d) 0 (ms.map (litNeg k)) =
    -((amp k * (ms.map (litRule a b c d k)).sum : ℝ) : ℂ) := by
  induction ms with
  | nil => simp
  | cons m ms ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [List.map_cons, total_cons, ih h.2, lit_eval _ _ _ _ _ _ h.1, List.map_cons, List.sum_cons]
    push_cast
    ring

/-- The terms of `p` of degree 0 in the volume. -/
def evenPart (p : Poly) := p.filter fun a => a.1 / 1099511627776 == 0
/-- Every term of `p` has degree at most 1 in the volume. -/
def degreeOne (p : Poly) := p.all fun a => decide (a.1 / 1099511627776 ≤ 1)

theorem ev_reflect (g : Data) (t : ℂ) (p : Poly) (h : degreeOne p) :
    ev g t p + ev g (-t) p = 2 * ev g 0 (evenPart p) := by
  induction p with
  | nil => simp [evenPart]
  | cons a p ih =>
    rw [degreeOne, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have e := ih h.2
    rw [ev_cons, ev_cons]
    by_cases z : a.1 / 1099511627776 = 0
    · rw [show evenPart (a::p) = a::evenPart p by simp [evenPart, z], ev_cons]
      simp only [power, z, pow_zero]
      linear_combination e
    · have o : a.1 / 1099511627776 = 1 := by omega
      rw [show evenPart (a::p) = evenPart p by simp [evenPart, o]]
      simp only [power, o, pow_one]
      linear_combination e

/-- `k` is valid, `p` has degree at most 1 in the volume, every monomial of the deposit's
polynomial at `k` is `litGood`, and the part of `p` of degree 0 in the volume cancels them. -/
def fileTest (k : Key) (p : Poly) : Bool :=
  decide (valid k) && degreeOne p && (fileList k).all (litGood k) &&
    vanishes (evenPart p :: rounds 9 ((fileList k).map (litNeg k)))

theorem file_link (a b c d : R4) (k : Key) (p : Poly) (h : fileTest k p) :
    ev (gram a b c d) (vol a b c d) p + ev (gram a b c d) (-vol a b c d) p =
    2 * ((amp k * pFile k.n k.h k.i k.j (sigma a b c d) (nu a b c d) : ℝ) : ℂ) := by
  simp only [fileTest, Bool.and_eq_true] at h
  have e := vanishes_sound (gram a b c d) 0 h.2
  rw [total_cons, rounds_ev, file_total _ _ _ _ _ _ h.1.2, ← sub_eq_add_neg, sub_eq_zero] at e
  rw [ev_reflect _ _ _ h.1.1.2, e]
  rfl

end D4Packing.Zonal
