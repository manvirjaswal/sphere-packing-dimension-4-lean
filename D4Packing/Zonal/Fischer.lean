/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.SliceKernel.Model

/-!
# The Fischer pairing

The pairing `fp f g = Σ_d d! f_d g_d` of polynomials in four variables, where `d! = d₁! d₂! d₃! d₄!`
for an exponent `d`; it is bilinear, and conjugation is applied separately to its first argument
(`Weights`). Multiplication by `X_i` is adjoint to `∂/∂X_i` (`X_fp`), and the divided powers
`divided f n = fⁿ/n!` satisfy `∂(f^{n+1}/(n+1)!) = ∂f · fⁿ/n!` (`diff_divided`). The files of this
folder prove the zonal identity `ZonalAgrees pFile`: the deposit's zonal polynomials, from which the
kernel polynomials of the level-two certificates of Proposition 5.7 are assembled, agree with the
zonal matrices of [dLLdMK24] (Section D.6, proof of Proposition 5.7).
-/
noncomputable section
namespace D4Packing.Zonal
open D4Packing.SliceKernel MvPolynomial Finset
/-- The four variables. -/
abbrev I4 := Fin 4
/-- Complex `4 × 4` matrices. -/
abbrev Mat := Matrix I4 I4 ℂ
/-- Exponents of monomials in four variables. -/
abbrev Exp4 := I4 →₀ ℕ

/-- `d! = d₁! d₂! d₃! d₄!` for an exponent `d`. -/
def fac (d : Exp4) : ℂ := ∏ i, ((d i).factorial : ℂ)
/-- The Fischer pairing `Σ_d d! f_d g_d`, without conjugation. -/
def fp (f g : P4) : ℂ := ∑ d ∈ f.support, fac d * f.coeff d * g.coeff d

theorem fp_on (f g : P4) {s : Finset Exp4} (h : f.support ⊆ s) :
    fp f g = ∑ d ∈ s, fac d * f.coeff d * g.coeff d := by
  apply sum_subset h
  intro d _ hd
  rw [mem_support_iff, not_not] at hd
  rw [hd, mul_zero, zero_mul]

theorem fp_comm (f g : P4) : fp f g = fp g f := by
  rw [fp_on f g (subset_union_left (s₂ := g.support)),
      fp_on g f (subset_union_right (s₁ := f.support))]
  exact sum_congr rfl fun d _ => by ring

@[simp] theorem fp_zero (f : P4) : fp f 0 = 0 := by simp [fp]
@[simp] theorem zero_fp (f : P4) : fp 0 f = 0 := by rw [fp_comm, fp_zero]
theorem fp_add (f g h : P4) : fp f (g+h) = fp f g + fp f h := by
  simp [fp, mul_add, sum_add_distrib]
theorem add_fp (f g h : P4) : fp (f+g) h = fp f h + fp g h := by
  rw [fp_comm, fp_add, fp_comm h, fp_comm h]
theorem fp_C (f g : P4) (c : ℂ) : fp f (C c * g) = c * fp f g := by
  simp only [fp, coeff_C_mul, Finset.mul_sum]
  exact sum_congr rfl fun d _ => by ring
theorem C_fp (f g : P4) (c : ℂ) : fp (C c * f) g = c * fp f g := by
  rw [fp_comm, fp_C, fp_comm]
theorem fp_sum {ι : Type} (s : Finset ι) (f : P4) (g : ι → P4) :
    fp f (∑ i ∈ s, g i) = ∑ i ∈ s, fp f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [sum_insert ha, sum_insert ha, fp_add, ih]
theorem sum_fp {ι : Type} (s : Finset ι) (f : ι → P4) (g : P4) :
    fp (∑ i ∈ s, f i) g = ∑ i ∈ s, fp (f i) g := by
  rw [fp_comm, fp_sum]
  exact sum_congr rfl fun _ _ => fp_comm _ _

theorem mono_fp (d : Exp4) (c : ℂ) (g : P4) :
    fp (monomial d c) g = fac d * c * g.coeff d := by
  have h : (monomial d c : P4).support ⊆ {d} := by
    intro i hi
    by_contra h
    simp [mem_support_iff, coeff_monomial, Ne.symm (show i ≠ d by simpa using h)] at hi
  rw [fp_on _ _ h, sum_singleton, coeff_monomial, ite_eq_left rfl]

theorem fac_inc (d : Exp4) (i : I4) :
    fac (d + Finsupp.single i 1) = (d i + 1 : ℂ) * fac d := by
  unfold fac
  have h : ∀ j, (((d + Finsupp.single i 1 : Exp4) j).factorial : ℂ) =
      (if j = i then (d j + 1 : ℂ) else 1) * (d j).factorial := by
    intro j
    by_cases e : j = i
    · subst j
      simp [Nat.factorial_succ]
    · simp [Finsupp.single_apply, e, Ne.symm e]
  simp_rw [h]
  rw [prod_mul_distrib, prod_ite_eq', ite_eq_left (mem_univ i)]

theorem X_fp (i : I4) (f g : P4) : fp (X i * f) g = fp f (pderiv i g) := by
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq => rw [mul_add, add_fp, hp, hq, add_fp]
  | monomial d c =>
    rw [mul_comm, X, monomial_mul_monomial, mono_fp, mono_fp, coeff_pderiv, fac_inc]
    ring

theorem fp_X (i : I4) (f g : P4) : fp f (X i * g) = fp (pderiv i f) g := by
  rw [fp_comm, X_fp, fp_comm]

@[simp] theorem fp_unit : fp 1 1 = 1 := by
  have e : (1 : P4) = monomial 0 1 := rfl
  rw [e, mono_fp]
  simp [fac]

/-- The divided power `fⁿ/n!`. -/
def divided (f : P4) (n : ℕ) := C (n.factorial : ℂ)⁻¹ * f ^ n

@[simp] theorem divided_zero (f : P4) : divided f 0 = 1 := by simp [divided]

theorem diff_divided (i : I4) (f : P4) (n : ℕ) :
    pderiv i (divided f (n+1)) = pderiv i f * divided f n := by
  have h : ((n.factorial : ℂ)) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have h' : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have e : (↑(n+1) : P4) = C ((n:ℂ)+1) := by simp
  unfold divided
  rw [pderiv_C_mul, pderiv_pow, Nat.add_sub_cancel, e, ← mul_assoc, ← mul_assoc, ← map_mul,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      show (((n:ℂ)+1)*n.factorial)⁻¹ * (n+1) = (n.factorial:ℂ)⁻¹ by field_simp]
  ring

end D4Packing.Zonal
