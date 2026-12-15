/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Capture.Naturality
import D4Packing.Capture.RuleGeneric
import D4Packing.Capture.CoeffTests

/-!
# The residuals of a level-two certificate as polynomials

The residuals `r₁, …, r₄` of the identities of a certificate of Proposition 5.7 as polynomials with
rational coefficients (`r1Q`, `r2P`, `r3P`, `r4P`; the residual on pairs on each cell in the
coordinate that maps the cell onto `[−1, 1]`, `r2Z`), their bounds `ε̄_k`, the sums of the absolute
values of their coefficients, and the lemmas that each polynomial evaluates to the residual of the
certificate `sliceSem`.
-/

namespace D4Packing.Capture.Files

open MvPolynomial SA

/-! ### The two maps used: `aeval x` and `Rat.cast` -/

lemma saHom_aeval {σ : Type} (x : σ → ℝ) : SAHom (fun P : MvPolynomial σ ℚ => aeval x P) :=
  ⟨fun a b => map_add (aeval x) a b, fun a b => map_mul (aeval x) a b,
    fun a b => map_sub (aeval x) a b, fun q => aeval_C x q⟩

lemma saHom_cast : SAHom (fun q : ℚ => (q : ℝ)) :=
  ⟨fun a b => Rat.cast_add a b, fun a b => Rat.cast_mul a b, fun a b => Rat.cast_sub a b,
    fun _ => rfl⟩

/-! ### The polynomials -/

/-- `𝓗(t) = (4096/81)[(t+1)(t+½)t(t−½)]²` as a polynomial. -/
noncomputable def hP {σ : Type} (t : MvPolynomial σ ℚ) : MvPolynomial σ ℚ :=
  C (4096 / 81) * ((t + 1) * (t + C (1 / 2)) * t * (t - C (1 / 2))) ^ 2

/-- The residual `r₁`, a rational number. -/
def r1Q (p : Prog) (c : Cert) : ℚ :=
    -(ruleA2_1G c.toQ (gram1G : Fin 1 → Fin 1 → ℚ) + sosFam p c 1 [(0 : ℚ)])

/-- The residual `r₂` on pairs with the sum of squares of the cell `ci`, in the variable
`x = X 0`. -/
noncomputable def r2P (p : Prog) (c : Cert) (ci : Nat) : MvPolynomial (Fin 1) ℚ :=
  -(C (c.lo + c.hi) * hP (X 0) - hP (X 0) ^ 2) -
    (ruleA2_2G c.toQ (gram2G (X 0)) + sosPair c ci (X 0) - C 22 * gIdg c (X 0) +
      C c.lamW * ((C 24 + C 2 * X 0) * pW (X 0)))

/-- The affine map `z ↦ ((u − l)z + l + u)/2` of `[−1, 1]` onto the cell `[l, u]`. -/
noncomputable def affP (c : Cert) (ci : Nat) : MvPolynomial (Fin 1) ℚ :=
  C (((c.cells.getD (ci - 1) (0, 1)).2 - (c.cells.getD (ci - 1) (0, 1)).1) / 2) * X 0 +
    C (((c.cells.getD (ci - 1) (0, 1)).1 + (c.cells.getD (ci - 1) (0, 1)).2) / 2)

/-- The residual `r₂` on the cell `ci` in the coordinate `z` of the cell. -/
noncomputable def r2Z (p : Prog) (c : Cert) (ci : Nat) : MvPolynomial (Fin 1) ℚ :=
  bind₁ (fun _ => affP c ci) (r2P p c ci)

/-- The residual `r₃` on triples. -/
noncomputable def r3P (p : Prog) (c : Cert) : MvPolynomial (Fin 3) ℚ :=
  C 2 * (hP (X 0) * hP (X 1) + hP (X 0) * hP (X 2) + hP (X 1) * hP (X 2)) -
    (ruleA2_3G c.toQ (gram3G (X 0) (X 1) (X 2)) + sosFam p c 3 [X 0, X 1, X 2] +
      (gIdg c (X 0) + gIdg c (X 1) + gIdg c (X 2)) - C 21 * h3 c (X 0) (X 1) (X 2) +
      C 2 * C c.lamW * (X 0 * pW (X 1) + X 0 * pW (X 2) + X 1 * pW (X 0) + X 1 * pW (X 2) +
        X 2 * pW (X 0) + X 2 * pW (X 1)))

/-- The residual `r₄` on quadruples. -/
noncomputable def r4P (p : Prog) (c : Cert) : MvPolynomial (Fin 6) ℚ :=
  C 2 * (hP (X 0) * hP (X 5) + hP (X 1) * hP (X 4) + hP (X 2) * hP (X 3)) -
    (ruleA2_4G c.toQ (gram4G (X 0) (X 1) (X 2) (X 3) (X 4) (X 5)) +
      sosFam p c 4 [X 0, X 1, X 2, X 3, X 4, X 5] +
      (h3 c (X 0) (X 1) (X 3) + h3 c (X 0) (X 2) (X 4) + h3 c (X 1) (X 2) (X 5) +
          h3 c (X 3) (X 4) (X 5)) +
      C 2 * C c.lamW * (X 0 * pW (X 5) + X 5 * pW (X 0) + X 1 * pW (X 4) + X 4 * pW (X 1) +
        X 2 * pW (X 3) + X 3 * pW (X 2)))

/-- The sum of the absolute values of the coefficients of a polynomial. -/
noncomputable def l1 {σ : Type} (P : MvPolynomial σ ℚ) : ℚ := ∑ d ∈ P.support, |P.coeff d|

/-- The residual bound `ε̄_2`, the largest over the four cells. -/
noncomputable def eps2 (p : Prog) (c : Cert) : ℚ :=
  max (max (l1 (r2Z p c 1)) (l1 (r2Z p c 2))) (max (l1 (r2Z p c 3)) (l1 (r2Z p c 4)))
/-- The residual bound `ε̄_3`. -/
noncomputable def eps3 (p : Prog) (c : Cert) : ℚ := l1 (r3P p c)
/-- The residual bound `ε̄_4`. -/
noncomputable def eps4 (p : Prog) (c : Cert) : ℚ := l1 (r4P p c)

/-! ### Evaluation -/

lemma toQ_toReal (c : Cert) : c.toQ.toReal = c.toBlocks := by
  unfold QBlocks.toReal Cert.toQ Cert.toBlocks
  congr 1 <;> (funext; push_cast; rfl)

lemma aeval_hP {σ : Type} (x : σ → ℝ) (i : σ) : aeval x (hP (X i)) = hpoly (x i) := by
  unfold hP hpoly
  simp only [map_mul, map_pow, map_add, map_sub, aeval_X, aeval_C, map_one]
  norm_num [algebraMap_real]

section Eval

variable (p : Prog) (c : Cert) (e1 e2 e3 e4 : ℝ)

lemma ofId_real (q : ℚ) : Algebra.ofId ℚ ℝ q = (q : ℝ) := rfl

lemma eval_A1 :
    ((ruleA2_1G c.toQ (gram1G : Fin 1 → Fin 1 → ℚ) : ℚ) : ℝ) = (sliceSem p c e1 e2 e3 e4).A1 := by
  rw [← ofId_real, map_ruleA2_1G, map_gram1G, ruleA2_1G_real, gram1G_real, toQ_toReal]; rfl

lemma eval_S1 : ((sosFam p c 1 [(0 : ℚ)] : ℚ) : ℝ) = (sliceSem p c e1 e2 e3 e4).S1 := by
  have h := saHom_cast.map_sosFam p c 1 [(0 : ℚ)]
  simp only [List.map_cons, List.map_nil, Rat.cast_zero] at h
  rw [h]; rfl

lemma eval_r1 : ((r1Q p c : ℚ) : ℝ) = (sliceSem p c e1 e2 e3 e4).r1 := by
  unfold r1Q SliceCertSem.r1
  push_cast
  rw [eval_A1 p c e1 e2 e3 e4, eval_S1 p c e1 e2 e3 e4]

lemma eval_r2P (ci : Nat) (x : ℝ) : aeval (fun _ => x) (r2P p c ci) =
    -(((c.lo + c.hi : ℚ) : ℝ) * hpoly x - hpoly x ^ 2) -
      ((sliceSem p c e1 e2 e3 e4).A2 x + sosPair c ci x - 22 * gIdg c x +
        (c.lamW : ℝ) * ((24 + 2 * x) * pW x)) := by
  unfold r2P
  have hA := map_ruleA2_2G (aeval (fun _ : Fin 1 => x)) c.toQ (gram2G (X 0))
  rw [map_gram2G, aeval_X, ruleA2_2G_real, gram2G_real, toQ_toReal] at hA
  have hS := (saHom_aeval (fun _ : Fin 1 => x)).map_sosPair c ci (X 0)
  have hG := (saHom_aeval (fun _ : Fin 1 => x)).map_gIdg c (X 0)
  have hW := (saHom_aeval (fun _ : Fin 1 => x)).map_pW (X 0)
  simp only [aeval_X] at hS hG hW
  simp only [map_sub, map_add, map_mul, map_neg, map_pow, aeval_C, aeval_X, aeval_hP,
    hA, hS, hG, hW,
    algebraMap_real]
  simp only [sliceSem]
  push_cast
  ring

lemma eval_r3P (x : Fin 3 → ℝ) :
    aeval x (r3P p c) = (sliceSem p c e1 e2 e3 e4).r3 (x 0) (x 1) (x 2) := by
  unfold r3P SliceCertSem.r3
  have hA := map_ruleA2_3G (aeval x) c.toQ (gram3G (X 0) (X 1) (X 2))
  rw [map_gram3G, aeval_X, aeval_X, aeval_X, ruleA2_3G_real, gram3G_real, toQ_toReal] at hA
  have hS := (saHom_aeval x).map_sosFam p c 3 [X 0, X 1, X 2]
  have hG := fun i => (saHom_aeval x).map_gIdg c (X i)
  have hH := (saHom_aeval x).map_h3 c (X 0) (X 1) (X 2)
  have hW := fun i => (saHom_aeval x).map_pW (X i)
  simp only [aeval_X, List.map_cons, List.map_nil] at hS hG hH hW
  simp only [map_sub, map_add, map_mul, map_pow, aeval_C, aeval_X, aeval_hP, hA, hS, hG, hH, hW,
    algebraMap_real]
  simp only [sliceSem]
  push_cast
  ring

lemma eval_r4P (x : Fin 6 → ℝ) :
    aeval x (r4P p c) = (sliceSem p c e1 e2 e3 e4).r4 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  unfold r4P SliceCertSem.r4
  have hA := map_ruleA2_4G (aeval x) c.toQ (gram4G (X 0) (X 1) (X 2) (X 3) (X 4) (X 5))
  rw [map_gram4G] at hA
  simp only [aeval_X] at hA
  rw [ruleA2_4G_real, gram4G_real, toQ_toReal] at hA
  have hS := (saHom_aeval x).map_sosFam p c 4 [X 0, X 1, X 2, X 3, X 4, X 5]
  have hH := fun i j k => (saHom_aeval x).map_h3 c (X i) (X j) (X k)
  have hW := fun i => (saHom_aeval x).map_pW (X i)
  simp only [aeval_X, List.map_cons, List.map_nil] at hS hH hW
  simp only [map_sub, map_add, map_mul, map_pow, aeval_C, aeval_X, aeval_hP, hA, hS, hH, hW,
    algebraMap_real]
  simp only [sliceSem]
  push_cast
  ring

lemma eval_r2Z (ci : Nat) (z : ℝ) : aeval (fun _ => z) (r2Z p c ci) =
    aeval (fun _ =>
        ((((c.cells.getD (ci - 1) (0, 1)).2 - (c.cells.getD (ci - 1) (0, 1)).1 : ℚ) : ℝ) * z +
        (((c.cells.getD (ci - 1) (0, 1)).1 + (c.cells.getD (ci - 1) (0, 1)).2 : ℚ) : ℝ)) / 2)
      (r2P p c ci) := by
  unfold r2Z
  rw [aeval_bind₁]
  congr 2
  funext i
  unfold affP
  simp only [map_add, map_mul, aeval_C, aeval_X, algebraMap_real]
  push_cast
  ring

end Eval

end D4Packing.Capture.Files
