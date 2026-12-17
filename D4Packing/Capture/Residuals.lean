/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Capture.Naturality
import D4Packing.Capture.RuleGeneric
import D4Packing.Capture.CoeffTests

/-!
# Evaluation of the residual polynomials of a level-two certificate

Evaluating the rational residual polynomials defined in `D4Packing.StatementDefs`
gives the real residuals of the identities in Proposition 5.7.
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


/-- The residual `r₁`, a rational number. -/
def r1Q (p : Prog) (c : Cert) : ℚ :=
    -(ruleA2_1G c.toQ (gram1G : Fin 1 → Fin 1 → ℚ) + sosFam p c 1 [(0 : ℚ)])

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
  simp only [map_sub, map_add, map_mul, aeval_C, aeval_X, aeval_hP, hA, hS, hG, hH, hW,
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
  simp only [map_sub, map_add, map_mul, aeval_C, aeval_X, aeval_hP, hA, hS, hH, hW,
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
