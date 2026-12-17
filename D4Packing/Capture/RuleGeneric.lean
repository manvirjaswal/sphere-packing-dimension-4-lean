/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.SliceKernel.Certificates.Rule
import D4Packing.Capture.Decode

/-!
# Evaluation and maps for the level-two kernel

The polynomial assembly over a commutative `ℚ`-algebra is in
`D4Packing.StatementDefs`. Over `ℝ` it gives the assembly in `D4Packing.SliceKernel`,
and it commutes with `ℚ`-algebra maps.
-/

open D4Packing.SlicePolynomials D4Packing.SliceKernel

namespace D4Packing.Capture.Files

/-- The numbers of a certificate as reals, `CertBlocks`. -/
noncomputable def QBlocks.toReal (D : QBlocks) : CertBlocks where
  blk l r c := (D.blk l r c : ℝ)
  Dh i j := (D.Dh i j : ℝ)
  b t := (D.b t : ℝ)

/-! ### On `ℝ`: the definitions of `D4Packing.SliceKernel` -/

lemma algebraMap_real (q : ℚ) : algebraMap ℚ ℝ q = (q : ℝ) := rfl

lemma pFileG_real (l1 l2 k1 k2 : ℕ) (σ ν : Fin 4 → ℝ) :
    pFileG l1 l2 k1 k2 σ ν = pFile l1 l2 k1 k2 σ ν := by
  unfold pFileG pFile
  congr 1

lemma zRuleG_real (l1 l2 w1 w2 : ℕ) (u : Fin 6 → ℝ) :
    zRuleG l1 l2 w1 w2 u = zRule l1 l2 w1 w2 u := by
  unfold zRuleG zRule
  split_ifs <;> exact pFileG_real _ _ _ _ _ _

lemma uRuleG_real {k : ℕ} (g : Fin k → Fin k → ℝ) (J1 J2 : LS k) :
    uRuleG g J1 J2 = uRule g J1 J2 := by
  cases J1 <;> cases J2 <;> rfl

lemma ruleEntryG_real {k : ℕ} (g : Fin k → Fin k → ℝ) (l1 l2 : ℕ) (t t' : Tup) (J1 J2 : LS k) :
    ruleEntryG g l1 l2 t t' J1 J2 = ruleEntry g l1 l2 t t' J1 J2 := by
  unfold ruleEntryG ruleEntry
  rw [uRuleG_real, zRuleG_real]

lemma replBlockQ_real (Dh : Fin 10 → Fin 10 → ℚ) (b : Fin 11 → ℚ) (t t' : Fin 11) :
    ((replBlockQ 24 Dh b t t' : ℚ) : ℝ) = replBlock 24 (fun i j => (Dh i j : ℝ))
    (fun t => (b t : ℝ)) t t' := by
  unfold replBlockQ replBlock
  have hp : ((padDQ Dh t t' : ℚ) : ℝ) = padD (fun i j => (Dh i j : ℝ)) t t' := by
    unfold padDQ padD
    refine Fin.cases ?_ (fun i => ?_) t
    · simp
    · refine Fin.cases ?_ (fun j => ?_) t' <;> simp
  have hv : ∀ s, ((vNQ 24 s : ℚ) : ℝ) = vN 24 s := by
    intro s; unfold vNQ vN; split_ifs <;> simp
  push_cast
  rw [hp, hv, hv]

lemma ruleKG_real (D : QBlocks) {k : ℕ} (g : Fin k → Fin k → ℝ) (J1 J2 : LS k) :
    ruleKG D g J1 J2 = ruleK D.toReal g J1 J2 := by
  unfold ruleKG ruleK
  simp only [algebraMap_real, ruleEntryG_real, replBlockQ_real]
  rfl

lemma ruleA2_1G_real (D : QBlocks) (g : Fin 1 → Fin 1 → ℝ) :
    ruleA2_1G D g = ruleA2_1 D.toReal g := by
  simp only [ruleA2_1G, ruleA2_1, ruleKG_real]
lemma ruleA2_2G_real (D : QBlocks) (g : Fin 2 → Fin 2 → ℝ) :
    ruleA2_2G D g = ruleA2_2 D.toReal g := by
  simp only [ruleA2_2G, ruleA2_2, ruleKG_real]
lemma ruleA2_3G_real (D : QBlocks) (g : Fin 3 → Fin 3 → ℝ) :
    ruleA2_3G D g = ruleA2_3 D.toReal g := by
  simp only [ruleA2_3G, ruleA2_3, ruleKG_real]
lemma ruleA2_4G_real (D : QBlocks) (g : Fin 4 → Fin 4 → ℝ) :
    ruleA2_4G D g = ruleA2_4 D.toReal g := by
  simp only [ruleA2_4G, ruleA2_4, ruleKG_real]

lemma gram1G_real : (gram1G : Fin 1 → Fin 1 → ℝ) = gram1 := rfl
lemma gram2G_real (x : ℝ) : gram2G x = gram2 x := by
  funext i j; fin_cases i <;> fin_cases j <;> rfl
lemma gram3G_real (x1 x2 x3 : ℝ) : gram3G x1 x2 x3 = gram3 x1 x2 x3 := by
  funext i j; fin_cases i <;> fin_cases j <;> rfl
lemma gram4G_real (x1 x2 x3 x4 x5 x6 : ℝ) : gram4G x1 x2 x3 x4 x5 x6 = gram4 x1 x2 x3 x4 x5 x6 := by
  funext i j; fin_cases i <;> fin_cases j <;> rfl

/-! ### Commuting with `ℚ`-algebra maps -/

section Nat

variable {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] (φ : R →ₐ[ℚ] S)

lemma map_pFileG (l1 l2 k1 k2 : ℕ) (σ ν : Fin 4 → R) :
    φ (pFileG l1 l2 k1 k2 σ ν) = pFileG l1 l2 k1 k2 (fun i => φ (σ i)) (fun i => φ (ν i)) := by
  unfold pFileG
  rw [map_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun m _ => ?_
  simp [ruleMonoG, map_mul, map_pow, AlgHom.commutes]

lemma map_sigUG (u : Fin 6 → R) : (fun i => φ (sigUG u i)) = sigUG (fun i => φ (u i)) := by
  funext i; fin_cases i <;> simp [sigUG]

lemma map_piUG (u : Fin 6 → R) : (fun i => φ (piUG u i)) = piUG (fun i => φ (u i)) := by
  funext i; fin_cases i <;> simp [piUG, map_ofNat]

lemma map_swapUG (u : Fin 6 → R) : (fun i => φ (swapUG u i)) = swapUG (fun i => φ (u i)) := by
  funext i; fin_cases i <;> simp [swapUG]

lemma map_zRuleG (l1 l2 w1 w2 : ℕ) (u : Fin 6 → R) :
    φ (zRuleG l1 l2 w1 w2 u) = zRuleG l1 l2 w1 w2 (fun i => φ (u i)) := by
  unfold zRuleG
  split_ifs
  · rw [map_pFileG, map_sigUG, map_piUG]
  · rw [map_pFileG, map_sigUG, map_piUG, map_swapUG]

lemma map_uRuleG {k : ℕ} (g : Fin k → Fin k → R) (J1 J2 : LS k) :
    (fun i => φ (uRuleG g J1 J2 i)) = uRuleG (fun a b => φ (g a b)) J1 J2 := by
  funext i
  cases J1 <;> cases J2 <;> fin_cases i <;> simp [uRuleG]

lemma map_ruleEntryG {k : ℕ} (g : Fin k → Fin k → R) (l1 l2 : ℕ) (t t' : Tup) (J1 J2 : LS k) :
    φ (ruleEntryG g l1 l2 t t' J1 J2) = ruleEntryG (fun a b => φ (g a b)) l1 l2 t t' J1 J2 := by
  unfold ruleEntryG
  split_ifs
  · rw [map_mul, map_mul, map_pow, map_pow, map_zRuleG, map_uRuleG]
    have h0 := congrFun (map_uRuleG φ g J1 J2) 0
    have h1 := congrFun (map_uRuleG φ g J1 J2) 1
    rw [h0, h1]
  · exact map_zero φ

lemma map_ruleKG (D : QBlocks) {k : ℕ} (g : Fin k → Fin k → R) (J1 J2 : LS k) :
    φ (ruleKG D g J1 J2) = ruleKG D (fun a b => φ (g a b)) J1 J2 := by
  unfold ruleKG
  simp only [map_add, map_sum, map_mul, AlgHom.commutes, map_ruleEntryG]

lemma map_ruleA2_1G (D : QBlocks) (g : Fin 1 → Fin 1 → R) :
    φ (ruleA2_1G D g) = ruleA2_1G D (fun a b => φ (g a b)) := by
  simp only [ruleA2_1G, map_add, map_mul, map_ofNat, map_ruleKG]
lemma map_ruleA2_2G (D : QBlocks) (g : Fin 2 → Fin 2 → R) :
    φ (ruleA2_2G D g) = ruleA2_2G D (fun a b => φ (g a b)) := by
  simp only [ruleA2_2G, map_add, map_mul, map_ofNat, map_ruleKG]
lemma map_ruleA2_3G (D : QBlocks) (g : Fin 3 → Fin 3 → R) :
    φ (ruleA2_3G D g) = ruleA2_3G D (fun a b => φ (g a b)) := by
  simp only [ruleA2_3G, map_add, map_mul, map_ofNat, map_ruleKG]
lemma map_ruleA2_4G (D : QBlocks) (g : Fin 4 → Fin 4 → R) :
    φ (ruleA2_4G D g) = ruleA2_4G D (fun a b => φ (g a b)) := by
  simp only [ruleA2_4G, map_add, map_mul, map_ofNat, map_ruleKG]

lemma map_gram1G : (fun a b => φ ((gram1G : Fin 1 → Fin 1 → R) a b)) = gram1G := by
  funext a b; simp [gram1G]
lemma map_gram2G (x : R) : (fun a b => φ (gram2G x a b)) = gram2G (φ x) := by
  funext a b; fin_cases a <;> fin_cases b <;> simp [gram2G]
lemma map_gram3G (x1 x2 x3 : R) :
    (fun a b => φ (gram3G x1 x2 x3 a b)) = gram3G (φ x1) (φ x2) (φ x3) := by
  funext a b; fin_cases a <;> fin_cases b <;> simp [gram3G]
lemma map_gram4G (x1 x2 x3 x4 x5 x6 : R) :
    (fun a b => φ (gram4G x1 x2 x3 x4 x5 x6 a b)) = gram4G (φ x1) (φ x2) (φ x3) (φ x4)
    (φ x5) (φ x6) := by
  funext a b; fin_cases a <;> fin_cases b <;> simp [gram4G]

end Nat

/-! ### From a decoded certificate -/


end D4Packing.Capture.Files
