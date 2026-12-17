/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Capture.LowRangeFile
import D4Packing.Capture.RuleGeneric
import D4Packing.Capture.CoeffTests

/-!
# Evaluation and maps for the class A expression

On `ℝ` the algebraic functions defined in `D4Packing.StatementDefs` agree with the
real expressions of Proposition 5.3. They commute with `ℚ`-algebra maps.
-/

open scoped RealInnerProductSpace
open Finset

namespace D4Packing.Capture.Files


lemma F_U_q (j : Fin 24) (a : Fin 3) (k : Fin 24) : ⟪F j a, U k⟫ = (fuQ j a k : ℝ) := by
  rw [inner_eq]; simp only [F, U, PiLp.toLp_apply, fuQ]; push_cast; rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun m _ => by ring

lemma F_F_q (i : Fin 24) (a : Fin 3) (j : Fin 24) (b : Fin 3) :
    ⟪F i a, F j b⟫ = (ffQ i a j b : ℝ) := by
  rw [inner_eq]; simp only [F, PiLp.toLp_apply, ffQ]; push_cast; rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun m _ => by ring

lemma U_U_q (i j : Fin 24) : ⟪U i, U j⟫ = (uuQ i j : ℝ) := by
  rw [U_inner, uuQ]; push_cast; rfl


/-- The image of a point under a map of the coordinates. -/
def YG.map {R S : Type*} (f : R → S) (y : YG R) : YG S :=
    ⟨fun j a => f (y.c j a), fun r => f (y.al r), fun i j => f (y.X i j)⟩

/-- A real point as a point over `ℝ`. -/
def Y.toG (y : Y) : YG ℝ := ⟨y.c, y.al, y.X⟩

section Gen
variable {R : Type*} [CommRing R] [Algebra ℚ R]

local notation "q" => algebraMap ℚ R

end Gen

/-! ### On `ℝ` -/

section Real

variable (P : RowPQ) (D : RowDataQ) (y : Y)

lemma XvG_real (i j : Fin 24) : XvG y.toG i j = Xv y i j := rfl

lemma utauG_real (k j : Fin 24) : utauG y.toG k j = utau y k j := by
  unfold utauG utau; simp only [algebraMap_real, F_U_q]; rfl

lemma TG_real : TG y.toG = T y := rfl

lemma pairSumG_real : pairSumG y.toG = pairSum y := by
  unfold pairSumG pairSum
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · simp only [algebraMap_real, XvG_real]; push_cast; simp only [Y.toG]; ring
  · rfl

lemma fvalG_real (n : FName) : fvalG P y.toG n = fval P.toReal y n := by
  cases n <;>
  simp only [fvalG, fval, algebraMap_real, utauG_real, XvG_real, TG_real, pairSumG_real,
      RowPQ.toReal, CAP] <;>
  push_cast <;> simp only [Y.toG] <;> ring

lemma linkG_real (i j : Fin 24) : linkG y.toG i j = link y i j := by
  unfold linkG link
  split_ifs
  · simp only [algebraMap_real, Y.toG]; push_cast; ring
  · rw [utauG_real, utauG_real, XvG_real]
    simp only [algebraMap_real, F_F_q, U_U_q, Y.toG]; push_cast; ring

lemma GG_real : GG y.toG = G y := rfl

lemma zvalG_real (p : Fin 24 → Fin 24) (Z : Fin 24 → Fin 24 → ℚ) :
    zvalG y.toG p Z = zval y p (fun i j => (Z i j : ℝ)) := by
  unfold zvalG zval; simp only [algebraMap_real, XvG_real]

lemma QdG_real : QdG P D y.toG = Qd P.toReal D.toReal y := by
  unfold QdG Qd RowDataQ.toReal
  simp only [List.map_map, Function.comp_def, algebraMap_real, fvalG_real, zvalG_real,
      linkG_real, XvG_real]
  rfl

lemma RG_real :
    RG P D y.toG = P.toReal.gamma - T y + P.toReal.s * G y - Qd P.toReal D.toReal y := by
  unfold RG; rw [QdG_real, TG_real, GG_real]; simp only [algebraMap_real, RowPQ.toReal]

end Real

/-! ### Commuting with `ℚ`-algebra maps -/

section Nat
variable {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] (f : R →ₐ[ℚ] S)
variable (P : RowPQ) (D : RowDataQ) (y : YG R)

lemma map_XvG (i j : Fin 24) : f (XvG y i j) = XvG (y.map f) i j := by
  unfold XvG; split_ifs <;> rfl

lemma map_utauG (k j : Fin 24) : f (utauG y k j) = utauG (y.map f) k j := by
  unfold utauG; simp [map_sum, map_mul, AlgHom.commutes, YG.map]

lemma map_TG : f (TG y) = TG (y.map f) := by unfold TG; simp [map_sum, YG.map]

lemma map_pairSumG : f (pairSumG y) = pairSumG (y.map f) := by
  unfold pairSumG; rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · simp [map_add, map_mul, AlgHom.commutes, map_XvG, YG.map]
  · simp

lemma map_fvalG (n : FName) : f (fvalG P y n) = fvalG P (y.map f) n := by
  cases n <;> simp [fvalG, map_sub, map_add, map_mul, map_pow, AlgHom.commutes, map_utauG, map_XvG,
    map_TG, map_pairSumG, YG.map]

lemma map_linkG (i j : Fin 24) : f (linkG y i j) = linkG (y.map f) i j := by
  unfold linkG; split_ifs <;>
  simp [map_sub, map_add, map_mul, map_pow, map_sum, AlgHom.commutes, map_utauG, map_XvG, YG.map]

lemma map_GG : f (GG y) = GG (y.map f) := by
  unfold GG
  simp only [map_add, map_one, map_sum, map_pow, YG.map]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

lemma map_zvalG (p : Fin 24 → Fin 24) (Z : Fin 24 → Fin 24 → ℚ) :
    f (zvalG y p Z) = zvalG (y.map f) p Z := by
  unfold zvalG; simp [map_sum, map_mul, AlgHom.commutes, map_XvG]

lemma map_QdG : f (QdG P D y) = QdG P D (y.map f) := by
  unfold QdG
  simp only [map_add, map_list_sum, List.map_map, Function.comp_def, map_mul,
    AlgHom.commutes, map_fvalG,
    map_zvalG, map_sub, map_pow, map_XvG, map_linkG]
  rfl

lemma map_RG : f (RG P D y) = RG P D (y.map f) := by
  unfold RG; simp only [map_add, map_sub, map_mul, AlgHom.commutes, map_TG, map_GG, map_QdG]

end Nat

end D4Packing.Capture.Files
