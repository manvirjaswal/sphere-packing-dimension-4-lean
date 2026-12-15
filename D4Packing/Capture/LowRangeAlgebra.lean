/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Capture.LowRangeFile
import D4Packing.Capture.RuleGeneric
import D4Packing.Capture.CoeffTests

/-!
# The class A quantity `γ − t + ŝG − Q` over any commutative `ℚ`-algebra

The functions of `LowRange.lean` (`Xv`, `utau`, `T`, `pairSum`, `fval`, `link`, `G`, `zval`, `Qd`)
for rational parameters and coefficients, over any commutative `ℚ`-algebra `R`. On `ℝ` they are the
real ones (`RG_real`), and they commute with `ℚ`-algebra maps (`map_RG`). With `R` a polynomial ring
this states the identity of a class A certificate as an identity of polynomials. The inner products
of roots and frame vectors are rational: `⟨f_{j,a}, u_k⟩ = fuQ`, `⟨f_{i,a}, f_{j,b}⟩ = ffQ`,
`⟨u_i, u_j⟩ = uuQ`.
-/

open scoped RealInnerProductSpace
open Finset

namespace D4Packing.Capture.Files

/-- The inner product `⟨f_{j,a}, u_k⟩`, a rational number. -/
def fuQ (j : Fin 24) (a : Fin 3) (k : Fin 24) : ℚ := ((∑ m, frI j a m * ckI k m : ℤ) : ℚ) / 4
/-- The inner product `⟨f_{i,a}, f_{j,b}⟩`, a rational number. -/
def ffQ (i : Fin 24) (a : Fin 3) (j : Fin 24) (b : Fin 3) : ℚ :=
    ((∑ m, frI i a m * frI j b m : ℤ) : ℚ) / 4
/-- The inner product `⟨u_i, u_j⟩`, a rational number. -/
def uuQ (i j : Fin 24) : ℚ := ((∑ m, ckI i m * ckI j m : ℤ) : ℚ) / 4

lemma F_U_q (j : Fin 24) (a : Fin 3) (k : Fin 24) : ⟪F j a, U k⟫ = (fuQ j a k : ℝ) := by
  rw [inner_eq]; simp only [F, U, PiLp.toLp_apply, fuQ]; push_cast; rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun m _ => by ring

lemma F_F_q (i : Fin 24) (a : Fin 3) (j : Fin 24) (b : Fin 3) :
    ⟪F i a, F j b⟫ = (ffQ i a j b : ℝ) := by
  rw [inner_eq]; simp only [F, PiLp.toLp_apply, ffQ]; push_cast; rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun m _ => by ring

lemma U_U_q (i j : Fin 24) : ⟪U i, U j⟫ = (uuQ i j : ℝ) := by
  rw [U_inner, uuQ]; push_cast; rfl

/-- A point `y = (1, c, α, X)` of the coordinates of the class A identities over `R`. -/
structure YG (R : Type*) where
  /-- The frame coordinates `c_{r,a}`. -/
  c : Fin 24 → Fin 3 → R
  /-- The squared displacements `α_r`. -/
  al : Fin 24 → R
  /-- The inner products `X_rs`, used for `r < s`. -/
  X : Fin 24 → Fin 24 → R

/-- The image of a point under a map of the coordinates. -/
def YG.map {R S : Type*} (f : R → S) (y : YG R) : YG S :=
    ⟨fun j a => f (y.c j a), fun r => f (y.al r), fun i j => f (y.X i j)⟩

/-- A real point as a point over `ℝ`. -/
def Y.toG (y : Y) : YG ℝ := ⟨y.c, y.al, y.X⟩

section Gen
variable {R : Type*} [CommRing R] [Algebra ℚ R]

local notation "q" => algebraMap ℚ R

/-- `Xv` over `R`. -/
def XvG (y : YG R) (i j : Fin 24) : R :=
    if i = j then y.al i else if i < j then y.X i j else y.X j i

/-- `utau` over `R`. -/
def utauG (y : YG R) (k j : Fin 24) : R := ∑ a, q (fuQ j a k) * y.c j a

/-- `T` over `R`. -/
def TG (y : YG R) : R := ∑ i, y.al i

/-- `pairSum` over `R`. -/
def pairSumG (y : YG R) : R :=
  ∑ i, if i < partnerT i then q (1 / 2) * y.al i + q (1 / 2) * y.al (partnerT i) +
      XvG y i (partnerT i) else 0

/-- `fval` over `R`. -/
def fvalG (P : RowPQ) (y : YG R) : FName → R
  | .cap i j => q (318 / 625 - 1 / 2) - utauG y i j - utauG y j i + q (1 / 4) * y.al i +
      q (1 / 4) * y.al j - XvG y i j
  | .defect j => q P.defect_max - q (1 / 2) * y.al j - q (1 / 2) * y.al (partnerT j) -
      XvG y j (partnerT j)
  | .amax j => y.al 0 - y.al j
  | .sum i j => y.al i + y.al j + q 2 * XvG y i j
  | .diff i j => y.al i + y.al j - q 2 * XvG y i j
  | .one => 1
  | .a_hi => q P.a_hi - y.al 0
  | .a_lo => y.al 0 - q P.a_lo
  | .t_lo => TG y - q P.t_lo
  | .t_hi => q (P.rho ^ 2) - TG y
  | .t24 => q 24 * y.al 0 - TG y
  | .sigma => q P.sigma_max - pairSumG y

/-- `link` over `R`. -/
def linkG (y : YG R) (i j : Fin 24) : R :=
  if i = j then y.al i - q (1 / 4) * y.al i ^ 2 - ∑ a, y.c i a ^ 2
  else XvG y i j - (∑ a, ∑ b, q (ffQ i a j b) * (y.c i a * y.c j b)) +
    q (1 / 2) * y.al j * utauG y j i + q (1 / 2) * y.al i * utauG y i j -
    q (uuQ i j / 4) * (y.al i * y.al j)

/-- `G` over `R`. -/
def GG (y : YG R) : R :=
  1 + ∑ r, ∑ a, y.c r a ^ 2 + ∑ r, y.al r ^ 2 + ∑ i, ∑ j, if i < j then y.X i j ^ 2 else 0

/-- `zval` over `R`, for a rational matrix `Z`. -/
def zvalG (y : YG R) (p : Fin 24 → Fin 24) (Z : Fin 24 → Fin 24 → ℚ) : R :=
  ∑ i, ∑ j, q (Z i j) * XvG y (p i) (p j)

/-- `Qd` over `R`, for rational parameters and coefficients. -/
def QdG (P : RowPQ) (D : RowDataQ) (y : YG R) : R :=
  (D.prods.map fun x => q x.2.2 * (fvalG P y x.1 * fvalG P y x.2.1)).sum +
  (D.zs.map fun z => fvalG P y z.1 * zvalG y z.2.1 z.2.2).sum +
  (D.cs.map fun w => q w.2.2 * (y.al w.1 * y.al w.2.1 - XvG y w.1 w.2.1 ^ 2)).sum +
  (D.links.map fun l => q l.2.2 * linkG y l.1 l.2.1).sum

/-- `γ − t + ŝG − Q`, which the identity of a class A certificate shows to be nonnegative at every
stationary point. -/
def RG (P : RowPQ) (D : RowDataQ) (y : YG R) : R := q P.gamma - TG y + q P.s * GG y - QdG P D y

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
