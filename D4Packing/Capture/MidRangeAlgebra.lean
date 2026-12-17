/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Capture.MidRangeFile
import D4Packing.Capture.RuleGeneric

/-!
# Evaluation and maps for the class B expression

The algebraic class B sum defined in `D4Packing.StatementDefs` agrees with `PhiB`
over `ℝ` and commutes with `ℚ`-algebra maps.
-/

open scoped RealInnerProductSpace
open Finset

namespace D4Packing.Capture.Files


/-- The image of a point under a map of the coordinates. -/
def XBG.map {R S : Type*} (f : R → S) (x : XBG R) : XBG S :=
    ⟨fun i => f (x.n i), fun i a => f (x.τ i a)⟩

/-- A real point as a point over `ℝ`. -/
def XB.toG (x : XB) : XBG ℝ := ⟨x.n, x.τ⟩

section Gen
variable {R : Type*} [CommRing R] [Algebra ℚ R]
local notation "q" => algebraMap ℚ R

end Gen

/-! ### On `ℝ` -/

section Real
variable (x : XB)

lemma wG_real (i : Fin 24) (k : Fin 4) : wG x.toG i k = (U i + eB x i) k := by
  simp only [wG, eB, U, FB, PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_sum,
    Finset.sum_apply, smul_eq_mul, algebraMap_real, XB.toG]
  push_cast; ring

lemma capBG_real (i j : Fin 24) : capBG x.toG i j = capB x i j := by
  unfold capBG capB; rw [inner_eq]; simp only [wG_real, algebraMap_real, CAP]; push_cast; ring

lemma tBG_real :
    tBG x.toG = tB x := by unfold tBG tB; simp only [algebraMap_real, XB.toG]; push_cast; ring

lemma bvalG_real (T0 T1 : ℚ) (f : BForm) : bvalG T0 T1 x.toG f = bval (T0 : ℝ) (T1 : ℝ) x f := by
  cases f <;> simp only [bvalG, bval, tBG_real, capBG_real, algebraMap_real]; push_cast; rfl

lemma xFreeG_real (v : Nat) : xFreeG x.toG v = xFree x v := by
  unfold xFreeG xFree
  split_ifs with h
  · rfl
  · rcases hf : freeTau[v - 24]? with _ | ⟨i, a⟩ <;> simp only []; rfl

lemma mBG_real (a : Nat) : mBG x.toG a = mB x a := by
  unfold mBG mB
  split_ifs
  · rfl
  · exact xFreeG_real x _
  · rcases hf : pairs2[a - 91]? with _ | ⟨v, w⟩ <;> simp only [xFreeG_real]

lemma gram91G_real (V : Nat → Nat → Int) : gram91G V x.toG = gram91 V x := by
  unfold gram91G gram91; simp only [algebraMap_real]; push_cast; rfl

lemma PhiG_real (T0 T1 : ℚ) (d : BFile) (β0 β1 β2 : ℝ) :
    PhiG T0 T1 d x.toG = PhiB (T0 : ℝ) (T1 : ℝ) (d.toBData β0 β1 β2) x := by
  unfold PhiG PhiB BFile.toBData SG gramsG wtsQ prodsQ
  simp only [algebraMap_real, mBG_real, gram91G_real, bvalG_real, capBG_real,
    List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, List.map_flatMap, List.map_map, Function.comp_def]
  push_cast
  rfl

lemma gV_real (i : Fin 24) : gV x.toG i = x.n i ^ 2 + 2 * x.n i + ∑ a, x.τ i a ^ 2 := by
  simp only [gV, algebraMap_real, XB.toG]; push_cast; ring

end Real

/-! ### Commuting with `ℚ`-algebra maps -/

section Nat
variable {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] (f : R →ₐ[ℚ] S)
variable (x : XBG R)

lemma map_wG (i k) :
    f (wG x i k) = wG (x.map f) i k := by simp [wG, map_sum, map_mul, map_add, XBG.map]
lemma map_capBG (i j) : f (capBG x i j) = capBG (x.map f) i j := by
  simp [capBG, map_sum, map_mul, map_sub, map_wG]
lemma map_tBG : f (tBG x) = tBG (x.map f) := by simp [tBG, map_sum, XBG.map]
lemma map_bvalG (T0 T1 : ℚ) (form : BForm) :
    f (bvalG T0 T1 x form) = bvalG T0 T1 (x.map f) form := by
  cases form <;> simp [bvalG, map_sub, map_mul, map_sum, map_tBG, map_capBG, apply_ite f]
lemma map_xFreeG (v : Nat) : f (xFreeG x v) = xFreeG (x.map f) v := by
  unfold xFreeG; split_ifs
  · rfl
  · split <;> simp_all [XBG.map]
lemma map_mBG (a : Nat) : f (mBG x a) = mBG (x.map f) a := by
  unfold mBG; split_ifs
  · simp
  · exact map_xFreeG f x _
  · split <;> simp [map_mul, map_xFreeG]
lemma map_yBG (v : Nat) : f (yBG x v) = yBG (x.map f) v := by
  unfold yBG; split_ifs
  · simp
  · exact map_xFreeG f x _
lemma map_gram91G (V : Nat → Nat → Int) : f (gram91G V x) = gram91G V (x.map f) := by
  simp [gram91G, map_sum, map_pow, map_mul, map_yBG]
lemma map_PhiG (T0 T1 : ℚ) (d : BFile) : f (PhiG T0 T1 d x) = PhiG T0 T1 d (x.map f) := by
  unfold PhiG SG gramsG
  simp only [map_add, map_mul, map_sum, map_pow, AlgHom.commutes, map_mBG,
    map_list_sum, List.map_map,
    Function.comp_def, map_bvalG, map_gram91G, map_capBG, List.map_cons, List.map_nil]
lemma map_gV (i : Fin 24) : f (gV x i) = gV (x.map f) i := by
  simp [gV, map_add, map_mul, map_pow, map_sum, XBG.map]

end Nat

end D4Packing.Capture.Files
