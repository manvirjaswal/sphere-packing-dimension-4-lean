/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Capture.MidRangeFile
import D4Packing.Capture.RuleGeneric

/-!
# The class B sum `𝓠` over any commutative `ℚ`-algebra

The sum `𝓠` of a class B certificate (as `BFile.toBData` assembles it from its file) for the decoded
data, over any commutative `ℚ`-algebra `R`. On `ℝ` it is `PhiB` (`PhiG_real`), and it commutes with
`ℚ`-algebra maps (`map_PhiG`); with `R` a polynomial ring this states the identity of a class B
certificate as an identity of polynomials.
-/

open scoped RealInnerProductSpace
open Finset

namespace D4Packing.Capture.Files

/-- A point of the class B coordinates over `R`. -/
structure XBG (R : Type*) where
  /-- The normal coordinates `n_i`. -/
  n : Fin 24 → R
  /-- The tangential coordinates `τ_{i,a}`. -/
  τ : Fin 24 → Fin 3 → R

/-- The image of a point under a map of the coordinates. -/
def XBG.map {R S : Type*} (f : R → S) (x : XBG R) : XBG S :=
    ⟨fun i => f (x.n i), fun i a => f (x.τ i a)⟩

/-- A real point as a point over `ℝ`. -/
def XB.toG (x : XB) : XBG ℝ := ⟨x.n, x.τ⟩

section Gen
variable {R : Type*} [CommRing R] [Algebra ℚ R]
local notation "q" => algebraMap ℚ R

/-- The coordinates of `w_i = u_i + e_i`. -/
def wG (x : XBG R) (i : Fin 24) (k : Fin 4) : R :=
  q ((ckI i k : ℚ) / 2) + x.n i * q ((ckI i k : ℚ) / 2) + ∑ a, x.τ i a * q ((frIB i a k : ℚ) / 2)

/-- `capB` over `R`. -/
def capBG (x : XBG R) (i j : Fin 24) : R := q (318 / 625) - ∑ k, wG x i k * wG x j k

/-- `tB` over `R`. -/
def tBG (x : XBG R) : R := q (-2) * ∑ i, x.n i

/-- `bval` over `R`. -/
def bvalG (T0 T1 : ℚ) (x : XBG R) : BForm → R
  | .a => tBG x - q T0
  | .b => q T1 - tBG x
  | .cbar => q (1 / 96) * ∑ i, ∑ j, if i < j ∧ Adj i j then capBG x i j else 0
  | .cap i j => capBG x i j

/-- `xFree` over `R`. -/
def xFreeG (x : XBG R) (v : Nat) : R :=
  if h : v < 24 then x.n ⟨v, h⟩ else
  match freeTau[v - 24]? with
  | some (i, a) => x.τ (Fin.ofNat 24 i) (Fin.ofNat 3 a)
  | none => 0

/-- `mB` over `R`. -/
def mBG (x : XBG R) (a : Nat) : R :=
  if a = 0 then 1 else if a ≤ 90 then xFreeG x (a - 1) else
  match pairs2[a - 91]? with
  | some (v, w) => xFreeG x v * xFreeG x w
  | none => 0

/-- `yB` over `R`. -/
def yBG (x : XBG R) (v : Nat) : R := if v = 0 then 1 else xFreeG x (v - 1)

/-- `gram91` over `R`. -/
def gram91G (V : Nat → Nat → Int) (x : XBG R) : R :=
  ∑ k ∈ range 91, (∑ v ∈ range 91, q (V v k : ℚ) * yBG x v) ^ 2

/-- The weight terms of the file, rational. -/
def wtsQ (d : BFile) : List (Fin 24 × Fin 24 × Fin 24 × Fin 24 × ℚ) :=
  (List.range 96).flatMap fun p => (List.range 96).map fun r =>
    let ep := edgesB.getD p (0, 0); let eq := edgesB.getD r (0, 0)
    (Fin.ofNat 24 ep.1, Fin.ofNat 24 ep.2, Fin.ofNat 24 eq.1, Fin.ofNat 24 eq.2,
        (d.w p r : ℚ) * pow2neg d.Wexp)

/-- The products of two forms in the file, rational. -/
def prodsQ (d : BFile) : List (BForm × BForm × ℚ) :=
  [(.b, .a, (d.zz 0 : ℚ) * pow2neg d.zexp), (.a, .cbar, (d.zz 1 : ℚ) * pow2neg d.zexp),
    (.b, .cbar, (d.zz 2 : ℚ) * pow2neg d.zexp)]

/-- The sum of squares `mᵗFFᵗm / 4^{F_exp}` over `R`. -/
def SG (d : BFile) (x : XBG R) : R :=
  (∑ k ∈ range 4162, (∑ a ∈ range 4162, q (d.f a k : ℚ) * mBG x a) ^ 2) * q (pow2neg (2 * d.Fexp))

/-- The Gram terms over `R`, each with the form that multiplies it. -/
def gramsG (d : BFile) (x : XBG R) : List (BForm × R) :=
  [(.a, gram91G d.va x * q (pow2neg (2 * d.Vaexp))),
      (.b, gram91G d.vb x * q (pow2neg (2 * d.Vbexp)))]

/-- The sum `𝓠` of the certificate over `R`. -/
def PhiG (T0 T1 : ℚ) (d : BFile) (x : XBG R) : R :=
  SG d x + ((gramsG d x).map fun g => bvalG T0 T1 x g.1 * g.2).sum +
  ((wtsQ d).map fun w => q w.2.2.2.2 * (capBG x w.1 w.2.1 * capBG x w.2.2.1 w.2.2.2.1)).sum +
  ((prodsQ d).map fun p => q p.2.2 * (bvalG T0 T1 x p.1 * bvalG T0 T1 x p.2.1)).sum

/-- The polynomials `n_i² + 2n_i + |τ_i|²` of the variety `V`. -/
def gV (x : XBG R) (i : Fin 24) : R := x.n i ^ 2 + q 2 * x.n i + ∑ a, x.τ i a ^ 2

end Gen

/-! ### On `ℝ` -/

section Real
variable (x : XB)

lemma wG_real (i : Fin 24) (k : Fin 4) : wG x.toG i k = (U i + eB x i) k := by
  simp only [wG, eB, U, FB, PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_sum,
    Finset.sum_apply, smul_eq_mul,
    PiLp.toLp_apply, algebraMap_real, XB.toG]
  push_cast; ring

lemma capBG_real (i j : Fin 24) : capBG x.toG i j = capB x i j := by
  unfold capBG capB; rw [inner_eq]; simp only [wG_real, algebraMap_real, CAP]; push_cast; ring

lemma tBG_real :
    tBG x.toG = tB x := by unfold tBG tB; simp only [algebraMap_real, XB.toG]; push_cast; ring

lemma bvalG_real (T0 T1 : ℚ) (f : BForm) : bvalG T0 T1 x.toG f = bval (T0 : ℝ) (T1 : ℝ) x f := by
  cases f <;> simp only [bvalG, bval, tBG_real, capBG_real, algebraMap_real] <;> push_cast <;> rfl

lemma xFreeG_real (v : Nat) : xFreeG x.toG v = xFree x v := by
  unfold xFreeG xFree
  split_ifs with h
  · rfl
  · rcases hf : freeTau[v - 24]? with _ | ⟨i, a⟩ <;> simp only [hf] <;> rfl

lemma mBG_real (a : Nat) : mBG x.toG a = mB x a := by
  unfold mBG mB
  split_ifs
  · rfl
  · exact xFreeG_real x _
  · rcases hf : pairs2[a - 91]? with _ | ⟨v, w⟩ <;> simp only [hf, xFreeG_real] <;> rfl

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
lemma map_bvalG (T0 T1 : ℚ) (b : BForm) : f (bvalG T0 T1 x b) = bvalG T0 T1 (x.map f) b := by
  cases b <;> simp [bvalG, map_sub, map_mul, map_sum, map_tBG, map_capBG, apply_ite f]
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
