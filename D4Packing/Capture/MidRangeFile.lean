/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Capture.MidRangeFileDecode
import D4Packing.Capture.MidRange

/-!
# The check of a class B file

A class B certificate of the proof of Proposition 5.3 read from the literal text of its file, and
the data of `CheckB` built from it. The sum of squares `𝓠` is assembled from the decoded arrays: the
Gram part `mᵗFFᵗm / 4^{F_exp}`; the Gram terms `a·|V_aᵗy|² / 4^{Va_exp}` and
`b·|V_bᵗy|² / 4^{Vb_exp}` with `y = (1, x)` (a third array `V_c` must be empty); the weight terms
`Σ_{p,q} W_pq c_p c_q / 2^{W_exp}` over the 96 adjacent pairs; and the products
`z₀ba + z₁ac̄ + z₂bc̄` over `2^{z_exp}`. Here `x` is the 90 free coordinates (24 normal and 66
tangential) and `m = (1, x_v, x_v x_w)` the vector of reduced monomials of degree at most `2`.
-/

open Finset

namespace D4Packing.Capture.Files

/-- The free coordinate `x_v`: the normal coordinate `n_v` for `v < 24`, else the tangential
coordinate listed at `freeTau[v − 24]`. -/
def xFree (x : XB) (v : Nat) : ℝ :=
  if h : v < 24 then x.n ⟨v, h⟩ else
  match freeTau[v - 24]? with
  | some (i, a) => x.τ (Fin.ofNat 24 i) (Fin.ofNat 3 a)
  | none => 0

/-- The vector `m` of reduced monomials: `1`, the 90 `x_v`, then `x_v x_w` over the pairs
`pairs2`. -/
def mB (x : XB) (a : Nat) : ℝ :=
  if a = 0 then 1 else if a ≤ 90 then xFree x (a - 1) else
  match pairs2[a - 91]? with
  | some (v, w) => xFree x v * xFree x w
  | none => 0

/-- The vector `y = (1, x)`. -/
def yB (x : XB) (v : Nat) : ℝ := if v = 0 then 1 else xFree x (v - 1)

/-- The sum of squares `Σ_k (Σ_v V(v, k) y_v)²` for a `91 × 91` matrix. -/
def gram91 (V : Nat → Nat → Int) (x : XB) : ℝ :=
  ∑ k ∈ range 91, (∑ v ∈ range 91, (V v k : ℝ) * yB x v) ^ 2

/-- The data of `CheckB` from a decoded file, with the bounds `β₀, β₁, β₂` of the weighted row sums
in degrees `0, 1, 2`. -/
noncomputable def BFile.toBData (d : BFile) (β0 β1 β2 : ℝ) : BData where
  S x := (∑ k ∈ range 4162,
      (∑ a ∈ range 4162, (d.f a k : ℝ) * mB x a) ^ 2) * (pow2neg (2 * d.Fexp) : ℝ)
  grams := [(.a, fun x => gram91 d.va x * (pow2neg (2 * d.Vaexp) : ℝ)),
            (.b, fun x => gram91 d.vb x * (pow2neg (2 * d.Vbexp) : ℝ))]
  wts := (List.range 96).flatMap fun p => (List.range 96).map fun q =>
    let ep := edgesB.getD p (0, 0); let eq := edgesB.getD q (0, 0)
    (Fin.ofNat 24 ep.1, Fin.ofNat 24 ep.2, Fin.ofNat 24 eq.1, Fin.ofNat 24 eq.2,
      (d.w p q : ℝ) * (pow2neg d.Wexp : ℝ))
  prods := [(.b, .a, (d.zz 0 : ℝ) * (pow2neg d.zexp : ℝ)),
            (.a, .cbar, (d.zz 1 : ℝ) * (pow2neg d.zexp : ℝ)),
            (.b, .cbar, (d.zz 2 : ℝ) * (pow2neg d.zexp : ℝ))]
  nu := d.nu
  β0 := β0
  β1 := β1
  β2 := β2

end D4Packing.Capture.Files
