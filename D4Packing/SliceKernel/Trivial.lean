/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.SliceKernel.Model
import D4Packing.SliceKernel.ZonalMatrixFacts

/-!
# The block of the trivial representation

At the signature `λ = (0, 0)` the zonal matrix is the product of two scalar functions (`Z_trivial`),
the vector `ψ(J)` of the proof of Proposition 5.7 (Section D.6): its entry at `(0,0,0)` is `1` if
`J = ∅`, at `(1,0,0)` it is `1` if `|J| = 1`, at `(2,j,0)` it is `⟨x,y⟩^j` if `J = {x,y}`, and its
other entries vanish. At the empty set it is normalized to `1` (`Z_empty`).
-/

namespace D4Packing.SliceKernel
open Finset MvPolynomial

noncomputable section

/-- The scalar equivariant functions of the trivial representation, the entries of `ψ(J)`. -/
def psi0 (t : Tup) : Sub2 → ℝ
  | .empty => if t.i = 0 then 1 else 0
  | .single _ => if t.i = 1 then 1 else 0
  | .pair x y => if t.i = 2 then dot x y ^ t.j else 0

theorem psi_trivial (t : Tup) (hk : t.k = 0) (J : Sub2) :
    psi 0 0 t J = C ((psi0 t J : ℝ) : ℂ) := by
  cases J with
  | empty => by_cases h : t.i = 0 <;> simp [psi, psi0, h]
  | single x => by_cases h : t.i = 1 <;> simp [psi, psi0, h, gen, hk]
  | pair x y => by_cases h : t.i = 2 <;> simp [psi, psi0, h, gen, hk]

theorem hermRe_const (c c' : ℝ) : hermRe 0 0 (C (c : ℂ)) (C (c' : ℂ)) = c * c' / 2 := by
  simp [hermRe, wt, mon]
  ring

theorem psi0_kap (t : Tup) (J : Sub2) : psi0 t J.kap = psi0 t J := by
  cases J <;> simp [psi0, Sub2.kap, dot_kap]

/-- The trivial block: for tuples with `k = 0` (all the admissible ones at `λ = (0,0)`),
`Z_{(0,0)}(J, J')_{t,t'} = ψ_t(J) ψ_{t'}(J')`. -/
theorem Z_trivial (t t' : Tup) (hk : t.k = 0) (hk' : t'.k = 0) (J J' : Sub2) :
    Z 0 0 t t' J J' = psi0 t J * psi0 t' J' := by
  have hZ : Z 0 0 t t' J J' = hermRe 0 0 (psi 0 0 t J) (psi 0 0 t' J')
      + hermRe 0 0 (psi 0 0 t J.kap) (psi 0 0 t' J'.kap) := rfl
  rw [hZ, psi_trivial t hk, psi_trivial t' hk', psi_trivial t hk, psi_trivial t' hk', psi0_kap,
    psi0_kap, hermRe_const]
  ring

/-- The normalization at the tuple `(0,0,0)`, that of the Haar measure of total mass `1`. -/
theorem Z_empty : Z 0 0 ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ .empty .empty = 1 := by
  rw [Z_trivial _ _ rfl rfl]
  simp [psi0]

end

end D4Packing.SliceKernel
