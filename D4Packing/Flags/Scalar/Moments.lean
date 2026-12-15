/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.Tri

/-!
# The moments of `z` under `𝔼`

For `z = α + βu² + γv²` and `𝔼` the uniform probability on the triangle `0 ≤ v ≤ u ≤ 1`,
`𝔼 zⁿ = Σ_c Σ_b C(n,c) C(n−c,b) α^(n−c−b) β^b γ^c · 2/((2c+1)(2b+2c+2))`. Used for (2.6) and (2.7),
where `z = T₃(1−u²) + T₄(u²−v²) + T₅v²` as in Appendix A.
-/

namespace D4Packing.Scalar

open D4Packing.CellBounds Finset D4Packing.PackingBounds

theorem Etri_sum {ι : Type} (s : Finset ι) (f : ι → ℝ → ℝ → ℝ)
    (hf : ∀ i, Continuous (Function.uncurry (f i))) :
    Etri (fun u v => ∑ i ∈ s, f i u v) = ∑ i ∈ s, Etri (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Etri_const 0
  | insert a s ha ih =>
    simp only [sum_insert ha]
    have hs : Continuous (Function.uncurry fun u v => ∑ i ∈ s, f i u v) :=
      (continuous_finsetSum s (fun i _ => hf i)).congr (fun p => rfl)
    rw [Etri_add (hf a) hs, ih]

/-- The moment `𝔼 u^(2b) v^(2c) = 2/((2c+1)(2b+2c+2))`. -/
noncomputable def momR (b c : ℕ) : ℝ := 2 / ((2 * (c : ℝ) + 1) * (2 * (b : ℝ) + 2 * (c : ℝ) + 2))

/-- The value of `𝔼 (α + βu² + γv²)ⁿ`, expanded by the binomial formula into moments. -/
noncomputable def EzR (n : ℕ) (α β γ : ℝ) : ℝ :=
  ∑ c ∈ range (n + 1), ∑ b ∈ range (n - c + 1),
    ((n.choose c : ℝ) * ((n - c).choose b : ℝ) * α ^ (n - c - b) * β ^ b * γ ^ c) * momR b c

theorem Etri_zpow (α β γ : ℝ) (n : ℕ) :
    Etri (fun u v => (α + β * u ^ 2 + γ * v ^ 2) ^ n) = EzR n α β γ := by
  have key : ∀ u v : ℝ, (α + β * u ^ 2 + γ * v ^ 2) ^ n =
      ∑ c ∈ range (n + 1), ∑ b ∈ range (n - c + 1),
        ((n.choose c : ℝ) * ((n - c).choose b : ℝ) * α ^ (n - c - b) * β ^ b * γ ^ c) * (u ^
            (2 * b) * v ^ (2 * c)) := by
    intro u v
    rw [show α + β * u ^ 2 + γ * v ^ 2 = γ * v ^ 2 + (β * u ^ 2 + α) by ring, add_pow]
    apply sum_congr rfl
    intro c _
    rw [add_pow, mul_sum, sum_mul]
    apply sum_congr rfl
    intro b _
    rw [pow_mul, pow_mul]
    ring
  simp_rw [key]
  have hc : ∀ (c b : ℕ) (k : ℝ), Continuous (Function.uncurry fun u v : ℝ =>
      k * (u ^ (2 * b) * v ^ (2 * c))) :=
    fun c b k => by unfold Function.uncurry; fun_prop
  rw [Etri_sum _ _ (fun c => (continuous_finsetSum _ (fun b _ => hc c b _)).congr (fun p => rfl))]
  unfold EzR
  apply sum_congr rfl
  intro c _
  rw [Etri_sum _ _ (fun b => hc c b _)]
  apply sum_congr rfl
  intro b _
  rw [Etri_smul, Etri_mono_pow]
  unfold momR
  push_cast
  ring

end D4Packing.Scalar
