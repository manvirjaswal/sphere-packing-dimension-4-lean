/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib
import D4Packing.Reduction.Defs

/-!
# The checks of Section 3

Each check is a statement about certificate data, in the terms of the paper: the Bernstein bound in
the proof of Lemma 3.3 (`ContractBernsteinCheck`); the hypotheses of Lemma 3.4 for given data
(`RadialCapTests`) and the certificates of Proposition 3.5 (`NearCheck`); the one-point, pair and
triple tests of the proof of Proposition 3.7 (`MixedTests`) and its certificates for parts (a) and
(b) (`MixedACheck`, `MixedBCheck`); and the certificate of Proposition 3.8 (`ThirtyThreeCheck`).
`ContractBernsteinCheck` is proved in `D4Packing.Reduction.Bern`. The other four are hypotheses
that suitable data exist, which the certificates of Section 8 witness.

Points have norms `h ∈ [1, R]`, `a = h² − 1` and `d = k² − 1`; `g(h) = G(2h)`, and a point is inner
if `h ≤ r_w` and outer otherwise, as in Section 3.
-/

namespace D4Packing.Reduction

open Real Finset D4Packing.PackingBounds

/-! ## Lemma 3.3 -/

/-- The polynomial `(1 − 2γr₀)²(1 − t²) − (1 + τ − 2tr₀)²(1 − γ²)`, `t = γ + D(τ)`, of the proof of
Lemma 3.3. -/
noncomputable def contractPoly (τ γ : ℝ) : ℝ :=
  (1 - 2 * γ * r0) ^ 2 * (1 - (γ + D τ) ^ 2) - (1 + τ - 2 * (γ + D τ) * r0) ^ 2 * (1 - γ ^ 2)

/-- For `0 ≤ τ ≤ 0.206` and `0 ≤ η ≤ 1`, with `γ = r₀ + η((1 + τ)/(2r₀) − D(τ) − r₀)`, the
polynomial `contractPoly τ γ` is nonnegative, as the proof of Lemma 3.3 shows from its Bernstein
coefficients in `(τ/0.206, η)` after division by `τ`. -/
def ContractBernsteinCheck : Prop :=
  ∀ τ η : ℝ, 0 ≤ τ → τ ≤ 0.206 → 0 ≤ η → η ≤ 1 →
    0 ≤ contractPoly τ (r0 + η * ((1 + τ) / (2 * r0) - D τ - r0))

/-! ## Lemma 3.4: its hypotheses for given data -/

/-- The left side of the first hypothesis of Lemma 3.4 without `g(h)`:
`2bᵗv(a) + 𝒦(a, a, 1) + H(a)`, `a = h² − 1`. -/
noncomputable def onePt (X : RadialData) (Hf : ℝ → ℝ) (h : ℝ) : ℝ :=
  2 * X.bv (h ^ 2 - 1) + X.K (h ^ 2 - 1) (h ^ 2 - 1) 1 + Hf (h ^ 2 - 1)

/-- The right side `½(H(a)𝒢_c(k − 1, t) + H(d)𝒢_c(h − 1, t))` of the second hypothesis of
Lemma 3.4, `a = h² − 1`, `d = k² − 1`. -/
noncomputable def capCredit (Hf : ℝ → ℝ) (h k t : ℝ) : ℝ :=
  (Hf (h ^ 2 - 1) * Gc (k - 1) t + Hf (k ^ 2 - 1) * Gc (h - 1) t) / 2

/-- The hypotheses of Lemma 3.4 for data `X`, a function `H`, a radius `R` and numbers `β₀, β₁`:
`M₀` and `A_1, …, A_p` are positive semidefinite, `H ≥ 0` on `[0, R² − 1]`, and for
`1 ≤ h, k ≤ R`, `2bᵗv(a) + 𝒦(a, a, 1) + H(a) + g(h) ≤ β_l`, with `l = 0` for `h ≤ r_w` and `l = 1`
for `h ≥ r_w`, and `𝒦(a, d, t) ≤ ½(H(a)𝒢_c(k − 1, t) + H(d)𝒢_c(h − 1, t))` for
`−1 ≤ t ≤ (1 + a + d)/(2hk)`. -/
def RadialCapTests (X : RadialData) (Hf : ℝ → ℝ) (R β0 β1 : ℝ) : Prop :=
  X.PSD ∧ (∀ a, 0 ≤ a → a ≤ R ^ 2 - 1 → 0 ≤ Hf a) ∧
  (∀ h, 1 ≤ h → h ≤ R → (h ≤ r_w → onePt X Hf h + g h ≤ β0) ∧
      (r_w ≤ h → onePt X Hf h + g h ≤ β1)) ∧
  (∀ h k t, 1 ≤ h → h ≤ R → 1 ≤ k → k ≤ R → -1 ≤ t →
      t ≤ (1 + (h ^ 2 - 1) + (k ^ 2 - 1)) / (2 * h * k) →
    X.K (h ^ 2 - 1) (k ^ 2 - 1) t ≤ capCredit Hf h k t)

/-! ## Proposition 3.5 -/

/-- The certificates of Proposition 3.5: for each row `(m, R)`, the hypotheses of Lemma 3.4 hold for
some data, a polynomial `H` and numbers `β₀, β₁` with `c + m·max{β₀, β₁} < 24`. -/
def NearCheck : Prop :=
  ∀ r ∈ nearRows, ∃ (X : RadialData) (H : Polynomial ℝ) (β0 β1 : ℝ),
    RadialCapTests X (fun a => H.eval a) r.2 β0 β1 ∧ X.c + r.1 * max β0 β1 < 24

/-! ## Proposition 3.7: the three tests, for given data -/

/-- The left side `Ω₁(h) + H(a) + g(h)` of the one-point test in the proof of Proposition 3.7, where
`Ω₁(h) = 2bᵗv(a) + 𝒦(a, a, 1) + μ_h ξ_hᵗJ_*ξ_h − (n − 1)F(δ_h) − (L − δ_h)Q(δ_h)` as after (B.5),
with the weight `μ_h`, the number `δ_h` and the vector `ξ_h` written `Mw h`, `τ h` and `ξ h`. -/
noncomputable def mixedOne (X : RadialData) (T : TripleData) (Hf F Q Mw τ : ℝ → ℝ)
    (ξ : ℝ → Fin T.e → ℝ) (n L h : ℝ) : ℝ :=
  Mw h * bil T.Jstar (ξ h) (ξ h) + onePt X Hf h + g h - (n - 1) * F (τ h) - (L - τ h) * Q (τ h)

/-- `Ω₂(h, k, t) − 𝒦(a, d, t)`, with `Ω₂` as after (B.5) in the proof of Proposition 3.7:
`μ_hμ_k[½(μ_h + μ_k)C(t, t, 1) + (ξ_h + ξ_k)ᵗJ_{*0}V^(0)(t)] + μ_hμ_k(W − μ_h − μ_k)S(t)
+ ½[F(δ_h) + F(δ_k) + δ_hQ(δ_k) + δ_kQ(δ_h)]`, with `μ_h`, `δ_h`, `ξ_h` written `Mw h`, `τ h`,
`ξ h` and the constant `W = Σ_i μ_i` written `Mtot`. -/
noncomputable def mixedExtra (T : TripleData) (S F Q Mw τ : ℝ → ℝ) (ξ : ℝ → Fin T.e → ℝ)
    (Mtot h k t : ℝ) : ℝ :=
  Mw h * Mw k * ((Mw h + Mw k) / 2 * T.C t t 1 + bil T.Jstar0 (ξ h + ξ k) (T.V 0 t)
      + (Mtot - Mw h - Mw k) * S t)
    + (F (τ h) + F (τ k) + τ h * Q (τ k) + τ k * Q (τ h)) / 2

/-- The one-point, pair and triple tests of the proof of Proposition 3.7 for given data, with
`n = |𝒵|` and the constant `W` written `Mtot`. -/
structure MixedTests (X : RadialData) (T : TripleData) (Hf S F Q Mw τ : ℝ → ℝ)
    (ξ : ℝ → Fin T.e → ℝ) (R n Mtot L ε β0 β1 : ℝ) : Prop where
  /-- `M₀` and `A_1, …, A_p` are positive semidefinite. -/
  psdX : X.PSD
  /-- `J_0, …, J_d` are positive semidefinite. -/
  psdT : T.PSD
  /-- `H ≥ 0` on `[0, R² − 1]`. -/
  Hnonneg : ∀ a, 0 ≤ a → a ≤ R ^ 2 - 1 → 0 ≤ Hf a
  /-- The one-point test `Ω₁(h) + H(a) + g(h) ≤ β` for `1 ≤ h ≤ R`, with `β₀` for `h ≤ r_w` and
  `β₁` for `h ≥ r_w` (the paper tests `β₀` on `[1, 1.057624]` and `β₁` on `[1.057623, R]`, which
  contain these). -/
  one : ∀ h, 1 ≤ h → h ≤ R →
    (h ≤ r_w → mixedOne X T Hf F Q Mw τ ξ n L h ≤ β0) ∧ (r_w ≤ h →
        mixedOne X T Hf F Q Mw τ ξ n L h ≤ β1)
  /-- The pair test `Ω₂(h, k, t) ≤ ½(H(a)𝒢_c(k − 1, t) + H(d)𝒢_c(h − 1, t)) + ε` for
  `1 ≤ h, k ≤ R` and `−1 ≤ t ≤ (1 + a + d)/(2hk)`. -/
  pair : ∀ h k t, 1 ≤ h → h ≤ R → 1 ≤ k → k ≤ R → -1 ≤ t →
    t ≤ (1 + (h ^ 2 - 1) + (k ^ 2 - 1)) / (2 * h * k) →
    X.K (h ^ 2 - 1) (k ^ 2 - 1) t + mixedExtra T S F Q Mw τ ξ Mtot h k t ≤ capCredit Hf h k t + ε
  /-- The triple test `Ω₃(x, y, z) = C(x, y, z) + C(x, z, y) + C(y, z, x) − S(x) − S(y) − S(z) ≤ 0`
  for `x, y, z ∈ [−1, 1 − 1/(2R²)]` with nonnegative Gram determinant `1 + 2xyz − x² − y² − z²`. -/
  triple : ∀ x y z, -1 ≤ x → x ≤ 1 - 1 / (2 * R ^ 2) → -1 ≤ y → y ≤ 1 - 1 / (2 * R ^ 2) → -1 ≤ z →
    z ≤ 1 - 1 / (2 * R ^ 2) → 0 ≤ 1 + 2 * x * y * z - x ^ 2 - y ^ 2 - z ^ 2 →
    T.C x y z + T.C x z y + T.C y z x ≤ S x + S y + S z

/-- The length of `V^(m) = (V_0, …, V_(d−m))`, where `V^(0)` has two more entries. -/
def sizeB (d m : ℕ) : ℕ := if m = 0 then d + 3 else d + 1 - m

/-- `V^(m)(t) = (V_0(t), …, V_(d−m)(t))ᵗ` with `V_j(t) = T_j((8t + 1)/7)`, for `m = 0` followed by
`25(t − 1/2)₊` and `25(t − R/2)₊`. -/
noncomputable def VB (d : ℕ) (R : ℝ) (m : ℕ) (t : ℝ) : Fin (sizeB d m) → ℝ :=
  fun j => if (j : ℕ) ≤ d then Vj j t
    else if (j : ℕ) = d + 1 then 25 * max (t - 1 / 2) 0 else 25 * max (t - R / 2) 0

/-- The three-point data of the proof of Proposition 3.7: the matrices `J_0, …, J_d`, with `J_*` of
order 2, and the vectors `V^(m)`. -/
noncomputable def tripleB (d : ℕ) (R : ℝ) (Jstar : Matrix (Fin 2) (Fin 2) ℝ)
    (Jstar0 : Matrix (Fin 2) (Fin (sizeB d 0)) ℝ)
    (Jb : (m : ℕ) → Matrix (Fin (sizeB d m)) (Fin (sizeB d m)) ℝ) : TripleData :=
  ⟨d, 2, sizeB d, Jstar, Jstar0, Jb, VB d R⟩

/-- `δ_h = (1 − g(h))/(1 − g(R))`, as chosen in part (a) of the proof of Proposition 3.7. -/
noncomputable def tauf (R h : ℝ) : ℝ := (1 - g h) / (1 - g R)

/-- `ξ_h = (1, δ_h)ᵗ`, as chosen in part (a) of the proof of Proposition 3.7. -/
noncomputable def xif (R h : ℝ) : Fin 2 → ℝ := ![1, tauf R h]

/-- `L = (n − 24)/(1 − g(R))`, the value of `Σ_i δ_i` when `Σ g = 24`. -/
noncomputable def Lf (n R : ℝ) : ℝ := (n - 24) / (1 - g R)

/-- The certificates of Proposition 3.7 (a): for each row `(|𝒵|, R)` of `(25, 1.021)`,
`(26, 1.070)`, `(27, 1.100)`, some data pass the one-point, pair and triple tests with the choices
of part (a) of the proof (`μ_h = 1`, `W = n`, `δ_h`, `ξ_h` and `L` as above, `ε = 0` and
`β₀ = β₁ = β`) and have `c + nβ < 24` (the paper's `F` and `Q` are quadratic polynomials without
constant term, here any functions; the two extra entries of `V^(0)` come last). -/
def MixedACheck : Prop :=
  ∀ (k : ℕ) (R : ℝ), (k, R) ∈ ([(25, 1.021), (26, 1.070), (27, 1.100)] : List (ℕ × ℝ)) →
    ∃ (X : RadialData) (H : Polynomial ℝ) (S F Q : ℝ → ℝ) (β : ℝ) (d : ℕ) (Jstar :
        Matrix (Fin 2) (Fin 2) ℝ)
      (Jstar0 : Matrix (Fin 2) (Fin (sizeB d 0)) ℝ)
      (Jb : (m : ℕ) → Matrix (Fin (sizeB d m)) (Fin (sizeB d m)) ℝ),
      MixedTests X (tripleB d R Jstar Jstar0 Jb) (fun a =>
          H.eval a) S F Q (fun _ => 1) (tauf R) (xif R)
        R k k (Lf k R) 0 β β ∧
      X.c + k * β < 24

/-- The certificates of Proposition 3.7 (b): for each row `(|𝒵|, n₀, R)` of `(28, 19, 1.32)`,
`(29, 19, 1.32)`, `(30, 20, 1.32)`, `(31, 20, 1.32)`, `(32, 21, 1.32)`, some data as in (a) pass the
one-point, pair and triple tests with the choices of part (b) of the proof (`μ_h = g(h)`, `W = 24`,
`δ_h`, `ξ_h` and `L` as in (a), `ε = 10⁻⁶`) and have `β₁ ≤ β₀` and
`c + n₀β₀ + (n − n₀)β₁ + εn(n − 1) < 24` (the paper has `β₀ > β₁`). -/
def MixedBCheck : Prop :=
  ∀ (k a : ℕ) (R : ℝ),
    (k, a, R) ∈ ([(28, 19, 1.32), (29, 19, 1.32), (30, 20, 1.32),
        (31, 20, 1.32), (32, 21, 1.32)] :
      List (ℕ × ℕ × ℝ)) →
    ∃ (X : RadialData) (H : Polynomial ℝ) (S F Q : ℝ → ℝ) (β0 β1 : ℝ) (d : ℕ)
      (Jstar : Matrix (Fin 2) (Fin 2) ℝ) (Jstar0 : Matrix (Fin 2) (Fin (sizeB d 0)) ℝ)
      (Jb : (m : ℕ) → Matrix (Fin (sizeB d m)) (Fin (sizeB d m)) ℝ),
      MixedTests X (tripleB d R Jstar Jstar0 Jb) (fun a => H.eval a) S F Q g (tauf R) (xif R)
        R k 24 (Lf k R) (1 / 10 ^ 6) β0 β1 ∧
      β1 ≤ β0 ∧ X.c + a * β0 + ((k : ℝ) - a) * β1 + 1 / 10 ^ 6 * ((k : ℝ) * ((k : ℝ) - 1)) < 24

/-! ## Proposition 3.8 -/

/-- The certificate of Proposition 3.8: `M₀` and `A_1, …, A_p` positive semidefinite with
`c < 37.09697`; `𝒦(a, d, t) ≤ 0` for `1 ≤ h, k ≤ 1.3` and `−1 ≤ t ≤ (1 + a + d)/(2hk)`; and, for
`(μ, α, λ, β) = (1, −0.387246, 0, −0.423031)` and `(41/40, −0.456650, 0.75, −0.443919)`, with
`B_μ(τ) = K₁(2h) + 2μbᵗv(a) + 𝒦(a, a, 1)` and `τ = h − 1 ∈ [0, 0.286365]`, `B_μ(τ) ≤ α − λτ` for
inner and `B_μ(τ) ≤ β` for outer points (the paper's certificate has `p = 10` and positive definite
matrices of orders 4 and 3; here `p` and the orders are any). -/
def ThirtyThreeCheck : Prop :=
  ∃ X : RadialData, X.PSD ∧ X.c < 37.09697 ∧
    (∀ h k t, 1 ≤ h → h ≤ 1.3 → 1 ≤ k → k ≤ 1.3 → -1 ≤ t →
      t ≤ (1 + (h ^ 2 - 1) + (k ^ 2 - 1)) / (2 * h * k) → X.K (h ^ 2 - 1) (k ^ 2 - 1) t ≤ 0) ∧
    (∀ p ∈ ([(1, -0.387246, 0, -0.423031),
        (41 / 40, -0.456650, 0.75, -0.443919)] : List (ℝ × ℝ × ℝ × ℝ)),
      ∀ h, 1 ≤ h → h ≤ 1.286365 →
        (h ≤ r_w → K1 (2 * h) + 2 * p.1 * X.bv (h ^ 2 - 1) + X.K (h ^ 2 - 1) (h ^ 2 - 1) 1
            ≤ p.2.1 - p.2.2.1 * (h - 1)) ∧
        (r_w < h → K1 (2 * h) + 2 * p.1 * X.bv (h ^ 2 - 1) + X.K (h ^ 2 - 1) (h ^ 2 - 1) 1
            ≤ p.2.2.2))

end D4Packing.Reduction
