/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib
import D4Packing.Counts.Defs

/-!
# The objects of Section 3

Musin's polynomial `f_M` and `g_M(t) = f_M(−t)`, the function `𝒢_c` of Lemma 3.3 (written `Gc`),
the polynomials `Z_k` and `H_k` of Section 4.1, the vector `v(a)`, the kernel `𝒦` and the matrix
`M₀` of Lemma 3.4, and the data of the three-point form of the proof of Proposition 3.7
(Appendix B). Also three statements used as hypotheses by the files that follow: Lemma 3.2
(`CapHyp`), Lemma 4.1 (a) and (b) for `k ≥ 1` (`PosAHyp`, `PosBHyp`), and Lemma 3.3
(`ContractStmt`); they are proved as `capHyp`, `posA`, `posB` and `contract`.

Points `z_i = h_i x_i` are written with their norms `h_i` and unit vectors `x_i`, as in Section 3,
where the points have mutual distances at least `1`.
-/

namespace D4Packing.Reduction

open Real Finset D4Packing.PackingBounds

/-! ## Musin's polynomial and the function `𝒢_c` (Section 3.2) -/

/-- Musin's polynomial `f_M`:
`500 f_M(t) = 26880t⁹ − 53760t⁷ + 35280t⁵ + 8192t⁴ − 4916t³ − 2064t² − 217t − 8`. -/
noncomputable def fM (t : ℝ) : ℝ :=
  (26880 * t ^ 9 - 53760 * t ^ 7 + 35280 * t ^ 5 + 8192 * t ^ 4 - 4916 * t ^ 3 - 2064 * t ^ 2
      - 217 * t - 8) / 500

/-- `g_M(t) = f_M(−t)`. -/
noncomputable def gM (t : ℝ) : ℝ := fM (-t)

/-- `D(x) = 11x/10 + 19x²/5`. -/
noncomputable def D (x : ℝ) : ℝ := 11 * x / 10 + 19 * x ^ 2 / 5

/-- `r₀ = 607/1000`. -/
noncomputable def r0 : ℝ := 607 / 1000

/-- `𝒢_c(x, t) = f_M(t + D(x))₊ / 6.1` if `−t − D(x) ≥ r₀`, and `0` otherwise (Section 3.2). -/
noncomputable def Gc (x t : ℝ) : ℝ := if r0 ≤ -t - D x then max (fM (t + D x)) 0 / 6.1 else 0

/-- **Lemma 3.2.** If unit vectors `x_1, …, x_m` of `ℝ⁴` have pairwise inner products at most
`1/2` and `e` is a unit vector, then `Σ_{i : ⟨e, x_i⟩ ≥ 0} max{g_M(⟨e, x_i⟩), 0} ≤ 6.1`. -/
def CapHyp : Prop :=
  ∀ (m : ℕ) (x : Fin m → E4) (e : E4), (∀ i, ‖x i‖ = 1) → ‖e‖ = 1 →
    (∀ i j, i ≠ j → inner ℝ (x i) (x j) ≤ 1 / 2) →
    ∑ i ∈ univ.filter (fun i => 0 ≤ inner ℝ e (x i)), max (gM (inner ℝ e (x i))) 0 ≤ 6.1

/-! ## The polynomials of Lemma 4.1 (Section 4.1) -/

/-- The Chebyshev polynomials of the second kind: `U_0 = 1`, `U_1 = 2x`,
`U_(k+2) = 2x U_(k+1) − U_k`. -/
def Uk : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => 2 * x
  | k + 2, x => 2 * x * Uk (k + 1) x - Uk k x

/-- `Z_k = U_k/(k + 1)`, the zonal harmonics of `S³` normalized by `Z_k(1) = 1` (Section 4.1). -/
noncomputable def Zk (k : ℕ) (t : ℝ) : ℝ := Uk k t / (k + 1)

/-- The polynomials `H_k` of Section 4.1, by their recurrence: `H_0 = 1`, `H_1 = z − xy`,
`(k+1) H_(k+1) = (2k+1)(z − xy) H_k − k(1 − x²)(1 − y²) H_(k−1)`. -/
noncomputable def Hk : ℕ → ℝ → ℝ → ℝ → ℝ
  | 0, _, _, _ => 1
  | 1, x, y, z => z - x * y
  | k + 2, x, y, z =>
    ((2 * k + 3) * (z - x * y) * Hk (k + 1) x y z
        - (k + 1) * ((1 - x ^ 2) * (1 - y ^ 2)) * Hk k x y z) / (k + 2)

/-- The bilinear form `uᵗ Q v = Σ_{a,b} u_a Q_{ab} v_b`. -/
def bil {α β : Type*} [Fintype α] [Fintype β] (Q : Matrix α β ℝ) (u : α → ℝ) (v : β → ℝ) : ℝ :=
  ∑ a, ∑ b, u a * Q a b * v b

/-- **Lemma 4.1 (a), first claim.** Let `x_1, …, x_n` be unit vectors in `ℝ⁴`. Let `Q` be a
positive semidefinite matrix and `p_1, …, p_n` vectors of its size. Then for `k ≥ 1`,
`Σ_{i,j} p_iᵗ Q p_j Z_k(x_ij) ≥ 0`, the sum running over all ordered pairs, `i = j` included. -/
def PosAHyp : Prop :=
  ∀ (ℓ : ℕ) (Q : Matrix (Fin ℓ) (Fin ℓ) ℝ), Q.PosSemidef → ∀ k : ℕ, 1 ≤ k →
    ∀ (n : ℕ) (x : Fin n → E4) (p : Fin n → Fin ℓ → ℝ), (∀ i, ‖x i‖ = 1) →
      0 ≤ ∑ i, ∑ j, bil Q (p i) (p j) * Zk k (inner ℝ (x i) (x j))

/-- **Lemma 4.1 (b), for `k ≥ 1`.** Fix an index `i`. Let `F` be a positive semidefinite matrix,
let `q_j` for `j ≠ i` be vectors of its size and let `k ≥ 1`. Then
`Σ_{j,l ≠ i} q_jᵗ F q_l H_k(x_ij, x_il, x_jl) ≥ 0`, the sum running over ordered pairs, `j = l`
included. (For `k ≥ 1` the vector `e` of the lemma is `0`. Here `x_i` is any unit vector `r` and
the other points are `x_j`, `j ∈ Fin n`.) -/
def PosBHyp : Prop :=
  ∀ (ℓ : ℕ) (F : Matrix (Fin ℓ) (Fin ℓ) ℝ), F.PosSemidef → ∀ k : ℕ, 1 ≤ k →
    ∀ (n : ℕ) (r : E4) (x : Fin n → E4) (q : Fin n → Fin ℓ → ℝ), ‖r‖ = 1 → (∀ j, ‖x j‖ = 1) →
      0 ≤ ∑ j, ∑ l, bil F (q j) (q l) * Hk k (inner ℝ r (x j)) (inner ℝ r (x l)) (inner ℝ
          (x j) (x l))

/-! ## The kernel `𝒦` of Section 3.3 -/

/-- `v(a) = (1, a, …, a^(ℓ−1))ᵗ / (1 + a)²`. -/
noncomputable def vvec (ℓ : ℕ) (a : ℝ) : Fin ℓ → ℝ := fun i => a ^ (i : ℕ) / (1 + a) ^ 2

/-- `𝒦(a, d, t) = Σ_{n=0}^{p} ((1+a)(1+d))^(n/2) v(a)ᵗ A_n v(d) Z_n(t)` (Section 3.3), with the
power written `(√((1+a)(1+d)))^n`. -/
noncomputable def Kker {ℓ : ℕ} (p : ℕ) (A : ℕ → Matrix (Fin ℓ) (Fin ℓ) ℝ) (a d t : ℝ) : ℝ :=
  ∑ n ∈ range (p + 1), √((1 + a) * (1 + d)) ^ n * bil (A n) (vvec ℓ a) (vvec ℓ d) * Zk n t

/-- The block matrix `M₀ = [[c, bᵗ], [b, A₀]]` of Lemma 3.4. -/
def M0 {ℓ : ℕ} (c : ℝ) (b : Fin ℓ → ℝ) (A0 : Matrix (Fin ℓ) (Fin ℓ) ℝ) :
    Matrix (Unit ⊕ Fin ℓ) (Unit ⊕ Fin ℓ) ℝ :=
  Matrix.fromBlocks (Matrix.of fun _ _ => c) (Matrix.of fun _ j => b j) (Matrix.of
      fun i _ => b i) A0

/-- The matrices of a certificate of Lemma 3.4: `M₀ = [[c, bᵗ], [b, A 0]]` and `A 1, …, A p`, all
of order `ℓ` except `M₀`. -/
structure RadialData where
  /-- The order `ℓ` of the matrices `A_n`. -/
  ℓ : ℕ
  /-- The largest degree `p` in `𝒦`. -/
  p : ℕ
  /-- The corner entry `c` of `M₀`. -/
  c : ℝ
  /-- The vector `b` of `M₀`. -/
  b : Fin ℓ → ℝ
  /-- The matrices `A_0, …, A_p` (only these are used). -/
  A : ℕ → Matrix (Fin ℓ) (Fin ℓ) ℝ

/-- `M₀` and `A_1, …, A_p` are positive semidefinite. -/
def RadialData.PSD (X : RadialData) : Prop :=
  (M0 X.c X.b (X.A 0)).PosSemidef ∧ ∀ n, 1 ≤ n → n ≤ X.p → (X.A n).PosSemidef

/-- The kernel `𝒦` of a certificate. -/
noncomputable def RadialData.K (X : RadialData) (a d t : ℝ) : ℝ := Kker X.p X.A a d t

/-- `bᵗ v(a)`. -/
noncomputable def RadialData.bv (X : RadialData) (a : ℝ) : ℝ := ∑ i, X.b i * vvec X.ℓ a i

/-! ## Configurations -/

/-- Points `z_i = h_i x_i` with unit vectors `x_i`, norms `h_i ∈ [1, R]` and mutual distances at
least `1`, the last written `2 h_i h_j ⟨x_i, x_j⟩ ≤ h_i² + h_j² − 1` (the law of cosines). -/
structure Config {ι : Type} (R : ℝ) (h : ι → ℝ) (x : ι → E4) : Prop where
  /-- Each direction `x_i` is a unit vector. -/
  unit : ∀ i, ‖x i‖ = 1
  /-- Each norm `h_i` is at least `1`. -/
  lo : ∀ i, 1 ≤ h i
  /-- Each norm `h_i` is at most `R`. -/
  hi : ∀ i, h i ≤ R
  /-- Mutual distances at least `1`: `|z_i − z_j|² ≥ 1` for `i ≠ j`, by the law of cosines. -/
  sep : ∀ i j, i ≠ j → 2 * h i * h j * inner ℝ (x i) (x j) ≤ h i ^ 2 + h j ^ 2 - 1

/-- **Lemma 3.3.** Let `z_i = h_i x_i` be points with unit vectors `x_i`, norms `h_i = |z_i|` in
`[1, 1.32]` and mutual distances at least `1`, and let `ω` be a unit vector. Then
`Σ_i 𝒢_c(h_i − 1, ⟨ω, x_i⟩) ≤ 1`. (The points form a `Config` over a finite index type.) -/
def ContractStmt : Prop :=
  ∀ (ι : Type) [Fintype ι] (h : ι → ℝ) (x : ι → E4), Config 1.32 h x → ∀ ω : E4, ‖ω‖ = 1 →
    ∑ i, Gc (h i - 1) (inner ℝ ω (x i)) ≤ 1

/-! ## The three-point form of the proof of Proposition 3.7 (Appendix B) -/

/-- The Chebyshev polynomials of the first kind: `T_0 = 1`, `T_1 = x`,
`T_(k+2) = 2x T_(k+1) − T_k`. -/
def Tk : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => x
  | k + 2, x => 2 * x * Tk (k + 1) x - Tk k x

/-- `V_j(t) = T_j((8t + 1)/7)`. -/
noncomputable def Vj (j : ℕ) (t : ℝ) : ℝ := Tk j ((8 * t + 1) / 7)

/-- The matrices of a three-point certificate, in blocks:
`J₀ = [[J_*, J_{*0}], [J_{*0}ᵗ, J̄₀]]` with `e` extra first coordinates, and `J̄_m = J_m` for
`1 ≤ m ≤ d`, with the vectors `V^(m)` they act on. -/
structure TripleData where
  /-- The largest index `d` of the matrices `J_m`. -/
  d : ℕ
  /-- The number of extra first coordinates of `J₀` (the order of `J_*`). -/
  e : ℕ
  /-- `s m` is the length of the vector `V^(m)`. -/
  s : ℕ → ℕ
  /-- The block `J_*` of `J₀`. -/
  Jstar : Matrix (Fin e) (Fin e) ℝ
  /-- The block `J_{*0}` of `J₀`. -/
  Jstar0 : Matrix (Fin e) (Fin (s 0)) ℝ
  /-- The matrices `J̄_m`: the block `J̄₀` of `J₀`, and `J_m` for `m ≥ 1`. -/
  Jb : (m : ℕ) → Matrix (Fin (s m)) (Fin (s m)) ℝ
  /-- The vectors `V^(m)(t)`. -/
  V : (m : ℕ) → ℝ → Fin (s m) → ℝ

/-- The matrix `J₀ = [[J_*, J_{*0}], [J_{*0}ᵗ, J̄₀]]`. -/
def TripleData.J0 (T : TripleData) : Matrix (Fin T.e ⊕ Fin (T.s 0)) (Fin T.e ⊕ Fin (T.s 0)) ℝ :=
  Matrix.fromBlocks T.Jstar T.Jstar0 T.Jstar0.transpose (T.Jb 0)

/-- `J_0, …, J_d` are positive semidefinite. -/
def TripleData.PSD (T : TripleData) : Prop :=
  T.J0.PosSemidef ∧ ∀ m, 1 ≤ m → m ≤ T.d → (T.Jb m).PosSemidef

/-- `C(x, y, z) = Σ_{m=0}^{d} H_m(x, y, z) V^(m)(x)ᵗ J̄_m V^(m)(y)`. -/
noncomputable def TripleData.C (T : TripleData) (x y z : ℝ) : ℝ :=
  ∑ m ∈ range (T.d + 1), Hk m x y z * bil (T.Jb m) (T.V m x) (T.V m y)

end D4Packing.Reduction
