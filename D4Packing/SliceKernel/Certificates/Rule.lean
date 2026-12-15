/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib
import D4Packing.SliceKernel.Certificates.Zonal
import D4Packing.SliceKernel.Certificates.Replaced

/-!
# The assembly of a level-two certificate

The polynomials `𝒜₂K_k`, `k = 1, …, 4`, of a level-two certificate of Proposition 5.7
(Section D.6), written out on a family of `k` points from the certificate's blocks `CertBlocks`,
the free vector `b`, the deposit's zonal polynomials (by `pFile`) and the inner products `g` of the
points. A set of at most two of the points is an `LS k`; the zonal entry `zRule` is evaluated at the
vector `u` of six inner products given by `uRule`; `ruleK` is the kernel at a pair of sets, with the
trivial block replaced by `0 ⊕ D̂ + v_N bᵗ + b v_Nᵗ`, `N = 24`; and `ruleA2_k` sums it over the
pairs of sets with union the `k` points.
-/

namespace D4Packing.SlicePolynomials
open D4Packing.SliceKernel

noncomputable section

/-! ### The zonal entry on six inner products -/

/-- `σ = (u₃+u₄+u₅+u₆, u₃+u₄−u₅−u₆, u₃−u₄+u₅−u₆, u₃−u₄−u₅+u₆)` (entries of `u` numbered from 1). -/
def sigU (u : Fin 6 → ℝ) : Fin 4 → ℝ :=
  ![u 2 + u 3 + u 4 + u 5, u 2 + u 3 - u 4 - u 5, u 2 - u 3 + u 4 - u 5, u 2 - u 3 - u 4 + u 5]

/-- `π = (2(1+u₁), 2(1−u₁), 2(1+u₂), 2(1−u₂))`. -/
def piU (u : Fin 6 → ℝ) : Fin 4 → ℝ :=
  ![2 * (1 + u 0), 2 * (1 - u 0), 2 * (1 + u 1), 2 * (1 - u 1)]

/-- `(u₂, u₁, u₃, u₅, u₄, u₆)`, the replacement made when `w₁ < w₂`. -/
def swapU (u : Fin 6 → ℝ) : Fin 6 → ℝ := ![u 1, u 0, u 2, u 4, u 3, u 5]

/-- The zonal entry `Z_λ(w₁, w₂)(u)` by the evaluation rule: with `i = max(w₁,w₂)`,
`j = min(w₁,w₂)`, the deposit's `P_{λ,i,j}` at `σ`, `π` of `u`, after the replacement of `u` when
`w₁ < w₂`. -/
def zRule (l1 l2 w1 w2 : ℕ) (u : Fin 6 → ℝ) : ℝ :=
  if w2 ≤ w1 then pFile l1 l2 w1 w2 (sigU u) (piU u)
  else pFile l1 l2 w2 w1 (sigU (swapU u)) (piU (swapU u))

/-! ### Labeled sets of at most two of `k` points, and the vector `u` -/

/-- A set of at most two of the points `1, …, k`, with its points listed. -/
inductive LS (k : ℕ) : Type
  | empty : LS k
  | single : Fin k → LS k
  | pair : Fin k → Fin k → LS k

/-- The size of a labeled set. -/
def LS.card {k : ℕ} : LS k → ℕ
  | .empty => 0
  | .single _ => 1
  | .pair _ _ => 2

/-- The vector `u` of six inner products at two sets `J₁`, `J₂`, from the inner products `g` of the
points: with `J(2) = J(1)` for a singleton,
`u = (⟨J₁(1),J₁(2)⟩, ⟨J₂(1),J₂(2)⟩, ⟨J₁(1),J₂(1)⟩, ⟨J₁(1),J₂(2)⟩, ⟨J₁(2),J₂(1)⟩, ⟨J₁(2),J₂(2)⟩)`
if both sets are non-empty; otherwise every entry is `1` except `u₁ = ⟨J₁(1),J₁(2)⟩` if `J₁ ≠ ∅` and
`u₂ = ⟨J₂(1),J₂(2)⟩` if `J₂ ≠ ∅`. -/
def uRule {k : ℕ} (g : Fin k → Fin k → ℝ) : LS k → LS k → Fin 6 → ℝ
  | .empty, .empty => ![1, 1, 1, 1, 1, 1]
  | .empty, .single i => ![1, g i i, 1, 1, 1, 1]
  | .empty, .pair i j => ![1, g i j, 1, 1, 1, 1]
  | .single i, .empty => ![g i i, 1, 1, 1, 1, 1]
  | .pair i j, .empty => ![g i j, 1, 1, 1, 1, 1]
  | .single i, .single i' => ![g i i, g i' i', g i i', g i i', g i i', g i i']
  | .single i, .pair i' j' => ![g i i, g i' j', g i i', g i j', g i i', g i j']
  | .pair i j, .single i' => ![g i j, g i' i', g i i', g i i', g j i', g j i']
  | .pair i j, .pair i' j' => ![g i j, g i' j', g i i', g i j', g j i', g j j']

/-! ### The certificate's blocks -/

/-- The kernel signatures other than `(0,0)`. -/
def lamS : Finset (ℕ × ℕ) := lamList.toFinset.erase (0, 0)

/-- The number of index tuples of a signature. -/
abbrev lenL (l : ℕ × ℕ) : ℕ := (tupsRule l.1 l.2).length

/-- The index tuple in row `r` of the block of signature `l`. -/
def tupL (l : ℕ × ℕ) (r : Fin (lenL l)) : Tup :=
  ⟨((tupsRule l.1 l.2).get r).1, ((tupsRule l.1 l.2).get r).2.1, ((tupsRule l.1 l.2).get r).2.2⟩

/-- The numbers of a level-two certificate, as real numbers. -/
structure CertBlocks where
  /-- The block of each signature `l ≠ (0,0)`, rows and columns in the order of `tupsRule`. -/
  blk : (l : ℕ × ℕ) → Matrix (Fin (lenL l)) (Fin (lenL l)) ℝ
  /-- The reduced trivial block `D̂`, over the tuples `(1,0,0), (2,0,0), …, (2,8,0)`. -/
  Dh : Matrix (Fin 10) (Fin 10) ℝ
  /-- The free vector `b = (b_1, …, b_11)`, over the tuples `(0,0,0), (1,0,0), (2,j,0)`. -/
  b : Fin 11 → ℝ

/-- The entry of the block of signature `(l1, l2)` at the tuples `t`, `t'` and the labeled sets
`J₁`, `J₂`: zero unless the tuples' first entries are `|J₁|`, `|J₂|`; then
`u₁^{j} u₂^{j'} Z_λ(w, w')(u)`. -/
def ruleEntry {k : ℕ} (g : Fin k → Fin k → ℝ) (l1 l2 : ℕ) (t t' : Tup) (J1 J2 : LS k) : ℝ :=
  if t.i = J1.card ∧ t'.i = J2.card then
    uRule g J1 J2 0 ^ t.j * uRule g J1 J2 1 ^ t'.j * zRule l1 l2 t.k t'.k (uRule g J1 J2)
  else 0

/-- The kernel `Σ_λ ⟨K_λ, Z_λ(J₁, J₂)⟩` at one pair `(J₁, J₂)` by the entries `ruleEntry`, the
trivial block replaced by `0 ⊕ D̂ + v_N bᵗ + b v_Nᵗ`, `v_N = (−24, 1, 0, …, 0)`. -/
def ruleK (D : CertBlocks) {k : ℕ} (g : Fin k → Fin k → ℝ) (J1 J2 : LS k) : ℝ :=
  ∑ l ∈ lamS, ∑ r, ∑ c, D.blk l r c * ruleEntry g l.1 l.2 (tupL l r) (tupL l c) J1 J2
    + ∑ t, ∑ t', replBlock 24 D.Dh D.b t t' * ruleEntry g 0 0 (tup0 t) (tup0 t') J1 J2

/-- `𝒜₂K₁`: the pairs `(∅,{1})` (weight 2) and `({1},{1})`. -/
def ruleA2_1 (D : CertBlocks) (g : Fin 1 → Fin 1 → ℝ) : ℝ :=
  2 * ruleK D g .empty (.single 0) + ruleK D g (.single 0) (.single 0)

/-- `𝒜₂K₂`: `(∅,{12})`, `({1},{2})`, `({1},{12})`, `({2},{12})` (weight 2) and `({12},{12})`. -/
def ruleA2_2 (D : CertBlocks) (g : Fin 2 → Fin 2 → ℝ) : ℝ :=
  2 * ruleK D g .empty (.pair 0 1) + 2 * ruleK D g (.single 0) (.single 1)
    + 2 * ruleK D g (.single 0) (.pair 0 1) + 2 * ruleK D g (.single 1) (.pair 0 1)
    + ruleK D g (.pair 0 1) (.pair 0 1)

/-- `𝒜₂K₃`: `({1},{23})`, `({2},{13})`, `({3},{12})`, `({12},{13})`, `({12},{23})`,
`({13},{23})`, weight 2. -/
def ruleA2_3 (D : CertBlocks) (g : Fin 3 → Fin 3 → ℝ) : ℝ :=
  2 * ruleK D g (.single 0) (.pair 1 2) + 2 * ruleK D g (.single 1) (.pair 0 2)
    + 2 * ruleK D g (.single 2) (.pair 0 1) + 2 * ruleK D g (.pair 0 1) (.pair 0 2)
    + 2 * ruleK D g (.pair 0 1) (.pair 1 2) + 2 * ruleK D g (.pair 0 2) (.pair 1 2)

/-- `𝒜₂K₄`: `({12},{34})`, `({13},{24})`, `({14},{23})`, weight 2. -/
def ruleA2_4 (D : CertBlocks) (g : Fin 4 → Fin 4 → ℝ) : ℝ :=
  2 * ruleK D g (.pair 0 1) (.pair 2 3) + 2 * ruleK D g (.pair 0 2) (.pair 1 3)
    + 2 * ruleK D g (.pair 0 3) (.pair 1 2)

/-- The inner products of one unit vector. -/
def gram1 : Fin 1 → Fin 1 → ℝ := fun _ _ => 1

/-- The inner products of two unit vectors with `⟨1,2⟩ = x`. -/
def gram2 (x : ℝ) : Fin 2 → Fin 2 → ℝ := !![1, x; x, 1]

/-- The inner products of three unit vectors, `x1, x2, x3` at `(1,2), (1,3), (2,3)`. -/
def gram3 (x1 x2 x3 : ℝ) : Fin 3 → Fin 3 → ℝ := !![1, x1, x2; x1, 1, x3; x2, x3, 1]

/-- The inner products of four unit vectors, `x1, …, x6` at `(1,2), (1,3), (1,4), (2,3), (2,4),
(3,4)`. -/
def gram4 (x1 x2 x3 x4 x5 x6 : ℝ) : Fin 4 → Fin 4 → ℝ :=
  !![1, x1, x2, x3; x1, 1, x4, x5; x2, x4, 1, x6; x3, x5, x6, 1]

end

end D4Packing.SlicePolynomials
