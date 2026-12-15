/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.SliceKernel.Certificates.Rule
import D4Packing.Capture.Decode

/-!
# The assembly of `𝓐₂K` over any commutative `ℚ`-algebra

`D4Packing.SliceKernel` assembles the polynomials `𝓐₂K` of a level-two kernel from its blocks and
the zonal polynomials (`ruleA2_k`) over `ℝ` only. Here the same definitions are written over any
commutative `ℚ`-algebra `R`, with the numbers of the certificate rational (`QBlocks`). On `ℝ` they
are those of `D4Packing.SliceKernel` (`ruleA2_*G_real`), and they commute with `ℚ`-algebra maps
(`map_ruleA2_*G`). So over a polynomial ring they give polynomials whose values are `ruleA2_k`, and
over `ℚ` they are computable.
-/

open D4Packing.SlicePolynomials D4Packing.SliceKernel

namespace D4Packing.Capture.Files

section Generic

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- `ruleMono` over `R`. -/
def ruleMonoG (l1 l2 k1 k2 : ℕ) (σ ν : Fin 4 → R) (m : Mono) : R :=
  algebraMap ℚ R m.1 * σ 0 ^ m.2.1 * σ 1 ^ m.2.2.1 * σ 2 ^ m.2.2.2.1 * σ 3 ^ m.2.2.2.2 *
    ν 0 ^ ((l1 - k1 - m.2.1 - m.2.2.2.1) / 2) * ν 1 ^ ((l2 + k1 - m.2.2.1 - m.2.2.2.2) / 2) *
    ν 2 ^ ((l1 - k2 - m.2.1 - m.2.2.1) / 2) * ν 3 ^ ((l2 + k2 - m.2.2.2.1 - m.2.2.2.2) / 2)

/-- `pFile` over `R`. -/
def pFileG (l1 l2 k1 k2 : ℕ) (σ ν : Fin 4 → R) : R :=
  ((zonalOf l1 l2 k1 k2).map (ruleMonoG l1 l2 k1 k2 σ ν)).sum

/-- `sigU` over `R`. -/
def sigUG (u : Fin 6 → R) : Fin 4 → R :=
  ![u 2 + u 3 + u 4 + u 5, u 2 + u 3 - u 4 - u 5, u 2 - u 3 + u 4 - u 5, u 2 - u 3 - u 4 + u 5]

/-- `piU` over `R`. -/
def piUG (u : Fin 6 → R) : Fin 4 → R :=
  ![2 * (1 + u 0), 2 * (1 - u 0), 2 * (1 + u 1), 2 * (1 - u 1)]

/-- `swapU` over `R`. -/
def swapUG (u : Fin 6 → R) : Fin 6 → R := ![u 1, u 0, u 2, u 4, u 3, u 5]

/-- `zRule` over `R`. -/
def zRuleG (l1 l2 w1 w2 : ℕ) (u : Fin 6 → R) : R :=
  if w2 ≤ w1 then pFileG l1 l2 w1 w2 (sigUG u) (piUG u)
  else pFileG l1 l2 w2 w1 (sigUG (swapUG u)) (piUG (swapUG u))

/-- `uRule` over `R`. -/
def uRuleG {k : ℕ} (g : Fin k → Fin k → R) : LS k → LS k → Fin 6 → R
  | .empty, .empty => ![1, 1, 1, 1, 1, 1]
  | .empty, .single i => ![1, g i i, 1, 1, 1, 1]
  | .empty, .pair i j => ![1, g i j, 1, 1, 1, 1]
  | .single i, .empty => ![g i i, 1, 1, 1, 1, 1]
  | .pair i j, .empty => ![g i j, 1, 1, 1, 1, 1]
  | .single i, .single i' => ![g i i, g i' i', g i i', g i i', g i i', g i i']
  | .single i, .pair i' j' => ![g i i, g i' j', g i i', g i j', g i i', g i j']
  | .pair i j, .single i' => ![g i j, g i' i', g i i', g i i', g j i', g j i']
  | .pair i j, .pair i' j' => ![g i j, g i' j', g i i', g i j', g j i', g j j']

/-- `ruleEntry` over `R`. -/
def ruleEntryG {k : ℕ} (g : Fin k → Fin k → R) (l1 l2 : ℕ) (t t' : Tup) (J1 J2 : LS k) : R :=
  if t.i = J1.card ∧ t'.i = J2.card then
    uRuleG g J1 J2 0 ^ t.j * uRuleG g J1 J2 1 ^ t'.j * zRuleG l1 l2 t.k t'.k (uRuleG g J1 J2)
  else 0

end Generic

/-- The numbers of a level-two certificate, rational. -/
structure QBlocks where
  /-- The kernel block `irrep λ` for `λ ≠ (0, 0)`. -/
  blk : (l : ℕ × ℕ) → Fin (lenL l) → Fin (lenL l) → ℚ
  /-- The reduced trivial block `D̂`. -/
  Dh : Fin 10 → Fin 10 → ℚ
  /-- The free vector `b`. -/
  b : Fin 11 → ℚ

/-- `padD` with rational entries: `0 ⊕ D̂`. -/
def padDQ (Dh : Fin 10 → Fin 10 → ℚ) (t t' : Fin 11) : ℚ :=
  Fin.cases 0 (fun i => Fin.cases 0 (fun j => Dh i j) t') t

/-- `vN` with rational entries: `v_N = −N e_{(0,0,0)} + e_{(1,0,0)}`. -/
def vNQ (N : ℕ) (t : Fin 11) : ℚ := if t.val = 0 then -(N : ℚ) else if t.val = 1 then 1 else 0

/-- `replBlock` with rational entries: the trivial block `0 ⊕ D̂ + v_N bᵗ + b v_Nᵗ`. -/
def replBlockQ (N : ℕ) (Dh : Fin 10 → Fin 10 → ℚ) (b : Fin 11 → ℚ) (t t' : Fin 11) : ℚ :=
  padDQ Dh t t' + vNQ N t * b t' + b t * vNQ N t'

/-- The numbers of a certificate as reals, `CertBlocks`. -/
noncomputable def QBlocks.toReal (D : QBlocks) : CertBlocks where
  blk l r c := (D.blk l r c : ℝ)
  Dh i j := (D.Dh i j : ℝ)
  b t := (D.b t : ℝ)

section Generic2

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- `ruleK` over `R`. -/
def ruleKG (D : QBlocks) {k : ℕ} (g : Fin k → Fin k → R) (J1 J2 : LS k) : R :=
  ∑ l ∈ lamS, ∑ r, ∑ c,
    algebraMap ℚ R (D.blk l r c) * ruleEntryG g l.1 l.2 (tupL l r) (tupL l c) J1 J2
    + ∑ t, ∑ t', algebraMap ℚ R (replBlockQ 24 D.Dh D.b t t') * ruleEntryG g 0 0 (tup0 t)
        (tup0 t') J1 J2

/-- `ruleA2_1` over `R`. -/
def ruleA2_1G (D : QBlocks) (g : Fin 1 → Fin 1 → R) : R :=
  2 * ruleKG D g .empty (.single 0) + ruleKG D g (.single 0) (.single 0)

/-- `ruleA2_2` over `R`. -/
def ruleA2_2G (D : QBlocks) (g : Fin 2 → Fin 2 → R) : R :=
  2 * ruleKG D g .empty (.pair 0 1) + 2 * ruleKG D g (.single 0) (.single 1)
    + 2 * ruleKG D g (.single 0) (.pair 0 1) + 2 * ruleKG D g (.single 1) (.pair 0 1)
    + ruleKG D g (.pair 0 1) (.pair 0 1)

/-- `ruleA2_3` over `R`. -/
def ruleA2_3G (D : QBlocks) (g : Fin 3 → Fin 3 → R) : R :=
  2 * ruleKG D g (.single 0) (.pair 1 2) + 2 * ruleKG D g (.single 1) (.pair 0 2)
    + 2 * ruleKG D g (.single 2) (.pair 0 1) + 2 * ruleKG D g (.pair 0 1) (.pair 0 2)
    + 2 * ruleKG D g (.pair 0 1) (.pair 1 2) + 2 * ruleKG D g (.pair 0 2) (.pair 1 2)

/-- `ruleA2_4` over `R`. -/
def ruleA2_4G (D : QBlocks) (g : Fin 4 → Fin 4 → R) : R :=
  2 * ruleKG D g (.pair 0 1) (.pair 2 3) + 2 * ruleKG D g (.pair 0 2) (.pair 1 3)
    + 2 * ruleKG D g (.pair 0 3) (.pair 1 2)

/-- `gram1` over `R`. -/
def gram1G : Fin 1 → Fin 1 → R := fun _ _ => 1
/-- `gram2` over `R`. -/
def gram2G (x : R) : Fin 2 → Fin 2 → R := ![![1, x], ![x, 1]]
/-- `gram3` over `R`. -/
def gram3G (x1 x2 x3 : R) : Fin 3 → Fin 3 → R := ![![1, x1, x2], ![x1, 1, x3], ![x2, x3, 1]]
/-- `gram4` over `R`. -/
def gram4G (x1 x2 x3 x4 x5 x6 : R) : Fin 4 → Fin 4 → R :=
  ![![1, x1, x2, x3], ![x1, 1, x4, x5], ![x2, x4, 1, x6], ![x3, x5, x6, 1]]

end Generic2

/-! ### On `ℝ`: the definitions of `D4Packing.SliceKernel` -/

lemma algebraMap_real (q : ℚ) : algebraMap ℚ ℝ q = (q : ℝ) := rfl

lemma pFileG_real (l1 l2 k1 k2 : ℕ) (σ ν : Fin 4 → ℝ) :
    pFileG l1 l2 k1 k2 σ ν = pFile l1 l2 k1 k2 σ ν := by
  unfold pFileG pFile
  congr 1

lemma zRuleG_real (l1 l2 w1 w2 : ℕ) (u : Fin 6 → ℝ) :
    zRuleG l1 l2 w1 w2 u = zRule l1 l2 w1 w2 u := by
  unfold zRuleG zRule
  split_ifs <;> exact pFileG_real _ _ _ _ _ _

lemma uRuleG_real {k : ℕ} (g : Fin k → Fin k → ℝ) (J1 J2 : LS k) :
    uRuleG g J1 J2 = uRule g J1 J2 := by
  cases J1 <;> cases J2 <;> rfl

lemma ruleEntryG_real {k : ℕ} (g : Fin k → Fin k → ℝ) (l1 l2 : ℕ) (t t' : Tup) (J1 J2 : LS k) :
    ruleEntryG g l1 l2 t t' J1 J2 = ruleEntry g l1 l2 t t' J1 J2 := by
  unfold ruleEntryG ruleEntry
  rw [uRuleG_real, zRuleG_real]

lemma replBlockQ_real (Dh : Fin 10 → Fin 10 → ℚ) (b : Fin 11 → ℚ) (t t' : Fin 11) :
    ((replBlockQ 24 Dh b t t' : ℚ) : ℝ) = replBlock 24 (fun i j => (Dh i j : ℝ))
    (fun t => (b t : ℝ)) t t' := by
  unfold replBlockQ replBlock
  have hp : ((padDQ Dh t t' : ℚ) : ℝ) = padD (fun i j => (Dh i j : ℝ)) t t' := by
    unfold padDQ padD
    refine Fin.cases ?_ (fun i => ?_) t
    · simp
    · refine Fin.cases ?_ (fun j => ?_) t' <;> simp
  have hv : ∀ s, ((vNQ 24 s : ℚ) : ℝ) = vN 24 s := by
    intro s; unfold vNQ vN; split_ifs <;> simp
  push_cast
  rw [hp, hv, hv]

lemma ruleKG_real (D : QBlocks) {k : ℕ} (g : Fin k → Fin k → ℝ) (J1 J2 : LS k) :
    ruleKG D g J1 J2 = ruleK D.toReal g J1 J2 := by
  unfold ruleKG ruleK
  simp only [algebraMap_real, ruleEntryG_real, replBlockQ_real]
  rfl

lemma ruleA2_1G_real (D : QBlocks) (g : Fin 1 → Fin 1 → ℝ) :
    ruleA2_1G D g = ruleA2_1 D.toReal g := by
  simp only [ruleA2_1G, ruleA2_1, ruleKG_real]
lemma ruleA2_2G_real (D : QBlocks) (g : Fin 2 → Fin 2 → ℝ) :
    ruleA2_2G D g = ruleA2_2 D.toReal g := by
  simp only [ruleA2_2G, ruleA2_2, ruleKG_real]
lemma ruleA2_3G_real (D : QBlocks) (g : Fin 3 → Fin 3 → ℝ) :
    ruleA2_3G D g = ruleA2_3 D.toReal g := by
  simp only [ruleA2_3G, ruleA2_3, ruleKG_real]
lemma ruleA2_4G_real (D : QBlocks) (g : Fin 4 → Fin 4 → ℝ) :
    ruleA2_4G D g = ruleA2_4 D.toReal g := by
  simp only [ruleA2_4G, ruleA2_4, ruleKG_real]

lemma gram1G_real : (gram1G : Fin 1 → Fin 1 → ℝ) = gram1 := rfl
lemma gram2G_real (x : ℝ) : gram2G x = gram2 x := by
  funext i j; fin_cases i <;> fin_cases j <;> rfl
lemma gram3G_real (x1 x2 x3 : ℝ) : gram3G x1 x2 x3 = gram3 x1 x2 x3 := by
  funext i j; fin_cases i <;> fin_cases j <;> rfl
lemma gram4G_real (x1 x2 x3 x4 x5 x6 : ℝ) : gram4G x1 x2 x3 x4 x5 x6 = gram4 x1 x2 x3 x4 x5 x6 := by
  funext i j; fin_cases i <;> fin_cases j <;> rfl

/-! ### Commuting with `ℚ`-algebra maps -/

section Nat

variable {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] (φ : R →ₐ[ℚ] S)

lemma map_pFileG (l1 l2 k1 k2 : ℕ) (σ ν : Fin 4 → R) :
    φ (pFileG l1 l2 k1 k2 σ ν) = pFileG l1 l2 k1 k2 (fun i => φ (σ i)) (fun i => φ (ν i)) := by
  unfold pFileG
  rw [map_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun m _ => ?_
  simp [ruleMonoG, map_mul, map_pow, AlgHom.commutes]

lemma map_sigUG (u : Fin 6 → R) : (fun i => φ (sigUG u i)) = sigUG (fun i => φ (u i)) := by
  funext i; fin_cases i <;> simp [sigUG]

lemma map_piUG (u : Fin 6 → R) : (fun i => φ (piUG u i)) = piUG (fun i => φ (u i)) := by
  funext i; fin_cases i <;> simp [piUG, map_ofNat]

lemma map_swapUG (u : Fin 6 → R) : (fun i => φ (swapUG u i)) = swapUG (fun i => φ (u i)) := by
  funext i; fin_cases i <;> simp [swapUG]

lemma map_zRuleG (l1 l2 w1 w2 : ℕ) (u : Fin 6 → R) :
    φ (zRuleG l1 l2 w1 w2 u) = zRuleG l1 l2 w1 w2 (fun i => φ (u i)) := by
  unfold zRuleG
  split_ifs
  · rw [map_pFileG, map_sigUG, map_piUG]
  · rw [map_pFileG, map_sigUG, map_piUG, map_swapUG]

lemma map_uRuleG {k : ℕ} (g : Fin k → Fin k → R) (J1 J2 : LS k) :
    (fun i => φ (uRuleG g J1 J2 i)) = uRuleG (fun a b => φ (g a b)) J1 J2 := by
  funext i
  cases J1 <;> cases J2 <;> fin_cases i <;> simp [uRuleG]

lemma map_ruleEntryG {k : ℕ} (g : Fin k → Fin k → R) (l1 l2 : ℕ) (t t' : Tup) (J1 J2 : LS k) :
    φ (ruleEntryG g l1 l2 t t' J1 J2) = ruleEntryG (fun a b => φ (g a b)) l1 l2 t t' J1 J2 := by
  unfold ruleEntryG
  split_ifs
  · rw [map_mul, map_mul, map_pow, map_pow, map_zRuleG, map_uRuleG]
    have h0 := congrFun (map_uRuleG φ g J1 J2) 0
    have h1 := congrFun (map_uRuleG φ g J1 J2) 1
    rw [h0, h1]
  · exact map_zero φ

lemma map_ruleKG (D : QBlocks) {k : ℕ} (g : Fin k → Fin k → R) (J1 J2 : LS k) :
    φ (ruleKG D g J1 J2) = ruleKG D (fun a b => φ (g a b)) J1 J2 := by
  unfold ruleKG
  simp only [map_add, map_sum, map_mul, AlgHom.commutes, map_ruleEntryG]

lemma map_ruleA2_1G (D : QBlocks) (g : Fin 1 → Fin 1 → R) :
    φ (ruleA2_1G D g) = ruleA2_1G D (fun a b => φ (g a b)) := by
  simp only [ruleA2_1G, map_add, map_mul, map_ofNat, map_ruleKG]
lemma map_ruleA2_2G (D : QBlocks) (g : Fin 2 → Fin 2 → R) :
    φ (ruleA2_2G D g) = ruleA2_2G D (fun a b => φ (g a b)) := by
  simp only [ruleA2_2G, map_add, map_mul, map_ofNat, map_ruleKG]
lemma map_ruleA2_3G (D : QBlocks) (g : Fin 3 → Fin 3 → R) :
    φ (ruleA2_3G D g) = ruleA2_3G D (fun a b => φ (g a b)) := by
  simp only [ruleA2_3G, map_add, map_mul, map_ofNat, map_ruleKG]
lemma map_ruleA2_4G (D : QBlocks) (g : Fin 4 → Fin 4 → R) :
    φ (ruleA2_4G D g) = ruleA2_4G D (fun a b => φ (g a b)) := by
  simp only [ruleA2_4G, map_add, map_mul, map_ofNat, map_ruleKG]

lemma map_gram1G : (fun a b => φ ((gram1G : Fin 1 → Fin 1 → R) a b)) = gram1G := by
  funext a b; simp [gram1G]
lemma map_gram2G (x : R) : (fun a b => φ (gram2G x a b)) = gram2G (φ x) := by
  funext a b; fin_cases a <;> fin_cases b <;> simp [gram2G]
lemma map_gram3G (x1 x2 x3 : R) :
    (fun a b => φ (gram3G x1 x2 x3 a b)) = gram3G (φ x1) (φ x2) (φ x3) := by
  funext a b; fin_cases a <;> fin_cases b <;> simp [gram3G]
lemma map_gram4G (x1 x2 x3 x4 x5 x6 : R) :
    (fun a b => φ (gram4G x1 x2 x3 x4 x5 x6 a b)) = gram4G (φ x1) (φ x2) (φ x3) (φ x4)
    (φ x5) (φ x6) := by
  funext a b; fin_cases a <;> fin_cases b <;> simp [gram4G]

end Nat

/-! ### From a decoded certificate -/

/-- The numbers of a decoded certificate, rational, each entry times `2^{−P}`. -/
def Cert.toQ (c : Cert) : QBlocks where
  blk l r col := (symEntry (c.block s!"irrep {l.1} {l.2}") r.val col.val : ℚ) * c.den
  Dh i j := (symEntry (c.block "irrep 0 0") i.val j.val : ℚ) * c.den
  b t := (c.freeZ s!"b_{t.val + 1}" : ℚ) * c.den

end D4Packing.Capture.Files
