/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.SliceKernel.Certificates.AsmLemmas
import D4Packing.SliceKernel.Certificates.Certificate
import D4Packing.SliceKernel.Certificates.ToSlices

/-!
# The assembly of a certificate is the kernel

Under the zonal identity for the deposit's polynomials (`ZonalFilesAgree`), the assembly
`ruleA2_k` of a level-two certificate at `k` unit vectors equals the sum of the kernel `KC` of the
certificate (its blocks rescaled by the singleton factor `2^{λ₁}`, its trivial block replaced) over
the pairs of sets of at most two of the points whose union is all `k` (`matches_of_checks`). With
the positivity of the kernel this gives the inequality of the proof of Proposition 5.7 on every
code (`kernelStep_of_deposit`, Section D.6).
-/

namespace D4Packing.SlicePolynomials
open D4Packing.SliceKernel D4Packing.Capture MvPolynomial Matrix

noncomputable section

variable {k : ℕ}

/-! ### Points of labeled sets -/

/-- The first point `J(1)` of a labeled set. -/
def e1 (p : Fin k → R4) : LS k → R4
  | .empty => 0
  | .single i => p i
  | .pair i _ => p i

/-- The second point `J(2)` of a labeled set (`J(2) = J(1)` for a singleton). -/
def e2 (p : Fin k → R4) : LS k → R4
  | .empty => 0
  | .single i => p i
  | .pair _ j => p j

/-- The set of points of a labeled set. -/
def toS (p : Fin k → R4) : LS k → Sub2
  | .empty => .empty
  | .single i => .single (p i)
  | .pair i j => .pair (p i) (p j)

/-- `⟨J(1), J(2)⟩` (and `1` for the empty set). -/
def selfG (g : Fin k → Fin k → ℝ) : LS k → ℝ
  | .empty => 1
  | .single i => g i i
  | .pair i j => g i j

theorem uRule_0 (g : Fin k → Fin k → ℝ) (J1 J2 : LS k) : uRule g J1 J2 0 = selfG g J1 := by
  cases J1 <;> cases J2 <;> rfl

theorem uRule_1 (g : Fin k → Fin k → ℝ) (J1 J2 : LS k) : uRule g J1 J2 1 = selfG g J2 := by
  cases J1 <;> cases J2 <;> rfl

theorem uRule_nonempty (p : Fin k → R4) (g : Fin k → Fin k → ℝ)
    (hg : ∀ i j, g i j = dot (p i) (p j))
    (J1 J2 : LS k) (h1 : J1 ≠ .empty) (h2 : J2 ≠ .empty) :
    uRule g J1 J2 = ![dot (e1 p J1) (e2 p J1), dot (e1 p J2) (e2 p J2), dot (e1 p J1) (e1 p J2),
      dot (e1 p J1) (e2 p J2), dot (e2 p J1) (e1 p J2), dot (e2 p J1) (e2 p J2)] := by
  cases J1 <;> cases J2 <;> simp_all [uRule, e1, e2]

theorem sz_toS (p : Fin k → R4) (J : LS k) : sz (toS p J) = J.card := by cases J <;> rfl

theorem toS_ne (p : Fin k → R4) (J : LS k) (h : J ≠ .empty) : toS p J ≠ .empty := by
  cases J <;> simp_all [toS]

theorem selfG_pow (p : Fin k → R4) (g : Fin k → Fin k → ℝ) (hg : ∀ i j, g i j = dot (p i) (p j))
    (hp : ∀ i, dot (p i) (p i) = 1) (t : Tup) (J : LS k) (h : J ≠ .empty) :
    selfG g J ^ t.j = jp t (toS p J) := by
  cases J with
  | empty => exact absurd rfl h
  | single i => simp [selfG, jp, toS, hg, hp]
  | pair i j => simp [selfG, jp, toS, hg]

theorem e_unit1 (p : Fin k → R4) (hp : ∀ i, dot (p i) (p i) = 1) (J : LS k) (h : J ≠ .empty) :
    dot (e1 p J) (e1 p J) = 1 := by
  cases J <;> simp_all [e1]

theorem e_unit2 (p : Fin k → R4) (hp : ∀ i, dot (p i) (p i) = 1) (J : LS k) (h : J ≠ .empty) :
    dot (e2 p J) (e2 p J) = 1 := by
  cases J <;> simp_all [e2]

theorem orth_e (p : Fin k → R4) (hp : ∀ i, dot (p i) (p i) = 1) (J : LS k) (h : J ≠ .empty) :
    dot (e1 p J + e2 p J) (e1 p J - e2 p J) = 0 := by
  rw [dot_add_sub, e_unit1 p hp J h, e_unit2 p hp J h, sub_self]

/-! ### The zonal entry by the rule is the frame kernel -/

/-- Under the zonal identity, the zonal entry of the evaluation rule at two non-empty labeled sets
of unit vectors is the frame kernel at the columns `J(1) ± J(2)` (both orders of `w₁, w₂`). -/
theorem zRule_eq (hZ : ZonalFilesAgree) (p : Fin k → R4) (g : Fin k → Fin k → ℝ)
    (hg : ∀ i j, g i j = dot (p i) (p j)) (hp : ∀ i, dot (p i) (p i) = 1) (l1 l2 : ℕ) (t t' : Tup)
    (ft : TupFacts l1 l2 t) (ft' : TupFacts l1 l2 t') (J1 J2 : LS k) (h1 : J1 ≠ .empty)
    (h2 : J2 ≠ .empty) :
    zRule l1 l2 t.k t'.k (uRule g J1 J2)
      = Zfr l1 l2 t.k t'.k (e1 p J1 + e2 p J1) (e1 p J1 - e2 p J1) (e1 p J2 + e2 p J2)
          (e1 p J2 - e2 p J2) := by
  rw [uRule_nonempty p g hg J1 J2 h1 h2]
  unfold zRule
  split_ifs with hk
  · rw [sigU_pts, piU_pts _ _ _ _ (e_unit1 p hp J1 h1) (e_unit2 p hp J1 h1) (e_unit1 p hp J2 h2)
      (e_unit2 p hp J2 h2)]
    exact hZ l1 l2 t.k t'.k ft.h21 ft.h14 hk ft.hk ft.he ft'.he _ _ _ _ (orth_e p hp J1 h1)
      (orth_e p hp J2 h2)
  · rw [swapU_pts, sigU_pts, piU_pts _ _ _ _ (e_unit1 p hp J2 h2) (e_unit2 p hp J2 h2)
      (e_unit1 p hp J1 h1) (e_unit2 p hp J1 h1), Zfr_symm]
    exact hZ l1 l2 t'.k t.k ft.h21 ft.h14 (le_of_lt (not_le.1 hk)) ft'.hk ft'.he ft.he _ _ _ _
      (orth_e p hp J2 h2) (orth_e p hp J1 h1)

/-- The singleton factor of a tuple: `2^{λ₁}` on the singletons' tuple `(1,0,0)`, `1` otherwise. -/
def dfac (l1 : ℕ) (t : Tup) : ℝ := if t.i = 1 then 2 ^ l1 else 1

theorem two_smul_eq (x : R4) : x + x = (2 : ℝ) • x := (two_smul ℝ x).symm

/-- The columns `J(1) ± J(2)` of the evaluation rule against the columns of `psi`, first frame:
they differ by the singleton factor. -/
theorem Zfr_rule1 (p : Fin k → R4) (l1 l2 : ℕ) (t : Tup) (ft : TupFacts l1 l2 t) (k' : ℕ) (J : LS k)
    (h : J ≠ .empty) (hi : t.i = J.card) (a' b' : R4) :
    Zfr l1 l2 t.k k' (e1 p J + e2 p J) (e1 p J - e2 p J) a' b'
      = dfac l1 t * Zfr l1 l2 t.k k' (colA (toS p J)) (colB (toS p J)) a' b' := by
  cases J with
  | empty => exact absurd rfl h
  | single i =>
    have hi1 : t.i = 1 := hi
    obtain ⟨hl2, hk0⟩ := ft.h1 hi1
    simp only [e1, e2, toS, colA, colB, sub_self, dfac, ite_eq_left hi1]
    rw [two_smul_eq, Zfr_smul1, hl2, hk0]
    simp
  | pair i j =>
    have hi2 : t.i = 2 := hi
    simp [e1, e2, toS, colA, colB, dfac, hi2]

/-- The same, second frame. -/
theorem Zfr_rule2 (p : Fin k → R4) (l1 l2 : ℕ) (t' : Tup) (ft : TupFacts l1 l2 t') (kk : ℕ)
    (J : LS k) (h : J ≠ .empty) (hi : t'.i = J.card) (a b : R4) :
    Zfr l1 l2 kk t'.k a b (e1 p J + e2 p J) (e1 p J - e2 p J)
      = dfac l1 t' * Zfr l1 l2 kk t'.k a b (colA (toS p J)) (colB (toS p J)) := by
  cases J with
  | empty => exact absurd rfl h
  | single i =>
    have hi1 : t'.i = 1 := hi
    obtain ⟨hl2, hk0⟩ := ft.h1 hi1
    simp only [e1, e2, toS, colA, colB, sub_self, dfac, ite_eq_left hi1]
    rw [two_smul_eq, Zfr_smul3, hl2, hk0]
    simp
  | pair i j =>
    have hi2 : t'.i = 2 := hi
    simp [e1, e2, toS, colA, colB, dfac, hi2]

/-- One entry of a non-trivial block: the entry of the evaluation rule is the entry of the zonal
matrix, rescaled by the singleton factors. -/
theorem ruleEntry_eq (hZ : ZonalFilesAgree) (p : Fin k → R4) (g : Fin k → Fin k → ℝ)
    (hg : ∀ i j, g i j = dot (p i) (p j)) (hp : ∀ i, dot (p i) (p i) = 1) (l1 l2 : ℕ)
    (hl : ¬ (l1 = 0 ∧ l2 = 0)) (t t' : Tup) (ft : TupFacts l1 l2 t) (ft' : TupFacts l1 l2 t')
    (J1 J2 : LS k) :
    ruleEntry g l1 l2 t t' J1 J2 = dfac l1 t * dfac l1 t' * Z l1 l2 t t' (toS p J1) (toS p J2) := by
  by_cases e1' : J1 = .empty
  · subst e1'
    have hti : t.i ≠ 0 := fun h0 => hl (ft.h0 h0)
    rw [ruleEntry, ite_eq_right (fun h => hti h.1),
        Z_ne_sz_left _ _ _ _ _ _ (by simpa [toS, sz] using hti), mul_zero]
  by_cases e2' : J2 = .empty
  · subst e2'
    have hti : t'.i ≠ 0 := fun h0 => hl (ft'.h0 h0)
    rw [ruleEntry, ite_eq_right (fun h => hti h.2),
        Z_ne_sz_right _ _ _ _ _ _ (by simpa [toS, sz] using hti), mul_zero]
  by_cases hi : t.i = J1.card ∧ t'.i = J2.card
  · rw [ruleEntry, ite_eq_left hi, uRule_0, uRule_1,
      zRule_eq hZ p g hg hp l1 l2 t t' ft ft' J1 J2 e1' e2',
      Zfr_rule1 p l1 l2 t ft _ J1 e1' hi.1, Zfr_rule2 p l1 l2 t' ft' _ J2 e2' hi.2,
      selfG_pow p g hg hp t J1 e1', selfG_pow p g hg hp t' J2 e2',
      Z_nonempty l1 l2 t t' _ _ (toS_ne p J1 e1') (toS_ne p J2 e2') (by rw [sz_toS]; exact hi.1)
        (by rw [sz_toS]; exact hi.2)]
    ring
  · rw [ruleEntry, ite_eq_right hi]
    by_cases h1 : t.i = J1.card
    · have h2 : t'.i ≠ J2.card := fun h2 => hi ⟨h1, h2⟩
      rw [Z_ne_sz_right _ _ _ _ _ _ (by rw [sz_toS]; exact h2), mul_zero]
    · rw [Z_ne_sz_left _ _ _ _ _ _ (by rw [sz_toS]; exact h1), mul_zero]

/-! ### The trivial block -/

theorem psi0_toS (p : Fin k → R4) (g : Fin k → Fin k → ℝ) (hg : ∀ i j, g i j = dot (p i) (p j))
    (hp : ∀ i, dot (p i) (p i) = 1) (t : Tup) (J : LS k) :
    psi0 t (toS p J) = if t.i = J.card then selfG g J ^ t.j else 0 := by
  cases J with
  | empty => simp [psi0, toS, selfG, LS.card]
  | single i => simp [psi0, toS, selfG, LS.card, hg, hp]
  | pair i j => simp [psi0, toS, selfG, LS.card, hg]

theorem zRule_0000 (u : Fin 6 → ℝ) : zRule 0 0 0 0 u = 1 := by
  simp [zRule, pFile_0000]

/-- One entry of the trivial block: the entry of the evaluation rule is the entry of the zonal
matrix (with no hypothesis: the deposit's `P_{(0,0),0,0} = 1` is a kernel computation). -/
theorem ruleEntry_triv (p : Fin k → R4) (g : Fin k → Fin k → ℝ)
    (hg : ∀ i j, g i j = dot (p i) (p j))
    (hp : ∀ i, dot (p i) (p i) = 1) (t t' : Fin 11) (J1 J2 : LS k) :
    ruleEntry g 0 0 (tup0 t) (tup0 t') J1 J2 = Z 0 0 (tup0 t) (tup0 t') (toS p J1) (toS p J2) := by
  rw [Z_trivial _ _ (tup0_k t) (tup0_k t'), psi0_toS p g hg hp, psi0_toS p g hg hp, ruleEntry,
    tup0_k, tup0_k, zRule_0000, uRule_0, uRule_1]
  split_ifs <;> simp_all

/-! ### The rescaled blocks -/

/-- The singleton factors of the block `l`. -/
def dvec (l : ℕ × ℕ) (r : Fin (lenL l)) : ℝ := dfac l.1 (tupL l r)

/-- The blocks of the kernel of a certificate: `diag(d) · B · diag(d)` (the evaluation of a
singleton `{x}` as the pair `{x, x}` multiplies the singletons' row and column by `2^{λ₁}`). -/
def Fsc (D : CertBlocks) (l : ℕ × ℕ) : Matrix (Fin (lenL l)) (Fin (lenL l)) ℝ :=
  diagonal (dvec l) * D.blk l * diagonal (dvec l)

theorem Fsc_apply (D : CertBlocks) (l : ℕ × ℕ) (r c : Fin (lenL l)) :
    Fsc D l r c = dvec l r * D.blk l r c * dvec l c := by
  simp [Fsc, mul_diagonal, diagonal_mul]

theorem Fsc_psd (D : CertBlocks) (l : ℕ × ℕ) (h : (D.blk l).PosSemidef) : (Fsc D l).PosSemidef := by
  have := h.mul_mul_conjTranspose_same (diagonal (dvec l))
  simpa [Fsc, diagonal_conjTranspose] using this

/-- The kernel of a certificate: the blocks `Fsc` and the replaced trivial block, `N = 24`. -/
def KC (D : CertBlocks) : Sub2 → Sub2 → ℝ :=
  KernR lamS Prod.fst Prod.snd (fun l => Fin (lenL l)) tupL (Fsc D) 24 D.Dh D.b

/-- The kernel `ruleK` of the evaluation rule at a pair of labeled sets is the kernel `KC` at
their points. -/
theorem ruleK_eq (hZ : ZonalFilesAgree) (D : CertBlocks) (p : Fin k → R4) (g : Fin k → Fin k → ℝ)
    (hg : ∀ i j, g i j = dot (p i) (p j)) (hp : ∀ i, dot (p i) (p i) = 1) (J1 J2 : LS k) :
    ruleK D g J1 J2 = KC D (toS p J1) (toS p J2) := by
  unfold ruleK KC KernR Kern
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun l hl => Finset.sum_congr rfl fun r _ =>
      Finset.sum_congr rfl fun c _ => ?_
    have hl0 : ¬ (l.1 = 0 ∧ l.2 = 0) := fun h => (Finset.mem_erase.1 hl).1 (Prod.ext h.1 h.2)
    rw [ruleEntry_eq hZ p g hg hp l.1 l.2 hl0 _ _ (tupL_facts l hl r) (tupL_facts l hl c),
        Fsc_apply]
    simp only [dvec]
    ring
  · refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
    rw [ruleEntry_triv p g hg hp]

/-! ### Symmetry -/

theorem padD_symm (Dh : Matrix (Fin 10) (Fin 10) ℝ) (hD : ∀ i j, Dh i j = Dh j i) (t t' : Fin 11) :
    padD Dh t t' = padD Dh t' t := by
  refine Fin.cases ?_ (fun i => ?_) t <;> refine Fin.cases ?_ (fun j => ?_) t' <;> simp [padD, hD]

theorem KernR_symm {Λ : Type*} (S : Finset Λ) (l1 l2 : Λ → ℕ) (T : Λ → Type*) [∀ a, Fintype (T a)]
    (tup : ∀ a, T a → Tup) (F : ∀ a, Matrix (T a) (T a) ℝ)
    (hF : ∀ a ∈ S, ∀ t t', F a t t' = F a t' t)
    (N : ℕ) (Dh : Matrix (Fin 10) (Fin 10) ℝ) (hD : ∀ i j, Dh i j = Dh j i) (b : Fin 11 → ℝ)
    (J J' : Sub2) : KernR S l1 l2 T tup F N Dh b J J' = KernR S l1 l2 T tup F N Dh b J' J := by
  unfold KernR Kern
  congr 1
  · refine Finset.sum_congr rfl fun a ha => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
    rw [hF a ha t t', Z_symm]
  · conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
    have : replBlock N Dh b t t' = replBlock N Dh b t' t := by
      simp only [replBlock]
      rw [padD_symm Dh hD t t']
      ring
    rw [this, Z_symm]

theorem symm_of_psd {n : Type*} [Fintype n] (M : Matrix n n ℝ) (h : M.PosSemidef) (i j : n) :
    M i j = M j i := by
  have := h.isHermitian.apply i j
  simpa using this.symm

theorem KC_symm (D : CertBlocks) (hb : ∀ l ∈ lamS, (D.blk l).PosSemidef) (hD : D.Dh.PosSemidef)
    (J J' : Sub2) : KC D J J' = KC D J' J :=
  KernR_symm _ _ _ _ _ _ (fun l hl t t' => symm_of_psd _ (Fsc_psd D l (hb l hl)) t t') _ _
    (symm_of_psd _ hD) _ J J'

/-! ### The certificate's polynomials are the union sums -/

theorem KC_empty (D : CertBlocks) : KC D .empty .empty = -48 * D.b 0 := by
  unfold KC
  rw [KernR_empty]
  · norm_num
  · intro l hl h
    exact (Finset.mem_erase.1 hl).1 (Prod.ext h.1 h.2)

/-- Under the zonal identity, the conditions `DepositChecks` give `KernelMatches` for the kernel
`KC` of the certificate. -/
theorem matches_of_checks (hZ : ZonalFilesAgree) (C : SliceCertSem) (D : CertBlocks)
    (hC : DepositChecks C D) : KernelMatches C (KC D) := by
  have hb : ∀ l ∈ lamS, (D.blk l).PosSemidef := fun l hl => (hC.pd l hl).posSemidef
  have hS := KC_symm D hb hC.pdD.posSemidef
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hC.K0, KC_empty]
  · intro x hx
    have hp : ∀ i : Fin 1, dot (![x] i) (![x] i) = 1 := fun i => by fin_cases i; simpa using hx
    have hg : ∀ i j : Fin 1, gram1 i j = dot (![x] i) (![x] j) := fun i j => by
      fin_cases i; fin_cases j; simp [gram1, hx]
    rw [hC.A1, ruleA2_1, ruleK_eq hZ D _ _ hg hp, ruleK_eq hZ D _ _ hg hp]
    simp only [toS, k1p, Matrix.cons_val_zero]
    rw [hS (.single x) .empty]
    ring
  · intro x y hx hy
    have hp : ∀ i : Fin 2, dot (![x, y] i) (![x, y] i) = 1 := fun i => by fin_cases i <;> simpa
    have hg : ∀ i j : Fin 2, gram2 (dot x y) i j = dot (![x, y] i) (![x, y] j) := fun i j => by
      fin_cases i <;> fin_cases j <;> simp [gram2, hx, hy, dot_comm]
    rw [hC.A2, ruleA2_2]
    simp only [ruleK_eq hZ D _ _ hg hp, toS, k2p, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hS (.pair x y) .empty, hS (.single y) (.single x), hS (.pair x y) (.single x),
      hS (.pair x y) (.single y)]
    ring
  · intro x y z hx hy hz
    have hp : ∀ i : Fin 3, dot (![x, y, z] i) (![x, y, z] i) = 1 := fun i => by
      fin_cases i <;> simpa
    have hg : ∀ i j : Fin 3, gram3 (dot x y) (dot x z) (dot y z) i j
        = dot (![x, y, z] i) (![x, y, z] j) :=
      fun i j => by fin_cases i <;> fin_cases j <;> simp [gram3, hx, hy, hz, dot_comm]
    rw [hC.A3, ruleA2_3]
    simp only [ruleK_eq hZ D _ _ hg hp, toS, k3p, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
    rw [hS (.pair y z) (.single x), hS (.pair x z) (.single y), hS (.pair x y) (.single z),
      hS (.pair x z) (.pair x y), hS (.pair y z) (.pair x y), hS (.pair y z) (.pair x z)]
    ring
  · intro x y z w hx hy hz hw
    have hp : ∀ i : Fin 4, dot (![x, y, z, w] i) (![x, y, z, w] i) = 1 := fun i => by
      fin_cases i <;> simpa
    have hg : ∀ i j : Fin 4, gram4 (dot x y) (dot x z) (dot x w) (dot y z) (dot y w) (dot z w) i j
        = dot (![x, y, z, w] i) (![x, y, z, w] j) := fun i j => by
      fin_cases i <;> fin_cases j <;> simp [gram4, hx, hy, hz, hw, dot_comm]
    rw [hC.A4, ruleA2_4]
    simp only [ruleK_eq hZ D _ _ hg hp, toS, k4p, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
    rw [hS (.pair z w) (.pair x y), hS (.pair y w) (.pair x z), hS (.pair y z) (.pair x w)]
    ring

/-- The level-two inequality for a certificate of the deposit (Section D.6, the proof of
Proposition 5.7): if the zonal identity holds for the deposit's polynomials (`ZonalFilesAgree`) and
the certificate meets the conditions `DepositChecks` (its constant is `−48 b_1`, its polynomials
`𝒜₂K_k` are the assembly from its blocks, and its blocks are positive definite), then for every
code `W` of 24 unit vectors at cap `1003/2000`,
`0 ≤ K(∅,∅) + 24 𝒜₂K₁ + Σ_{i<j} 𝒜₂K₂ + Σ_{i<j<k} 𝒜₂K₃ + Σ_{i<j<k<l} 𝒜₂K₄`. -/
theorem kernelStep_of_deposit (C : SliceCertSem) (D : CertBlocks) (hZ : ZonalFilesAgree)
    (hC : DepositChecks C D) : KernelStep C :=
  kernelStep_of_match C lamS Prod.fst Prod.snd (fun l => Fin (lenL l)) tupL (Fsc D)
    (fun l hl => Fsc_psd D l (hC.pd l hl).posSemidef) D.Dh hC.pdD.posSemidef D.b
    (matches_of_checks hZ C D hC)

end

end D4Packing.SlicePolynomials
