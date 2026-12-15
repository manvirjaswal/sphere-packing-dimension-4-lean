/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib
import D4Packing.Engine.Radial.Basic
import D4Packing.Basic.Weight

/-!
# Proposition E.4: the radial bound

The setting of Section E.5: two classes of `n_0` and `n_1` points with half-norms `h = s/2` in
intervals `[h̲_r, h̄_r] ⊂ [1, 1.32]` (`hlo r`, `hhi r`) and the coordinate
`ξ = (h − h̲_r)/(h̄_r − h̲_r)`; the vectors `β_y`, `α̃_y`, a radial certificate (`RadCert`) and its
rows `R_r` (`rowD`) and `R_rl` (`rowP`); and Proposition E.4 (`thm_radial`), with Lemma 4.1 (a) as
the hypothesis `MatZonalPSD`. The inequality `radial_core` serves Proposition E.5 as well.
-/

namespace D4Packing.Radial
open Finset Matrix D4Packing.PackingBounds

/-! ## The setting of Section E.5 -/

/-- Two classes, of `n0` and `n1` points, with half-norm intervals
`[h̲_r, h̄_r] = [hlo r, hhi r]`. -/
structure RadClasses where
  n0 : ℕ
  n1 : ℕ
  hlo : Fin 2 → ℝ
  hhi : Fin 2 → ℝ

namespace RadClasses
variable (C : RadClasses)

/-- The intervals satisfy `[h̲_r, h̄_r] ⊂ [1, 1.32]` and `h̲_r < h̄_r`. -/
def ok : Prop := ∀ r, 1 ≤ C.hlo r ∧ C.hlo r < C.hhi r ∧ C.hhi r ≤ 1.32

/-- The number `n_r` of points of class `r`. -/
def n (r : Fin 2) : ℕ := if r = 0 then C.n0 else C.n1

/-- The points: class `0` indexed by `Fin n0`, class `1` (the outer points) by `Fin n1`. -/
abbrev Pt := Fin C.n0 ⊕ Fin C.n1

/-- The half-norm `h = h̲_r + ξ (h̄_r − h̲_r)` with coordinate `ξ` in class `r`. -/
def hOf (r : Fin 2) (ξ : ℝ) : ℝ := C.hlo r + ξ * (C.hhi r - C.hlo r)

/-- The coordinate `ξ = (h − h̲_r)/(h̄_r − h̲_r)` of the half-norm `h` in class `r`. -/
noncomputable def xiOf (r : Fin 2) (h : ℝ) : ℝ := (h - C.hlo r) / (C.hhi r - C.hlo r)

end RadClasses

variable {C : RadClasses}

/-- The class of a point. -/
def cls : C.Pt → Fin 2
  | Sum.inl _ => 0
  | Sum.inr _ => 1

/-- The rank `i` of a point among the outer points: `0` in class `0`, and `i + 1` for the outer
point labeled `i : Fin n1`. -/
def rank : C.Pt → ℕ
  | Sum.inl _ => 0
  | Sum.inr i => i.val + 1

/-- The index set of `β ∈ ℝ^{1+2m}`: `none` is the reserved coordinate `0`, and `some (r, j)` is
entry `j + 1` of block `r`. -/
abbrev I0 (m : ℕ) := Option (Fin 2 × Fin m)
/-- The index set of `α̃ ∈ ℝ^{2m+2}`: `(r, j)` is entry `j` of block `r`, for `j = 0, …, m`. -/
abbrev I1 (m : ℕ) := Fin 2 × Fin (m + 1)

/-- The unit vector `e` of the coordinate `0`. -/
def eV (m : ℕ) : I0 m → ℝ := fun i => if i = none then 1 else 0

/-- The vector `β_y`, with the entries `(ξ − r)^k`, `k = 1, …, m`, in block `r` and zero
elsewhere. -/
def betaV (m : ℕ) (r : Fin 2) (ξ : ℝ) : I0 m → ℝ
  | none => 0
  | some p => if p.1 = r then (ξ - (r.val : ℝ)) ^ (p.2.val + 1) else 0

/-- The vector `α̃_y`, with the entries `(ξ − r)^k`, `k = 0, …, m`, in block `r` and zero
elsewhere. -/
def alphaV (m : ℕ) (r : Fin 2) (ξ : ℝ) : I1 m → ℝ :=
  fun p => if p.1 = r then (ξ - (r.val : ℝ)) ^ p.2.val else 0

/-- A radial certificate: matrices `M₀` of size `1 + 2m` and `M_k` of size `2m + 2` for
`1 ≤ k ≤ k_max`, functions `f_rl(ξ)` (polynomials in the paper), and numbers `β*_i` and `ε_τ` for
the three types of pairs (positive semidefiniteness is `RadCert.psd`). -/
structure RadCert (m : ℕ) where
  kmax : ℕ
  M0 : Matrix (I0 m) (I0 m) ℝ
  M : ℕ → Matrix (I1 m) (I1 m) ℝ
  f : Fin 2 → Fin 2 → ℝ → ℝ
  bstar : ℕ → ℝ
  eps00 : ℝ
  eps01 : ℝ
  eps11 : ℝ

namespace RadCert
variable {m : ℕ} (R : RadCert m)

/-- The number `ε_rl = ε_τ` of the type `τ = {r, l}`. -/
def eps (r l : Fin 2) : ℝ :=
    if r = 0 ∧ l = 0 then R.eps00 else if r = 1 ∧ l = 1 then R.eps11 else R.eps01

/-- The matrices `M₀` and `M_k`, `1 ≤ k ≤ k_max`, are positive semidefinite. -/
def psd : Prop := R.M0.PosSemidef ∧ ∀ k ∈ Icc 1 R.kmax, (R.M k).PosSemidef

end RadCert

variable {m : ℕ}

/-- The one-point row `R_r(ξ)` of Section E.5 for a point of rank `i`, with a function `K` in place
of `K₁`. -/
def rowD (C : RadClasses) (R : RadCert m) (K : ℝ → ℝ) (r : Fin 2) (i : ℕ) (ξ : ℝ) : ℝ :=
  K (2 * C.hOf r ξ) + 2 * (eV m ⬝ᵥ (R.M0 *ᵥ betaV m r ξ)) + betaV m r ξ ⬝ᵥ (R.M0 *ᵥ betaV m r ξ)
    + ∑ k ∈ Icc 1 R.kmax, alphaV m r ξ ⬝ᵥ (R.M k *ᵥ alphaV m r ξ)
    + 2 * ∑ l : Fin 2, ((C.n l : ℝ) - if l = r then 1 else 0) * R.f r l ξ - R.bstar i

/-- The pair row `R_rl(ξ, ξ', x)` of Section E.5. -/
noncomputable def rowP (R : RadCert m) (r l : Fin 2) (ξ ξ' x : ℝ) : ℝ :=
  betaV m r ξ ⬝ᵥ (R.M0 *ᵥ betaV m l ξ')
    + ∑ k ∈ Icc 1 R.kmax, Zk k x * (alphaV m r ξ ⬝ᵥ (R.M k *ᵥ alphaV m l ξ'))
    - R.f r l ξ - R.f l r ξ' - R.eps r l

/-- The bound `(h² + h'² − 1)/(2hh')` that separation gives on the cosine at half-norms `h`,
`h'`. -/
noncomputable def kappaH (h h' : ℝ) : ℝ := (h ^ 2 + h' ^ 2 - 1) / (2 * h * h')

/-- The direction `y/|y|` of a point. -/
noncomputable def unitv (y : E4) : E4 := ‖y‖⁻¹ • y

/-- The configurations of Proposition E.4: mutual distances at least `2`, half-norms in the class
intervals, and the half-norm of the outer point labeled `i` at least `φ_i`. -/
def Admissible (C : RadClasses) (φ : Fin C.n1 → ℝ) (y : C.Pt → E4) : Prop :=
  (∀ a b, a ≠ b → 2 ≤ ‖y a - y b‖) ∧ (∀ a, C.hlo (cls a) ≤ ‖y a‖ / 2 ∧ ‖y a‖ / 2 ≤ C.hhi (cls a)) ∧
    (∀ i, φ i ≤ ‖y (Sum.inr i)‖ / 2)

/-- The sum `2 Σ_τ n_τ ε_τ`, `n_τ` being the number of pairs of type `τ`. -/
noncomputable def epsTotal (C : RadClasses) (R : RadCert m) : ℝ :=
  2 * ((C.n0.choose 2 : ℝ) * R.eps00 + ((C.n0 : ℝ) * C.n1) * R.eps01 +
      (C.n1.choose 2 : ℝ) * R.eps11)

/-! ## Finite-sum algebra -/

theorem sum_split {ι : Type} [Fintype ι] [DecidableEq ι] (F : ι → ι → ℝ) :
    ∑ a, ∑ b, F a b = ∑ a, F a a + ∑ a, ∑ b ∈ univ.erase a, F a b := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_erase_eq_sub (mem_univ a)]; ring

/-- The identity in the proof of Proposition E.4: the one-point rows summed over the points and the
pair rows over the ordered pairs. -/
theorem core_identity {ι m1 m2 : Type} [Fintype ι] [DecidableEq ι] [Fintype m1] [Fintype m2]
    (M0 : Matrix m1 m1 ℝ) (hM0 : ∀ v w, qf M0 v w = qf M0 w v) (Ms : ℕ → Matrix m2 m2 ℝ)
        (S : Finset ℕ)
    (Z : ℕ → ι → ι → ℝ) (hZ : ∀ k ∈ S, ∀ a, Z k a a = 1)
    (e : m1 → ℝ) (β : ι → m1 → ℝ) (α : ι → m2 → ℝ) (Kv bs X : ι → ℝ) (g eps Y : ι → ι → ℝ) :
    ∑ a, (Kv a + 2 * qf M0 e (β a) + qf M0 (β a) (β a) + ∑ k ∈ S, qf (Ms k) (α a) (α a)
        + 2 * ∑ b ∈ univ.erase a, g a b - bs a + X a)
      + ∑ a, ∑ b ∈ univ.erase a, (qf M0 (β a) (β b) + ∑ k ∈ S, Z k a b * qf (Ms k) (α a) (α b)
        - g a b - g b a - eps a b + Y a b)
    = ∑ a, Kv a + (qf M0 (e + ∑ a, β a) (e + ∑ a, β a)
        + ∑ k ∈ S, ∑ a, ∑ b, Z k a b * qf (Ms k) (α a) (α b))
      - qf M0 e e - ∑ a, bs a - ∑ a, ∑ b ∈ univ.erase a, eps a b
      + (∑ a, X a + ∑ a, ∑ b ∈ univ.erase a, Y a b) := by
  have hβ : qf M0 (e + ∑ a, β a) (e + ∑ a, β a) = qf M0 e e + 2 * ∑ a, qf M0 e (β a)
      + (∑ a, qf M0 (β a) (β a) + ∑ a, ∑ b ∈ univ.erase a, qf M0 (β a) (β b)) := by
    rw [qf_add_left, qf_add_right, qf_add_right, qf_sum_right, qf_sum_left, qf_sum_left]
    simp only [qf_sum_right]
    have hs := sum_split (fun a b => qf M0 (β a) (β b))
    have : ∑ a, qf M0 (β a) e = ∑ a, qf M0 e (β a) := Finset.sum_congr rfl fun a _ => hM0 _ _
    linarith
  have hα : ∑ k ∈ S, ∑ a, ∑ b, Z k a b * qf (Ms k) (α a) (α b)
      = ∑ a, ∑ k ∈ S, qf (Ms k) (α a) (α a)
        + ∑ a, ∑ b ∈ univ.erase a, ∑ k ∈ S, Z k a b * qf (Ms k) (α a) (α b) := by
    have h1 : ∑ k ∈ S, ∑ a, ∑ b, Z k a b * qf (Ms k) (α a) (α b)
        = ∑ a, ∑ b, ∑ k ∈ S, Z k a b * qf (Ms k) (α a) (α b) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
    rw [h1, sum_split]
    congr 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k hk => ?_
    rw [hZ k hk a, one_mul]
  have hg : ∑ a, ∑ b ∈ univ.erase a, g b a = ∑ a, ∑ b ∈ univ.erase a, g a b := by
    have h1 := sum_split (fun a b => g b a)
    have h2 := sum_split g
    have h3 : ∑ a, ∑ b, g b a = ∑ a, ∑ b, g a b := Finset.sum_comm
    linarith
  rw [hβ, hα]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hg]
  ring

section count
variable (C)

theorem sum_cls (g : Fin 2 → ℝ) : ∑ b : C.Pt, g (cls b) = (C.n0 : ℝ) * g 0 + (C.n1 : ℝ) * g 1 := by
  simp [Fintype.sum_sum_type, cls]

theorem sum_erase_cls (a : C.Pt) (g : Fin 2 → ℝ) :
    ∑ b ∈ univ.erase a, g (cls b) = ∑ l : Fin 2,
        ((C.n l : ℝ) - if l = cls a then 1 else 0) * g l := by
  rw [Finset.sum_erase_eq_sub (mem_univ a), sum_cls, Fin.sum_univ_two]
  cases a <;> simp [cls, RadClasses.n] <;> ring

theorem sum_eps (R : RadCert m) :
    ∑ a : C.Pt, ∑ b ∈ univ.erase a, R.eps (cls a) (cls b) = epsTotal C R := by
  have h : ∀ a : C.Pt, ∑ b ∈ univ.erase a, R.eps (cls a) (cls b)
      = (C.n0 : ℝ) * R.eps (cls a) 0 + (C.n1 : ℝ) * R.eps (cls a) 1 - R.eps (cls a) (cls a) := by
    intro a
    rw [Finset.sum_erase_eq_sub (mem_univ a), sum_cls C (fun l => R.eps (cls a) l)]
  simp only [h, Fintype.sum_sum_type, cls, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, epsTotal,
        Nat.cast_choose_two,
    RadCert.eps]
  norm_num
  ring

end count

/-! ## Geometry: directions, normalized coordinates, the separation bound -/

theorem norm_unitv {y : E4} (hy : y ≠ 0) : ‖unitv y‖ = 1 := by
  unfold unitv; exact norm_smul_inv_norm hy

theorem inner_unitv (y z : E4) : inner ℝ (unitv y) (unitv z) = inner ℝ y z / (‖y‖ * ‖z‖) := by
  unfold unitv
  rw [real_inner_smul_left, real_inner_smul_right]
  field_simp

theorem cos_sep {y z : E4} (hy : 0 < ‖y‖) (hz : 0 < ‖z‖) (hs : 2 ≤ ‖y - z‖) :
    -1 ≤ inner ℝ (unitv y) (unitv z) ∧ inner ℝ (unitv y) (unitv z) ≤
        kappaH (‖y‖ / 2) (‖z‖ / 2) := by
  constructor
  · have h := abs_real_inner_le_norm (unitv y) (unitv z)
    rw [norm_unitv (norm_pos_iff.mp hy), norm_unitv (norm_pos_iff.mp hz)] at h
    linarith [neg_abs_le (inner ℝ (unitv y) (unitv z))]
  · have h1 := norm_sub_sq_real y z
    have h2 : (4 : ℝ) ≤ ‖y - z‖ ^ 2 := by nlinarith
    rw [inner_unitv, kappaH, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hy hz]

variable (C)

theorem hOf_xiOf (hC : C.ok) (r : Fin 2) (h : ℝ) : C.hOf r (C.xiOf r h) = h := by
  have := (hC r).2.1
  unfold RadClasses.hOf RadClasses.xiOf
  field_simp [sub_ne_zero.mpr (ne_of_gt this)]
  ring

theorem xiOf_mem (hC : C.ok) (r : Fin 2) {h : ℝ} (h1 : C.hlo r ≤ h) (h2 : h ≤ C.hhi r) :
    C.xiOf r h ∈ Set.Icc (0 : ℝ) 1 := by
  have := (hC r).2.1
  unfold RadClasses.xiOf
  constructor
  · exact div_nonneg (by linarith) (by linarith)
  · rw [div_le_one (by linarith)]; linarith

theorem norm_pos_of_adm (hC : C.ok) {φ : Fin C.n1 → ℝ} {y : C.Pt → E4} (hy : Admissible C φ y)
    (a : C.Pt) :
    0 < ‖y a‖ := by
  have := (hy.2.1 a).1; have := (hC (cls a)).1; linarith

/-! ## The core inequality -/

/-- The inequality in the proofs of Propositions E.4 and E.5: if each one-point row plus a term
`X a`, and each pair row plus a term `Y a b`, is nonpositive on the configuration, then the sum of
`K` over the points plus these terms is at most `eᵗM₀e + Σ_y β*_{i(y)} + 2 Σ_τ n_τ ε_τ`. -/
theorem radial_core (hpos : MatZonalPSD) (hC : C.ok) (R : RadCert m) (hR : R.psd) (φ : Fin C.n1 → ℝ)
    (K : ℝ → ℝ) (X : C.Pt → ℝ) (Y : C.Pt → C.Pt → ℝ) (y : C.Pt → E4) (hy : Admissible C φ y)
    (hD : ∀ a, rowD C R K (cls a) (rank a) (C.xiOf (cls a) (‖y a‖ / 2)) + X a ≤ 0)
    (hP : ∀ a b, a ≠ b → rowP R (cls a) (cls b) (C.xiOf (cls a) (‖y a‖ / 2))
        (C.xiOf (cls b) (‖y b‖ / 2))
      (inner ℝ (unitv (y a)) (unitv (y b))) + Y a b ≤ 0) :
    ∑ a, K ‖y a‖ + (∑ a, X a + ∑ a, ∑ b ∈ univ.erase a, Y a b)
      ≤ eV m ⬝ᵥ (R.M0 *ᵥ eV m) + ∑ a : C.Pt, R.bstar (rank a) + epsTotal C R := by
  set ξ : C.Pt → ℝ := fun a => C.xiOf (cls a) (‖y a‖ / 2) with hξ
  set β : C.Pt → I0 m → ℝ := fun a => betaV m (cls a) (ξ a) with hβ
  set α : C.Pt → I1 m → ℝ := fun a => alphaV m (cls a) (ξ a) with hα
  set Z : ℕ → C.Pt → C.Pt → ℝ := fun k a b => Zk k (inner ℝ (unitv (y a)) (unitv (y b))) with hZ
  have hne : ∀ a, y a ≠ 0 := fun a => norm_pos_iff.mp (norm_pos_of_adm C hC hy a)
  have hZ1 : ∀ k ∈ Icc 1 R.kmax, ∀ a, Z k a a = 1 := by
    intro k _ a
    simp only [hZ, real_inner_self_eq_norm_sq, norm_unitv (hne a), one_pow, Zk_one]
  have hDa : ∀ a, rowD C R K (cls a) (rank a) (ξ a) = K ‖y a‖ + 2 * qf R.M0 (eV m) (β a)
      + qf R.M0 (β a) (β a) + ∑ k ∈ Icc 1 R.kmax, qf (R.M k) (α a) (α a)
      + 2 * ∑ b ∈ univ.erase a, R.f (cls a) (cls b) (ξ a) - R.bstar (rank a) := by
    intro a
    have h2 : 2 * C.hOf (cls a) (ξ a) = ‖y a‖ := by
      simp only [hξ, hOf_xiOf C hC]; ring
    rw [sum_erase_cls C a (fun l => R.f (cls a) l (ξ a))]
    simp only [rowD, h2, dot_mulVec_eq_qf, hβ, hα]
  have hPa : ∀ a b, rowP R (cls a) (cls b) (ξ a) (ξ b) (inner ℝ (unitv (y a)) (unitv (y b)))
      = qf R.M0 (β a) (β b) + ∑ k ∈ Icc 1 R.kmax, Z k a b * qf (R.M k) (α a) (α b)
        - R.f (cls a) (cls b) (ξ a) - R.f (cls b) (cls a) (ξ b) - R.eps (cls a) (cls b) := by
    intro a b
    simp only [rowP, dot_mulVec_eq_qf, hβ, hα, hZ]
  have hsum : ∑ a, (rowD C R K (cls a) (rank a) (ξ a) + X a)
      + ∑ a, ∑ b ∈ univ.erase a, (rowP R (cls a) (cls b) (ξ a) (ξ b)
        (inner ℝ (unitv (y a)) (unitv (y b))) + Y a b) ≤ 0 := by
    have h1 : ∑ a, (rowD C R K (cls a) (rank a) (ξ a) + X a) ≤ 0 :=
      Finset.sum_nonpos fun a _ => hD a
    have h2 : ∑ a, ∑ b ∈ univ.erase a, (rowP R (cls a) (cls b) (ξ a) (ξ b)
        (inner ℝ (unitv (y a)) (unitv (y b))) + Y a b) ≤ 0 :=
      Finset.sum_nonpos fun a _ => Finset.sum_nonpos fun b hb =>
          hP a b (Finset.ne_of_mem_erase hb).symm
    linarith
  have hid := core_identity R.M0 (qf_comm hR.1) R.M (Icc 1 R.kmax) Z hZ1 (eV m) β α
    (fun a => K ‖y a‖) (fun a => R.bstar (rank a)) X (fun a b => R.f (cls a) (cls b) (ξ a))
    (fun a b => R.eps (cls a) (cls b)) Y
  simp only [← hDa, ← hPa] at hid
  have hS0 : 0 ≤ qf R.M0 (eV m + ∑ a, β a) (eV m + ∑ a, β a) := qf_nonneg hR.1 _
  have hS1 : 0 ≤ ∑ k ∈ Icc 1 R.kmax, ∑ a, ∑ b, Z k a b * qf (R.M k) (α a) (α b) := by
    refine Finset.sum_nonneg fun k hk => ?_
    have h := hpos (I1 m) C.Pt (R.M k) (hR.2 k hk) (fun a => unitv (y a)) α k
        (Finset.mem_Icc.mp hk).1
      (fun a => norm_unitv (hne a))
    simp only [dot_mulVec_eq_qf] at h
    simpa only [hZ, mul_comm] using h
  rw [dot_mulVec_eq_qf, ← sum_eps C R]
  linarith

/-! ## Proposition E.4 -/

/-- Proposition E.4 with any function `K` in place of `K₁`. -/
theorem radial_K (hpos : MatZonalPSD) (hC : C.ok) (R : RadCert m) (hR : R.psd) (φ : Fin C.n1 → ℝ)
    (K : ℝ → ℝ)
    (hD0 : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, rowD C R K 0 0 ξ ≤ 0)
    (hD1 : ∀ i : Fin C.n1, ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
        φ i ≤ C.hOf 1 ξ → rowD C R K 1 (i.val + 1) ξ ≤ 0)
    (hP : ∀ (r l : Fin 2) (ξ ξ' x : ℝ), ξ ∈ Set.Icc (0 : ℝ) 1 → ξ' ∈ Set.Icc (0 : ℝ) 1 → -1 ≤ x →
      x ≤ kappaH (C.hOf r ξ) (C.hOf l ξ') → rowP R r l ξ ξ' x ≤ 0)
    (y : C.Pt → E4) (hy : Admissible C φ y) :
    ∑ a, K ‖y a‖ ≤ eV m ⬝ᵥ (R.M0 *ᵥ eV m) + ∑ a : C.Pt, R.bstar (rank a) + epsTotal C R := by
  have h := radial_core C hpos hC R hR φ K (fun _ => 0) (fun _ _ => 0) y hy ?_ ?_
  · simpa using h
  · intro a
    have hm := xiOf_mem C hC (cls a) (hy.2.1 a).1 (hy.2.1 a).2
    rcases a with i | i
    · simpa [cls, rank] using hD0 _ hm
    · have hf : φ i ≤ C.hOf 1 (C.xiOf 1 (‖y (Sum.inr i)‖ / 2)) := by
        rw [hOf_xiOf C hC]; exact hy.2.2 i
      simpa [rank, cls] using hD1 i _ hm hf
  · intro a b hab
    have hs := cos_sep (norm_pos_of_adm C hC hy a) (norm_pos_of_adm C hC hy b) (hy.1 a b hab)
    have := hP (cls a) (cls b) _ _ _ (xiOf_mem C hC (cls a) (hy.2.1 a).1 (hy.2.1 a).2)
      (xiOf_mem C hC (cls b) (hy.2.1 b).1 (hy.2.1 b).2) hs.1
      (by rw [hOf_xiOf C hC, hOf_xiOf C hC]; exact hs.2)
    simpa using this

/-- **Proposition E.4.** Suppose `R_r ≤ 0` on `[0, 1]` (for the outer point of rank `i`, on the
half-norms at least a given lower bound `φ_i`), and `R_rl ≤ 0` for `ξ, ξ' ∈ [0, 1]` and
`−1 ≤ x ≤ (h² + h'² − 1)/(2hh')`. Then every `n_0 + n_1` points of `ℝ⁴` at mutual distances at least
`2`, with half-norms in the class intervals (and the `i`-th smallest outer half-norm at least
`φ_i`), satisfy `Σ_y K₁(s_y) ≤ eᵗM₀e + Σ_y β*_{i(y)} + 2 Σ_τ n_τ ε_τ`, where `n_τ` is the number of
pairs of type `τ`. (Lemma 4.1 (a) is the hypothesis `hpos`, discharged in `Final.lean`; the outer
points carry labels, and the bound `φ_i` applies to the point labeled `i`, which is the paper's
condition when the labels follow the order of the half-norms.) -/
theorem thm_radial (hpos : MatZonalPSD) (hC : C.ok) (R : RadCert m) (hR : R.psd) (φ : Fin C.n1 → ℝ)
    (hD0 : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, rowD C R K1 0 0 ξ ≤ 0)
    (hD1 : ∀ i : Fin C.n1, ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
        φ i ≤ C.hOf 1 ξ → rowD C R K1 1 (i.val + 1) ξ ≤ 0)
    (hP : ∀ (r l : Fin 2) (ξ ξ' x : ℝ), ξ ∈ Set.Icc (0 : ℝ) 1 → ξ' ∈ Set.Icc (0 : ℝ) 1 → -1 ≤ x →
      x ≤ kappaH (C.hOf r ξ) (C.hOf l ξ') → rowP R r l ξ ξ' x ≤ 0)
    (y : C.Pt → E4) (hy : Admissible C φ y) :
    ∑ a, K1 ‖y a‖ ≤ eV m ⬝ᵥ (R.M0 *ᵥ eV m) + ∑ a : C.Pt, R.bstar (rank a)
      + 2 * ((C.n0.choose 2 : ℝ) * R.eps00 + ((C.n0 : ℝ) * C.n1) * R.eps01
        + (C.n1.choose 2 : ℝ) * R.eps11) :=
  radial_K C hpos hC R hR φ K1 hD0 hD1 hP y hy

end D4Packing.Radial
