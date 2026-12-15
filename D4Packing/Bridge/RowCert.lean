/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib
import D4Packing.Bridge.Rows
import D4Packing.Bridge.EigCert

/-!
# The certificates of the line tables

The certificate of a row of the line tables of Section D.6 for one pattern, in integers and
rationals only, in the form the deposit's program `check_lines.py` tests it (`DeadCert`,
`AliveCert`, `HalfFrameCert`), with the proofs that it gives the rows `RowDead`, `RowLive` and
`RowD4` of method (i), and hence a gap (`gap_of_lineRow`).
-/

namespace D4Packing.Bridge
open Finset
noncomputable section
open Classical

/-- A rational matrix as a real matrix. -/
def castM (M : Matrix (Fin 12) (Fin 12) ℚ) : Matrix (Fin 12) (Fin 12) ℝ :=
    Matrix.of fun i j => (M i j : ℝ)

/-- `⟨X, Y⟩ = Σ_{i,j} X_ij Y_ij` for rational matrices. -/
def frobQ (X Y : Matrix (Fin 12) (Fin 12) ℚ) : ℚ := ∑ i, ∑ j, X i j * Y i j

theorem frob_cast (X Y : Matrix (Fin 12) (Fin 12) ℚ) :
    frob (castM X) (castM Y) = (frobQ X Y : ℝ) := by
  simp [frob, frobQ, castM]

/-- The lower end of the cell of the entry `l` at cap `c` (rational form of `cellLo`). -/
def cellLoQ (l c : ℚ) : ℚ := if l = -(1 / 2) then -c else if l = 0 then -(1 / 4) else 1 / 4

/-- The upper end of the cell of the entry `l` at cap `c` (rational form of `cellHi`). -/
def cellHiQ (l c : ℚ) : ℚ := if l = -(1 / 2) then -(1 / 4) else if l = 0 then 1 / 4 else c

theorem cast_eq_neg_half (l : ℚ) : ((l : ℝ) = -(1 / 2)) ↔ l = -(1 / 2) := by
  constructor
  · intro h
    have : (l : ℝ) = ((-(1 / 2) : ℚ) : ℝ) := by rw [h]; norm_num
    exact_mod_cast this
  · intro h; rw [h]; norm_num

theorem cellLo_cast (l c : ℚ) : cellLo (l : ℝ) (c : ℝ) = (cellLoQ l c : ℝ) := by
  unfold cellLo cellLoQ
  by_cases h1 : l = -(1 / 2)
  · rw [if_pos h1, if_pos ((cast_eq_neg_half l).mpr h1)]; norm_num
  · rw [if_neg h1, if_neg (fun h => h1 ((cast_eq_neg_half l).mp h))]
    by_cases h2 : l = 0
    · rw [if_pos h2, if_pos (Rat.cast_eq_zero.mpr h2)]; norm_num
    · rw [if_neg h2, if_neg (fun h => h2 (Rat.cast_eq_zero.mp h))]; norm_num

theorem cellHi_cast (l c : ℚ) : cellHi (l : ℝ) (c : ℝ) = (cellHiQ l c : ℝ) := by
  unfold cellHi cellHiQ
  by_cases h1 : l = -(1 / 2)
  · rw [if_pos h1, if_pos ((cast_eq_neg_half l).mpr h1)]; norm_num
  · rw [if_neg h1, if_neg (fun h => h1 ((cast_eq_neg_half l).mp h))]
    by_cases h2 : l = 0
    · rw [if_pos h2, if_pos (Rat.cast_eq_zero.mpr h2)]; norm_num
    · rw [if_neg h2, if_neg (fun h => h2 (Rat.cast_eq_zero.mp h))]

/-- The matrix `B` of (D.5) for rational `L`, `Y`, `c` (rational form of `cellB`). -/
def cellBQ (L Y : Matrix (Fin 12) (Fin 12) ℚ) (c : ℚ) : Matrix (Fin 12) (Fin 12) ℚ :=
  Matrix.of fun i j => if i = j then 1 else
    if 0 ≤ Y i j then cellHiQ (L i j) c else cellLoQ (L i j) c

theorem cellB_cast (L Y : Matrix (Fin 12) (Fin 12) ℚ) (c : ℚ) :
    cellB (castM L) (castM Y) (c : ℝ) = castM (cellBQ L Y c) := by
  ext i j
  simp only [cellB, cellBQ, castM, Matrix.of_apply]
  by_cases hij : i = j
  · rw [if_pos hij, if_pos hij]; norm_num
  · rw [if_neg hij, if_neg hij]
    by_cases hy : 0 ≤ Y i j
    · have hy' : (0 : ℝ) ≤ ((Y i j : ℚ) : ℝ) := Rat.cast_nonneg.mpr hy
      rw [if_pos hy]
      exact (if_pos hy').trans (cellHi_cast _ _)
    · have hy' : ¬ (0 : ℝ) ≤ ((Y i j : ℚ) : ℝ) := fun h => hy (Rat.cast_nonneg.mp h)
      rw [if_neg hy]
      exact (if_neg hy').trans (cellLo_cast _ _)

/-- `⟨u_r, u_s⟩` as a rational number. -/
def rootG (r s : Fin 24) : ℚ := ((∑ c, root2 r c * root2 s c : ℤ) : ℚ) / 4

theorem rootG_comm (r s : Fin 24) : rootG r s = rootG s r := by
  unfold rootG
  congr 2
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _

/-- The Gram matrix `G⁰ = U Uᵗ` of the rows `u_ρ(0), …, u_ρ(11)`, as a rational matrix. -/
def gramQ (ρ : Fin 12 → Fin 24) : Matrix (Fin 12) (Fin 12) ℚ :=
    Matrix.of fun i j => rootG (ρ i) (ρ j)

theorem gramM_root (ρ : Fin 12 → Fin 24) : gramM (fun k => root (ρ k)) = castM (gramQ ρ) := by
  ext i j
  simp only [gramM, gramQ, castM, Matrix.of_apply, rootG]
  rw [inner_root]
  push_cast
  rfl

/-- Twelve roots, no two equal or opposite, form a half-frame. -/
theorem isHalfFrame_of_distinct (ρ : Fin 12 → Fin 24)
    (h : ∀ i j, i ≠ j → ρ i ≠ ρ j ∧ ρ i ≠ negIdx (ρ j)) : IsHalfFrame ρ := by
  have hinj : Function.Injective (hfMap ρ) := by
    rintro ⟨k, s⟩ ⟨l, s'⟩ he
    have key : k = l := by
      by_contra hkl
      cases s <;> cases s'
      · exact (h k l hkl).1 he
      · exact (h k l hkl).2 he
      · exact (h l k (Ne.symm hkl)).2 he.symm
      · have he' : negIdx (ρ k) = negIdx (ρ l) := he
        have := congrArg negIdx he'
        rw [negIdx_negIdx, negIdx_negIdx] at this
        exact (h k l hkl).1 this
    subst key
    cases s <;> cases s'
    · rfl
    · exact absurd (show ρ k = negIdx (ρ k) from he).symm (negIdx_ne _)
    · exact absurd (show negIdx (ρ k) = ρ k from he) (negIdx_ne _)
    · rfl
  have hbij : Function.Bijective (hfMap ρ) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp⟩
  intro r
  obtain ⟨⟨k, s⟩, hk⟩ := hbij.2 r
  have hk' : ρ k = r ∨ ρ k = negIdx r := by
    cases s
    · exact Or.inl hk
    · right
      have he' : negIdx (ρ k) = r := hk
      rw [← he', negIdx_negIdx]
  refine ⟨k, hk', ?_⟩
  intro k2 hk2
  by_contra hne
  obtain ⟨a1, a2⟩ := h k2 k hne
  rcases hk2 with e2 | e2 <;> rcases hk' with e1 | e1
  · exact a1 (e2.trans e1.symm)
  · exact a2 (by rw [e2, e1, negIdx_negIdx])
  · exact a2 (by rw [e2, e1])
  · exact a1 (e2.trans e1.symm)

/-- The integer matrix `y` at the scale `s`, as a rational matrix `y/s`. -/
def yQ (y : Matrix (Fin 12) (Fin 12) ℤ) (s : ℚ) : Matrix (Fin 12) (Fin 12) ℚ :=
  Matrix.of fun i j => (y i j : ℚ) / s

/-- The certificate of a row of the line tables that excludes the pattern `L`, as the deposit's
function `dead_bound` tests it: a symmetric integer matrix `y` (`Y = y/2^30`), an integer matrix
`T = D·(L − Y/2)` with `D > 0`, an eigenvalue certificate for `T` with value `tot`, and
`b < tot/(2D²) + ½⟨Y, L⟩ − ⅛‖Y‖_F² − ½⟨Y, B⟩`, `B` the ends of the cells of `L` at cap `c` chosen by
the sign of `Y`. -/
def DeadCert (L : Matrix (Fin 12) (Fin 12) ℚ) (c b : ℚ) : Prop :=
  ∃ (y T : Matrix (Fin 12) (Fin 12) ℤ) (Dn : ℕ) (tot : ℚ),
    (∀ i j, y i j = y j i) ∧ 0 < Dn
    ∧ (∀ i j, (T i j : ℚ) = Dn * (L i j - (y i j : ℚ) / 2 ^ 30 / 2))
    ∧ PhiCert T tot
    ∧ b < tot / (2 * (Dn : ℚ) ^ 2) + 1 / 2 * frobQ (yQ y (2 ^ 30)) L
        - 1 / 8 * frobQ (yQ y (2 ^ 30)) (yQ y (2 ^ 30))
        - 1 / 2 * frobQ (yQ y (2 ^ 30)) (cellBQ L (yQ y (2 ^ 30)) c)

/-- `μ = 1 + 2^30/λ̂` for the integer `λ̂` of the certificate. -/
def muQ (lam : ℕ) : ℚ := 1 + 2 ^ 30 / (lam : ℚ)

/-- `W = μL − G⁰ − Y′/2`, `Y′ = y/λ̂`. -/
def wQ (L : Matrix (Fin 12) (Fin 12) ℚ) (ρ : Fin 12 → Fin 24) (lam : ℕ)
    (y : Matrix (Fin 12) (Fin 12) ℤ) :
    Matrix (Fin 12) (Fin 12) ℚ :=
  Matrix.of fun i j => muQ lam * L i j - rootG (ρ i) (ρ j) - (y i j : ℚ) / (lam : ℚ) / 2

/-- The certificate of a row of the line tables with a half-frame for the pattern `L`, as the
deposit's functions `halfframe` and `alive_bound` test it: twelve roots `u_ρ(i)`, no two equal or
opposite (`G⁰` their Gram matrix), an integer `λ̂ > 0` (`μ = 1 + 2^30/λ̂`), a symmetric integer
matrix `y` (`Y′ = y/λ̂`), an integer matrix `T = D·W/(μ − 1)` with `W = μL − G⁰ − Y′/2`, an
eigenvalue certificate for `T` with value `tot`, and
`−(μ − 1) tot/(2D²) + ‖W‖_F²/(2(μ − 1)) + ½‖G⁰‖_F² − (μ/2)‖L‖_F² + μb + ½⟨Y′, B⟩ ≤ lim`. -/
def AliveCert (L : Matrix (Fin 12) (Fin 12) ℚ) (c b lim : ℚ) : Prop :=
  ∃ (ρ : Fin 12 → Fin 24) (lam : ℕ) (y T : Matrix (Fin 12) (Fin 12) ℤ) (Dn : ℕ) (tot : ℚ),
    (∀ i j, i ≠ j → ρ i ≠ ρ j ∧ ρ i ≠ negIdx (ρ j)) ∧ 0 < lam ∧ (∀ i j, y i j = y j i) ∧ 0 < Dn
    ∧ (∀ i j, (T i j : ℚ) = Dn * (wQ L ρ lam y i j / (muQ lam - 1)))
    ∧ PhiCert T tot
    ∧ -(muQ lam - 1) * (tot / (2 * (Dn : ℚ) ^ 2)) + frobQ (wQ L ρ lam y)
        (wQ L ρ lam y) / (2 * (muQ lam - 1))
        + 1 / 2 * frobQ (gramQ ρ) (gramQ ρ) - muQ lam / 2 * frobQ L L + muQ lam * b
        + 1 / 2 * frobQ (yQ y lam) (cellBQ L (yQ y lam) c) ≤ lim

/-- The certificate of the row of a pattern equal to the Gram matrix of a half-frame: twelve roots,
no two equal or opposite, with Gram matrix `L`, and `b ≤ lim`. -/
def HalfFrameCert (L : Matrix (Fin 12) (Fin 12) ℚ) (b lim : ℚ) : Prop :=
  ∃ ρ : Fin 12 → Fin 24, (∀ i j, i ≠ j → ρ i ≠ ρ j ∧ ρ i ≠ negIdx (ρ j))
    ∧ (∀ i j, L i j = rootG (ρ i) (ρ j)) ∧ b ≤ lim

theorem dead_sound {L : Matrix (Fin 12) (Fin 12) ℚ} {c b : ℚ} (hLs : ∀ i j, L i j = L j i)
    (h : DeadCert L c b) : RowDead (castM L) (c : ℝ) (b : ℝ) := by
  obtain ⟨y, T, Dn, tot, hy, hDn, hT, hphi, hb⟩ := h
  have hA : (castM L - (1 / 2 : ℝ) • castM (yQ y (2 ^ 30))).IsHermitian :=
    Matrix.IsHermitian.ext fun i j => by
      simp only [castM, yQ, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, star_trivial]
      rw [hLs j i, hy j i]
  refine ⟨castM (yQ y (2 ^ 30)), hA, ?_⟩
  have hDnR : (0 : ℝ) < (Dn : ℝ) := by exact_mod_cast hDn
  have hD := phiCert_sound hphi (Dn : ℝ) hDnR _ hA (fun i j => by
    have h1 := congrArg (Rat.cast : ℚ → ℝ) (hT i j)
    push_cast at h1
    simp only [castM, yQ, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    rw [h1]
    push_cast
    field_simp)
  have hbR : (b : ℝ) <
      (tot : ℝ) / (2 * (Dn : ℝ) ^ 2) + 1 / 2 * frob (castM (yQ y (2 ^ 30))) (castM L)
      - 1 / 8 * frob (castM (yQ y (2 ^ 30))) (castM (yQ y (2 ^ 30)))
      - 1 / 2 * frob (castM (yQ y (2 ^ 30))) (cellB (castM L) (castM (yQ y (2 ^ 30))) (c : ℝ)) := by
    rw [cellB_cast, frob_cast, frob_cast, frob_cast]
    have hbR := (Rat.cast_lt (K := ℝ)).mpr hb
    push_cast at hbR
    exact hbR
  linarith

theorem alive_sound {L : Matrix (Fin 12) (Fin 12) ℚ} {c b lim : ℚ} (hLs : ∀ i j, L i j = L j i)
    (h : AliveCert L c b lim) : RowLive (castM L) (c : ℝ) (b : ℝ) (lim : ℝ) := by
  obtain ⟨ρ, lam, y, T, Dn, tot, hρ, hlam, hy, hDn, hT, hphi, hb⟩ := h
  have hlamR : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast hlam
  have hlamQ : (0 : ℚ) < (lam : ℚ) := by exact_mod_cast hlam
  have hμ1Q : (0 : ℚ) < muQ lam - 1 := by unfold muQ; rw [add_sub_cancel_left]; positivity
  have hμ1 : (0 : ℝ) < ((muQ lam : ℚ) : ℝ) - 1 := by
    have : ((0 : ℚ) : ℝ) < ((muQ lam - 1 : ℚ) : ℝ) := Rat.cast_lt.mpr hμ1Q
    push_cast at this
    exact this
  have hwsym : ∀ i j, wQ L ρ lam y i j = wQ L ρ lam y j i := by
    intro i j
    simp only [wQ, Matrix.of_apply]
    rw [hLs i j, rootG_comm (ρ i) (ρ j), hy i j]
  set A : Matrix (Fin 12) (Fin 12) ℝ :=
    Matrix.of fun i j => (wQ L ρ lam y i j : ℝ) / (((muQ lam : ℚ) : ℝ) - 1) with hAdef
  have hA : A.IsHermitian := Matrix.IsHermitian.ext fun i j => by
    simp only [hAdef, Matrix.of_apply, star_trivial]
    rw [hwsym j i]
  have hW : ∀ i j, ((muQ lam : ℚ) : ℝ) * castM L i j - gramM (fun k => root (ρ k)) i j
      - 1 / 2 * castM (yQ y lam) i j = (wQ L ρ lam y i j : ℝ) := by
    intro i j
    rw [gramM_root]
    simp only [castM, yQ, wQ, gramQ, Matrix.of_apply]
    push_cast
    ring
  refine ⟨ρ, ((muQ lam : ℚ) : ℝ), castM (yQ y lam), A, hA,
      isHalfFrame_of_distinct ρ hρ, by linarith, ?_, ?_⟩
  · intro i j
    rw [hW]
    simp only [hAdef, Matrix.of_apply]
  · have hDnR : (0 : ℝ) < (Dn : ℝ) := by exact_mod_cast hDn
    have hD := phiCert_sound hphi (Dn : ℝ) hDnR A hA (fun i j => by
      have h1 := congrArg (Rat.cast : ℚ → ℝ) (hT i j)
      push_cast at h1
      simp only [hAdef, Matrix.of_apply]
      rw [h1]
      field_simp)
    have hsum : ∑ i, ∑ j, (((muQ lam : ℚ) : ℝ) * castM L i j - gramM (fun k => root (ρ k)) i j
        - 1 / 2 * castM (yQ y lam) i j) ^ 2 = (frobQ (wQ L ρ lam y) (wQ L ρ lam y) : ℝ) := by
      unfold frobQ
      push_cast
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hW]
      ring
    have hbR := (Rat.cast_le (K := ℝ)).mpr hb
    push_cast at hbR
    rw [hsum, gramM_root, cellB_cast, frob_cast, frob_cast, frob_cast]
    have h2 : (((muQ lam : ℚ) : ℝ) - 1) * ((tot : ℝ) / (2 * (Dn : ℝ) ^ 2))
        ≤ (((muQ lam : ℚ) : ℝ) - 1) * Dlow A hA 4 := mul_le_mul_of_nonneg_left hD hμ1.le
    linarith

theorem d4_sound {L : Matrix (Fin 12) (Fin 12) ℚ} {b lim : ℚ} (h : HalfFrameCert L b lim) :
    RowD4 (castM L) (b : ℝ) (lim : ℝ) := by
  obtain ⟨ρ, hρ, hL, hb⟩ := h
  refine ⟨ρ, isHalfFrame_of_distinct ρ hρ, fun i j => ?_, by exact_mod_cast hb⟩
  rw [gramM_root]
  simp only [castM, gramQ, Matrix.of_apply]
  rw [hL i j]

/-- The certificate of the row `(c, b)` of the line tables for the patterns `Ls`, with value `X`
(Section D.6, "Line tables"), as `check_lines.py` tests it: every pattern has a certificate that
excludes it, or one with a half-frame or as the Gram matrix of a half-frame, with bound at most
`X + 10⁻⁶`. -/
def LineRowCheck {ι : Type} (Ls : ι → Matrix (Fin 12) (Fin 12) ℚ) (c b X : ℚ) : Prop :=
  ∀ k : ι, DeadCert (Ls k) c b ∨ AliveCert (Ls k) c b (X + 1 / 10 ^ 6) ∨
      HalfFrameCert (Ls k) b (X + 1 / 10 ^ 6)

/-- `X′ ≤ L_lim(R², Σ̄)` from its test without square roots, as the deposit's function `passes`
makes it: with `A = R²/2` and `p² = Σ̄(R² − Σ̄)`, `r = 3A − A²/2 − p²/2 − X′ ≥ 0` and
`(3 − A)² p² ≤ r²`. -/
theorem le_Llim {X' s R2 : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ R2 / 2) (hR : R2 / 2 ≤ 3)
    (hr : 0 ≤ 3 * (R2 / 2) - (R2 / 2) ^ 2 / 2 - s * (R2 - s) / 2 - X')
    (hsq : (3 - R2 / 2) ^ 2 * (s * (R2 - s))
      ≤ (3 * (R2 / 2) - (R2 / 2) ^ 2 / 2 - s * (R2 - s) / 2 - X') ^ 2) : X' ≤ Llim R2 s := by
  unfold Llim tzero
  have ha2 : Real.sqrt (2 * R2 - 2 * s) ^ 2 = 2 * R2 - 2 * s := Real.sq_sqrt (by linarith)
  have hb2 : Real.sqrt (2 * s) ^ 2 = 2 * s := Real.sq_sqrt (by linarith)
  have ha0 := Real.sqrt_nonneg (2 * R2 - 2 * s)
  have hb0 := Real.sqrt_nonneg (2 * s)
  set a := Real.sqrt (2 * R2 - 2 * s)
  set bq := Real.sqrt (2 * s)
  have hp0 : 0 ≤ a * bq / 2 := by positivity
  have hp2 : (a * bq / 2) ^ 2 = s * (R2 - s) := by
    have : (a * bq / 2) ^ 2 = a ^ 2 * bq ^ 2 / 4 := by ring
    rw [this, ha2, hb2]; ring
  have ht : ((a - bq) / 2) ^ 2 = R2 / 2 - a * bq / 2 := by
    have : ((a - bq) / 2) ^ 2 = (a ^ 2 + bq ^ 2) / 4 - a * bq / 2 := by ring
    rw [this, ha2, hb2]; ring
  have h4 : ((a - bq) / 2) ^ 4 = (R2 / 2 - a * bq / 2) ^ 2 := by rw [← ht]; ring
  rw [ht, h4]
  have hkey : (3 - R2 / 2) * (a * bq / 2)
      ≤ 3 * (R2 / 2) - (R2 / 2) ^ 2 / 2 - s * (R2 - s) / 2 - X' := by
    refine (abs_le_of_sq_le_sq' ?_ hr).2
    rw [mul_pow, hp2]
    exact hsq
  nlinarith [hkey, hp2]

/-- Method (i) from a row of the line tables (Section D.4): if the conclusion of Lemma D.6 holds for
the patterns `Ls` at the bound `bd`, `b ≤ bd`, the row `(c, b)` with value `X` has its certificate,
`X + 10⁻⁶ ≤ L_lim(3/4, Σ̄)` by the test without square roots, and `c` bounds the cross inner
products for `Σ ≤ Σ̄` (Lemma D.2), then `b` is a gap at `(Σ̄, 3/4)`. (With Lemma D.4 as a
hypothesis.) -/
theorem gap_of_lineRow {ι : Type} {Ls : ι → Matrix (Fin 12) (Fin 12) ℚ} {bd : ℝ}
    (hc26 : RoundCover (fun k => castM (Ls k)) bd) (hLs : ∀ k i j, Ls k i j = Ls k j i)
    (hLd : ∀ k i, Ls k i i = 1) (hG : LemGramframe) {c b X s : ℚ} (hb : (b : ℝ) ≤ bd)
    (hs0 : 0 ≤ s) (hs : s ≤ 3 / 8)
    (hr : 0 ≤ 3 * (3 / 8 : ℚ) - (3 / 8) ^ 2 / 2 - s * (3 / 4 - s) / 2 - (X + 1 / 10 ^ 6))
    (hsq : (3 - 3 / 8 : ℚ) ^ 2 * (s * (3 / 4 - s))
      ≤ (3 * (3 / 8 : ℚ) - (3 / 8) ^ 2 / 2 - s * (3 / 4 - s) / 2 - (X + 1 / 10 ^ 6)) ^ 2)
    (hca : (318 / 625 : ℝ) ≤ c)
    (hc : (87 / 100 : ℝ) ≤ c ∨ ((s : ℝ) ≤ 49 / 50 ∧ kappaA ((s : ℝ) / 2) ≤ c))
    (h : LineRowCheck Ls c b X) : IsGap (b : ℝ) (s : ℝ) (3 / 4) := by
  have hs0R : (0 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs0
  have hsR : (s : ℝ) ≤ (3 / 4 : ℝ) / 2 := by
    have := (Rat.cast_le (K := ℝ)).mpr hs
    push_cast at this
    linarith
  have hrR := (Rat.cast_le (K := ℝ)).mpr hr
  have hsqR := (Rat.cast_le (K := ℝ)).mpr hsq
  push_cast at hrR hsqR
  have hlim : ((X + 1 / 10 ^ 6 : ℚ) : ℝ) ≤ Llim (3 / 4) (s : ℝ) := by
    push_cast
    refine le_Llim hs0R hsR (by norm_num) ?_ ?_
    · norm_num at hrR ⊢; linarith
    · norm_num at hsqR ⊢; nlinarith [hsqR]
  refine gap_of_rows hc26 (fun k i j => by simp only [castM, Matrix.of_apply]; rw [hLs k i j])
    (fun k i =>
        by simp only [castM, Matrix.of_apply]; rw [hLd k i]; norm_num) hG hb hs0R hsR (by norm_num)
    hlim (fun W hW hm hS i j hij hns => cross_abs_le hW hm hS hca hc hij hns) (fun k => ?_)
  rcases h k with hd | ha | h4
  · exact Or.inl (dead_sound (hLs k) hd)
  · exact Or.inr (Or.inl (alive_sound (hLs k) ha))
  · exact Or.inr (Or.inr (d4_sound h4))

end

end D4Packing.Bridge
