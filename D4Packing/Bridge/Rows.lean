/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Bridge.PatternGap
import D4Packing.Bridge.LineTab
import D4Packing.Bridge.FullError
import D4Packing.Bridge.LemmaD2

/-!
# Method (i): gaps from the line tables

Method (i) of Section D.4 with the line tables of Section D.6, from statements about the eigenvalues
of explicit matrices only. For each pattern, a row of the line tables either excludes it by (D.5)
with no cuts (`RowDead`), or gives a half-frame and a bound on `E_all` from the inequality of the
line tables (`RowLive`), or the pattern is the Gram matrix of a half-frame (`RowD4`); if every
pattern has such a row with bound at most `L_lim`, then `e` is a gap (`gap_of_rows`). Also the cap
`c` on the cross inner products that Lemma D.2 gives (`cross_abs_le`).
-/

namespace D4Packing.Bridge
open Finset
noncomputable section
open Classical

/-- The lower end of the cell of the entry `l ∈ {−½, 0, ½}` at cap `c`, the cells being `[−c, −¼]`,
`[−¼, ¼]` and `[¼, c]`. -/
def cellLo (l c : ℝ) : ℝ := if l = -(1 / 2) then -c else if l = 0 then -(1 / 4) else 1 / 4

/-- The upper end of the cell of the entry `l ∈ {−½, 0, ½}` at cap `c`. -/
def cellHi (l c : ℝ) : ℝ := if l = -(1 / 2) then -(1 / 4) else if l = 0 then 1 / 4 else c

theorem cell_bounds {l x c : ℝ} (h : InCell l x) (hx : |x| ≤ c) :
    cellLo l c ≤ x ∧ x ≤ cellHi l c := by
  have hx' := abs_le.mp hx
  unfold cellLo cellHi
  rcases h with ⟨rfl, h1⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1⟩
  · simp only [↓reduceIte]
    exact ⟨hx'.1, h1⟩
  · have e : ¬ ((0 : ℝ) = -(1 / 2)) := by norm_num
    simp only [e, ↓reduceIte]
    exact ⟨h1, h2⟩
  · have e1 : ¬ ((1 / 2 : ℝ) = -(1 / 2)) := by norm_num
    have e2 : ¬ ((1 / 2 : ℝ) = 0) := by norm_num
    simp only [e1, e2, ↓reduceIte]
    exact ⟨h1, hx'.2⟩

/-- The matrix `B` of (D.5): the end of each cell of `L` chosen by the sign of `Y`, and `B_ii = 1`.
-/
def cellB (L Y : Matrix (Fin 12) (Fin 12) ℝ) (c : ℝ) : Matrix (Fin 12) (Fin 12) ℝ :=
  Matrix.of fun i j => if i = j then 1 else if 0 ≤ Y i j then cellHi (L i j) c else cellLo (L i j) c

theorem cellB_valid (V : Fin 12 → E4) (hV : ∀ k, ‖V k‖ = 1)
    (L Y : Matrix (Fin 12) (Fin 12) ℝ) (c : ℝ)
    (hcell : ∀ i j, i ≠ j → InCell (L i j) (inner ℝ (V i) (V j)))
    (hcap : ∀ i j, i ≠ j → |inner ℝ (V i) (V j)| ≤ c) (i j : Fin 12) :
    Y i j * (gramM V i j - cellB L Y c i j) ≤ 0 := by
  simp only [gramM, cellB, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, inner_self_of_unit (hV i)]
    simp
  · rw [ite_eq_right hij]
    obtain ⟨h1, h2⟩ := cell_bounds (hcell i j hij) (hcap i j hij)
    exact cell_end h1 h2

/-- A row of the line tables that excludes the pattern `L` at cap `c` and bound `b` (Section D.6,
"Line tables"): a matrix `Y` for which the right side of (D.5), with no cuts, exceeds `b`. -/
def RowDead (L : Matrix (Fin 12) (Fin 12) ℝ) (c b : ℝ) : Prop :=
  ∃ (Y : Matrix (Fin 12) (Fin 12) ℝ) (hA : (L - (1 / 2 : ℝ) • Y).IsHermitian),
    b < Dlow (L - (1 / 2 : ℝ) • Y) hA 4 + 1 / 2 * frob Y L - 1 / 8 * frob Y Y
      - 1 / 2 * frob Y (cellB L Y c)

/-- A row of the line tables with a half-frame for the pattern `L` at cap `c` and bound `b`, with
value at most `lim` (Section D.6, "Line tables"): a half-frame `U_L` (rows `u_ρ(k)`, Gram matrix
`G⁰`), `μ > 1` and `Y` for which the right side of the inequality of the line tables is at most
`lim`. -/
def RowLive (L : Matrix (Fin 12) (Fin 12) ℝ) (c b lim : ℝ) : Prop :=
  ∃ (ρ : Fin 12 → Fin 24) (μ : ℝ) (Y A : Matrix (Fin 12) (Fin 12) ℝ) (hA : A.IsHermitian),
    IsHalfFrame ρ ∧ 1 < μ
    ∧ (∀ i j, A i j = (μ * L i j - gramM (fun k => root (ρ k)) i j - 1 / 2 * Y i j) / (μ - 1))
    ∧ -(μ - 1) * Dlow A hA 4
        + (∑ i, ∑ j,
            (μ * L i j - gramM (fun k => root (ρ k)) i j - 1 / 2 * Y i j) ^ 2) / (2 * (μ - 1))
        + 1 / 2 * frob (gramM fun k => root (ρ k)) (gramM fun k => root (ρ k)) - μ / 2 * frob L L
        + μ * b + 1 / 2 * frob Y (cellB L Y c) ≤ lim

/-- The row of a pattern equal to the Gram matrix `U_L U_Lᵗ` of a half-frame, for which
`E_all = Λ ≤ b` (Section D.6, "Line tables"): a half-frame whose Gram matrix is `L`, and `b ≤ lim`.
-/
def RowD4 (L : Matrix (Fin 12) (Fin 12) ℝ) (b lim : ℝ) : Prop :=
  ∃ ρ : Fin 12 → Fin 24, IsHalfFrame ρ ∧ (∀ i j, L i j = gramM (fun k => root (ρ k)) i j) ∧ b ≤ lim

/-- Method (i) gives a gap (Section D.4): let `Ls` be symmetric matrices with unit diagonal for
which the conclusion of Lemma D.6 holds at the bound `bd` (the 28 patterns at `13/50`, or the 4 at
`18/100`). Let `e ≤ bd`, `0 ≤ Σ̄ ≤ R²/2` and `R² ≤ 1`, let `c` bound the absolute values of the
cross inner products of every code as in the definition of a gap, and let `lim ≤ L_lim`. If each
pattern has a row at `(c, e)` that excludes it, or one with a half-frame and value at most `lim`, or
is the Gram matrix of a half-frame with `e ≤ lim`, then `e` is a gap at `(Σ̄, R²)`. (With Lemma D.4
as a hypothesis.) -/
theorem gap_of_rows {ι : Type} {Ls : ι → Matrix (Fin 12) (Fin 12) ℝ} {bd : ℝ}
    (hc26 : RoundCover Ls bd)
    (hLs : ∀ k i j, Ls k i j = Ls k j i) (hLd : ∀ k i, Ls k i i = 1)
    (hG : LemGramframe) {e Sb R2 c lim : ℝ} (he : e ≤ bd)
    (h1 : 0 ≤ Sb) (h2 : Sb ≤ R2 / 2) (hR : R2 ≤ 1) (hlim : lim ≤ Llim R2 Sb)
    (hcap : ∀ W : Fin 24 → E4, IsCode (318 / 625) W → mStrong W = 12 → SigmaW W ≤ Sb →
      ∀ i j, i ≠ j → ¬ Strong W i j → |inner ℝ (W i) (W j)| ≤ c)
    (hrows : ∀ k : ι, RowDead (Ls k) c e ∨ RowLive (Ls k) c e lim ∨ RowD4 (Ls k) e lim) :
    IsGap e Sb R2 := by
  refine gap_of_classes hc26 he fun k W hW hm hS hfar t ht η hcell => ?_
  set V : Fin 12 → E4 := fun k => sg (η k) • W (t k) with hVdef
  have hV : ∀ k, ‖V k‖ = 1 := by
    intro k
    show ‖sg (η k) • W (t k)‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_sg, one_mul, hW.unit]
  have hcapV : ∀ i j, i ≠ j → |inner ℝ (V i) (V j)| ≤ c := by
    intro i j hij
    have hne : t i ≠ t j := fun e0 => hij ((ht (t i)).unique (Or.inl rfl) (Or.inl e0.symm))
    have hns : ¬ Strong W (t i) (t j) := fun hs =>
      hij ((ht (t i)).unique (Or.inl rfl) (Or.inr (partner_eq hW hs).symm))
    have := hcap W hW hm hS (t i) (t j) hne hns
    show |inner ℝ (sg (η i) • W (t i)) (sg (η j) • W (t j))| ≤ c
    rw [real_inner_smul_left, real_inner_smul_right, abs_mul, abs_mul, abs_sg, abs_sg,
        one_mul, one_mul]
    exact this
  have hYB := fun Y => cellB_valid V hV (Ls k) Y c hcell hcapV
  rcases hrows k with ⟨Y, hA, hb⟩ | ⟨ρ, μ, Y, A, hA, hρ, hμ, hAe, hb⟩ | ⟨ρ, hρ, hL, hb⟩
  · refine class_excluded (ι := Fin 0) V hV (Ls k) Y (cellB (Ls k) Y c) (hLs k)
      (hLd k) hcell (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun t => t.elim0) (fun t => t.elim0)
      (hYB Y) Y (fun i j => by simp) hA e ?_
    simpa using hb
  · by_contra hle
    have hΛ : 1 / 2 * ∑ i, ∑ j, (gramM V i j - Ls k i j) ^ 2 ≤ e := by
      rw [← lam_eq_half_frob V hV (Ls k) (hLs k) (hLd k) hcell]
      exact not_lt.mp hle
    have hE := line_table_bound (gramM V) (gramM_posSemidef V) 4 (by norm_num) (gramM_rank V) (Ls k)
      (gramM fun k => root (ρ k)) Y (cellB (Ls k) Y c) A μ e hμ hΛ (hYB Y) hAe hA
    rw [← Eall_eq_half_frob V hV ρ] at hE
    exact fit_not_far hG hW hm ht η hρ h1 h2 hR hS ((hE.trans hb).trans hlim) hfar
  · by_contra hle
    have hΛ : 1 / 2 * ∑ i, ∑ j, (gramM V i j - Ls k i j) ^ 2 ≤ e := by
      rw [← lam_eq_half_frob V hV (Ls k) (hLs k) (hLd k) hcell]
      exact not_lt.mp hle
    have hE : Eall V ρ ≤ lim := by
      rw [Eall_eq_half_frob V hV ρ]
      have e0 : ∑ i, ∑ j, (gramM V i j - gramM (fun k => root (ρ k)) i j) ^ 2
          = ∑ i, ∑ j, (gramM V i j - Ls k i j) ^ 2 :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hL i j]
      rw [e0]
      linarith
    exact fit_not_far hG hW hm ht η hρ h1 h2 hR hS (hE.trans hlim) hfar

/-- The cap `c` on the cross inner products (Section D.4, from Lemma D.2): if `a ≤ c` and either
`c_* ≤ c`, or `Σ̄ ≤ 49/50` and `κ_a(Σ̄/2) ≤ c`, then every inner product between points of distinct
nearly antipodal pairs of a code with `m = 12` and `Σ ≤ Σ̄` has absolute value at most `c`. -/
theorem cross_abs_le {W : Fin 24 → E4} (hW : IsCode (318 / 625) W) (hm : mStrong W = 12) {Sb c : ℝ}
    (hS : SigmaW W ≤ Sb) (hca : 318 / 625 ≤ c)
    (hc : 87 / 100 ≤ c ∨ (Sb ≤ 49 / 50 ∧ kappaA (Sb / 2) ≤ c)) {i j : Fin 24} (hij : i ≠ j)
    (hns : ¬ Strong W i j) : |inner ℝ (W i) (W j)| ≤ c := by
  rw [abs_le]
  refine ⟨?_, (hW.cap i j hij).trans hca⟩
  rcases hc with hc | ⟨hSb, hc⟩
  · have : -(87 / 100 : ℝ) ≤ inner ℝ (W i) (W j) := not_lt.mp hns
    linarith
  · have hperf := perfect_of_m12 hW hm
    have h1 : partner W i ≠ j := fun e0 => hns (e0 ▸ strong_partner (hperf i))
    have h2 : partner W j ≠ i := fun e0 => hns (e0 ▸ strong_partner (hperf j)).symm
    have h :=
        lem_crosscap_sigma W hW (strong_partner (hperf i)) (strong_partner (hperf j)) hij h1 h2
    have h0 := SigmaW_nonneg hW
    have hk := kappaA_mono (e1 := min (SigmaW W / 2) 0.13) (e2 := Sb / 2)
      (le_min (by linarith) (by norm_num)) ((min_le_left _ _).trans (by linarith))
          (by norm_num; linarith)
    linarith

end

end D4Packing.Bridge
