/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Cells.Flags.DeletionIneq

/-!
# Proposition 2.8 for successive deletion

A face is an affinely independent family of sites `v : ι → ℝ⁴` at mutual distances at least
`2`, with a circumcenter in its affine span at squared distance `s < 2`; its value is
`χ = E_s/(2 + E_s)`, and the law of Lemma 2.7 deletes its site `vᵢ` with probability `zᵢ/N_s`.
The expectation of `F(a, b, c, d)` over an order drawn by successive deletion from a set `S` of
`k + 1` sites is `expF F v`, where `a, b, c, d` are the values of the initial faces with
`2, 3, 4, 5` sites, set to `1` beyond `S`; the two orders of the last edge give the same `F` and
are not listed. Proposition 2.8 (`prop_scalar`): if `F` satisfies (2.4)–(2.7), this expectation
is nonnegative.
-/

namespace D4Packing.CellBounds

open Finset

section Face

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The squared circumradius of a face is determined by its sites, since `Σ zᵢ = 2/(2 − s)`. -/
theorem face_s_unique {v : ι → V4} {q q' : V4} {s s' : ℝ} (h1 : Face v q s) (h2 : Face v q' s') :
    s = s' := by
  have e := (sum_z h1).symm.trans (sum_z h2)
  have a1 : 0 < 2 - s := by linarith [h1.lt2]
  have a2 : 0 < 2 - s' := by linarith [h2.lt2]
  unfold Nval at e
  rw [div_eq_div_iff a1.ne' a2.ne'] at e
  linarith

end Face

/-- The squared circumradius of a face (any choice satisfying `Face`; it is unique by
`face_s_unique`). -/
noncomputable def sOf {ι : Type*} (v : ι → V4) : ℝ := Classical.epsilon (fun s => ∃ q, Face v q s)

theorem sOf_spec {ι : Type*} {v : ι → V4} (h : ∃ q s, Face v q s) : ∃ q, Face v q (sOf v) := by
  obtain ⟨q, s, hf⟩ := h
  exact Classical.epsilon_spec (p := fun s => ∃ q, Face v q s) ⟨s, q, hf⟩

/-- The value `χ` of a face. -/
noncomputable def xOf {ι : Type*} [Fintype ι] (v : ι → V4) : ℝ := xval (sOf v) (Fintype.card ι)

/-- The probability `zᵢ/N_s` of deleting the site `vᵢ` of a face (Lemma 2.7). -/
noncomputable def wOf {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → V4) (i : ι) : ℝ :=
  zvec v i / Nval (sOf v)

section Levels

variable (F : ℝ → ℝ → ℝ → ℝ → ℝ)

/-- The expectation of `F(a, b, c, d)` over the edges of a face `v` with three sites and value `b`:
the edge `v ∖ {vᵢ}`, of value `a`, has probability `zᵢ/N_s`. -/
noncomputable def lev3 {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → V4) (c d : ℝ) : ℝ :=
  ∑ i, wOf v i * F (xOf (del v i)) (xOf v) c d

/-- The expectation over a face with four sites and value `c`: the average of `lev3` over its
triangles. -/
noncomputable def lev4 {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → V4) (d : ℝ) : ℝ :=
  ∑ i, wOf v i * lev3 F (del v i) (xOf v) d

/-- The expectation over a face with five sites and value `d`: the average of `lev4` over its faces
with four sites. -/
noncomputable def lev5 {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → V4) : ℝ :=
  ∑ i, wOf v i * lev4 F (del v i) (xOf v)

/-- The expectation of `F` over the orders of a set of `k + 1 ∈ {2, …, 5}` sites drawn by successive
deletion. -/
noncomputable def expF {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → V4) : ℝ :=
  if Fintype.card ι = 2 then F (xOf v) 1 1 1
  else if Fintype.card ι = 3 then lev3 F v 1 1
  else if Fintype.card ι = 4 then lev4 F v 1
  else lev5 F v

end Levels

/-- What one step of deletion from a face provides, by Lemma 2.6. -/
structure DelFacts {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → V4) : Prop where
  /-- The deletion probabilities are nonnegative. -/
  w_nonneg : ∀ i, 0 ≤ wOf v i
  /-- The deletion probabilities sum to `1`. -/
  w_sum : ∑ i, wOf v i = 1
  /-- `χ ≥ 0`. -/
  x0 : 0 ≤ xOf v
  /-- `χ < 1`. -/
  x1 : xOf v < 1
  /-- `χᵢ ≥ 0`. -/
  xi0 : ∀ i, 0 ≤ xOf (del v i)
  /-- `χᵢ ≤ χ`. -/
  xi_le : ∀ i, xOf (del v i) ≤ xOf v
  /-- The second inequality of (2.3): `Σᵢ (zᵢ/N_s) χᵢ/(1 + χ − χᵢ) ≥ p_ℓ(χ)χ`. -/
  del1 : pm (Fintype.card ι) (xOf v) * xOf v ≤
    ∑ i, wOf v i * (xOf (del v i) / (1 + xOf v - xOf (del v i)))
  /-- The first and second inequalities of (2.3) together: `Σᵢ (zᵢ/N_s) χᵢ ≥ p_ℓ(χ)χ`. -/
  del2 : pm (Fintype.card ι) (xOf v) * xOf v ≤ ∑ i, wOf v i * xOf (del v i)
  /-- Each `v ∖ {vᵢ}` is a face. -/
  sub : ∀ i, ∃ q s, Face (del v i) q s

theorem xval_lt_one {s : ℝ} {m : ℕ} (h : 0 ≤ Eval s m) : xval s m < 1 := by
  unfold xval; rw [div_lt_one (by linarith)]; linarith

/-- By Lemma 2.6, `DelFacts` holds at every face with at least three sites. -/
theorem delFacts {ι : Type*} [Fintype ι] [DecidableEq ι] {v : ι → V4} (hS : ∃ q s, Face v q s)
    (h3 : 3 ≤ Fintype.card ι) : DelFacts v := by
  obtain ⟨q, hF⟩ := sOf_spec hS
  have hne : ∀ i : ι, Nonempty {j // j ≠ i} := by
    intro i
    have : 1 < Fintype.card ι := by omega
    obtain ⟨j, hj⟩ := Fintype.exists_ne_of_one_lt_card this i
    exact ⟨⟨j, hj⟩⟩
  have hsub : ∀ i, ∃ q' s', s' ≤ sOf v ∧ Face (del v i) q' s' := fun i => by
    have : Nonempty {j // j ≠ i} := hne i
    exact face_del hF i
  choose q' s' _ hF' using hsub
  have hs' : ∀ i, s' i = sOf (del v i) := by
    intro i
    obtain ⟨q'', h''⟩ := sOf_spec ⟨q' i, s' i, hF' i⟩
    exact face_s_unique (hF' i) h''
  have L := lem_deletion hF h3 q' s' hF'
  simp only [hs'] at L
  obtain ⟨-, ⟨hw1, -⟩, hz1, hxi, hd1, hd2, hpm⟩ := L
  have hN := Nval_pos hF.lt2
  have hE0 := E_nonneg hF
  refine ⟨?_, hw1, xval_nonneg hE0, xval_lt_one hE0, ?_, hxi, ?_, ?_, ?_⟩
  · intro i; exact div_nonneg (by linarith [hz1 i]) hN.le
  · intro i
    obtain ⟨_, h''⟩ := sOf_spec ⟨q' i, s' i, hF' i⟩
    exact xval_nonneg (E_nonneg h'')
  · unfold wOf xOf; rw [← hpm]
    calc ((Fintype.card ι : ℝ) - 2) / Nval (sOf v) * xval (sOf v) (Fintype.card ι) =
        ((Fintype.card ι : ℝ) - 2) * xval (sOf v) (Fintype.card ι) / Nval (sOf v) := by ring
      _ ≤ _ := hd2
  · unfold wOf xOf; rw [← hpm]
    calc ((Fintype.card ι : ℝ) - 2) / Nval (sOf v) * xval (sOf v) (Fintype.card ι) =
        ((Fintype.card ι : ℝ) - 2) * xval (sOf v) (Fintype.card ι) / Nval (sOf v) := by ring
      _ ≤ _ := hd2.trans hd1
  · intro i; exact ⟨q' i, s' i, hF' i⟩

variable {F : ℝ → ℝ → ℝ → ℝ → ℝ}

/-- The average over the edge at a face with three sites and value `b`:
`lev3 ≥ F(0, 0, c, d) + b C(b)`. -/
theorem bound3 (hF : ScalarIneqs F) {ι : Type*} [Fintype ι] [DecidableEq ι] {v : ι → V4}
    (hS : ∃ q s, Face v q s) (h3 : Fintype.card ι = 3) {c d : ℝ} (hc : xOf v ≤ c) (hcd : c ≤ d)
    (hd : d ≤ 1) : F 0 0 c d + xOf v * Cfun (xOf v) ≤ lev3 F v c d := by
  have D := delFacts hS h3.ge
  have d1 := D.del1; rw [h3] at d1
  apply level_edge univ (wOf v) hF auxFacts (fun i => xOf (del v i)) (fun i _ =>
      D.w_nonneg i) D.w_sum
  · intro i _
    exact ⟨D.xi0 i, D.xi_le i, hc, hcd, hd, lt_of_le_of_lt (D.xi_le i) D.x1⟩
  · exact_mod_cast d1

/-- The average over the triangle at a face with four sites and value `c`:
`lev4 ≥ F(0, 0, 0, d) + c H(d)/(1 + d − c)`. -/
theorem bound4 (hF : ScalarIneqs F) {ι : Type*} [Fintype ι] [DecidableEq ι] {v : ι → V4}
    (hS : ∃ q s, Face v q s) (h4 : Fintype.card ι = 4) {d : ℝ} (hd0 : xOf v ≤ d) (hd : d ≤ 1) :
    F 0 0 0 d + xOf v * Hfun d / (1 + d - xOf v) ≤ lev4 F v d := by
  have D := delFacts hS (by omega)
  have d2 := D.del2; rw [h4] at d2
  apply level_tri univ (wOf v) hF auxFacts (fun i => xOf (del v i)) (fun i =>
      lev3 F (del v i) (xOf v) d)
    (fun i _ => D.w_nonneg i) D.w_sum (fun i _ => ⟨D.xi0 i, D.xi_le i⟩) hd0 hd
  · intro i _
    apply bound3 hF (D.sub i) (by rw [card_del, h4]) (D.xi_le i) hd0 hd
  · exact_mod_cast d2
  · exact D.x0
  · exact ⟨0, 0, le_rfl, le_rfl, D.x0, hd0, hd, by norm_num⟩

/-- **Proposition 2.8.** Suppose that `F` satisfies (2.4)–(2.7) for `0 ≤ a ≤ b ≤ c ≤ d ≤ 1` with
`a < 1`. Then the expectation of `F` under the law of Lemma 2.7 is nonnegative. (Here for every face
`v` with `2` to `5` sites, the expectation being `expF F v`; the quotients are taken where their
denominators are positive; the conclusion "Theorem 2.4 holds" is `thm_flags`.) -/
theorem prop_scalar (hF : ScalarIneqs F) {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → V4)
    (hS : ∃ q s, Face v q s) (h2 : 2 ≤ Fintype.card ι) (h5 : Fintype.card ι ≤ 5) :
    0 ≤ expF F v := by
  have hA := auxFacts
  -- (2.6) and (2.7) at `c = d = 1`, where `p₄(1) = p₅(1) = 0`
  have h6 := hF.ineq26 0 0 1 1 ⟨le_rfl, le_rfl, zero_le_one, le_rfl, le_rfl, by norm_num⟩ one_pos
  have h7 := hF.ineq27 0 0 0 1 ⟨le_rfl, le_rfl, le_rfl, zero_le_one, le_rfl, by norm_num⟩
  have hp4 : pm 4 1 = 0 := by unfold pm Lm; norm_num
  have hp5 : pm 5 1 = 0 := by unfold pm Lm; norm_num
  have hH1 := hA.H_nonneg 1 zero_le_one le_rfl
  simp only [hp4, hp5, mul_zero, add_zero, div_one] at h6 h7
  have hF0011 : 0 ≤ F 0 0 1 1 := by linarith
  unfold expF
  split_ifs with c2 c3 c4
  · obtain ⟨q, hFv⟩ := sOf_spec hS
    have hE0 := E_nonneg hFv
    exact case_edge hF hA (xval_nonneg hE0) (xval_lt_one hE0)
  · have D := delFacts hS (by omega)
    have := bound3 hF hS c3 D.x1.le le_rfl le_rfl
    have hC := hA.C_pos (xOf v) D.x0 D.x1.le
    nlinarith [D.x0]
  · have D := delFacts hS (by omega)
    have := bound4 hF hS c4 D.x1.le le_rfl
    have : 0 ≤ xOf v * Hfun 1 / (1 + 1 - xOf v) :=
      div_nonneg (mul_nonneg D.x0 hH1) (by linarith [D.x1])
    linarith
  · have c5 : Fintype.card ι = 5 := by omega
    have D := delFacts hS (by omega)
    have d1 := D.del1; rw [c5] at d1
    apply level_top univ (wOf v) hF hA (fun i => xOf (del v i)) (fun i => lev4 F (del v i) (xOf v))
      (fun i _ => D.w_nonneg i) D.w_sum (fun i _ => ⟨D.xi0 i, D.xi_le i⟩) D.x1.le D.x0
    · intro i _
      exact bound4 hF (D.sub i) (by rw [card_del, c5]) (D.xi_le i) D.x1.le
    · exact_mod_cast d1

end D4Packing.CellBounds
