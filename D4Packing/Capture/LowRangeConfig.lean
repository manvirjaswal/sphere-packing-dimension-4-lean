/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Capture.LowRange
import D4Packing.Capture.Statements

/-!
# From a labeled code to a configuration of the class A identities

`config_of`: if `W`, `σ` satisfy the hypotheses of Proposition 5.3, there is a configuration `e`
with the roots in the order of `U` (`Config`: unit vectors, the cap on adjacent roots, stationarity,
the largest `α` at root `0`) with `Σ α = t_σ(W)`. This is the start of the proof of Proposition 5.3
in Section D.6: take a best rotation `Q` (`exists_best`) and the displacements
`e⁰_r = Q⁻¹ w_{σ⁻¹(π r)} − u_r`; for the root `r₀` with the largest `|e⁰_r|²`, the orthogonal map
`g = g_{r₀}` permutes the roots and carries `u_{r₀}` to `u_0`; put `e_s = g e⁰_{ρ⁻¹ s}`.
Stationarity follows from the minimality of `Q` through the rotations `Q g⁻¹ R g` (`stat_of_max`).

Then what a class A identity concludes: `ladder_sound` for the three along `ρ = 3/5, 9/20, 3/10`,
and `cell_empty` for one on a cell.
-/

open scoped RealInnerProductSpace
open Finset

namespace D4Packing.Capture.Files

lemma inner_symm (A : O4) (x y : E4) : ⟪x, A y⟫ = ⟪A.symm x, y⟫ := by
  rw [← LinearIsometryEquiv.inner_map_map A.symm x (A y), LinearIsometryEquiv.symm_apply_apply]

/-- The stationarity equations of a best rotation, from the maximality of `Σ ⟨v_r, R u_r⟩` over
`R ∈ O(4)`. -/
lemma stat_of_max (u v : Fin 24 → E4) (hmax : ∀ R : O4, ∑ r, ⟪v r, R (u r)⟫ ≤ ∑ r, ⟪v r, u r⟫)
    (k l : Fin 4) (hkl : k ≠ l) : ∑ r, ⟪v r, Om k l (u r)⟫ = 0 := by
  have key : ∀ s : ℝ, ∑ r, ⟪v r, Rot k l s (u r)⟫ ≤ ∑ r, ⟪v r, u r⟫ := by
    intro s; have := hmax (RotO k l hkl s); simpa only [RotO_apply] using this
  have hexp : ∀ s : ℝ, ∑ r, ⟪v r, Rot k l s (u r)⟫ = ∑ r, ⟪v r, u r⟫ +
      (-2 * s ^ 2 / (1 + s ^ 2)) * ∑ r, ⟪v r, D4Packing.Capture.Pr k l (u r)⟫ +
      (2 * s / (1 + s ^ 2)) * ∑ r, ⟪v r, Om k l (u r)⟫ := by
    intro s
    simp only [Rot, inner_add_right, inner_smul_right, Finset.sum_add_distrib, ← Finset.mul_sum]
  apply lin_zero_of_quad (a := ∑ r, ⟪v r, D4Packing.Capture.Pr k l (u r)⟫)
  intro s
  have h1 := key s
  rw [hexp] at h1
  have hpos : 0 < 1 + s ^ 2 := by positivity
  set A := ∑ r, ⟪v r, D4Packing.Capture.Pr k l (u r)⟫
  set B := ∑ r, ⟪v r, Om k l (u r)⟫
  have h2 : (-2 * s ^ 2 / (1 + s ^ 2)) * A + (2 * s / (1 + s ^ 2)) * B ≤ 0 := by linarith
  have h3 : (-2 * s ^ 2 / (1 + s ^ 2)) * A + (2 * s / (1 + s ^ 2)) * B =
      (-2 * s ^ 2 * A + 2 * s * B) / (1 + s ^ 2) := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
  rw [h3, div_le_iff₀ hpos, zero_mul] at h2
  linarith

/-- The permutation `ρ_r⁻¹`. -/
def rhoInvE (r : Fin 24) : Equiv.Perm (Fin 24) where
  toFun := rhoInvT r
  invFun := rhoT r
  left_inv x := (rho_inv r x).2
  right_inv x := (rho_inv r x).1

/-- The permutation `π` of `piT`. -/
def piE : Equiv.Perm (Fin 24) where
  toFun := piT
  invFun := piInvT
  left_inv x := (pi_inv x).1
  right_inv x := (pi_inv x).2

lemma root_norm (m : Fin 24) : ‖root m‖ = 1 := by
  have : m = piT (piInvT m) := (pi_inv m).2.symm
  rw [this, root_pi, U_norm]

lemma errQ_split (W : Fin 24 → E4) (σ : Equiv.Perm (Fin 24)) (hW : ∀ i, ‖W i‖ = 1) (Q : O4) :
    errQ W σ Q = 48 - 2 * ∑ i, ⟪W i, Q (root (σ i))⟫ := by
  unfold errQ
  have : ∀ i, ‖W i - Q (root (σ i))‖ ^ 2 = 2 - 2 * ⟪W i, Q (root (σ i))⟫ := by
    intro i
    rw [norm_sub_sq_real, LinearIsometryEquiv.norm_map, hW, root_norm]; ring
  simp only [this, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]
  norm_num

/-- A labeled code with the hypotheses of Proposition 5.3 gives a configuration after a best
rotation with `Σ α = t_σ(W)`. -/
theorem config_of (W : Fin 24 → E4) (σ : Equiv.Perm (Fin 24)) (hW : CaptureHyp W σ) :
    ∃ e, Config e ∧ T (yOf e) = tsig W σ := by
  obtain ⟨Q, hQ, hQt⟩ := exists_best W σ
  set e0 : Fin 24 → E4 := fun r => Q.symm (W (σ.symm (piT r))) - U r with he0
  obtain ⟨r0, -, hr0⟩ :=
      Finset.exists_max_image Finset.univ (fun r => ‖e0 r‖ ^ 2) Finset.univ_nonempty
  set g := gO r0 with hg
  let E : Equiv.Perm (Fin 24) := (rhoInvE r0).trans (piE.trans σ.symm)
  have hE : ∀ s, E s = σ.symm (piT (rhoInvT r0 s)) := fun s => rfl
  set e : Fin 24 → E4 := fun s => g (e0 (rhoInvT r0 s)) with he
  have hUs : ∀ s, U s = g (U (rhoInvT r0 s)) := by
    intro s; rw [hg, gO_U, (rho_inv r0 s).2]
  have hv : ∀ s, U s + e s = g (Q.symm (W (E s))) := by
    intro s
    rw [hE, he]; simp only [he0, map_sub]
    rw [← hUs]; abel
  have hri0 : rhoInvT r0 0 = r0 := by have := (rho_inv r0 r0).1; rwa [rho_self] at this
  have hre : ∀ F : Fin 24 → ℝ, ∑ s, F (E s) = ∑ i, F i := fun F =>
    Fintype.sum_equiv E _ _ (fun _ => rfl)
  have hroot : ∀ s, root (σ (E s)) = U (rhoInvT r0 s) := by
    intro s; rw [hE, Equiv.apply_symm_apply, root_pi]
  -- a best rotation maximizes `Σ ⟨w_s, R u_s⟩`, which gives the stationarity equations
  have hmax : ∀ R : O4, ∑ s, ⟪U s + e s, R (U s)⟫ ≤ ∑ s, ⟪U s + e s, U s⟫ := by
    intro R
    let Q' : O4 := g.trans (R.trans (g.symm.trans Q))
    have h1 : ∀ s, ⟪U s + e s, R (U s)⟫ = (fun i => ⟪W i, Q' (root (σ i))⟫) (E s) := by
      intro s
      show _ = ⟪W (E s), Q' (root (σ (E s)))⟫
      rw [hroot, hv, hUs s]
      simp only [Q', LinearIsometryEquiv.trans_apply]
      rw [inner_symm Q, inner_symm g.symm, LinearIsometryEquiv.symm_symm]
    have h2 : ∀ s, ⟪U s + e s, U s⟫ = (fun i => ⟪W i, Q (root (σ i))⟫) (E s) := by
      intro s
      show _ = ⟪W (E s), Q (root (σ (E s)))⟫
      rw [hroot, hv, hUs s, LinearIsometryEquiv.inner_map_map, inner_symm Q]
    rw [Finset.sum_congr rfl (fun s _ => h1 s), Finset.sum_congr rfl (fun s _ => h2 s),
      hre (fun i => ⟪W i, Q' (root (σ i))⟫), hre (fun i => ⟪W i, Q (root (σ i))⟫)]
    have := hQ Q'
    rw [errQ_split W σ hW.1, errQ_split W σ hW.1] at this
    linarith
  refine ⟨e, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro r; rw [hv, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, hW.1]
  · intro i j hij
    rw [hv, hv, LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map]
    apply hW.2
    unfold Adjacent
    rw [hroot, hroot, ← LinearIsometryEquiv.inner_map_map g, ← hUs, ← hUs]
    exact hij
  · intro k l hkl
    have h1 : ∀ s, ⟪e s, Om k l (U s)⟫ = ⟪U s + e s, Om k l (U s)⟫ := by
      intro s; rw [inner_add_left, inner_Om_self k l hkl, zero_add]
    rw [Finset.sum_congr rfl (fun s _ => h1 s)]
    exact stat_of_max U (fun s => U s + e s) hmax k l hkl
  · intro j
    rw [he]; simp only
    rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, hri0]
    exact hr0 _ (Finset.mem_univ _)
  · rw [← hQt]
    unfold T yOf
    simp only
    have h1 : ∀ s, ‖e s‖ ^ 2 = (fun i => ‖W i - Q (root (σ i))‖ ^ 2) (E s) := by
      intro s
      show _ = ‖W (E s) - Q (root (σ (E s)))‖ ^ 2
      rw [hroot, he]; simp only [he0]
      rw [LinearIsometryEquiv.norm_map, ← LinearIsometryEquiv.norm_map Q, map_sub,
        LinearIsometryEquiv.apply_symm_apply, hE]
    rw [Finset.sum_congr rfl (fun s _ => h1 s)]
    exact hre (fun i => ‖W i - Q (root (σ i))‖ ^ 2)

/-! ### What a class A identity concludes -/

lemma al0_le_T (e : Fin 24 → E4) : ‖e 0‖ ^ 2 ≤ T (yOf e) :=
  Finset.single_le_sum (f := fun r => (yOf e).al r) (fun r _ => al_nn r) (Finset.mem_univ 0)

/-- A class A identity along `ρ`, whose cell and lower bound on `t` impose nothing (`α̲ ≤ 0`,
`t_lo ≤ 0`, `ρ² ≤ ᾱ`): `t_σ(W) ≤ ρ²` implies `t_σ(W) ≤ γ + ŝ(1 + ρ² + ρ⁴)`. -/
theorem ladder_sound (P : RowP) (D : RowData) (C : CheckA P D) (h0 : P.a_lo ≤ 0) (ht : P.t_lo ≤ 0)
    (ha : P.rho ^ 2 ≤ P.a_hi) (W : Fin 24 → E4) (σ : Equiv.Perm (Fin 24)) (hW : CaptureHyp W σ)
    (hrho : tsig W σ ≤ P.rho ^ 2) :
    tsig W σ ≤ P.gamma + P.s * (1 + P.rho ^ 2 + (P.rho ^ 2) ^ 2) := by
  obtain ⟨e, he, hT⟩ := config_of W σ hW
  rw [← hT] at hrho ⊢
  have h1 := al0_le_T e
  have h2 : 0 ≤ ‖e 0‖ ^ 2 := by positivity
  exact row_sound P D C he ⟨by linarith [T_nn (e := e)], hrho, by linarith, by linarith⟩

/-- A class A identity on a cell with `γ + ŝ(1 + ρ² + ρ⁴) < t_lo` excludes the cell: no
configuration has `t ∈ [t_lo, ρ²]` and `α_{i₀} ∈ [α̲, ᾱ]`. -/
theorem cell_empty (P : RowP) (D : RowData) (C : CheckA P D)
    (hb : P.gamma + P.s * (1 + P.rho ^ 2 + (P.rho ^ 2) ^ 2) < P.t_lo) (e : Fin 24 → E4)
    (he : Config e)
    (H : RowHyp P e) : False := by
  have := row_sound P D C he H
  have := H.t_lo
  linarith

end D4Packing.Capture.Files
