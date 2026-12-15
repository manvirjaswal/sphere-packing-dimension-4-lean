/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Capture.LowRangeGeometryReal
import D4Packing.Capture.BestRotation
import D4Packing.Capture.Names

/-!
# One class A identity: its check and its soundness

A class A identity of the proof of Proposition 5.3 (Section D.6, the range `t_σ(W) ≤ 49/100`), in
the coordinates `y = (1, c, α, X)` of a configuration after a best rotation, with the roots in the
order of `U`: `e_r` is the displacement of the root `r`, `α_r = |e_r|²`, `X_rs = ⟨e_r, e_s⟩` for
`r < s`, `τ_r = e_r + (α_r/2) u_r` and `c_{r,a} = ⟨τ_r, f_{r,a}⟩`. The check `CheckA` asks that
every `y` satisfying the six stationarity equations have `Q(y) ≤ γ − Σα + ŝ·G(y)`, where `Q` is the
sum of the identity's products of forms, its terms `F_k⟨𝓔, Z̃_k⟩`, its Cauchy–Schwarz terms and its
multiples of the relations between `τ`, `α` and `𝓔`, and `G(y) = 1 + |c|² + |α|² + Σ_{r<s} X_rs²`;
that the multipliers are nonnegative and the `Z̃_k` positive semidefinite; that the side conditions
of the forms used hold; and that `ŝ ≥ 0`.

`row_sound`: a configuration with the hypotheses of the identity has `Σα ≤ γ + ŝ(1 + ρ² + ρ⁴)`.
-/

open scoped RealInnerProductSpace
open Finset

namespace D4Packing.Capture.Files

/-- A point `y = (1, c, α, X)` of the coordinates of the class A identities, the constant coordinate
`1` left out. -/
structure Y where
  /-- The frame coordinates `c_{r,a}`. -/
  c : Fin 24 → Fin 3 → ℝ
  /-- The squared displacements `α_r`. -/
  al : Fin 24 → ℝ
  /-- The inner products `X_rs`, used for `r < s`. -/
  X : Fin 24 → Fin 24 → ℝ

/-- The parameters of a class A identity. -/
structure RowP where
  /-- The radius `ρ`: the identity assumes `t ≤ ρ²`. -/
  rho : ℝ
  /-- The lower end `α̲` of the cell of `α_{i₀}`. -/
  a_lo : ℝ
  /-- The upper end `ᾱ` of the cell of `α_{i₀}`. -/
  a_hi : ℝ
  /-- The lower bound on `t`. -/
  t_lo : ℝ
  /-- The constant `D ≥ min{ρ², 2ᾱ}` of the partner forms. -/
  defect_max : ℝ
  /-- The upper bound `S ≥ ρ²` on the sum over the opposite pairs. -/
  sigma_max : ℝ
  /-- The constant `γ` of the identity. -/
  gamma : ℝ
  /-- The shift `ŝ`. -/
  s : ℝ

/-- The cap `318/625` of Proposition 5.3. -/
noncomputable def CAP : ℝ := 318 / 625

/-- `X_ij` for any `i`, `j`, with `X_ii = α_i` and `X_ji = X_ij`. -/
def Xv (y : Y) (i j : Fin 24) : ℝ := if i = j then y.al i else if i < j then y.X i j else y.X j i

/-- `⟨u_k, τ_j⟩` in the coordinates. -/
noncomputable def utau (y : Y) (k j : Fin 24) : ℝ := ∑ a, ⟪F j a, U k⟫ * y.c j a

/-- The squared error `t = Σ_r α_r`. -/
def T (y : Y) : ℝ := ∑ i, y.al i


/-- The sum over the 12 opposite pairs of `(α_i + α_{i'})/2 + X_{ii'}`
(`= Σ (1 + ⟨w_i, w_{i'}⟩)`). -/
noncomputable def pairSum (y : Y) : ℝ :=
  ∑ i, if i < partnerT i then y.al i / 2 + y.al (partnerT i) / 2 + Xv y i (partnerT i) else 0

/-- The value at `y` of a named form `F_k`. -/
noncomputable def fval (P : RowP) (y : Y) : FName → ℝ
  | .cap i j => CAP - 1 / 2 - utau y i j - utau y j i + y.al i / 4 + y.al j / 4 - Xv y i j
  | .defect j => P.defect_max - y.al j / 2 - y.al (partnerT j) / 2 - Xv y j (partnerT j)
  | .amax j => y.al 0 - y.al j
  | .sum i j => y.al i + y.al j + 2 * Xv y i j
  | .diff i j => y.al i + y.al j - 2 * Xv y i j
  | .one => 1
  | .a_hi => P.a_hi - y.al 0
  | .a_lo => y.al 0 - P.a_lo
  | .t_lo => T y - P.t_lo
  | .t_hi => P.rho ^ 2 - T y
  | .t24 => 24 * y.al 0 - T y
  | .sigma => P.sigma_max - pairSum y

/-- The side condition under which a named form is nonnegative: adjacency of the labels for `cap`,
and the bounds `D ≥ min{ρ², 2ᾱ}` and `S ≥ ρ²` on the constants of the partner forms and of the sum
form. -/
def NameOK (P : RowP) : FName → Prop
  | .cap i j => ∑ k, ckI i k * ckI j k = 2
  | .defect _ => min (P.rho ^ 2) (2 * P.a_hi) ≤ P.defect_max
  | .sigma => P.rho ^ 2 ≤ P.sigma_max
  | _ => True

/-- The relation between `τ`, `α` and `𝓔` at `i`, `j`, which vanishes on configurations: for
`i = j`, `α_i − α_i²/4 − |τ_i|²`; for `i ≠ j`, `X_ij − ⟨e_i, e_j⟩` with `⟨e_i, e_j⟩` written in the
coordinates. -/
noncomputable def link (y : Y) (i j : Fin 24) : ℝ :=
  if i = j then y.al i - y.al i ^ 2 / 4 - ∑ a, y.c i a ^ 2
  else Xv y i j - (∑ a, ∑ b, ⟪F i a, F j b⟫ * (y.c i a * y.c j b)) + y.al j / 2 * utau y j i +
    y.al i / 2 * utau y i j - y.al i * y.al j * ⟪U i, U j⟫ / 4

/-- The function `G(y) = 1 + |c|² + |α|² + Σ_{r<s} X_rs²`. -/
def G (y : Y) : ℝ :=
  1 + ∑ r, ∑ a, y.c r a ^ 2 + ∑ r, y.al r ^ 2 + ∑ i, ∑ j, if i < j then y.X i j ^ 2 else 0

/-- `Σ_{i,j} Z_ij X_{p(i) p(j)}`, the coordinate form of `⟨Z, Gram(e_{p(1)}, …, e_{p(24)})⟩`. -/
def zval (y : Y) (p : Fin 24 → Fin 24) (Z : Fin 24 → Fin 24 → ℝ) : ℝ :=
  ∑ i, ∑ j, Z i j * Xv y (p i) (p j)

/-- The coefficients of a class A identity, expanded over the orbits. -/
structure RowData where
  /-- The products of forms `(A, B, M)`, standing for `M F_A F_B`. -/
  prods : List (FName × FName × ℝ)
  /-- The terms `(A, p, Z)`, standing for `F_A · Σ Z_ij X_{p(i)p(j)}`. -/
  zs : List (FName × (Fin 24 → Fin 24) × (Fin 24 → Fin 24 → ℝ))
  /-- The Cauchy–Schwarz terms `(i, j, w)`, standing for `w (α_i α_j − X_ij²)`. -/
  cs : List (Fin 24 × Fin 24 × ℝ)
  /-- The multiples `(i, j, μ)` of the relations `link y i j`. -/
  links : List (Fin 24 × Fin 24 × ℝ)

/-- The quadratic `Q(y)` of a class A identity. -/
noncomputable def Qd (P : RowP) (D : RowData) (y : Y) : ℝ :=
  (D.prods.map fun x => x.2.2 * (fval P y x.1 * fval P y x.2.1)).sum +
  (D.zs.map fun z => fval P y z.1 * zval y z.2.1 z.2.2).sum +
  (D.cs.map fun w => w.2.2 * (y.al w.1 * y.al w.2.1 - Xv y w.1 w.2.1 ^ 2)).sum +
  (D.links.map fun l => l.2.2 * link y l.1 l.2.1).sum

/-- The six stationarity equations of a best rotation, in the coordinates. -/
def Stat (y : Y) : Prop :=
  ∀ k l : Fin 4, k < l → ∑ r, ∑ a, ⟪F r a, Om k l (U r)⟫ * y.c r a = 0

/-- The check of a class A identity with parameters `P` and coefficients `D`. -/
structure CheckA (P : RowP) (D : RowData) : Prop where
  /-- The shift is nonnegative. -/
  s_nn : 0 ≤ P.s
  /-- The multipliers `M` of the products of forms are nonnegative. -/
  prods_nn : ∀ x ∈ D.prods, 0 ≤ x.2.2
  /-- The forms in the products satisfy their side conditions. -/
  prods_ok : ∀ x ∈ D.prods, NameOK P x.1 ∧ NameOK P x.2.1
  /-- The matrices `Z̃` are positive semidefinite. -/
  zs_psd : ∀ z ∈ D.zs, ∀ v : Fin 24 → ℝ, 0 ≤ ∑ i, ∑ j, v i * z.2.2 i j * v j
  /-- The forms multiplying the `Z̃` satisfy their side conditions. -/
  zs_ok : ∀ z ∈ D.zs, NameOK P z.1
  /-- The weights of the Cauchy–Schwarz terms are nonnegative. -/
  cs_nn : ∀ w ∈ D.cs, 0 ≤ w.2.2
  /-- The identity up to the shift: `Q(y) ≤ γ − t + ŝ G(y)` at every stationary `y`. -/
  main : ∀ y, Stat y → Qd P D y ≤ P.gamma - T y + P.s * G y

/-! ### Configurations -/

/-- A configuration after a best rotation, with the roots in the order of `U`: unit vectors
`w_r = u_r + e_r`, the cap on adjacent roots, stationarity of the rotation, and the largest `α` at
root `0`. -/
structure Config (e : Fin 24 → E4) : Prop where
  /-- Each `w_r = u_r + e_r` is a unit vector. -/
  unit : ∀ r, ‖U r + e r‖ = 1
  /-- `⟨w_i, w_j⟩ ≤ 318/625` on adjacent roots. -/
  cap : ∀ i j, ⟪U i, U j⟫ = 1 / 2 → ⟪U i + e i, U j + e j⟫ ≤ CAP
  /-- The six stationarity equations of a best rotation. -/
  stat : ∀ k l : Fin 4, k ≠ l → ∑ r, ⟪e r, Om k l (U r)⟫ = 0
  /-- Root `0` carries the largest `α`. -/
  amax : ∀ j, ‖e j‖ ^ 2 ≤ ‖e 0‖ ^ 2

/-- The coordinates `y` of a configuration. -/
noncomputable def yOf (e : Fin 24 → E4) : Y where
  c r a := ⟪e r + (‖e r‖ ^ 2 / 2) • U r, F r a⟫
  al r := ‖e r‖ ^ 2
  X r s := ⟪e r, e s⟫

/-- The hypotheses of a class A identity on a configuration. -/
structure RowHyp (P : RowP) (e : Fin 24 → E4) : Prop where
  /-- The lower bound on `t`. -/
  t_lo : P.t_lo ≤ T (yOf e)
  /-- `t ≤ ρ²`. -/
  t_hi : T (yOf e) ≤ P.rho ^ 2
  /-- `α̲ ≤ α_{i₀}`. -/
  a_lo : P.a_lo ≤ ‖e 0‖ ^ 2
  /-- `α_{i₀} ≤ ᾱ`. -/
  a_hi : ‖e 0‖ ^ 2 ≤ P.a_hi

section
variable {e : Fin 24 → E4}

/-- The part `τ_r = e_r + (α_r/2) u_r` of `e_r` orthogonal to `u_r`. -/
noncomputable def tau (e : Fin 24 → E4) (r : Fin 24) : E4 := e r + (‖e r‖ ^ 2 / 2) • U r

lemma inner_e_U (h : Config e) (r : Fin 24) : ⟪e r, U r⟫ = -(‖e r‖ ^ 2 / 2) := by
  have h1 := h.unit r
  have h2 : ‖U r + e r‖ ^ 2 = 1 := by rw [h1]; norm_num
  rw [norm_add_sq_real, U_norm, real_inner_comm] at h2
  linarith

lemma tau_U (h : Config e) (r : Fin 24) : ⟪tau e r, U r⟫ = 0 := by
  unfold tau
  rw [inner_add_left, inner_smul_left, inner_e_U h, U_inner_self]
  simp

lemma tau_expand (h : Config e) (r : Fin 24) :
    tau e r = ∑ a, (yOf e).c r a • F r a := by
  conv_lhs => rw [complete r (tau e r)]
  rw [tau_U h, zero_smul, zero_add]
  rfl

lemma utau_eq (h : Config e) (k j : Fin 24) : utau (yOf e) k j = ⟪U k, tau e j⟫ := by
  rw [tau_expand h j, inner_sum]
  unfold utau
  apply Finset.sum_congr rfl; intro a _
  rw [inner_smul_right, real_inner_comm, mul_comm]

lemma Xv_eq (i j : Fin 24) : Xv (yOf e) i j = ⟪e i, e j⟫ := by
  unfold Xv
  split_ifs with h1 h2
  · subst h1; simp [yOf, real_inner_self_eq_norm_sq]
  · rfl
  · show ⟪e j, e i⟫ = ⟪e i, e j⟫; rw [real_inner_comm]

lemma csq_eq (h : Config e) (r : Fin 24) :
    ∑ a, (yOf e).c r a ^ 2 = ‖e r‖ ^ 2 - (‖e r‖ ^ 2) ^ 2 / 4 := by
  have h1 : ⟪tau e r, tau e r⟫ = ∑ a, (yOf e).c r a ^ 2 := by
    conv_lhs => rw [tau_expand h r]
    rw [sum_inner]
    apply Finset.sum_congr rfl; intro a _
    rw [inner_smul_left]
    simp only [conj_trivial]
    rw [← tau_expand h r]
    show (yOf e).c r a * ⟪F r a, tau e r⟫ = (yOf e).c r a ^ 2
    rw [real_inner_comm]; show (yOf e).c r a * (yOf e).c r a = _; ring
  rw [← h1]
  unfold tau
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial]
  have he' : ⟪U r, e r⟫ = -(‖e r‖ ^ 2 / 2) := by rw [real_inner_comm]; exact inner_e_U h r
  have he2 : ⟪e r, U r⟫ = -(‖e r‖ ^ 2 / 2) := inner_e_U h r
  rw [he', U_inner_self, real_inner_self_eq_norm_sq]
  try rw [he2]
  ring

lemma tau_tau (h : Config e) (i j : Fin 24) :
    ⟪tau e i, tau e j⟫ = ∑ a, ∑ b, ⟪F i a, F j b⟫ * ((yOf e).c i a * (yOf e).c j b) := by
  rw [tau_expand h i, tau_expand h j, sum_inner]
  apply Finset.sum_congr rfl; intro a _
  rw [inner_sum]
  apply Finset.sum_congr rfl; intro b _
  rw [inner_smul_left, inner_smul_right]; simp only [conj_trivial]; ring

lemma link_zero (h : Config e) (i j : Fin 24) : link (yOf e) i j = 0 := by
  unfold link
  split_ifs with hij
  · rw [csq_eq h]; simp [yOf]
  · rw [Xv_eq, ← tau_tau h, utau_eq h, utau_eq h]
    show ⟪e i, e j⟫ - ⟪tau e i, tau e j⟫ + ‖e j‖ ^ 2 / 2 * ⟪U j, tau e i⟫ +
      ‖e i‖ ^ 2 / 2 * ⟪U i, tau e j⟫ -
      ‖e i‖ ^ 2 * ‖e j‖ ^ 2 * ⟪U i, U j⟫ / 4 = 0
    unfold tau
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial]
    have c1 : ⟪e i, U j⟫ = ⟪U j, e i⟫ := real_inner_comm _ _
    have c2 : ⟪U j, U i⟫ = ⟪U i, U j⟫ := real_inner_comm _ _
    rw [c1, c2]
    ring

lemma stat_yOf (h : Config e) : Stat (yOf e) := by
  intro k l hkl
  have hne : k ≠ l := ne_of_lt hkl
  have h1 : ∀ r, ∑ a, ⟪F r a, Om k l (U r)⟫ * (yOf e).c r a = ⟪tau e r, Om k l (U r)⟫ := by
    intro r
    rw [tau_expand h r, sum_inner]
    apply Finset.sum_congr rfl; intro a _
    rw [inner_smul_left]; simp only [conj_trivial]; ring
  rw [Finset.sum_congr rfl (fun r _ => h1 r)]
  unfold tau
  simp only [inner_add_left, inner_smul_left, conj_trivial, inner_Om_self k l hne,
      mul_zero, add_zero]
  exact h.stat k l hne

/-! ### The forms are nonnegative -/

lemma al_nn (r : Fin 24) : 0 ≤ (yOf e).al r := by simp only [yOf]; positivity

lemma T_nn : 0 ≤ T (yOf e) := Finset.sum_nonneg fun r _ => al_nn r

lemma pair_term_eq (j : Fin 24) :
    (yOf e).al j / 2 + (yOf e).al (partnerT j) / 2 + Xv (yOf e) j (partnerT j) =
      ‖e j + e (partnerT j)‖ ^ 2 / 2 := by
  rw [Xv_eq, norm_add_sq_real]; simp [yOf]; ring

lemma pair_term_nn (j : Fin 24) :
    0 ≤ (yOf e).al j / 2 + (yOf e).al (partnerT j) / 2 + Xv (yOf e) j (partnerT j) := by
  rw [pair_term_eq]; positivity

lemma pair_term_le (j : Fin 24) :
    (yOf e).al j / 2 + (yOf e).al (partnerT j) / 2 + Xv (yOf e) j (partnerT j) ≤
      (yOf e).al j + (yOf e).al (partnerT j) := by
  rw [pair_term_eq]
  have h3 := norm_sub_sq_real (e j) (e (partnerT j))
  have h4 := norm_add_sq_real (e j) (e (partnerT j))
  have h5 := sq_nonneg ‖e j - e (partnerT j)‖
  show _ ≤ ‖e j‖ ^ 2 + ‖e (partnerT j)‖ ^ 2
  linarith

/-- The partner map as a permutation. -/
def partnerPerm : Equiv.Perm (Fin 24) := Function.Involutive.toPerm partnerT partner_invol

lemma sum_pairs (f : Fin 24 → ℝ) :
    ∑ i, (if i < partnerT i then f i + f (partnerT i) else 0) = ∑ i, f i := by
  have h1 : ∑ i, (if i < partnerT i then f (partnerT i) else 0) =
      ∑ i, (if partnerT i < i then f i else 0) := by
    refine Fintype.sum_equiv partnerPerm _ _ (fun i => ?_)
    show _ = (if partnerT (partnerT i) < partnerT i then f (partnerT i) else 0)
    rw [partner_invol]
  have h2 : ∀ i, (if i < partnerT i then f i + f (partnerT i) else 0) =
      (if i < partnerT i then f i else 0) + (if i < partnerT i then f (partnerT i) else 0) := by
    intro i; split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun i _ => h2 i), Finset.sum_add_distrib, h1, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  have hne := partner_ne i
  rcases lt_or_gt_of_ne hne with h | h
  · rw [if_neg (not_lt.2 h.le), if_pos h]; ring
  · rw [if_pos h, if_neg (not_lt.2 h.le)]; ring

lemma pairSum_le : pairSum (yOf e) ≤ T (yOf e) := by
  unfold pairSum T
  rw [← sum_pairs (fun i => (yOf e).al i)]
  apply Finset.sum_le_sum; intro i _
  split_ifs
  · exact pair_term_le i
  · exact le_refl _

lemma pair_term_symm (j : Fin 24) :
    (yOf e).al (partnerT j) / 2 + (yOf e).al (partnerT (partnerT j)) / 2 +
      Xv (yOf e) (partnerT j) (partnerT (partnerT j)) =
    (yOf e).al j / 2 + (yOf e).al (partnerT j) / 2 + Xv (yOf e) j (partnerT j) := by
  rw [partner_invol, Xv_eq, Xv_eq, real_inner_comm]; ring

lemma pair_term_le_pairSum (j : Fin 24) :
    (yOf e).al j / 2 + (yOf e).al (partnerT j) / 2 + Xv (yOf e) j (partnerT j) ≤
    pairSum (yOf e) := by
  unfold pairSum
  have hnn : ∀ i ∈ Finset.univ, 0 ≤ (if i < partnerT i then
      (yOf e).al i / 2 + (yOf e).al (partnerT i) / 2 + Xv (yOf e) i (partnerT i) else 0) := by
    intro i _; split_ifs
    · exact pair_term_nn i
    · exact le_refl _
  rcases lt_or_gt_of_ne (partner_ne j) with h | h
  · have := Finset.single_le_sum hnn (Finset.mem_univ (partnerT j))
    rw [if_pos (by rw [partner_invol]; exact h), pair_term_symm] at this
    exact this
  · have := Finset.single_le_sum hnn (Finset.mem_univ j)
    rw [if_pos h] at this
    exact this

lemma fval_nn (P : RowP) (h : Config e) (H : RowHyp P e) (n : FName) (hn : NameOK P n) :
    0 ≤ fval P (yOf e) n := by
  cases n with
  | cap i j =>
    have hadj : ⟪U i, U j⟫ = 1 / 2 := by
      rw [U_inner]; simp only [NameOK] at hn; rw [hn]; norm_num
    have hadj' : ⟪U j, U i⟫ = 1 / 2 := by rw [real_inner_comm]; exact hadj
    have hc := h.cap i j hadj
    simp only [fval]
    rw [utau_eq h, utau_eq h, Xv_eq]
    unfold tau
    simp only [inner_add_left, inner_add_right, inner_smul_right] at hc ⊢
    have c1 : ⟪e i, U j⟫ = ⟪U j, e i⟫ := real_inner_comm _ _
    rw [hadj] at hc
    rw [c1] at hc
    rw [hadj, hadj']
    simp only [yOf]
    linarith
  | defect j =>
    simp only [fval, NameOK] at hn ⊢
    have h1 := pair_term_le (e := e) j
    have h2 := pair_term_le_pairSum (e := e) j
    have h3 := pairSum_le (e := e)
    have h4 : (yOf e).al j ≤ P.a_hi := le_trans (h.amax j) H.a_hi
    have h5 : (yOf e).al (partnerT j) ≤ P.a_hi := le_trans (h.amax _) H.a_hi
    have h6 := H.t_hi
    have hA :
        (yOf e).al j / 2 + (yOf e).al (partnerT j) / 2 + Xv (yOf e) j (partnerT j) ≤ P.rho ^ 2 := by
      linarith
    have hB : (yOf e).al j / 2 + (yOf e).al (partnerT j) / 2 + Xv (yOf e) j (partnerT j) ≤
        2 * P.a_hi := by
      linarith
    have hm := le_min hA hB
    linarith
  | amax j => simp only [fval]; have := h.amax j; simp only [yOf]; linarith
  | sum i j =>
    simp only [fval]; rw [Xv_eq]; simp only [yOf]
    have := norm_add_sq_real (e i) (e j); nlinarith [sq_nonneg ‖e i + e j‖]
  | diff i j =>
    simp only [fval]; rw [Xv_eq]; simp only [yOf]
    have := norm_sub_sq_real (e i) (e j); nlinarith [sq_nonneg ‖e i - e j‖]
  | one => simp [fval]
  | a_hi => simp only [fval]; have := H.a_hi; simp only [yOf]; linarith
  | a_lo => simp only [fval]; have := H.a_lo; simp only [yOf]; linarith
  | t_lo => simp only [fval]; have := H.t_lo; linarith
  | t_hi => simp only [fval]; have := H.t_hi; linarith
  | t24 =>
    simp only [fval, T]
    have : ∑ i, (yOf e).al i ≤ ∑ _i : Fin 24, (yOf e).al 0 :=
      Finset.sum_le_sum fun i _ => h.amax i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    push_cast at this; linarith
  | sigma =>
    simp only [fval, NameOK] at hn ⊢
    have := pairSum_le (e := e); have := H.t_hi; linarith

lemma zval_nn (p : Fin 24 → Fin 24) (Z : Fin 24 → Fin 24 → ℝ)
    (hZ : ∀ v : Fin 24 → ℝ, 0 ≤ ∑ i, ∑ j, v i * Z i j * v j) : 0 ≤ zval (yOf e) p Z := by
  unfold zval
  simp only [Xv_eq, inner_eq]
  have h1 : ∀ i j, Z i j * ∑ k, e (p i) k * e (p j) k = ∑ k, e (p i) k * Z i j * e (p j) k := by
    intro i j; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
  simp only [h1]
  have h2 : ∑ i, ∑ j, ∑ k, e (p i) k * Z i j * e (p j) k =
      ∑ k, ∑ i, ∑ j, e (p i) k * Z i j * e (p j) k := by
    calc ∑ i, ∑ j, ∑ k, e (p i) k * Z i j * e (p j) k
        = ∑ i, ∑ k, ∑ j, e (p i) k * Z i j * e (p j) k := by
          apply Finset.sum_congr rfl; intro i _; exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [h2]
  exact Finset.sum_nonneg fun k _ => hZ (fun i => e (p i) k)

lemma cs_nn' (i j : Fin 24) : 0 ≤ (yOf e).al i * (yOf e).al j - Xv (yOf e) i j ^ 2 := by
  rw [Xv_eq]; simp only [yOf]
  have := abs_real_inner_le_norm (e i) (e j)
  have h2 : ⟪e i, e j⟫ ^ 2 ≤ (‖e i‖ * ‖e j‖) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
  nlinarith

lemma G_le (P : RowP) (h : Config e) (H : RowHyp P e) :
    G (yOf e) ≤ 1 + P.rho ^ 2 + (P.rho ^ 2) ^ 2 := by
  unfold G
  have hT := H.t_hi
  have hT0 : 0 ≤ T (yOf e) := T_nn
  have h1 : ∑ r, ∑ a, (yOf e).c r a ^ 2 ≤ T (yOf e) := by
    unfold T
    apply Finset.sum_le_sum; intro r _
    rw [csq_eq h]; simp only [yOf]; nlinarith [sq_nonneg (‖e r‖ ^ 2)]
  have h2 : ∑ i, ∑ j, (if i < j then (yOf e).X i j ^ 2 else 0) ≤
      ∑ i, ∑ j, (if i < j then (yOf e).al i * (yOf e).al j else 0) := by
    apply Finset.sum_le_sum; intro i _; apply Finset.sum_le_sum; intro j _
    split_ifs with hij
    · have := cs_nn' (e := e) i j
      have hx :
          Xv (yOf e) i j = (yOf e).X i j := by unfold Xv; rw [if_neg (ne_of_lt hij), if_pos hij]
      rw [hx] at this; linarith
    · exact le_refl _
  have h3 : T (yOf e) ^ 2 = ∑ i, ∑ j, (yOf e).al i * (yOf e).al j := by
    unfold T; rw [sq, Finset.sum_mul_sum]
  have hpt : ∀ i j, (yOf e).al i * (yOf e).al j = (if i = j then (yOf e).al i ^ 2 else 0) +
      (if i < j then (yOf e).al i * (yOf e).al j else 0) +
          (if j < i then (yOf e).al i * (yOf e).al j else 0) := by
    intro i j; rcases lt_trichotomy i j with hij | hij | hij
    · rw [if_neg (ne_of_lt hij), if_pos hij, if_neg (not_lt.2 hij.le)]; ring
    · subst hij; simp [sq]
    · rw [if_neg (ne_of_gt hij), if_neg (not_lt.2 hij.le), if_pos hij]; ring
  have hdiag : ∑ i, ∑ j, (if i = j then (yOf e).al i ^ 2 else 0) = ∑ i, (yOf e).al i ^ 2 := by
    apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_ite_eq]; simp
  have h4 : ∑ i, ∑ j, (yOf e).al i * (yOf e).al j =
      ∑ i, (yOf e).al i ^ 2 + ∑ i, ∑ j, (if i < j then (yOf e).al i * (yOf e).al j else 0) +
      ∑ i, ∑ j, (if j < i then (yOf e).al i * (yOf e).al j else 0) := by
    rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hpt i j))]
    simp only [Finset.sum_add_distrib, hdiag]
  have h5 : 0 ≤ ∑ i, ∑ j, (if j < i then (yOf e).al i * (yOf e).al j else 0) := by
    apply Finset.sum_nonneg; intro i _; apply Finset.sum_nonneg; intro j _
    split_ifs
    · exact mul_nonneg (al_nn i) (al_nn j)
    · exact le_refl _
  have h6 : T (yOf e) ^ 2 ≤ (P.rho ^ 2) ^ 2 := pow_le_pow_left₀ hT0 hT 2
  linarith

/-- The soundness of a class A identity, as in Section D.6: under its check, every configuration
with its hypotheses has `t ≤ γ + ŝ(1 + ρ² + ρ⁴)`. -/
theorem row_sound (P : RowP) (D : RowData) (C : CheckA P D) (h : Config e) (H : RowHyp P e) :
    T (yOf e) ≤ P.gamma + P.s * (1 + P.rho ^ 2 + (P.rho ^ 2) ^ 2) := by
  have hQ : 0 ≤ Qd P D (yOf e) := by
    unfold Qd
    have l1 :
        0 ≤ (D.prods.map fun x => x.2.2 * (fval P (yOf e) x.1 * fval P (yOf e) x.2.1)).sum := by
      apply List.sum_nonneg; intro t ht
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ht
      exact mul_nonneg (C.prods_nn x hx) (mul_nonneg (fval_nn P h H _ (C.prods_ok x hx).1)
        (fval_nn P h H _ (C.prods_ok x hx).2))
    have l2 : 0 ≤ (D.zs.map fun z => fval P (yOf e) z.1 * zval (yOf e) z.2.1 z.2.2).sum := by
      apply List.sum_nonneg; intro t ht
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 ht
      exact mul_nonneg (fval_nn P h H _ (C.zs_ok z hz)) (zval_nn _ _ (C.zs_psd z hz))
    have l3 : 0 ≤ (D.cs.map fun w => w.2.2 * ((yOf e).al w.1 * (yOf e).al w.2.1 -
        Xv (yOf e) w.1 w.2.1 ^ 2)).sum := by
      apply List.sum_nonneg; intro t ht
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 ht
      exact mul_nonneg (C.cs_nn w hw) (cs_nn' _ _)
    have l4 : (D.links.map fun l => l.2.2 * link (yOf e) l.1 l.2.1).sum = 0 := by
      apply List.sum_eq_zero; intro t ht
      obtain ⟨l, _, rfl⟩ := List.mem_map.1 ht
      rw [link_zero h, mul_zero]
    linarith
  have hm := C.main (yOf e) (stat_yOf h)
  have hG := G_le P h H
  have hs := C.s_nn
  nlinarith

end

end D4Packing.Capture.Files
