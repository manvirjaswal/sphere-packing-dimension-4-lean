/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Bridge.Gap
import D4Packing.Bridge.Triangle

/-!
# Item (b) of Section D.5: ordered ranks

For a `(4,24,318/625)` code with a perfect matching (`m = 12`): the nearly antipodal pairs numbered
in the order of their defects, a sum over the 276 pairs split into the 12 nearly antipodal pairs and
the four cross pairs of each two nearly antipodal pairs, and the first inequality of item (b) of
Section D.5, `𝓕 ≥ C₀ + Σ_i [r_𝖠(ε_i − 1) + o_i ε_i + 2(11 − i) Θ_𝖡(ε_i − 1)]`, in which the four
cross pairs between nearly antipodal pairs `i < j` are assigned to `i` and form two triangles based
at pair `i`.
-/

namespace D4Packing.Bridge
open Finset
noncomputable section

/-- The inner product `p_k = ε_k − 1` of the `k`-th nearly antipodal pair of a numbering. -/
def Pairing.p {W : Fin 24 → E4} (P : Pairing W) (k : Fin 12) : ℝ :=
  inner ℝ (W (P.e (k, false))) (W (P.e (k, true)))

theorem Pairing.p_lt {W : Fin 24 → E4} (P : Pairing W) (k : Fin 12) :
    P.p k < -(87 / 100 : ℝ) := P.strong k

theorem Pairing.not_strong {W : Fin 24 → E4} (hW : IsCode (318 / 625) W)
    (P : Pairing W) {k l : Fin 12}
    (hkl : k ≠ l) (a b : Bool) : ¬ Strong W (P.e (k, a)) (P.e (l, b)) := by
  intro hs
  have h1 := partner_eq hW hs
  have h3 := partner_eq hW (P.strong' k a)
  rw [h1] at h3
  exact hkl (congrArg Prod.fst (P.e.injective h3)).symm

/-- For a code with a perfect matching, a sum over the 276 pairs is the sum over the 12 nearly
antipodal pairs plus the sums over the four cross pairs of each two nearly antipodal pairs. -/
theorem pair_decomp {W : Fin 24 → E4} (hW : IsCode (318 / 625) W) (P : Pairing W) (gA gB : ℝ → ℝ) :
    pairSum (fun t => if t < -(87 / 100 : ℝ) then gA t else gB t) W
      = ∑ k, gA (P.p k) + ∑ k, ∑ l, if k < l then
          ∑ a, ∑ b, gB (inner ℝ (W (P.e (k, a))) (W (P.e (l, b)))) else 0 := by
  set G : ℝ → ℝ := fun t => if t < -(87 / 100 : ℝ) then gA t else gB t with hG
  set F : Fin 24 → Fin 24 → ℝ := fun i j => if i = j then 0 else G (inner ℝ (W i) (W j)) with hF
  have hFs : ∀ i j, F i j = F j i := by
    intro i j
    simp only [hF]
    by_cases h : i = j
    · simp [h]
    · rw [ite_eq_right h, ite_eq_right (fun e : j = i => h e.symm), real_inner_comm]
  have hps : pairSum G W = psum F := by
    unfold pairSum psum
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i < j
    · simp [hF, h, h.ne]
    · simp [h]
  have h2 := sum_sum_eq_two_psum F hFs
  have hd : ∑ i, F i i = 0 := by simp [hF]
  set H : Fin 12 → Fin 12 → ℝ := fun k l => ∑ a, ∑ b, F (P.e (k, a)) (P.e (l, b)) with hH
  have hre : ∑ i, ∑ j, F i j = ∑ k, ∑ l, H k l := by
    rw [← Equiv.sum_comp P.e (fun i => ∑ j, F i j), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : ∀ a : Bool, ∑ j, F (P.e (k, a)) j = ∑ l, ∑ b, F (P.e (k, a)) (P.e (l, b)) := by
      intro a
      rw [← Equiv.sum_comp P.e (fun j => F (P.e (k, a)) j), Fintype.sum_prod_type]
    rw [Finset.sum_congr rfl fun a _ => this a, Finset.sum_comm]
  have hHs : ∀ k l, H k l = H l k := by
    intro k l
    simp only [hH]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => hFs _ _
  have hHd : ∀ k, H k k = 2 * gA (P.p k) := by
    intro k
    have hne : P.e (k, false) ≠ P.e (k, true) := fun e => by
      have := congrArg Prod.snd (P.e.injective e)
      simp at this
    have hs : inner ℝ (W (P.e (k, false))) (W (P.e (k, true))) < -(87 / 100 : ℝ) := P.strong k
    have e1 : F (P.e (k, false)) (P.e (k, true)) = gA (P.p k) := by
      simp only [hF]
      rw [ite_eq_right hne]
      simp only [hG]
      exact ite_eq_left hs
    have e2 : F (P.e (k, true)) (P.e (k, false)) = gA (P.p k) := by rw [hFs, e1]
    have e3 : ∀ a, F (P.e (k, a)) (P.e (k, a)) = 0 := fun a => by simp [hF]
    simp only [hH, Fintype.sum_bool]
    rw [e1, e2, e3, e3]
    ring
  have hHc : ∀ k l, k ≠ l →
      H k l = ∑ a, ∑ b, gB (inner ℝ (W (P.e (k, a))) (W (P.e (l, b)))) := by
    intro k l hkl
    simp only [hH]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [hF]
    have hne : P.e (k, a) ≠ P.e (l, b) := fun e => hkl (congrArg Prod.fst (P.e.injective e))
    have hns : ¬ inner ℝ (W (P.e (k, a))) (W (P.e (l, b))) < -(87 / 100 : ℝ) :=
        P.not_strong hW hkl a b
    rw [ite_eq_right hne]
    simp only [hG]
    exact ite_eq_right hns
  have h3 := sum_sum_eq_two_lt H hHs
  have hd2 : ∑ k, H k k = 2 * ∑ k, gA (P.p k) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => hHd k
  have h4 : ∑ k, ∑ l, (if k < l then H k l else 0)
      = ∑ k, ∑ l, if k < l then
          ∑ a, ∑ b, gB (inner ℝ (W (P.e (k, a))) (W (P.e (l, b)))) else 0 := by
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    by_cases h : k < l
    · rw [ite_eq_left h, ite_eq_left h, hHc k l h.ne]
    · rw [ite_eq_right h, ite_eq_right h]
  rw [hps]
  rw [hre, h3, hd2, h4] at h2
  rw [hd] at h2
  linarith

theorem sigma_eq_sum {W : Fin 24 → E4} (hW : IsCode (318 / 625) W) (P : Pairing W) :
    SigmaW W = ∑ k, (1 + P.p k) := by
  rw [SigmaW_eq, pair_decomp hW P (fun t => 1 + t) (fun _ => 0)]
  simp

/-- The nearly antipodal pairs can be numbered in the order of their defects, as in item (b). -/
theorem exists_sorted_pairing {W : Fin 24 → E4} (hW : IsCode (318 / 625) W) (hm : mStrong W = 12) :
    ∃ P : Pairing W, Monotone fun k => P.p k := by
  obtain ⟨P0⟩ := exists_pairing hW hm
  set σ : Equiv.Perm (Fin 12) := Tuple.sort (fun k => P0.p k) with hσ
  refine ⟨⟨(Equiv.prodCongr σ (Equiv.refl Bool)).trans P0.e, fun k => P0.strong (σ k)⟩, ?_⟩
  have hmono := Tuple.monotone_sort (fun k => P0.p k)
  intro k l hkl
  exact hmono hkl

theorem sum_lt_const (k : Fin 12) (c : ℝ) :
    ∑ l : Fin 12, (if k < l then c else 0) = (11 - (k : ℝ)) * c := by
  rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_lt_eq_Ioi, Fin.card_Ioi, nsmul_eq_mul]
  have hk : (k : ℕ) ≤ 11 := by omega
  rw [show (12 - 1 - (k : ℕ)) = 11 - (k : ℕ) from rfl, Nat.cast_sub hk]
  norm_num

/-- **Section D.5, item (b), first inequality.** Assign the four cross pairs between nearly
antipodal pairs `i < j` (in the order of the defects) to `i`; they form two triangles based at pair
`i`. Adding multipliers `μ_l ≥ 0` on `ε_{l+1} − ε_l ≥ 0`, with `o_i = μ_i − μ_{i−1}` and
`μ_{−1} = μ_{11} = 0`, `𝓕 ≥ C₀ + Σ_{i=0}^{11} φ̃_i(ε_i)`, where
`φ̃_i(ε) = r_𝖠(ε − 1) + o_i ε + 2(11 − i) Θ_𝖡(ε − 1)`. (For a `(4,24,318/625)` code with `m = 12`,
`E ≥ e` and `Σ₀ ≤ Σ ≤ Σ₁`, its nearly antipodal pairs numbered by `P` with nondecreasing defects,
and `z_k, w_E, w_lo, w_hi ≥ 0`; `o` is any vector with `Σ_i o_i ε_i ≤ 0` on nondecreasing sequences;
every cross inner product is at least `−κ̄`; and `θ_k`, a lower bound for `r_𝖡(x) + r_𝖡(y)` over
`x, y ∈ [−κ̄, a]` with `(y − p_k x)² ≤ (1 − p_k²)(1 − x²)`, stands for `Θ_𝖡(p_k)`. `r_𝖠`, `r_𝖡`
and `C₀ = −12 Σ_k z_k + w_E e + w_lo Σ₀ − w_hi Σ₁` are those of Section D.5.) -/
theorem itemB_bound {W : Fin 24 → E4} (hW : IsCode (318 / 625) W) (P : Pairing W)
    (hmono : Monotone fun k => P.p k) (K : ℕ)
    (z : ℕ → ℝ) (hz : ∀ k, 1 ≤ k → k ≤ K → 0 ≤ z k) (wE wlo whi e S0 S1 κ : ℝ)
    (hwE : 0 ≤ wE) (hwlo : 0 ≤ wlo) (hwhi : 0 ≤ whi)
    (hE : e ≤ Emean W) (hS0 : S0 ≤ SigmaW W) (hS1 : SigmaW W ≤ S1)
    (o : Fin 12 → ℝ) (ho : ∀ ε : Fin 12 → ℝ, Monotone ε → ∑ i, o i * ε i ≤ 0)
    (hκ : ∀ k l : Fin 12, k ≠ l → ∀ a b : Bool, -κ ≤ inner ℝ (W (P.e (k, a))) (W (P.e (l, b))))
    (θ : Fin 12 → ℝ)
    (hθ : ∀ k : Fin 12, ∀ x y : ℝ, -κ ≤ x → x ≤ 318 / 625 → -κ ≤ y → y ≤ 318 / 625 →
      (y - P.p k * x) ^ 2 ≤ (1 - P.p k ^ 2) * (1 - x ^ 2) →
      θ k ≤ (hfun x - ∑ k ∈ Finset.Icc 1 K, z k * Zk k x - wE / 4 * dist3sq x)
        + (hfun y - ∑ k ∈ Finset.Icc 1 K, z k * Zk k y - wE / 4 * dist3sq y)) :
    -12 * ∑ k ∈ Finset.Icc 1 K, z k + wE * e + wlo * S0 - whi * S1
      + ∑ k : Fin 12,
          ((hfun (P.p k) - ∑ j ∈ Finset.Icc 1 K, z j * Zk j (P.p k) + (whi - wlo) * (1 + P.p k))
          + o k * (1 + P.p k) + 2 * (11 - (k : ℝ)) * θ k) ≤ Fen W := by
  set zs : ℝ → ℝ := fun t => ∑ k ∈ Finset.Icc 1 K, z k * Zk k t with hzs
  set rA : ℝ → ℝ := fun p => hfun p - zs p + (whi - wlo) * (1 + p) with hrA
  set rB : ℝ → ℝ := fun x => hfun x - zs x - wE / 4 * dist3sq x with hrB
  set sig : ℝ → ℝ := fun t => if t < -(87 / 100 : ℝ) then 1 + t else 0 with hsig
  set crs : ℝ → ℝ := fun t => if t < -(87 / 100 : ℝ) then 0 else dist3sq t with hcrs
  -- `𝓕` minus the multiples of the inequalities: `r_𝖠` on the nearly antipodal pairs, `r_𝖡` on the
  -- others
  have e0 : (fun t => if t < -(87 / 100 : ℝ) then rA t else rB t)
      = fun t => hfun t - zs t - ((wlo - whi) * sig t + wE * (1 / 4 * crs t)) := by
    funext t
    by_cases hs : t < -(87 / 100 : ℝ)
    · simp only [hrA, hsig, hcrs, hs, ↓reduceIte]; ring
    · simp only [hrB, hsig, hcrs, hs, ↓reduceIte]; ring
  have e2 : pairSum (fun t => hfun t - zs t - ((wlo - whi) * sig t + wE * (1 / 4 * crs t))) W
      = Fen W - ∑ k ∈ Finset.Icc 1 K, z k * pairSum (Zk k) W
        - ((wlo - whi) * SigmaW W + wE * Emean W) := by
    rw [pairSum_sub (fun t => hfun t - zs t) (fun t => (wlo - whi) * sig t + wE * (1 / 4 * crs t)),
      pairSum_sub hfun zs,
      pairSum_add (fun t => (wlo - whi) * sig t) (fun t => wE * (1 / 4 * crs t)),
      pairSum_const_mul (wlo - whi) sig, pairSum_const_mul wE (fun t => 1 / 4 * crs t),
      pairSum_const_mul (1 / 4) crs, hzs, pairSum_zsum]
    rfl
  have e3 := pair_decomp hW P rA rB
  rw [e0, e2] at e3
  -- the two triangles based at pair `k` with the points of pair `l > k`
  have htri : ∀ k l : Fin 12, k < l →
      2 * θ k ≤ ∑ a, ∑ b, rB (inner ℝ (W (P.e (k, a))) (W (P.e (l, b)))) := by
    intro k l hkl
    rw [Finset.sum_comm]
    have hb : ∀ b : Bool, θ k ≤ ∑ a, rB (inner ℝ (W (P.e (k, a))) (W (P.e (l, b)))) := by
      intro b
      rw [Fintype.sum_bool, add_comm]
      have hne : ∀ a, P.e (k, a) ≠ P.e (l, b) :=
          fun a e => hkl.ne (congrArg Prod.fst (P.e.injective e))
      have hg :=
          tri_gram (hW.unit (P.e (k, false))) (hW.unit (P.e (k, true))) (hW.unit (P.e (l, b)))
      exact hθ k _ _ (hκ k l hkl.ne false b) (hW.cap _ _ (hne false)) (hκ k l hkl.ne true b)
        (hW.cap _ _ (hne true)) hg
    rw [Fintype.sum_bool]
    linarith [hb true, hb false]
  have hcross : ∑ k : Fin 12, 2 * (11 - (k : ℝ)) * θ k
      ≤ ∑ k, ∑ l,
          if k < l then ∑ a, ∑ b, rB (inner ℝ (W (P.e (k, a))) (W (P.e (l, b)))) else 0 := by
    refine Finset.sum_le_sum fun k _ => ?_
    have h1 : ∑ l : Fin 12, (if k < l then 2 * θ k else 0) = (11 - (k : ℝ)) * (2 * θ k) :=
        sum_lt_const k _
    have h2 : ∑ l : Fin 12, (if k < l then 2 * θ k else 0)
        ≤ ∑ l, if k < l then ∑ a, ∑ b, rB (inner ℝ (W (P.e (k, a))) (W (P.e (l, b)))) else 0 := by
      refine Finset.sum_le_sum fun l _ => ?_
      by_cases h : k < l
      · rw [ite_eq_left h, ite_eq_left h]; exact htri k l h
      · rw [ite_eq_right h, ite_eq_right h]
    linarith
  -- the multipliers `μ_l` on `ε_{l+1} − ε_l ≥ 0`
  have hord : ∑ k : Fin 12, o k * (1 + P.p k) ≤ 0 :=
    ho (fun k => 1 + P.p k) (fun k l hkl => by have := hmono hkl; simp only at this ⊢; linarith)
  have h3 := zsum_ge K z hz W hW.unit
  have h4 := mul_le_mul_of_nonneg_left hE hwE
  have h5 := mul_le_mul_of_nonneg_left hS0 hwlo
  have h6 := mul_le_mul_of_nonneg_left hS1 hwhi
  have hsplit : ∑ k : Fin 12, ((hfun (P.p k) - ∑ j ∈ Finset.Icc 1 K, z j * Zk j (P.p k)
        + (whi - wlo) * (1 + P.p k)) + o k * (1 + P.p k) + 2 * (11 - (k : ℝ)) * θ k)
      = ∑ k, rA (P.p k) + ∑ k : Fin 12, o k * (1 + P.p k) + ∑ k : Fin 12,
          2 * (11 - (k : ℝ)) * θ k := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  rw [hsplit]
  linarith

end

end D4Packing.Bridge
