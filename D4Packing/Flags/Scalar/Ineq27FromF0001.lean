/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.FAtZero
import D4Packing.Flags.Scalar.Moments
import D4Packing.Flags.Scalar.PolyL

/-!
# (2.7)

(2.7) for the `F` of (2.1), given `F(0,0,0,1) ≥ 0`, as in Appendix A.4. With `T₃ = 2/3`,
`T₄ = 1/2` (`b = c = 0`) and `T₅ = L₅(d)`, `z = 2/3 − u²/6 + (T₅ − 1/2)v²`. By the series (A.3) and
Lemma A.1, `F(0,0,0,d) − F(0,0,0,1) ≥ Σ_{n ≤ 42} qLo n (𝔼 z_dⁿ − 𝔼 z_1ⁿ) = T₅ S(T₅)` with `S` an
explicit rational polynomial. With `T₅ = 2ξ/5`, `d = 5(1−ξ)/(5−3ξ)` and `H(d) = 𝓑_r(ξ)`, (2.7)
follows from `Q7(ξ) = (5 − 3ξ) S(2ξ/5) + (15/2)(1 − ξ) 𝓑_r(ξ) ≥ 0` on `[0, 1]`, the sign test of
Appendix A.5.
-/

namespace D4Packing.Scalar

open D4Packing.CellBounds Real Finset D4Packing.PackingBounds

/-! ## Accumulated sums -/

/-- `Σ_{i ≤ k} f i` for rational polynomials. -/
def accQ (f : ℕ → List ℚ) : ℕ → List ℚ
  | 0 => f 0
  | k + 1 => addQ (accQ f k) (f (k + 1))

theorem evq_accQ (f : ℕ → List ℚ) (x : ℝ) : ∀ k : ℕ,
    evq (accQ f k) x = ∑ i ∈ range (k + 1), evq (f i) x
  | 0 => by simp [accQ]
  | k + 1 => by rw [accQ, evq_add, evq_accQ f x k, sum_range_succ (n := k + 1)]

/-- `Σ_{i ≤ k} f i` for rationals. -/
def accS (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => f 0
  | k + 1 => accS f k + f (k + 1)

theorem accS_cast (f : ℕ → ℚ) : ∀ k : ℕ, ((accS f k : ℚ) : ℝ) = ∑ i ∈ range (k + 1), ((f i : ℚ) : ℝ)
  | 0 => by simp [accS]
  | k + 1 => by rw [accS, Rat.cast_add, accS_cast f k, sum_range_succ (n := k + 1)]

/-! ## The moments as polynomials in `T₅` -/

/-- The moment `𝔼 u^(2b) v^(2c) = 2/((2c+1)(2b+2c+2))`, as a rational number. -/
def momQ (b c : ℕ) : ℚ := 2 / ((2 * c + 1) * (2 * b + 2 * c + 2))

theorem momQ_cast (b c : ℕ) : ((momQ b c : ℚ) : ℝ) = momR b c := by
  unfold momQ momR; push_cast; ring

/-- The coefficient of `γᶜ` in `𝔼 zⁿ` for `z = α + βu² + γv²` with `α = 2/3`, `β = −1/6`. -/
def Aq (n c : ℕ) : ℚ :=
  accS (fun b =>
      (n.choose c : ℚ) * ((n - c).choose b : ℚ) * (2 / 3) ^ (n - c - b) * (-1 / 6) ^ b * momQ b
      c) (n - c)

/-- `Pₙ(T₅) = 𝔼 zⁿ` as a polynomial in `T₅`, with `γ = T₅ − 1/2`. -/
def Pn (n : ℕ) : List ℚ := accQ (fun c => smulQ (Aq n c) (powQ [-1 / 2, 1] c)) n

theorem EzR_eq (n : ℕ) (T : ℝ) : EzR n (2 / 3) (-1 / 6) (T - 1 / 2) = evq (Pn n) T := by
  unfold Pn
  rw [evq_accQ]
  unfold EzR
  apply sum_congr rfl
  intro c _
  rw [evq_smul, evq_pow, Aq, accS_cast, sum_mul]
  have e : evq [-1 / 2, 1] T = T - 1 / 2 := by simp [evq, pv]; ring
  rw [e]
  apply sum_congr rfl
  intro b _
  push_cast
  rw [momQ_cast]
  ring

/-- The polynomial `S` with `Σ_{n ≤ 42} qLo n (Pₙ(T) − Pₙ(0)) = T S(T)`. -/
def Sq : List ℚ := accQ (fun n => smulQ (qLo n) (Pn n).tail) 42

theorem evq_sub_zero (p : List ℚ) (T : ℝ) : evq p T - evq p 0 = T * evq p.tail T := by
  cases p with
  | nil => simp [evq, pv]
  | cons a l => simp [evq_cons]

theorem S_identity (T : ℝ) :
    ∑ n ∈ range 43, (qLo n : ℝ) * (evq (Pn n) T - evq (Pn n) 0) = T * evq Sq T := by
  unfold Sq
  rw [evq_accQ, mul_sum]
  apply sum_congr rfl
  intro n _
  rw [evq_sub_zero, evq_smul]; ring

/-! ## The weight `H` as a list -/

/-- `𝓑_r` in monomial form, so that `H(d) = 𝓑_r(ξ)` for `ξ = 5T₅/2`. -/
def BrQ : List ℚ :=
  accQ (fun i => smulQ ((Nat.choose 6 i : ℚ) * (rH.getD i 0 : ℚ) / 1000000)
    (mulQ (powQ [0, 1] i) (powQ [1, -1] (6 - i)))) 6

theorem evq_BrQ (x : ℝ) : evq BrQ x = bern rH x := by
  unfold BrQ bern
  rw [evq_accQ, mul_sum]
  have hl : rH.length = 7 := rfl
  rw [hl]
  apply sum_congr rfl
  intro i _
  rw [evq_smul, evq_mul, evq_pow, evq_pow]
  have e1 : evq [0, 1] x = x := by simp [evq, pv]
  have e2 : evq [1, -1] x = 1 - x := by simp [evq, pv]; ring
  rw [e1, e2]
  push_cast
  ring

/-! ## The polynomial of (2.7) and its sign test -/

/-- The polynomial of (2.7), `Q7(ξ) = (5 − 3ξ) S(2ξ/5) + (15/2)(1 − ξ) 𝓑_r(ξ)`. -/
def Q7 : List ℚ := addQ (mulQ [5, -3] (sargQ (2 / 5) Sq)) (smulQ (15 / 2) (mulQ [1, -1] BrQ))

theorem evq_Q7 (x : ℝ) :
    evq Q7 x = (5 - 3 * x) * evq Sq (2 / 5 * x) + 15 / 2 * (1 - x) * bern rH x := by
  unfold Q7
  rw [evq_add, evq_mul, evq_sarg, evq_smul, evq_mul, evq_BrQ]
  simp [evq, pv]
  ring

/-! ## The inequality -/

/-- The statement `F(0,0,0,1) ≥ 0`, used for (2.7). (Section 2.4 gives `F(0,0,0,1) = 0`; only this
inequality is used, and it is proved directly from (2.1).) -/
def F1nonneg : Prop := 0 ≤ Fabcd 0 0 0 1

theorem L3_zero : Lm 3 0 = 2 / 3 := by unfold Lm; norm_num
theorem L4_zero : Lm 4 0 = 1 / 2 := by unfold Lm; norm_num
theorem L5_one : Lm 5 1 = 0 := by unfold Lm; norm_num

theorem zf_ineq27 (T u v :
    ℝ) : zf (2 / 3) (1 / 2) T u v = 2 / 3 + (-1 / 6) * u ^ 2 + (T - 1 / 2) * v ^ 2 := by
  unfold zf; ring

/-- `F(0,0,0,d) ≥ F(0,0,0,1) + T₅ S(T₅)`, from the series (A.3) with `qLo n ≤ qₙ` for `n ≤ 42`
and `qₙ ≥ 0` for `n > 42` (Lemma A.1). -/
theorem F00_lower {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    Fabcd 0 0 0 1 + Lm 5 d * evq Sq (Lm 5 d) ≤ Fabcd 0 0 0 d := by
  set T := Lm 5 d with hT
  have hTo : Tord (2 / 3) (1 / 2) T := by
    have := Tord_of le_rfl le_rfl hd0 hd1; rwa [L3_zero, L4_zero] at this
  have hTo0 : Tord (2 / 3) (1 / 2) 0 := ⟨le_rfl, by norm_num, by norm_num, le_rfl⟩
  rw [Fabcd_zero le_rfl le_rfl hd0 hd1,
      Fabcd_zero (b := 0) (c := 0) (d := 1) le_rfl le_rfl zero_le_one le_rfl, L3_zero, L4_zero,
    L5_one, ← hT]
  -- at a fixed point `(u, v)`, by the truncation of the series of `Φ`
  have hpt : ∀ u v, InTri u v →
      ∑ n ∈ range 43, (qLo n : ℝ) * (zf (2 / 3) (1 / 2) T u v ^ n - zf (2 / 3) (1 / 2) 0 u v ^ n) ≤
        PhiZ (2 / 3) (1 / 2) T u v - PhiZ (2 / 3) (1 / 2) 0 u v := by
    intro u v h
    have r1 := zf_range hTo h
    have r0 := zf_range hTo0 h
    unfold PhiZ
    rw [clamp_of r1.1 r1.2, clamp_of r0.1 r0.2]
    apply Phi_diff_ge r0.1 _ (by linarith [r1.2]) 42 (fun n => (qLo n : ℝ)) (fun n _ => qLo_le n)
      (fun n hn => qR_nonneg n (by omega))
    unfold zf; nlinarith [hTo.h5, sq_nonneg v]
  have hcP : ∀ T', Continuous (Function.uncurry
      (PhiZ (2 / 3) (1 / 2) T')) := fun T' => PhiZ_cont _ _ _
  have hcS : Continuous (Function.uncurry fun u v =>
      ∑ n ∈ range 43,
          (qLo n : ℝ) * (zf (2 / 3) (1 / 2) T u v ^ n - zf (2 / 3) (1 / 2) 0 u v ^ n)) := by
    unfold zf Function.uncurry; fun_prop
  have hcD : Continuous (Function.uncurry fun u v =>
      PhiZ (2 / 3) (1 / 2) T u v - PhiZ (2 / 3) (1 / 2) 0 u v) :=
    ((hcP T).sub (hcP 0)).congr (fun p => rfl)
  have hmono := Etri_mono hcS hcD hpt
  rw [Etri_sub (hcP T) (hcP 0)] at hmono
  -- the left side, by the moments `Pₙ`
  have hz : ∀ (n : ℕ) (T' : ℝ), Continuous (Function.uncurry fun u v =>
      zf (2 / 3) (1 / 2) T' u v ^ n) :=
    fun n T' => by unfold zf Function.uncurry; fun_prop
  rw [Etri_sum _ _ (fun n =>
      (continuous_const.mul ((hz n T).sub (hz n 0))).congr (fun p => rfl))] at hmono
  have hterm : ∀ n, Etri (fun u v =>
      (qLo n : ℝ) * (zf (2 / 3) (1 / 2) T u v ^ n - zf (2 / 3) (1 / 2) 0 u v ^ n)) =
      (qLo n : ℝ) * (evq (Pn n) T - evq (Pn n) 0) := by
    intro n
    rw [Etri_smul, Etri_sub (hz n T) (hz n 0)]
    simp_rw [zf_ineq27]
    rw [Etri_zpow, Etri_zpow, EzR_eq, show (0 : ℝ) - 1 / 2 = 0 - 1 / 2 from rfl, EzR_eq]
  simp_rw [hterm] at hmono
  rw [S_identity] at hmono
  linarith

/-- **(2.7)**: `F(0,0,0,d) + d H(d) p₅(d) ≥ 0`. (Given `F(0,0,0,1) ≥ 0` and `Q7 ≥ 0` on
`[0, 1]`.) -/
theorem ineq27_of (hF1 : F1nonneg) (hQ : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ evq Q7 x) :
    ∀ a b c d, Region a b c d → 0 ≤ Fabcd 0 0 0 d + d * Hfun d * pm 5 d := by
  intro a b c d hR
  obtain ⟨ha, hab, hbc, hcd, hd1, _⟩ := hR
  have hd0 : 0 ≤ d := ha.trans (hab.trans (hbc.trans hcd))
  have hlow := F00_lower hd0 hd1
  set T := Lm 5 d with hT
  have hT0 : 0 ≤ T := Lm_nonneg (by norm_num) hd0 hd1
  have hden : 0 < 5 - 3 * d := by linarith
  have hTd : T = 2 * (1 - d) / (5 - 3 * d) := by rw [hT]; unfold Lm; push_cast; ring_nf
  set ξ := 5 / 2 * T with hξ
  have hξ0 : 0 ≤ ξ := by positivity
  have hξ1 : ξ ≤ 1 := by
    rw [hξ, hTd, mul_div_assoc', div_le_one hden]; linarith
  have hH : Hfun d = bern rH ξ := by unfold Hfun; rw [← hT]
  have hp : pm 5 d = 3 / 2 * T := by unfold pm; rw [← hT]; push_cast; ring
  have hQ' := hQ ξ hξ0 hξ1
  rw [evq_Q7] at hQ'
  have e1 : 2 / 5 * ξ = T := by rw [hξ]; ring
  rw [e1] at hQ'
  -- `(5 − 3ξ)(3/2) d = (15/2)(1 − ξ)`
  have e2 : (5 - 3 * ξ) * (3 / 2 * d) = 15 / 2 * (1 - ξ) := by
    rw [hξ, hTd]; field_simp; ring
  have h53 : 0 < 5 - 3 * ξ := by linarith
  have hbr : 0 ≤ evq Sq T + 3 / 2 * d * bern rH ξ := by
    have : (5 - 3 * ξ) * (evq Sq T + 3 / 2 * d * bern rH ξ) = (5 - 3 * ξ) * evq Sq T +
        15 / 2 * (1 - ξ) * bern rH ξ := by rw [← e2]; ring
    have h := this ▸ hQ'
    exact (mul_nonneg_iff_of_pos_left h53).mp (by linarith [this])
  have hF1' : 0 ≤ Fabcd 0 0 0 1 := hF1
  rw [hH, hp]
  have : 0 ≤ T * (evq Sq T + 3 / 2 * d * bern rH ξ) := mul_nonneg hT0 hbr
  nlinarith

end D4Packing.Scalar
