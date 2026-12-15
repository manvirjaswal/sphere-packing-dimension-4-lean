/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Zonal.Moves

/-!
# Coded monomials

A natural number `n` with base-32 digits `n₀, n₁, …` codes the monomial
`x^{n₀} y^{n₁} z^{n₂} w^{n₃} A^{n₄} B^{n₅} C^{n₆} D^{n₇} t^{⌊n/32⁸⌋}` in the Gram data and the
volume `t` (`power`), and `ev` evaluates a coded polynomial. For codes whose first eight digits are
below 16 (`small`), adding codes multiplies monomials (`power_add`); and `relation` vanishes when
`t² = volSq` (`ev_relation`).
-/

noncomputable section
namespace D4Packing.Zonal

/-- The `i`-th base-32 digit of `n`. -/
def digit (n i : ℕ) := n / 32^i % 32
/-- The monomial with the code `n` at the Gram data `g` and the volume `t`. -/
def power (g : Data) (t : ℂ) (n : ℕ) :=
  g.x ^ digit n 0 * g.y ^ digit n 1 * g.z ^ digit n 2 * g.w ^ digit n 3 *
  g.A ^ digit n 4 * g.B ^ digit n 5 * g.C ^ digit n 6 * g.D ^ digit n 7 *
  t ^ (n / 1099511627776)
/-- The value of a coded polynomial at the Gram data `g` and the volume `t`. -/
def ev (g : Data) (t : ℂ) (p : Poly) := (p.map fun a => (a.2:ℂ) * power g t a.1).sum

/-- The first eight base-32 digits of `n` are below 16. -/
def small (n : ℕ) : Bool :=
  decide (digit n 0 < 16) && decide (digit n 1 < 16) &&
  decide (digit n 2 < 16) && decide (digit n 3 < 16) &&
  decide (digit n 4 < 16) && decide (digit n 5 < 16) &&
  decide (digit n 6 < 16) && decide (digit n 7 < 16)
/-- Every code of `p` is `small`. -/
def fits (p : Poly) := p.all fun a => small a.1

theorem digit_lt {n : ℕ} (h : small n) (i : ℕ) (hi : i < 8) : digit n i < 16 := by
  simp only [small, Bool.and_eq_true, decide_eq_true_eq] at h
  interval_cases i <;> tauto

theorem div_add {a b : ℕ} (ha : small a) (hb : small b) (i : ℕ) (hi : i ≤ 8) :
    (a+b) / 32^i = a / 32^i + b / 32^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
      ← Nat.div_div_eq_div_mul, ih (by omega)]
    have u := digit_lt ha i hi
    have v := digit_lt hb i hi
    unfold digit at u v
    omega

theorem digit_add {a b : ℕ} (ha : small a) (hb : small b) (i : ℕ) (hi : i < 8) :
    digit (a+b) i = digit a i + digit b i := by
  have u := digit_lt ha i hi
  have v := digit_lt hb i hi
  unfold digit at *
  rw [div_add ha hb _ (by omega)]
  omega

theorem power_add (g : Data) (t : ℂ) {a b : ℕ} (ha : small a) (hb : small b) :
    power g t (a+b) = power g t a * power g t b := by
  have d := div_add ha hb 8 (by decide)
  norm_num at d
  simp only [power, digit_add ha hb 0 (by decide), digit_add ha hb 1 (by decide),
    digit_add ha hb 2 (by decide), digit_add ha hb 3 (by decide), digit_add ha hb 4 (by decide),
    digit_add ha hb 5 (by decide), digit_add ha hb 6 (by decide), digit_add ha hb 7 (by decide),
    d, pow_add]
  ring

@[simp] theorem ev_nil (g : Data) (t : ℂ) : ev g t [] = 0 := rfl
@[simp] theorem ev_cons (g : Data) (t : ℂ) (e : ℕ × ℤ) (p : Poly) :
    ev g t (e::p) = e.2 * power g t e.1 + ev g t p := by simp [ev]
@[simp] theorem ev_append (g : Data) (t : ℂ) (p q : Poly) :
    ev g t (p++q) = ev g t p + ev g t q := by simp [ev]
@[simp] theorem pow0 (g : Data) (t : ℂ) : power g t 0 = 1 := by simp [power,digit]

/-- `p` multiplied by the integer `v` and the monomial with the code `b`. -/
def shift (b : ℕ) (v : ℤ) (p : Poly) : Poly := p.map fun a => (b + a.1, v * a.2)
theorem ev_shift (g : Data) (t : ℂ) (b : ℕ) (v : ℤ) (p : Poly) (hb : small b) (hp : fits p) :
    ev g t (shift b v p) = v * power g t b * ev g t p := by
  induction p with
  | nil => simp [shift]
  | cons x p ih =>
    simp only [fits, List.all_cons, Bool.and_eq_true] at hp
    change ev g t ((b+x.1,v*x.2)::shift b v p) = _
    rw [ev_cons, ev_cons, ih hp.2, power_add g t hb hp.1, Int.cast_mul]
    ring

theorem ev_relation (g : Data) (t : ℂ) (h : t^2 = g.volSq) : ev g t relation = 0 := by
  norm_num [relation, power, digit, h, Data.volSq, Data.W, Data.E]
  ring

end D4Packing.Zonal
