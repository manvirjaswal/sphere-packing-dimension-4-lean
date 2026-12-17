/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs

/-!
# The polynomial `g_M` and facts (i)–(iii) of the proof of Lemma 3.2

`g_M(t) = f_M(−t)`, its first two derivatives, and the three facts of the proof of Lemma 3.2 in
Appendix B, each read off from Bernstein coefficients, which are rational: (i) `g_M ≤ 0` on
`[0, r₀]`, from the coefficients of degree 9 of `−g_M` on `[0, r₀/4]`, `[r₀/4, r₀/2]` and
`[r₀/2, r₀]`; (ii) `g_M′ ≥ 0` on `[606/1000, 1]`, from its coefficients of degree 24 there; and
(iii) `g_M″ ≤ 160` on `[606/1000, 1]`, from the coefficients of degree 24 of `160 − g_M″` there.
Here `r₀ = 607/1000`, and a Bernstein form of degree `n` is `Σ_j a_j s^j (1 − s)^(n−j)`, as in
Section A.5.
-/

namespace D4Packing.CapLemma

noncomputable section

/-- `g_M(t) = f_M(−t)`, with Musin's polynomial
`500 f_M(t) = 26880t⁹ − 53760t⁷ + 35280t⁵ + 8192t⁴ − 4916t³ − 2064t² − 217t − 8`. -/
def gM (t : ℝ) : ℝ :=
  (-26880 * t ^ 9 + 53760 * t ^ 7 - 35280 * t ^ 5 + 8192 * t ^ 4 + 4916 * t ^ 3 - 2064 * t ^ 2
      + 217 * t - 8) / 500

/-- The derivative `g_M′`. -/
def gM1 (t : ℝ) : ℝ :=
  (-241920 * t ^ 8 + 376320 * t ^ 6 - 176400 * t ^ 4 + 32768 * t ^ 3 + 14748 * t ^ 2
      - 4128 * t + 217) / 500

/-- The second derivative `g_M″`. -/
def gM2 (t : ℝ) : ℝ :=
  (-1935360 * t ^ 7 + 2257920 * t ^ 5 - 705600 * t ^ 3 + 98304 * t ^ 2 + 29496 * t - 4128) / 500

theorem hasDerivAt_gM (t : ℝ) : HasDerivAt gM (gM1 t) t := by
  have h := ((hasDerivAt_pow 9 t).const_mul (-26880 : ℝ)
    |>.add ((hasDerivAt_pow 7 t).const_mul (53760 : ℝ))
    |>.sub ((hasDerivAt_pow 5 t).const_mul (35280 : ℝ))
    |>.add ((hasDerivAt_pow 4 t).const_mul (8192 : ℝ))
    |>.add ((hasDerivAt_pow 3 t).const_mul (4916 : ℝ))
    |>.sub ((hasDerivAt_pow 2 t).const_mul (2064 : ℝ))
    |>.add ((hasDerivAt_id t).const_mul (217 : ℝ))
    |>.sub_const (8 : ℝ)
    |>.div_const (500 : ℝ))
  convert h using 1
  · funext x; simp only [gM, Pi.add_apply, Pi.sub_apply, id]
  · simp only [gM1]; push_cast; ring

theorem hasDerivAt_gM1 (t : ℝ) : HasDerivAt gM1 (gM2 t) t := by
  have h := ((hasDerivAt_pow 8 t).const_mul (-241920 : ℝ)
    |>.add ((hasDerivAt_pow 6 t).const_mul (376320 : ℝ))
    |>.sub ((hasDerivAt_pow 4 t).const_mul (176400 : ℝ))
    |>.add ((hasDerivAt_pow 3 t).const_mul (32768 : ℝ))
    |>.add ((hasDerivAt_pow 2 t).const_mul (14748 : ℝ))
    |>.sub ((hasDerivAt_id t).const_mul (4128 : ℝ))
    |>.add_const (217 : ℝ)
    |>.div_const (500 : ℝ))
  convert h using 1
  · funext x; simp only [gM1, Pi.add_apply, Pi.sub_apply, id]
  · simp only [gM2]; push_cast; ring

/-- The Bernstein form `Σ_k B_k s^(j+k) u^(n−j−k)` of the list `B = [B_0, B_1, …]`, started at
index `j`. -/
def bsum : List ℚ → ℕ → ℕ → ℝ → ℝ → ℝ
  | [], _, _, _, _ => 0
  | b :: bs, j, n, s, u => (b : ℝ) * s ^ j * u ^ (n - j) + bsum bs (j + 1) n s u

theorem bsum_nonneg (B : List ℚ) (hB : ∀ b ∈ B, 0 ≤ b) (j n : ℕ) {s u : ℝ} (hs : 0 ≤ s)
    (hu : 0 ≤ u) :
    0 ≤ bsum B j n s u := by
  induction B generalizing j with
  | nil => simp [bsum]
  | cons b bs ih =>
    simp only [bsum]
    have hb : (0 : ℝ) ≤ b := by exact_mod_cast hB b (by simp)
    have := ih (fun c hc => hB c (by simp [hc])) (j + 1)
    positivity

/-- The Bernstein coefficients of degree 9 of `−g_M` on `[0, r₀/4]`, for fact (i). -/
def B_negg_0 : List ℚ := [(2 : ℚ) / 125, (156281 : ℚ) / 2000000, (72091921 : ℚ) / 500000000,
    (1047959092653 : ℚ) / 8000000000000, (54644169445643 : ℚ) / 500000000000000,
    (1150694099855886887 : ℚ) / 6400000000000000000, (370610696207310887 : ℚ) / 1600000000000000000,
    (511381960682847227743797 : ℚ) / 3200000000000000000000000,
    (88427541570113453743797 : ℚ) / 1600000000000000000000000,
    (781841534178868631975318739147 : ℚ) / 102400000000000000000000000000000]

/-- The Bernstein coefficients of degree 9 of `−g_M` on `[r₀/4, r₀/2]`, for fact (i). -/
def B_negg_1 : List ℚ := [(781841534178868631975318739147 : ℚ) / 102400000000000000000000000000000,
    (4206892477366187167976364652323 : ℚ) / 51200000000000000000000000000000,
    (2399975068488251103662454652323 : ℚ) / 6400000000000000000000000000000,
    (3029028963196067047284323522087 : ℚ) / 3200000000000000000000000000000,
    (4661714444758718545981916566261 : ℚ) / 3200000000000000000000000000000,
    (2275876725315273903024020566261 : ℚ) / 1600000000000000000000000000000,
    (354853513672536473826427522087 : ℚ) / 400000000000000000000000000000,
    (69034276824155421906814652323 : ℚ) / 200000000000000000000000000000,
    (31116815812069342018468652323 : ℚ) / 400000000000000000000000000000,
    (1602680073900525124190739147 : ℚ) / 200000000000000000000000000000]

/-- The Bernstein coefficients of degree 9 of `−g_M` on `[r₀/2, r₀]`, for fact (i). -/
def B_negg_2 : List ℚ := [(1602680073900525124190739147 : ℚ) / 200000000000000000000000000000,
    (6077773091622418167340652323 : ℚ) / 100000000000000000000000000000,
    (3037616984420476213863152323 : ℚ) / 12500000000000000000000000000,
    (5403313171994573058663022087 : ℚ) / 6250000000000000000000000000,
    (15641908489041716801975566261 : ℚ) / 6250000000000000000000000000,
    (14375855161432624187501566261 : ℚ) / 3125000000000000000000000000,
    (3757721966019441037939022087 : ℚ) / 781250000000000000000000000,
    (1013201847503238118703152323 : ℚ) / 390625000000000000000000000,
    (434606752057476615366652323 : ℚ) / 781250000000000000000000000,
    (666113322193098908739147 : ℚ) / 390625000000000000000000000]

/-- The Bernstein coefficients of degree 24 of `g_M′` on `[606/1000, 1]`, for fact (ii). -/
def B_dg : List ℚ := [(2660546280940749866771 : ℚ) / 1525878906250000000000,
    (5438631771616684506021 : ℚ) / 95367431640625000000,
    (32997360670396212591513 : ℚ) / 38146972656250000000,
    (155491533506883116746897 : ℚ) / 19073486328125000000,
    (4106989528494752210447661 : ℚ) / 76293945312500000000,
    (25354141465329785905188483 : ℚ) / 95367431640625000000,
    (195039945987044223345750771 : ℚ) / 190734863281250000000,
    (60019243334276893433371053 : ℚ) / 19073486328125000000,
    (1204343869754050589029466277 : ℚ) / 152587890625000000000,
    (311805528592529041372127753 : ℚ) / 19073486328125000000,
    (5380761889306320638223927771 : ℚ) / 190734863281250000000,
    (3890559695810217580344117483 : ℚ) / 95367431640625000000,
    (3783350019998491643445196361 : ℚ) / 76293945312500000000,
    (967041085211358441491954397 : ℚ) / 19073486328125000000,
    (1660303882016680089824792313 : ℚ) / 38146972656250000000,
    (2978726735914606232976576771 : ℚ) / 95367431640625000000,
    (28381962331458459605882514771 : ℚ) / 1525878906250000000000,
    (3467506971049633983871557 : ℚ) / 381469726562500000,
    (2736226169157260371501 : ℚ) / 762939453125000, (2723577017448377223 : ℚ) / 2441406250000,
    (4124151544888431 : ℚ) / 15625000000, (87609777218503 : ℚ) / 1953125000,
    (154460346207 : ℚ) / 31250000, (8794437 : ℚ) / 31250, (321 : ℚ) / 100]

/-- The Bernstein coefficients of degree 24 of `160 − g_M″` on `[606/1000, 1]`, for fact (iii). -/
def B_ddg160 : List ℚ := [(46336553709842033443 : ℚ) / 381469726562500000,
    (1045086542334996152031 : ℚ) / 381469726562500000,
    (2796663247401643710687 : ℚ) / 95367431640625000,
    (944461687898795830903 : ℚ) / 4768371582031250,
    (18060310628045731949967 : ℚ) / 19073486328125000,
    (324988201697914055575071 : ℚ) / 95367431640625000,
    (457463203414216373229821 : ℚ) / 47683715820312500,
    (1034729360563280122630683 : ℚ) / 47683715820312500,
    (1536782339747047106840733 : ℚ) / 38146972656250000,
    (2390315366627943086638433 : ℚ) / 38146972656250000,
    (996757633298080899610452 : ℚ) / 11920928955078125,
    (4699146465029892102256071 : ℚ) / 47683715820312500,
    (10093632053947886668772821 : ℚ) / 95367431640625000,
    (2018237906059003600452117 : ℚ) / 19073486328125000,
    (937644192577270276436781 : ℚ) / 9536743164062500,
    (3951700292911999037916031 : ℚ) / 47683715820312500,
    (23373392788549657232424531 : ℚ) / 381469726562500000,
    (14684967124854659973452943 : ℚ) / 381469726562500000,
    (15260493100305866889917 : ℚ) / 762939453125000, (25568280062708664771 : ℚ) / 3051757812500,
    (2683408513233609 : ℚ) / 976562500, (5298698542909 : ℚ) / 7812500, (462408100047 : ℚ) / 3906250,
    (406892331 : ℚ) / 31250, (84842 : ℚ) / 125]

theorem B_negg_0_nonneg : ∀ c ∈ B_negg_0, 0 ≤ c := by norm_num [B_negg_0]
theorem B_negg_1_nonneg : ∀ c ∈ B_negg_1, 0 ≤ c := by norm_num [B_negg_1]
theorem B_negg_2_nonneg : ∀ c ∈ B_negg_2, 0 ≤ c := by norm_num [B_negg_2]
theorem B_dg_nonneg : ∀ c ∈ B_dg, 0 ≤ c := by norm_num [B_dg]
theorem B_ddg160_nonneg : ∀ c ∈ B_ddg160, 0 ≤ c := by norm_num [B_ddg160]

theorem id_negg_0 (s : ℝ) : -gM (0 + (607 / 4000 - 0) * s) = bsum B_negg_0 0 9 s (1 - s) := by
  simp only [bsum, B_negg_0, gM]; push_cast; ring

theorem id_negg_1 (s : ℝ) :
    -gM (607 / 4000 + (607 / 2000 - 607 / 4000) * s) = bsum B_negg_1 0 9 s (1 - s) := by
  simp only [bsum, B_negg_1, gM]; push_cast; ring

theorem id_negg_2 (s : ℝ) :
    -gM (607 / 2000 + (607 / 1000 - 607 / 2000) * s) = bsum B_negg_2 0 9 s (1 - s) := by
  simp only [bsum, B_negg_2, gM]; push_cast; ring

theorem id_dg (s : ℝ) : gM1 (303 / 500 + (1 - 303 / 500) * s) = bsum B_dg 0 24 s (1 - s) := by
  simp only [bsum, B_dg, gM1]; push_cast; ring

theorem id_ddg160 (s : ℝ) :
    160 - gM2 (303 / 500 + (1 - 303 / 500) * s) = bsum B_ddg160 0 24 s (1 - s) := by
  simp only [bsum, B_ddg160, gM2]; push_cast; ring

/-- A polynomial whose Bernstein coefficients on `[a, b]` are nonnegative is nonnegative there. -/
theorem nonneg_of_bern {p : ℝ → ℝ} {a b : ℝ} (hab : a < b) {B : List ℚ} {n : ℕ}
    (hB : ∀ c ∈ B, 0 ≤ c)
    (hid : ∀ s, p (a + (b - a) * s) = bsum B 0 n s (1 - s)) (t : ℝ) (ht0 : a ≤ t) (ht1 : t ≤ b) :
    0 ≤ p t := by
  have hba : 0 < b - a := by linarith
  set s := (t - a) / (b - a) with hs
  have hs0 : 0 ≤ s := div_nonneg (by linarith) hba.le
  have hs1 : s ≤ 1 := by rw [hs, div_le_one hba]; linarith
  have ht : a + (b - a) * s = t := by rw [hs]; field_simp; ring
  have := hid s
  rw [ht] at this
  rw [this]
  exact bsum_nonneg B hB 0 n hs0 (by linarith)

/-- Fact (i) of the proof of Lemma 3.2: `g_M ≤ 0` on `[0, r₀]`, `r₀ = 607/1000`. -/
theorem fact_i (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 607 / 1000) : gM t ≤ 0 := by
  rcases le_total t (607 / 4000) with h | h
  · have := nonneg_of_bern (p := fun t =>
      -gM t) (by norm_num) B_negg_0_nonneg id_negg_0 t (by linarith) h
    simpa using this
  rcases le_total t (607 / 2000) with h' | h'
  · have := nonneg_of_bern (p := fun t => -gM t) (by norm_num) B_negg_1_nonneg id_negg_1 t h h'
    simpa using this
  · have := nonneg_of_bern (p := fun t => -gM t) (by norm_num) B_negg_2_nonneg id_negg_2 t h' h1
    simpa using this

/-- Fact (ii) of the proof of Lemma 3.2: `g_M′ ≥ 0` on `[606/1000, 1]`. -/
theorem fact_ii (t : ℝ) (h0 : 606 / 1000 ≤ t) (h1 : t ≤ 1) : 0 ≤ gM1 t :=
  nonneg_of_bern (p := gM1) (by norm_num) B_dg_nonneg id_dg t (by linarith) h1

/-- Fact (iii) of the proof of Lemma 3.2: `g_M″ ≤ 160` on `[606/1000, 1]`. -/
theorem fact_iii (t : ℝ) (h0 : 606 / 1000 ≤ t) (h1 : t ≤ 1) : gM2 t ≤ 160 := by
  have := nonneg_of_bern (p := fun t =>
      160 - gM2 t) (by norm_num) B_ddg160_nonneg id_ddg160 t (by linarith) h1
  have h2 : 0 ≤ 160 - gM2 t := this
  linarith

end

end D4Packing.CapLemma
