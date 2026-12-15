/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Capture.LowRangeConfig

/-!
# The parameters of the class A identities

The parameters `(ρ, α̲, ᾱ, t₀, D, S, γ, ŝ)` of the class A identities of Proposition 5.3: the 48 on the
cells that cover `9/25 ≤ t ≤ 49/100`, and the three along `ρ = 3/5, 9/20, 3/10`. The theorem `cover`
proves that the cells cover the region `9/25 ≤ t ≤ 49/100`, `t/24 ≤ α_0 ≤ t`.
-/

namespace D4Packing.Capture.Files

/-- Cell row `low_t-0.36-0.3844_a-0.07-0.075.json`. -/
noncomputable def cell0 : RowP := { rho := (31 / 50 : ℝ), a_lo := (7 / 100 : ℝ), a_hi := (3 / 40 : ℝ), t_lo := (9 / 25 : ℝ), defect_max := (3 / 20 : ℝ), sigma_max := (0 : ℝ), gamma := (89 / 250 : ℝ), s := (1 / 2000 : ℝ) }
/-- Cell row `low_t-0.36-0.4096_a-0.015-0.04.json`. -/
noncomputable def cell1 : RowP := { rho := (16 / 25 : ℝ), a_lo := (3 / 200 : ℝ), a_hi := (1 / 25 : ℝ), t_lo := (9 / 25 : ℝ), defect_max := (2 / 25 : ℝ), sigma_max := (0 : ℝ), gamma := (89 / 250 : ℝ), s := (1 / 2000 : ℝ) }
/-- Cell row `low_t-0.36-0.4096_a-0.04-0.05.json`. -/
noncomputable def cell2 : RowP := { rho := (16 / 25 : ℝ), a_lo := (1 / 25 : ℝ), a_hi := (1 / 20 : ℝ), t_lo := (9 / 25 : ℝ), defect_max := (1 / 10 : ℝ), sigma_max := (0 : ℝ), gamma := (89 / 250 : ℝ), s := (1 / 2000 : ℝ) }
/-- Cell row `low_t-0.36-0.4096_a-0.05-0.06.json`. -/
noncomputable def cell3 : RowP := { rho := (16 / 25 : ℝ), a_lo := (1 / 20 : ℝ), a_hi := (3 / 50 : ℝ), t_lo := (9 / 25 : ℝ), defect_max := (3 / 25 : ℝ), sigma_max := (0 : ℝ), gamma := (89 / 250 : ℝ), s := (1 / 2000 : ℝ) }
/-- Cell row `low_t-0.36-0.4096_a-0.06-0.065.json`. -/
noncomputable def cell4 : RowP := { rho := (16 / 25 : ℝ), a_lo := (3 / 50 : ℝ), a_hi := (13 / 200 : ℝ), t_lo := (9 / 25 : ℝ), defect_max := (13 / 100 : ℝ), sigma_max := (0 : ℝ), gamma := (89 / 250 : ℝ), s := (1 / 2000 : ℝ) }
/-- Cell row `low_t-0.36-0.4096_a-0.065-0.07.json`. -/
noncomputable def cell5 : RowP := { rho := (16 / 25 : ℝ), a_lo := (13 / 200 : ℝ), a_hi := (7 / 100 : ℝ), t_lo := (9 / 25 : ℝ), defect_max := (7 / 50 : ℝ), sigma_max := (0 : ℝ), gamma := (89 / 250 : ℝ), s := (1 / 2000 : ℝ) }
/-- Cell row `low_t-0.36-0.4096_a-0.075-0.08.json`. -/
noncomputable def cell6 : RowP := { rho := (16 / 25 : ℝ), a_lo := (3 / 40 : ℝ), a_hi := (2 / 25 : ℝ), t_lo := (9 / 25 : ℝ), defect_max := (4 / 25 : ℝ), sigma_max := (0 : ℝ), gamma := (89 / 250 : ℝ), s := (1 / 2000 : ℝ) }
/-- Cell row `low_t-0.36-0.4096_a-0.08-0.09.json`. -/
noncomputable def cell7 : RowP := { rho := (16 / 25 : ℝ), a_lo := (2 / 25 : ℝ), a_hi := (9 / 100 : ℝ), t_lo := (9 / 25 : ℝ), defect_max := (9 / 50 : ℝ), sigma_max := (0 : ℝ), gamma := (89 / 250 : ℝ), s := (1 / 2000 : ℝ) }
/-- Cell row `low_t-0.36-0.4096_a-0.09-0.1.json`. -/
noncomputable def cell8 : RowP := { rho := (16 / 25 : ℝ), a_lo := (9 / 100 : ℝ), a_hi := (1 / 10 : ℝ), t_lo := (9 / 25 : ℝ), defect_max := (1 / 5 : ℝ), sigma_max := (0 : ℝ), gamma := (89 / 250 : ℝ), s := (1 / 2000 : ℝ) }
/-- Cell row `low_t-0.36-0.4096_a-0.1-0.12.json`. -/
noncomputable def cell9 : RowP := { rho := (16 / 25 : ℝ), a_lo := (1 / 10 : ℝ), a_hi := (3 / 25 : ℝ), t_lo := (9 / 25 : ℝ), defect_max := (6 / 25 : ℝ), sigma_max := (0 : ℝ), gamma := (89 / 250 : ℝ), s := (1 / 2000 : ℝ) }
/-- Cell row `low_t-0.36-0.4096_a-0.12-0.16.json`. -/
noncomputable def cell10 : RowP := { rho := (16 / 25 : ℝ), a_lo := (3 / 25 : ℝ), a_hi := (4 / 25 : ℝ), t_lo := (9 / 25 : ℝ), defect_max := (8 / 25 : ℝ), sigma_max := (0 : ℝ), gamma := (89 / 250 : ℝ), s := (1 / 2000 : ℝ) }
/-- Cell row `low_t-0.36-0.4096_a-0.16-0.2.json`. -/
noncomputable def cell11 : RowP := { rho := (16 / 25 : ℝ), a_lo := (4 / 25 : ℝ), a_hi := (1 / 5 : ℝ), t_lo := (9 / 25 : ℝ), defect_max := (2 / 5 : ℝ), sigma_max := (0 : ℝ), gamma := (89 / 250 : ℝ), s := (1 / 2000 : ℝ) }
/-- Cell row `low_t-0.36-0.4096_a-0.2-0.3.json`. -/
noncomputable def cell12 : RowP := { rho := (16 / 25 : ℝ), a_lo := (1 / 5 : ℝ), a_hi := (3 / 10 : ℝ), t_lo := (9 / 25 : ℝ), defect_max := (256 / 625 : ℝ), sigma_max := (0 : ℝ), gamma := (89 / 250 : ℝ), s := (1 / 2000 : ℝ) }
/-- Cell row `low_t-0.36-0.4096_a-0.3-0.4096.json`. -/
noncomputable def cell13 : RowP := { rho := (16 / 25 : ℝ), a_lo := (3 / 10 : ℝ), a_hi := (256 / 625 : ℝ), t_lo := (9 / 25 : ℝ), defect_max := (256 / 625 : ℝ), sigma_max := (0 : ℝ), gamma := (89 / 250 : ℝ), s := (1 / 2000 : ℝ) }
/-- Cell row `low_t-0.3844-0.4096_a-0.07-0.075.json`. -/
noncomputable def cell14 : RowP := { rho := (16 / 25 : ℝ), a_lo := (7 / 100 : ℝ), a_hi := (3 / 40 : ℝ), t_lo := (961 / 2500 : ℝ), defect_max := (3 / 20 : ℝ), sigma_max := (0 : ℝ), gamma := (951 / 2500 : ℝ), s := (1 / 2000 : ℝ) }
/-- Cell row `low_t-0.4096-0.4356_a-0.05-0.06.json`. -/
noncomputable def cell15 : RowP := { rho := (33 / 50 : ℝ), a_lo := (1 / 20 : ℝ), a_hi := (3 / 50 : ℝ), t_lo := (256 / 625 : ℝ), defect_max := (3 / 25 : ℝ), sigma_max := (0 : ℝ), gamma := (507 / 1250 : ℝ), s := (1 / 2000 : ℝ) }
/-- Cell row `low_t-0.4096-0.4356_a-0.075-0.08.json`. -/
noncomputable def cell16 : RowP := { rho := (33 / 50 : ℝ), a_lo := (3 / 40 : ℝ), a_hi := (2 / 25 : ℝ), t_lo := (256 / 625 : ℝ), defect_max := (4 / 25 : ℝ), sigma_max := (0 : ℝ), gamma := (507 / 1250 : ℝ), s := (1 / 2000 : ℝ) }
/-- Cell row `low_t-0.4096-0.4624_a-0.017-0.04.json`. -/
noncomputable def cell17 : RowP := { rho := (17 / 25 : ℝ), a_lo := (17 / 1000 : ℝ), a_hi := (1 / 25 : ℝ), t_lo := (256 / 625 : ℝ), defect_max := (2 / 25 : ℝ), sigma_max := (0 : ℝ), gamma := (507 / 1250 : ℝ), s := (1 / 2000 : ℝ) }
/-- Cell row `low_t-0.4096-0.4624_a-0.04-0.05.json`. -/
noncomputable def cell18 : RowP := { rho := (17 / 25 : ℝ), a_lo := (1 / 25 : ℝ), a_hi := (1 / 20 : ℝ), t_lo := (256 / 625 : ℝ), defect_max := (1 / 10 : ℝ), sigma_max := (0 : ℝ), gamma := (507 / 1250 : ℝ), s := (1 / 2000 : ℝ) }
/-- Cell row `low_t-0.4096-0.4624_a-0.06-0.065.json`. -/
noncomputable def cell19 : RowP := { rho := (17 / 25 : ℝ), a_lo := (3 / 50 : ℝ), a_hi := (13 / 200 : ℝ), t_lo := (256 / 625 : ℝ), defect_max := (13 / 100 : ℝ), sigma_max := (0 : ℝ), gamma := (507 / 1250 : ℝ), s := (1 / 2000 : ℝ) }
/-- Cell row `low_t-0.4096-0.4624_a-0.065-0.07.json`. -/
noncomputable def cell20 : RowP := { rho := (17 / 25 : ℝ), a_lo := (13 / 200 : ℝ), a_hi := (7 / 100 : ℝ), t_lo := (256 / 625 : ℝ), defect_max := (7 / 50 : ℝ), sigma_max := (0 : ℝ), gamma := (507 / 1250 : ℝ), s := (1 / 2000 : ℝ) }
/-- Cell row `low_t-0.4096-0.4624_a-0.07-0.075.json`. -/
noncomputable def cell21 : RowP := { rho := (17 / 25 : ℝ), a_lo := (7 / 100 : ℝ), a_hi := (3 / 40 : ℝ), t_lo := (256 / 625 : ℝ), defect_max := (3 / 20 : ℝ), sigma_max := (0 : ℝ), gamma := (507 / 1250 : ℝ), s := (1 / 2000 : ℝ) }
/-- Cell row `low_t-0.4096-0.4624_a-0.08-0.09.json`. -/
noncomputable def cell22 : RowP := { rho := (17 / 25 : ℝ), a_lo := (2 / 25 : ℝ), a_hi := (9 / 100 : ℝ), t_lo := (256 / 625 : ℝ), defect_max := (9 / 50 : ℝ), sigma_max := (0 : ℝ), gamma := (507 / 1250 : ℝ), s := (1 / 2000 : ℝ) }
/-- Cell row `low_t-0.4096-0.4624_a-0.09-0.1.json`. -/
noncomputable def cell23 : RowP := { rho := (17 / 25 : ℝ), a_lo := (9 / 100 : ℝ), a_hi := (1 / 10 : ℝ), t_lo := (256 / 625 : ℝ), defect_max := (1 / 5 : ℝ), sigma_max := (0 : ℝ), gamma := (507 / 1250 : ℝ), s := (1 / 2000 : ℝ) }
/-- Cell row `low_t-0.4096-0.4624_a-0.1-0.12.json`. -/
noncomputable def cell24 : RowP := { rho := (17 / 25 : ℝ), a_lo := (1 / 10 : ℝ), a_hi := (3 / 25 : ℝ), t_lo := (256 / 625 : ℝ), defect_max := (6 / 25 : ℝ), sigma_max := (0 : ℝ), gamma := (507 / 1250 : ℝ), s := (1 / 2000 : ℝ) }
/-- Cell row `low_t-0.4096-0.4624_a-0.12-0.16.json`. -/
noncomputable def cell25 : RowP := { rho := (17 / 25 : ℝ), a_lo := (3 / 25 : ℝ), a_hi := (4 / 25 : ℝ), t_lo := (256 / 625 : ℝ), defect_max := (8 / 25 : ℝ), sigma_max := (0 : ℝ), gamma := (507 / 1250 : ℝ), s := (1 / 2000 : ℝ) }
/-- Cell row `low_t-0.4096-0.4624_a-0.16-0.2.json`. -/
noncomputable def cell26 : RowP := { rho := (17 / 25 : ℝ), a_lo := (4 / 25 : ℝ), a_hi := (1 / 5 : ℝ), t_lo := (256 / 625 : ℝ), defect_max := (2 / 5 : ℝ), sigma_max := (0 : ℝ), gamma := (507 / 1250 : ℝ), s := (1 / 2000 : ℝ) }
/-- Cell row `low_t-0.4096-0.4624_a-0.2-0.3.json`. -/
noncomputable def cell27 : RowP := { rho := (17 / 25 : ℝ), a_lo := (1 / 5 : ℝ), a_hi := (3 / 10 : ℝ), t_lo := (256 / 625 : ℝ), defect_max := (289 / 625 : ℝ), sigma_max := (0 : ℝ), gamma := (507 / 1250 : ℝ), s := (1 / 2000 : ℝ) }
/-- Cell row `low_t-0.4096-0.4624_a-0.3-0.4624.json`. -/
noncomputable def cell28 : RowP := { rho := (17 / 25 : ℝ), a_lo := (3 / 10 : ℝ), a_hi := (289 / 625 : ℝ), t_lo := (256 / 625 : ℝ), defect_max := (289 / 625 : ℝ), sigma_max := (0 : ℝ), gamma := (507 / 1250 : ℝ), s := (1 / 2000 : ℝ) }
/-- Cell row `low_t-0.4356-0.4489_a-0.075-0.0775.json`. -/
noncomputable def cell29 : RowP := { rho := (67 / 100 : ℝ), a_lo := (3 / 40 : ℝ), a_hi := (31 / 400 : ℝ), t_lo := (1089 / 2500 : ℝ), defect_max := (31 / 200 : ℝ), sigma_max := (0 : ℝ), gamma := (1079 / 2500 : ℝ), s := (1 / 2000 : ℝ) }
/-- Cell row `low_t-0.4356-0.4489_a-0.0775-0.08.json`. -/
noncomputable def cell30 : RowP := { rho := (67 / 100 : ℝ), a_lo := (31 / 400 : ℝ), a_hi := (2 / 25 : ℝ), t_lo := (1089 / 2500 : ℝ), defect_max := (4 / 25 : ℝ), sigma_max := (0 : ℝ), gamma := (1079 / 2500 : ℝ), s := (1 / 2000 : ℝ) }
/-- Cell row `low_t-0.4356-0.4624_a-0.05-0.06.json`. -/
noncomputable def cell31 : RowP := { rho := (17 / 25 : ℝ), a_lo := (1 / 20 : ℝ), a_hi := (3 / 50 : ℝ), t_lo := (1089 / 2500 : ℝ), defect_max := (3 / 25 : ℝ), sigma_max := (0 : ℝ), gamma := (1079 / 2500 : ℝ), s := (1 / 2000 : ℝ) }
/-- Cell row `low_t-0.4489-0.4624_a-0.075-0.08.json`. -/
noncomputable def cell32 : RowP := { rho := (17 / 25 : ℝ), a_lo := (3 / 40 : ℝ), a_hi := (2 / 25 : ℝ), t_lo := (4489 / 10000 : ℝ), defect_max := (4 / 25 : ℝ), sigma_max := (0 : ℝ), gamma := (4449 / 10000 : ℝ), s := (1 / 2000 : ℝ) }
/-- Cell row `low_t-0.4624-0.49_a-0.019-0.04.json`. -/
noncomputable def cell33 : RowP := { rho := (7 / 10 : ℝ), a_lo := (19 / 1000 : ℝ), a_hi := (1 / 25 : ℝ), t_lo := (289 / 625 : ℝ), defect_max := (2 / 25 : ℝ), sigma_max := (0 : ℝ), gamma := (573 / 1250 : ℝ), s := (1 / 2000 : ℝ) }
/-- Cell row `low_t-0.4624-0.49_a-0.04-0.05.json`. -/
noncomputable def cell34 : RowP := { rho := (7 / 10 : ℝ), a_lo := (1 / 25 : ℝ), a_hi := (1 / 20 : ℝ), t_lo := (289 / 625 : ℝ), defect_max := (1 / 10 : ℝ), sigma_max := (0 : ℝ), gamma := (573 / 1250 : ℝ), s := (1 / 2000 : ℝ) }
/-- Cell row `low_t-0.4624-0.49_a-0.05-0.06.json`. -/
noncomputable def cell35 : RowP := { rho := (7 / 10 : ℝ), a_lo := (1 / 20 : ℝ), a_hi := (3 / 50 : ℝ), t_lo := (289 / 625 : ℝ), defect_max := (3 / 25 : ℝ), sigma_max := (0 : ℝ), gamma := (573 / 1250 : ℝ), s := (1 / 2000 : ℝ) }
/-- Cell row `low_t-0.4624-0.49_a-0.06-0.065.json`. -/
noncomputable def cell36 : RowP := { rho := (7 / 10 : ℝ), a_lo := (3 / 50 : ℝ), a_hi := (13 / 200 : ℝ), t_lo := (289 / 625 : ℝ), defect_max := (13 / 100 : ℝ), sigma_max := (0 : ℝ), gamma := (573 / 1250 : ℝ), s := (1 / 2000 : ℝ) }
/-- Cell row `low_t-0.4624-0.49_a-0.065-0.07.json`. -/
noncomputable def cell37 : RowP := { rho := (7 / 10 : ℝ), a_lo := (13 / 200 : ℝ), a_hi := (7 / 100 : ℝ), t_lo := (289 / 625 : ℝ), defect_max := (7 / 50 : ℝ), sigma_max := (0 : ℝ), gamma := (573 / 1250 : ℝ), s := (1 / 2000 : ℝ) }
/-- Cell row `low_t-0.4624-0.49_a-0.07-0.075.json`. -/
noncomputable def cell38 : RowP := { rho := (7 / 10 : ℝ), a_lo := (7 / 100 : ℝ), a_hi := (3 / 40 : ℝ), t_lo := (289 / 625 : ℝ), defect_max := (3 / 20 : ℝ), sigma_max := (0 : ℝ), gamma := (573 / 1250 : ℝ), s := (1 / 2000 : ℝ) }
/-- Cell row `low_t-0.4624-0.49_a-0.075-0.08.json`. -/
noncomputable def cell39 : RowP := { rho := (7 / 10 : ℝ), a_lo := (3 / 40 : ℝ), a_hi := (2 / 25 : ℝ), t_lo := (289 / 625 : ℝ), defect_max := (4 / 25 : ℝ), sigma_max := (0 : ℝ), gamma := (573 / 1250 : ℝ), s := (1 / 2000 : ℝ) }
/-- Cell row `low_t-0.4624-0.49_a-0.08-0.085.json`. -/
noncomputable def cell40 : RowP := { rho := (7 / 10 : ℝ), a_lo := (2 / 25 : ℝ), a_hi := (17 / 200 : ℝ), t_lo := (289 / 625 : ℝ), defect_max := (17 / 100 : ℝ), sigma_max := (0 : ℝ), gamma := (573 / 1250 : ℝ), s := (1 / 2000 : ℝ) }
/-- Cell row `low_t-0.4624-0.49_a-0.085-0.09.json`. -/
noncomputable def cell41 : RowP := { rho := (7 / 10 : ℝ), a_lo := (17 / 200 : ℝ), a_hi := (9 / 100 : ℝ), t_lo := (289 / 625 : ℝ), defect_max := (9 / 50 : ℝ), sigma_max := (0 : ℝ), gamma := (573 / 1250 : ℝ), s := (1 / 2000 : ℝ) }
/-- Cell row `low_t-0.4624-0.49_a-0.09-0.1.json`. -/
noncomputable def cell42 : RowP := { rho := (7 / 10 : ℝ), a_lo := (9 / 100 : ℝ), a_hi := (1 / 10 : ℝ), t_lo := (289 / 625 : ℝ), defect_max := (1 / 5 : ℝ), sigma_max := (0 : ℝ), gamma := (573 / 1250 : ℝ), s := (1 / 2000 : ℝ) }
/-- Cell row `low_t-0.4624-0.49_a-0.1-0.12.json`. -/
noncomputable def cell43 : RowP := { rho := (7 / 10 : ℝ), a_lo := (1 / 10 : ℝ), a_hi := (3 / 25 : ℝ), t_lo := (289 / 625 : ℝ), defect_max := (6 / 25 : ℝ), sigma_max := (0 : ℝ), gamma := (573 / 1250 : ℝ), s := (1 / 2000 : ℝ) }
/-- Cell row `low_t-0.4624-0.49_a-0.12-0.16.json`. -/
noncomputable def cell44 : RowP := { rho := (7 / 10 : ℝ), a_lo := (3 / 25 : ℝ), a_hi := (4 / 25 : ℝ), t_lo := (289 / 625 : ℝ), defect_max := (8 / 25 : ℝ), sigma_max := (0 : ℝ), gamma := (573 / 1250 : ℝ), s := (1 / 2000 : ℝ) }
/-- Cell row `low_t-0.4624-0.49_a-0.16-0.2.json`. -/
noncomputable def cell45 : RowP := { rho := (7 / 10 : ℝ), a_lo := (4 / 25 : ℝ), a_hi := (1 / 5 : ℝ), t_lo := (289 / 625 : ℝ), defect_max := (2 / 5 : ℝ), sigma_max := (0 : ℝ), gamma := (573 / 1250 : ℝ), s := (1 / 2000 : ℝ) }
/-- Cell row `low_t-0.4624-0.49_a-0.2-0.3.json`. -/
noncomputable def cell46 : RowP := { rho := (7 / 10 : ℝ), a_lo := (1 / 5 : ℝ), a_hi := (3 / 10 : ℝ), t_lo := (289 / 625 : ℝ), defect_max := (49 / 100 : ℝ), sigma_max := (0 : ℝ), gamma := (573 / 1250 : ℝ), s := (1 / 2000 : ℝ) }
/-- Cell row `low_t-0.4624-0.49_a-0.3-0.49.json`. -/
noncomputable def cell47 : RowP := { rho := (7 / 10 : ℝ), a_lo := (3 / 10 : ℝ), a_hi := (49 / 100 : ℝ), t_lo := (289 / 625 : ℝ), defect_max := (49 / 100 : ℝ), sigma_max := (0 : ℝ), gamma := (573 / 1250 : ℝ), s := (1 / 2000 : ℝ) }

/-- The 48 cell rows. -/
noncomputable def cellP : Fin 48 → RowP
  | ⟨0, _⟩ => cell0
  | ⟨1, _⟩ => cell1
  | ⟨2, _⟩ => cell2
  | ⟨3, _⟩ => cell3
  | ⟨4, _⟩ => cell4
  | ⟨5, _⟩ => cell5
  | ⟨6, _⟩ => cell6
  | ⟨7, _⟩ => cell7
  | ⟨8, _⟩ => cell8
  | ⟨9, _⟩ => cell9
  | ⟨10, _⟩ => cell10
  | ⟨11, _⟩ => cell11
  | ⟨12, _⟩ => cell12
  | ⟨13, _⟩ => cell13
  | ⟨14, _⟩ => cell14
  | ⟨15, _⟩ => cell15
  | ⟨16, _⟩ => cell16
  | ⟨17, _⟩ => cell17
  | ⟨18, _⟩ => cell18
  | ⟨19, _⟩ => cell19
  | ⟨20, _⟩ => cell20
  | ⟨21, _⟩ => cell21
  | ⟨22, _⟩ => cell22
  | ⟨23, _⟩ => cell23
  | ⟨24, _⟩ => cell24
  | ⟨25, _⟩ => cell25
  | ⟨26, _⟩ => cell26
  | ⟨27, _⟩ => cell27
  | ⟨28, _⟩ => cell28
  | ⟨29, _⟩ => cell29
  | ⟨30, _⟩ => cell30
  | ⟨31, _⟩ => cell31
  | ⟨32, _⟩ => cell32
  | ⟨33, _⟩ => cell33
  | ⟨34, _⟩ => cell34
  | ⟨35, _⟩ => cell35
  | ⟨36, _⟩ => cell36
  | ⟨37, _⟩ => cell37
  | ⟨38, _⟩ => cell38
  | ⟨39, _⟩ => cell39
  | ⟨40, _⟩ => cell40
  | ⟨41, _⟩ => cell41
  | ⟨42, _⟩ => cell42
  | ⟨43, _⟩ => cell43
  | ⟨44, _⟩ => cell44
  | ⟨45, _⟩ => cell45
  | ⟨46, _⟩ => cell46
  | ⟨47, _⟩ => cell47
  | ⟨_ + 48, h⟩ => absurd h (by omega)
/-- Ladder row `low_ladder_rho-0.6.json`. -/
noncomputable def ladder1 : RowP := { rho := (3 / 5 : ℝ), a_lo := (0 : ℝ), a_hi := (9 / 25 : ℝ), t_lo := (0 : ℝ), defect_max := (9 / 25 : ℝ), sigma_max := (9 / 25 : ℝ), gamma := (74836789269 / 500000000000 : ℝ), s := (1 / 200 : ℝ) }
/-- Ladder row `low_ladder_rho-0.45.json`. -/
noncomputable def ladder2 : RowP := { rho := (9 / 20 : ℝ), a_lo := (0 : ℝ), a_hi := (81 / 400 : ℝ), t_lo := (0 : ℝ), defect_max := (81 / 400 : ℝ), sigma_max := (81 / 400 : ℝ), gamma := (7088605609 / 100000000000 : ℝ), s := (1 / 200 : ℝ) }
/-- Ladder row `low_ladder_rho-0.3.json`. -/
noncomputable def ladder3 : RowP := { rho := (3 / 10 : ℝ), a_lo := (0 : ℝ), a_hi := (9 / 100 : ℝ), t_lo := (0 : ℝ), defect_max := (9 / 100 : ℝ), sigma_max := (9 / 100 : ℝ), gamma := (27133174933 / 500000000000 : ℝ), s := (1 / 200 : ℝ) }

/-- The hypotheses of a cell on `(t, α_0)`. -/
def CellHyp (P : RowP) (t a : ℝ) : Prop := P.t_lo ≤ t ∧ t ≤ P.rho ^ 2 ∧ P.a_lo ≤ a ∧ a ≤ P.a_hi

set_option maxHeartbeats 4000000 in
/-- The 48 cells cover the region: every `t ∈ [9/25, 49/100]` and `α_0 ∈ [t/24, t]` lie in some
cell. -/
theorem cover (t a : ℝ) (h1 : 9 / 25 ≤ t) (h2 : t ≤ 49 / 100) (h3 : t ≤ 24 * a) (h4 : a ≤ t) :
    ∃ k : Fin 48, CellHyp (cellP k) t a := by
  rcases le_or_gt t (961 / 2500 : ℝ) with ht0 | ht0
  · rcases le_or_gt a (1 / 25 : ℝ) with ha | ha
    · exact ⟨1, by show CellHyp cell1 t a; unfold CellHyp cell1; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
    rcases le_or_gt a (1 / 20 : ℝ) with ha | ha
    · exact ⟨2, by show CellHyp cell2 t a; unfold CellHyp cell2; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
    rcases le_or_gt a (3 / 50 : ℝ) with ha | ha
    · exact ⟨3, by show CellHyp cell3 t a; unfold CellHyp cell3; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
    rcases le_or_gt a (13 / 200 : ℝ) with ha | ha
    · exact ⟨4, by show CellHyp cell4 t a; unfold CellHyp cell4; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
    rcases le_or_gt a (7 / 100 : ℝ) with ha | ha
    · exact ⟨5, by show CellHyp cell5 t a; unfold CellHyp cell5; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
    rcases le_or_gt a (3 / 40 : ℝ) with ha | ha
    · exact ⟨0, by show CellHyp cell0 t a; unfold CellHyp cell0; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
    rcases le_or_gt a (2 / 25 : ℝ) with ha | ha
    · exact ⟨6, by show CellHyp cell6 t a; unfold CellHyp cell6; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
    rcases le_or_gt a (9 / 100 : ℝ) with ha | ha
    · exact ⟨7, by show CellHyp cell7 t a; unfold CellHyp cell7; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
    rcases le_or_gt a (1 / 10 : ℝ) with ha | ha
    · exact ⟨8, by show CellHyp cell8 t a; unfold CellHyp cell8; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
    rcases le_or_gt a (3 / 25 : ℝ) with ha | ha
    · exact ⟨9, by show CellHyp cell9 t a; unfold CellHyp cell9; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
    rcases le_or_gt a (4 / 25 : ℝ) with ha | ha
    · exact ⟨10, by show CellHyp cell10 t a; unfold CellHyp cell10; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
    rcases le_or_gt a (1 / 5 : ℝ) with ha | ha
    · exact ⟨11, by show CellHyp cell11 t a; unfold CellHyp cell11; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
    rcases le_or_gt a (3 / 10 : ℝ) with ha | ha
    · exact ⟨12, by show CellHyp cell12 t a; unfold CellHyp cell12; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
    exact ⟨13, by show CellHyp cell13 t a; unfold CellHyp cell13; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
  rcases le_or_gt t (256 / 625 : ℝ) with ht1 | ht1
  · rcases le_or_gt a (1 / 25 : ℝ) with ha | ha
    · exact ⟨1, by show CellHyp cell1 t a; unfold CellHyp cell1; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
    rcases le_or_gt a (1 / 20 : ℝ) with ha | ha
    · exact ⟨2, by show CellHyp cell2 t a; unfold CellHyp cell2; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
    rcases le_or_gt a (3 / 50 : ℝ) with ha | ha
    · exact ⟨3, by show CellHyp cell3 t a; unfold CellHyp cell3; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
    rcases le_or_gt a (13 / 200 : ℝ) with ha | ha
    · exact ⟨4, by show CellHyp cell4 t a; unfold CellHyp cell4; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
    rcases le_or_gt a (7 / 100 : ℝ) with ha | ha
    · exact ⟨5, by show CellHyp cell5 t a; unfold CellHyp cell5; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
    rcases le_or_gt a (3 / 40 : ℝ) with ha | ha
    · exact ⟨14, by show CellHyp cell14 t a; unfold CellHyp cell14; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
    rcases le_or_gt a (2 / 25 : ℝ) with ha | ha
    · exact ⟨6, by show CellHyp cell6 t a; unfold CellHyp cell6; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
    rcases le_or_gt a (9 / 100 : ℝ) with ha | ha
    · exact ⟨7, by show CellHyp cell7 t a; unfold CellHyp cell7; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
    rcases le_or_gt a (1 / 10 : ℝ) with ha | ha
    · exact ⟨8, by show CellHyp cell8 t a; unfold CellHyp cell8; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
    rcases le_or_gt a (3 / 25 : ℝ) with ha | ha
    · exact ⟨9, by show CellHyp cell9 t a; unfold CellHyp cell9; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
    rcases le_or_gt a (4 / 25 : ℝ) with ha | ha
    · exact ⟨10, by show CellHyp cell10 t a; unfold CellHyp cell10; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
    rcases le_or_gt a (1 / 5 : ℝ) with ha | ha
    · exact ⟨11, by show CellHyp cell11 t a; unfold CellHyp cell11; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
    rcases le_or_gt a (3 / 10 : ℝ) with ha | ha
    · exact ⟨12, by show CellHyp cell12 t a; unfold CellHyp cell12; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
    exact ⟨13, by show CellHyp cell13 t a; unfold CellHyp cell13; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
  rcases le_or_gt t (1089 / 2500 : ℝ) with ht2 | ht2
  · rcases le_or_gt a (1 / 25 : ℝ) with ha | ha
    · exact ⟨17, by show CellHyp cell17 t a; unfold CellHyp cell17; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
    rcases le_or_gt a (1 / 20 : ℝ) with ha | ha
    · exact ⟨18, by show CellHyp cell18 t a; unfold CellHyp cell18; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
    rcases le_or_gt a (3 / 50 : ℝ) with ha | ha
    · exact ⟨15, by show CellHyp cell15 t a; unfold CellHyp cell15; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
    rcases le_or_gt a (13 / 200 : ℝ) with ha | ha
    · exact ⟨19, by show CellHyp cell19 t a; unfold CellHyp cell19; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
    rcases le_or_gt a (7 / 100 : ℝ) with ha | ha
    · exact ⟨20, by show CellHyp cell20 t a; unfold CellHyp cell20; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
    rcases le_or_gt a (3 / 40 : ℝ) with ha | ha
    · exact ⟨21, by show CellHyp cell21 t a; unfold CellHyp cell21; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
    rcases le_or_gt a (2 / 25 : ℝ) with ha | ha
    · exact ⟨16, by show CellHyp cell16 t a; unfold CellHyp cell16; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
    rcases le_or_gt a (9 / 100 : ℝ) with ha | ha
    · exact ⟨22, by show CellHyp cell22 t a; unfold CellHyp cell22; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
    rcases le_or_gt a (1 / 10 : ℝ) with ha | ha
    · exact ⟨23, by show CellHyp cell23 t a; unfold CellHyp cell23; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
    rcases le_or_gt a (3 / 25 : ℝ) with ha | ha
    · exact ⟨24, by show CellHyp cell24 t a; unfold CellHyp cell24; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
    rcases le_or_gt a (4 / 25 : ℝ) with ha | ha
    · exact ⟨25, by show CellHyp cell25 t a; unfold CellHyp cell25; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
    rcases le_or_gt a (1 / 5 : ℝ) with ha | ha
    · exact ⟨26, by show CellHyp cell26 t a; unfold CellHyp cell26; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
    rcases le_or_gt a (3 / 10 : ℝ) with ha | ha
    · exact ⟨27, by show CellHyp cell27 t a; unfold CellHyp cell27; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
    exact ⟨28, by show CellHyp cell28 t a; unfold CellHyp cell28; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
  rcases le_or_gt t (4489 / 10000 : ℝ) with ht3 | ht3
  · rcases le_or_gt a (1 / 25 : ℝ) with ha | ha
    · exact ⟨17, by show CellHyp cell17 t a; unfold CellHyp cell17; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
    rcases le_or_gt a (1 / 20 : ℝ) with ha | ha
    · exact ⟨18, by show CellHyp cell18 t a; unfold CellHyp cell18; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
    rcases le_or_gt a (3 / 50 : ℝ) with ha | ha
    · exact ⟨31, by show CellHyp cell31 t a; unfold CellHyp cell31; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
    rcases le_or_gt a (13 / 200 : ℝ) with ha | ha
    · exact ⟨19, by show CellHyp cell19 t a; unfold CellHyp cell19; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
    rcases le_or_gt a (7 / 100 : ℝ) with ha | ha
    · exact ⟨20, by show CellHyp cell20 t a; unfold CellHyp cell20; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
    rcases le_or_gt a (3 / 40 : ℝ) with ha | ha
    · exact ⟨21, by show CellHyp cell21 t a; unfold CellHyp cell21; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
    rcases le_or_gt a (31 / 400 : ℝ) with ha | ha
    · exact ⟨29, by show CellHyp cell29 t a; unfold CellHyp cell29; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
    rcases le_or_gt a (2 / 25 : ℝ) with ha | ha
    · exact ⟨30, by show CellHyp cell30 t a; unfold CellHyp cell30; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
    rcases le_or_gt a (9 / 100 : ℝ) with ha | ha
    · exact ⟨22, by show CellHyp cell22 t a; unfold CellHyp cell22; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
    rcases le_or_gt a (1 / 10 : ℝ) with ha | ha
    · exact ⟨23, by show CellHyp cell23 t a; unfold CellHyp cell23; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
    rcases le_or_gt a (3 / 25 : ℝ) with ha | ha
    · exact ⟨24, by show CellHyp cell24 t a; unfold CellHyp cell24; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
    rcases le_or_gt a (4 / 25 : ℝ) with ha | ha
    · exact ⟨25, by show CellHyp cell25 t a; unfold CellHyp cell25; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
    rcases le_or_gt a (1 / 5 : ℝ) with ha | ha
    · exact ⟨26, by show CellHyp cell26 t a; unfold CellHyp cell26; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
    rcases le_or_gt a (3 / 10 : ℝ) with ha | ha
    · exact ⟨27, by show CellHyp cell27 t a; unfold CellHyp cell27; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
    exact ⟨28, by show CellHyp cell28 t a; unfold CellHyp cell28; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
  rcases le_or_gt t (289 / 625 : ℝ) with ht4 | ht4
  · rcases le_or_gt a (1 / 25 : ℝ) with ha | ha
    · exact ⟨17, by show CellHyp cell17 t a; unfold CellHyp cell17; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
    rcases le_or_gt a (1 / 20 : ℝ) with ha | ha
    · exact ⟨18, by show CellHyp cell18 t a; unfold CellHyp cell18; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
    rcases le_or_gt a (3 / 50 : ℝ) with ha | ha
    · exact ⟨31, by show CellHyp cell31 t a; unfold CellHyp cell31; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
    rcases le_or_gt a (13 / 200 : ℝ) with ha | ha
    · exact ⟨19, by show CellHyp cell19 t a; unfold CellHyp cell19; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
    rcases le_or_gt a (7 / 100 : ℝ) with ha | ha
    · exact ⟨20, by show CellHyp cell20 t a; unfold CellHyp cell20; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
    rcases le_or_gt a (3 / 40 : ℝ) with ha | ha
    · exact ⟨21, by show CellHyp cell21 t a; unfold CellHyp cell21; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
    rcases le_or_gt a (2 / 25 : ℝ) with ha | ha
    · exact ⟨32, by show CellHyp cell32 t a; unfold CellHyp cell32; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
    rcases le_or_gt a (9 / 100 : ℝ) with ha | ha
    · exact ⟨22, by show CellHyp cell22 t a; unfold CellHyp cell22; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
    rcases le_or_gt a (1 / 10 : ℝ) with ha | ha
    · exact ⟨23, by show CellHyp cell23 t a; unfold CellHyp cell23; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
    rcases le_or_gt a (3 / 25 : ℝ) with ha | ha
    · exact ⟨24, by show CellHyp cell24 t a; unfold CellHyp cell24; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
    rcases le_or_gt a (4 / 25 : ℝ) with ha | ha
    · exact ⟨25, by show CellHyp cell25 t a; unfold CellHyp cell25; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
    rcases le_or_gt a (1 / 5 : ℝ) with ha | ha
    · exact ⟨26, by show CellHyp cell26 t a; unfold CellHyp cell26; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
    rcases le_or_gt a (3 / 10 : ℝ) with ha | ha
    · exact ⟨27, by show CellHyp cell27 t a; unfold CellHyp cell27; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
    exact ⟨28, by show CellHyp cell28 t a; unfold CellHyp cell28; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
  rcases le_or_gt a (1 / 25 : ℝ) with ha | ha
  · exact ⟨33, by show CellHyp cell33 t a; unfold CellHyp cell33; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
  rcases le_or_gt a (1 / 20 : ℝ) with ha | ha
  · exact ⟨34, by show CellHyp cell34 t a; unfold CellHyp cell34; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
  rcases le_or_gt a (3 / 50 : ℝ) with ha | ha
  · exact ⟨35, by show CellHyp cell35 t a; unfold CellHyp cell35; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
  rcases le_or_gt a (13 / 200 : ℝ) with ha | ha
  · exact ⟨36, by show CellHyp cell36 t a; unfold CellHyp cell36; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
  rcases le_or_gt a (7 / 100 : ℝ) with ha | ha
  · exact ⟨37, by show CellHyp cell37 t a; unfold CellHyp cell37; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
  rcases le_or_gt a (3 / 40 : ℝ) with ha | ha
  · exact ⟨38, by show CellHyp cell38 t a; unfold CellHyp cell38; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
  rcases le_or_gt a (2 / 25 : ℝ) with ha | ha
  · exact ⟨39, by show CellHyp cell39 t a; unfold CellHyp cell39; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
  rcases le_or_gt a (17 / 200 : ℝ) with ha | ha
  · exact ⟨40, by show CellHyp cell40 t a; unfold CellHyp cell40; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
  rcases le_or_gt a (9 / 100 : ℝ) with ha | ha
  · exact ⟨41, by show CellHyp cell41 t a; unfold CellHyp cell41; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
  rcases le_or_gt a (1 / 10 : ℝ) with ha | ha
  · exact ⟨42, by show CellHyp cell42 t a; unfold CellHyp cell42; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
  rcases le_or_gt a (3 / 25 : ℝ) with ha | ha
  · exact ⟨43, by show CellHyp cell43 t a; unfold CellHyp cell43; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
  rcases le_or_gt a (4 / 25 : ℝ) with ha | ha
  · exact ⟨44, by show CellHyp cell44 t a; unfold CellHyp cell44; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
  rcases le_or_gt a (1 / 5 : ℝ) with ha | ha
  · exact ⟨45, by show CellHyp cell45 t a; unfold CellHyp cell45; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
  rcases le_or_gt a (3 / 10 : ℝ) with ha | ha
  · exact ⟨46, by show CellHyp cell46 t a; unfold CellHyp cell46; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩
  exact ⟨47, by show CellHyp cell47 t a; unfold CellHyp cell47; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (norm_num <;> linarith)⟩

end D4Packing.Capture.Files
