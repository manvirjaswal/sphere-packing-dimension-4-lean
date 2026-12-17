/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-! # Root coordinates, tangent frames and class A cell parameters -/

set_option maxRecDepth 4096

section

namespace D4Packing.Capture.Files

/-- Twice the coordinates of the roots, in the order of the class A identities. -/
def ckI : Fin 24 → Fin 4 → ℤ := ![![2, 0, 0, 0], ![-2, 0, 0, 0], ![0, 2, 0, 0], ![0, -2, 0, 0],
    ![0, 0, 2, 0], ![0, 0, -2, 0], ![0, 0, 0, 2], ![0, 0, 0, -2], ![1, 1, 1, 1], ![1, 1, 1, -1],
    ![1, 1, -1, 1], ![1, 1, -1, -1], ![1, -1, 1, 1], ![1, -1, 1, -1], ![1, -1, -1, 1],
    ![1, -1, -1, -1], ![-1, 1, 1, 1], ![-1, 1, 1, -1], ![-1, 1, -1, 1], ![-1, 1, -1, -1],
    ![-1, -1, 1, 1], ![-1, -1, 1, -1], ![-1, -1, -1, 1], ![-1, -1, -1, -1]]
/-- Twice the coordinates of an orthonormal frame `f_{r,1}, f_{r,2}, f_{r,3}` of the tangent space
at each root `u_r`. -/
def frI : Fin 24 → Fin 3 → Fin 4 → ℤ := ![![![0, 2, 0, 0], ![0, 0, 2, 0], ![0, 0, 0, 2]],
    ![![0, 2, 0, 0], ![0, 0, 2, 0], ![0, 0, 0, 2]], ![![2, 0, 0, 0], ![0, 0, 2, 0], ![0, 0, 0, 2]],
    ![![2, 0, 0, 0], ![0, 0, 2, 0], ![0, 0, 0, 2]], ![![2, 0, 0, 0], ![0, 2, 0, 0], ![0, 0, 0, 2]],
    ![![2, 0, 0, 0], ![0, 2, 0, 0], ![0, 0, 0, 2]], ![![2, 0, 0, 0], ![0, 2, 0, 0], ![0, 0, 2, 0]],
    ![![2, 0, 0, 0], ![0, 2, 0, 0], ![0, 0, 2, 0]], ![![1, -1, 1, -1],
    ![1, 1, -1, -1], ![1, -1, -1, 1]], ![![1, -1, 1, 1], ![1, 1, -1, 1], ![1, -1, -1, -1]],
    ![![1, -1, -1, -1], ![1, 1, 1, -1], ![1, -1, 1, 1]], ![![1, -1, -1, 1], ![1, 1, 1, 1],
    ![1, -1, 1, -1]], ![![1, 1, 1, -1], ![1, -1, -1, -1], ![1, 1, -1, 1]], ![![1, 1, 1, 1],
    ![1, -1, -1, 1], ![1, 1, -1, -1]], ![![1, 1, -1, -1], ![1, -1, 1, -1], ![1, 1, 1, 1]],
    ![![1, 1, -1, 1], ![1, -1, 1, 1], ![1, 1, 1, -1]], ![![-1, -1, 1, -1],
    ![-1, 1, -1, -1], ![-1, -1, -1, 1]], ![![-1, -1, 1, 1], ![-1, 1, -1, 1], ![-1, -1, -1, -1]],
    ![![-1, -1, -1, -1], ![-1, 1, 1, -1], ![-1, -1, 1, 1]], ![![-1, -1, -1, 1], ![-1, 1, 1, 1],
    ![-1, -1, 1, -1]], ![![-1, 1, 1, -1], ![-1, -1, -1, -1], ![-1, 1, -1, 1]], ![![-1, 1, 1, 1],
    ![-1, -1, -1, 1], ![-1, 1, -1, -1]], ![![-1, 1, -1, -1], ![-1, -1, 1, -1], ![-1, 1, 1, 1]],
    ![![-1, 1, -1, 1], ![-1, -1, 1, 1], ![-1, 1, 1, -1]]]
/-- The index of the opposite root. -/
def partnerT : Fin 24 → Fin 24 :=
    ![1, 0, 3, 2, 5, 4, 7, 6, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8]

end D4Packing.Capture.Files

end

section

namespace D4Packing.Capture.Files

/-- Twice the coordinates of the orthonormal frames of the tangent spaces at the roots, in the class
B certificates. -/
def frIB : Fin 24 → Fin 3 → Fin 4 → ℤ := ![![![0, 2, 0, 0], ![0, 0, 2, 0], ![0, 0, 0, 2]],
    ![![0, 2, 0, 0], ![0, 0, 2, 0], ![0, 0, 0, 2]], ![![2, 0, 0, 0], ![0, 0, 2, 0], ![0, 0, 0, 2]],
    ![![2, 0, 0, 0], ![0, 0, 2, 0], ![0, 0, 0, 2]], ![![2, 0, 0, 0], ![0, 2, 0, 0], ![0, 0, 0, 2]],
    ![![2, 0, 0, 0], ![0, 2, 0, 0], ![0, 0, 0, 2]], ![![2, 0, 0, 0], ![0, 2, 0, 0], ![0, 0, 2, 0]],
    ![![2, 0, 0, 0], ![0, 2, 0, 0], ![0, 0, 2, 0]], ![![1, 1, -1, -1], ![1, -1, 1, -1],
    ![1, -1, -1, 1]], ![![1, 1, -1, 1], ![1, -1, 1, 1], ![1, -1, -1, -1]], ![![1, 1, 1, -1],
    ![1, -1, -1, -1], ![1, -1, 1, 1]], ![![1, 1, 1, 1], ![1, -1, -1, 1], ![1, -1, 1, -1]],
    ![![1, -1, -1, -1], ![1, 1, 1, -1], ![1, 1, -1, 1]], ![![1, -1, -1, 1], ![1, 1, 1, 1],
    ![1, 1, -1, -1]], ![![1, -1, 1, -1], ![1, 1, -1, -1], ![1, 1, 1, 1]], ![![1, -1, 1, 1],
    ![1, 1, -1, 1], ![1, 1, 1, -1]], ![![-1, 1, -1, -1], ![-1, -1, 1, -1], ![-1, -1, -1, 1]],
    ![![-1, 1, -1, 1], ![-1, -1, 1, 1], ![-1, -1, -1, -1]], ![![-1, 1, 1, -1], ![-1, -1, -1, -1],
    ![-1, -1, 1, 1]], ![![-1, 1, 1, 1], ![-1, -1, -1, 1], ![-1, -1, 1, -1]], ![![-1, -1, -1, -1],
    ![-1, 1, 1, -1], ![-1, 1, -1, 1]], ![![-1, -1, -1, 1], ![-1, 1, 1, 1], ![-1, 1, -1, -1]],
    ![![-1, -1, 1, -1], ![-1, 1, -1, -1], ![-1, 1, 1, 1]],
    ![![-1, -1, 1, 1], ![-1, 1, -1, 1], ![-1, 1, 1, -1]]]

end D4Packing.Capture.Files

end

namespace D4Packing.Capture.Files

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

end D4Packing.Capture.Files

section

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

end D4Packing.Capture.Files

end
