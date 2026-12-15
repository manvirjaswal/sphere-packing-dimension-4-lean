/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Cases.Pairs.LemmaE1c.Rungs

/-!
# Lemma E.1 (c) from its certificates

The rungs of Lemma E.1 (c) (`Rungs23`) from the certificate of Lemma 6.6, one certificate of Lemma
6.3 per rung and the vertex comparisons (`rungs23_of`), and Lemma E.1 (c) from these
(`lemma_ladders_c'`).
-/

namespace D4Packing.CasePairs

open D4Packing.PackingBounds Real Finset D4Packing.Cases

/-- The certificate of a rung of Lemma E.1 (c) excludes the system of Lemma 6.3 for 23 inner and
`k + 2` outer points, with steps `d` from `2` and `d/0.56` from `2.115246` and windows
`[2, 2.11525]` and `[2.115246, R]`. -/
def Steps23Check (k : ℕ) (R d : ℝ) : Prop :=
  ¬ StepSolvable (cls2 (n := 23 + (k + 2)) 23) (f2 2 2.115246) (f2 2.11525 R) (f2 d (d / 0.56))

/-- The rows of Table 3 for 23 inner points as `(m − 2, R_m, η_m, d_m)`. -/
noncomputable def rungs23d : List (ℕ × ℝ × ℝ × ℝ) :=
  [(1, 2.455, 0.039, 0.284066), (2, 2.520, 0.0195, 0.510426), (3, 2.545, 0.0105, 0.759886),
   (4, 2.556, 0.0054, 1.016693), (5, 2.563, 0.0025, 1.277182), (6, 2.566, 0.00008, 1.535100)]

/-- For each rung of Lemma E.1 (c), the certificate of Lemma 6.3 and the vertex comparison. -/
def Check23 : Prop := ∀ r ∈ rungs23d,
    Steps23Check r.1 r.2.1 r.2.2.2 ∧ Vertex23Check r.1 r.2.1 r.2.2.2 r.2.2.1

/-- The rungs of Lemma E.1 (c), from the certificate of Lemma 6.6 and `Check23`. -/
theorem rungs23_of (C2302 : Check2302) (C : Check23) : Rungs23 := by
  intro r hr
  simp only [rungs23, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · have h := C (1, 2.455, 0.039, 0.284066) (by simp [rungs23d])
    exact rung23 1 2.455 0.284066 0.039 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) C2302 h.1 h.2
  · have h := C (2, 2.520, 0.0195, 0.510426) (by simp [rungs23d])
    exact rung23 2 2.520 0.510426 0.0195 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) C2302 h.1 h.2
  · have h := C (3, 2.545, 0.0105, 0.759886) (by simp [rungs23d])
    exact rung23 3 2.545 0.759886 0.0105 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) C2302 h.1 h.2
  · have h := C (4, 2.556, 0.0054, 1.016693) (by simp [rungs23d])
    exact rung23 4 2.556 1.016693 0.0054 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) C2302 h.1 h.2
  · have h := C (5, 2.563, 0.0025, 1.277182) (by simp [rungs23d])
    exact rung23 5 2.563 1.277182 0.0025 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) C2302 h.1 h.2
  · have h := C (6, 2.566, 0.00008, 1.535100) (by simp [rungs23d])
    exact rung23 6 2.566 1.535100 0.00008 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) C2302 h.1 h.2

/-- Lemma E.1 (c) from the certificate of Lemma 6.6 and `Check23`. -/
theorem lemma_ladders_c' (C2302 : Check2302) (C : Check23) :
    ∀ p ∈ ([(3, 0.039), (4, 0.0195), (5, 0.0105), (6, 0.0054), (7, 0.0025),
        (8, 0.00008)] : List (ℕ × ℝ)),
      ∀ Y, InOut 23 p.1 Y → ∑ y ∈ Y, K1 ‖y‖ < 24 - p.2 :=
  lemma_ladders_c C2302 (rungs23_of C2302 C)

end D4Packing.CasePairs
