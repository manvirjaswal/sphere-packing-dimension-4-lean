/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Reduction.Cap.Checks
import D4Packing.Reduction.Cap.Main

import D4Packing.Reduction.Cap.TreeProof.Tree1
import D4Packing.Reduction.Cap.TreeProof.Tree2
import D4Packing.Reduction.Cap.TreeProof.Tree3
import D4Packing.Reduction.Cap.TreeProof.Tree4
import D4Packing.Reduction.Cap.TreeProof.Tree5
import D4Packing.Reduction.Cap.TreeProof.Tree6
import D4Packing.Reduction.Cap.TreeProof.Tree7
import D4Packing.Reduction.Cap.TreeProof.Tree8
import D4Packing.Reduction.Cap.TreeProof.Tree9

/-!
# Lemma 3.2 with its finite check

`capTreeCheck_eq_true` proves `CapTreeCheck` by evaluating the checker on each of the nine trees in
the kernel (`decide +kernel`, so no compiled code is trusted), and `lem_cap_proved` is Lemma 3.2
with no hypothesis.
-/

namespace D4Packing.CapLemma

/-- The finite check of the proof of Lemma 3.2, by kernel evaluation of the checker on the nine
trees. -/
theorem capTreeCheck_eq_true : CapTreeCheck := by
  intro ν h1 h9
  interval_cases ν
  · exact capTree1_ok
  · exact capTree2_ok
  · exact capTree3_ok
  · exact capTree4_ok
  · exact capTree5_ok
  · exact capTree6_ok
  · exact capTree7_ok
  · exact capTree8_ok
  · exact capTree9_ok

/-- **Lemma 3.2**, with the finite check discharged by the kernel. -/
theorem lem_cap_proved : LemCap := lem_cap capTreeCheck_eq_true

end D4Packing.CapLemma
