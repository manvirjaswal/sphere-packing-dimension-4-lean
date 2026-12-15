/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Reduction.Cap.Checks
import D4Packing.Reduction.Cap.Main

/-!
# Lemma 3.2 with its finite check

`capTreeCheck_eq_true` proves `CapTreeCheck` by evaluating the checker on each of the nine trees in
the kernel (`decide +kernel`, so no compiled code is trusted), and `lem_cap_proved` is Lemma 3.2
with no hypothesis.
-/

namespace D4Packing.CapLemma

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem capTree1_ok : check 1 (capTree 1) (fun _ => Lg) (fun _ => Bg) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem capTree2_ok : check 2 (capTree 2) (fun _ => Lg) (fun _ => Bg) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem capTree3_ok : check 3 (capTree 3) (fun _ => Lg) (fun _ => Bg) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem capTree4_ok : check 4 (capTree 4) (fun _ => Lg) (fun _ => Bg) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem capTree5_ok : check 5 (capTree 5) (fun _ => Lg) (fun _ => Bg) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem capTree6_ok : check 6 (capTree 6) (fun _ => Lg) (fun _ => Bg) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem capTree7_ok : check 7 (capTree 7) (fun _ => Lg) (fun _ => Bg) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem capTree8_ok : check 8 (capTree 8) (fun _ => Lg) (fun _ => Bg) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem capTree9_ok : check 9 (capTree 9) (fun _ => Lg) (fun _ => Bg) = true := by decide +kernel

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
