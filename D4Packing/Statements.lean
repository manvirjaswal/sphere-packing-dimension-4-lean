/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Main

/-!
# The statements, their hypotheses and their axioms, printed

Building this file prints the main theorems and their parts with full names, the structures of
hypotheses they take, and the axioms each theorem depends on. Only the root `D4Packing` (the
default target) imports it.
-/

set_option pp.fullNames true
set_option pp.funBinderTypes true

#check D4Packing.theorem_1_1
#check D4Packing.spherePackingConstant_four
#check D4Packing.theorem_1_2
#check D4Packing.corollary_1_3
#check D4Packing.theorem_1_4
#check D4Packing.cor_union

#check D4Packing.volume
#check D4Packing.count_inputs
#check D4Packing.count_bound
#check D4Packing.count_attained
#check D4Packing.count_equality

#print D4Packing.D4set
#print D4Packing.Hypotheses.CertificateChecks
#print D4Packing.Hypotheses.ReductionChecks
#print D4Packing.Hypotheses.PoleChecks
#print D4Packing.Hypotheses.CaseChecks
#print D4Packing.Radial.TammesValues

/-! The named form of Theorem 1.1 used inside the proof is the written-out form, by definition. -/

example : (D4Packing.DensityBound ∧ D4Packing.DensityAttained) ↔
    ((∀ S : SpherePacking 4, S.separation = 2 → S.density ≤ ENNReal.ofReal (Real.pi ^ 2 / 16)) ∧
      ∃ S : SpherePacking 4, S.centers = D4Packing.D4set ∧ S.separation = 2 ∧
        S.density = ENNReal.ofReal (Real.pi ^ 2 / 16)) := Iff.rfl

#print axioms D4Packing.theorem_1_1
#print axioms D4Packing.spherePackingConstant_four
#print axioms D4Packing.theorem_1_2
#print axioms D4Packing.corollary_1_3
#print axioms D4Packing.theorem_1_4
#print axioms D4Packing.cor_union
#print axioms D4Packing.zonal
#print axioms D4Packing.volume
#print axioms D4Packing.count_inputs
#print axioms D4Packing.count_bound
#print axioms D4Packing.count_attained
#print axioms D4Packing.count_equality
