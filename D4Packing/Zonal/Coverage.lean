/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Zonal.Block

/-!
# Covering the zonal table

`GroupOK ks` says that every key of `ks` has its block. Blocks for a list of keys equal to the keys
of the zonal table, `ruleKeys`, give `ZonalIdentity` (`cover`); the block `(0,0,0,0)` is
`existing`.
-/

namespace D4Packing.Zonal
open D4Packing.SlicePolynomials D4Packing.SliceKernel

/-- Every key of `ks` has its block. -/
def GroupOK (ks : List Key) : Prop := ∀ k ∈ ks, Block k

theorem GroupOK.nil : GroupOK [] := by simp [GroupOK]

theorem GroupOK.cons {k : Key} {ks : List Key} (h : Block k) (t : GroupOK ks) :
    GroupOK (k :: ks) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl|e
  · exact h
  · exact t x e

theorem GroupOK.app {ks ls : List Key} (s : GroupOK ks) (t : GroupOK ls) :
    GroupOK (ks ++ ls) := by
  intro x hx
  exact (List.mem_append.mp hx).elim (s x) (t x)

/-- The keys of the zonal table, `keysRule`, as keys. -/
def ruleKeys : List Key := keysRule.map fun x => ⟨x.1,x.2.1,x.2.2.1,x.2.2.2⟩

theorem in_rule {n h i j : ℕ} (e1 : h ≤ n) (e2 : n+h ≤ 14) (e3 : j ≤ i)
    (e4 : i ≤ n-h) (e5 : Even (h+i)) (e6 : Even (h+j)) :
    (⟨n,h,i,j⟩ : Key) ∈ ruleKeys := by
  have e5' := Nat.even_iff.mp e5
  have e6' := Nat.even_iff.mp e6
  have hi : i ∈ allowedW n h := by simp [allowedW, e5']; omega
  have hj : j ∈ allowedW n h := by simp [allowedW, e6']; omega
  have hl : (n,h) ∈ lamList := by
    refine List.mem_flatMap.mpr ⟨n, List.mem_range.mpr (by omega), ?_⟩
    refine List.mem_map.mpr ⟨h, ?_, rfl⟩
    simp [e2]
    <;> omega
  refine List.mem_map.mpr ⟨(n,h,i,j), ?_, rfl⟩
  refine List.mem_flatMap.mpr ⟨(n,h), hl, ?_⟩
  refine List.mem_flatMap.mpr ⟨i, hi, ?_⟩
  refine List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨hj, decide_eq_true e3⟩, rfl⟩

theorem existing : Block ⟨0,0,0,0⟩ := by
  intro a b c d _ _
  exact zonal_identity_0000 a b c d

theorem cover {ks : List Key} (checked : GroupOK ks) (eqn : ks = ruleKeys) :
    D4Packing.SlicePolynomials.ZonalIdentity := by
  intro n h i j e1 e2 e3 e4 e5 e6 _ a b c d hab hcd
  rw [eqn] at checked
  exact checked _ (in_rule e1 e2 e3 e4 e5 e6) a b c d hab hcd

end D4Packing.Zonal
