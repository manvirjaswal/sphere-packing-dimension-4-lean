/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Capture.Semantic
import Mathlib.Algebra.MvPolynomial.Basic

/-!
# The functions of the certificates commute with maps that respect `+`, `−`, `×` and the rationals

For `φ : α → β` between two `SA` types with `φ (a + b) = φ a + φ b`, `φ (a * b) = φ a * φ b`,
`φ (a − b) = φ a − φ b` and `φ (ofRat q) = ofRat q` (`SAHom φ`), each function of
`D4Packing.Capture.Decode` (`spow`, `pev`, `cheb`, `sosVal`, `sosFam`, `sosPair`, `ya`, `gIdg`,
`h3`, `pW`) commutes with `φ`. This is used with `φ = aeval x : MvPolynomial σ ℚ → ℝ`, so that the
polynomial forms evaluate to the real functions, and with `φ = Rat.cast`.
-/

namespace D4Packing.Capture.Files

open SA

/-- Polynomials over `ℚ` as scalars of the certificates, with the constants from `ℚ`. -/
noncomputable instance saMv {σ : Type} : SA (MvPolynomial σ ℚ) := ⟨MvPolynomial.C⟩

variable {α β : Type} [SA α] [SA β]

/-- `φ` respects `+`, `−`, `×` and the rationals. -/
structure SAHom (φ : α → β) : Prop where
  /-- `φ` respects `+`. -/
  add : ∀ a b, φ (a + b) = φ a + φ b
  /-- `φ` respects `×`. -/
  mul : ∀ a b, φ (a * b) = φ a * φ b
  /-- `φ` respects `−`. -/
  sub : ∀ a b, φ (a - b) = φ a - φ b
  /-- `φ` fixes the rationals. -/
  rat : ∀ q, φ (ofRat q) = ofRat q

lemma map_foldl' {γ : Type*} {A B : Type} (φ : A → B) (f : A → γ → A) (g : B → γ → B)
    (h : ∀ a c, φ (f a c) = g (φ a) c) : ∀ (l : List γ) (a : A), φ (l.foldl f a) = l.foldl g (φ a)
  | [], _ => rfl
  | c :: l, a => by simp only [List.foldl_cons]; rw [map_foldl' φ f g h l, h]

/-- The quadratic form of `sosVal` for one vector. -/
def sosQ {γ : Type} [SA γ] (B : Array (Array Int)) (v : List γ) : γ :=
  (List.range v.toArray.size).foldl (fun s i =>
    (List.range v.toArray.size).foldl (fun s2 j =>
      s2 + v.toArray.getD i (ofRat 0) * ofRat (symEntry B i j : Rat) *
          v.toArray.getD j (ofRat 0)) s) (ofRat 0)

lemma sosVal_eq {γ : Type} [SA γ] (den : Rat) (B : Array (Array Int)) (parts : List (γ × List γ)) :
    sosVal den B parts =
        parts.foldl (fun acc wv => acc + wv.1 * sosQ B wv.2) (ofRat 0) * ofRat den := rfl

variable {φ : α → β} (hφ : SAHom φ)
include hφ

lemma SAHom.map_spow (x : α) : ∀ n, φ (spow x n) = spow (φ x) n
  | 0 => hφ.rat 1
  | n + 1 => by
      simp only [D4Packing.Capture.Files.spow]
      rw [hφ.mul, SAHom.map_spow x n]

lemma SAHom.map_mono (xs : List α) (e : List Nat) :
    φ ((xs.zip e).foldl (fun m xe => m * spow xe.1 xe.2) (ofRat 1)) =
      ((xs.map φ).zip e).foldl (fun m xe => m * spow xe.1 xe.2) (ofRat 1) := by
  rw [List.zip_map_left, List.foldl_map,
    map_foldl' φ _ (fun m (xe : α × Nat) => m * spow (φ xe.1) xe.2)
      (fun a c => by rw [hφ.mul, SAHom.map_spow hφ]), hφ.rat]
  rfl

lemma SAHom.map_pev (p : SPoly) (xs : List α) : φ (pev p xs) = pev p (xs.map φ) := by
  unfold D4Packing.Capture.Files.pev
  rw [map_foldl' φ _ (fun acc (ce : Rat × List Nat) => acc + ofRat ce.1 *
      ((xs.map φ).zip ce.2).foldl (fun m xe => m * spow xe.1 xe.2) (ofRat 1))
      (fun a ce => by rw [hφ.add, hφ.mul, hφ.rat, SAHom.map_mono hφ]), hφ.rat]

lemma SAHom.map_chebPair (y : α) : ∀ n, φ (chebPair y n).1 = (chebPair (φ y) n).1 ∧
    φ (chebPair y n).2 = (chebPair (φ y) n).2
  | 0 => ⟨hφ.rat 1, rfl⟩
  | n + 1 => by
      obtain ⟨h1, h2⟩ := SAHom.map_chebPair y n
      simp only [D4Packing.Capture.Files.chebPair]
      exact ⟨h2, by rw [hφ.sub, hφ.mul, hφ.mul, hφ.rat, h1, h2]⟩

lemma SAHom.map_cheb (y : α) (n : Nat) : φ (cheb y n) = cheb (φ y) n :=
    (SAHom.map_chebPair hφ y n).1

lemma SAHom.map_getD (l : List α) (i : Nat) :
    φ (l.toArray.getD i (ofRat 0)) = (l.map φ).toArray.getD i (ofRat 0) := by
  simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map]
  cases l[i]? <;> simp [hφ.rat]

lemma SAHom.map_sosQ (B : Array (Array Int)) (v : List α) : φ (sosQ B v) = sosQ B (v.map φ) := by
  unfold sosQ
  simp only [List.size_toArray, List.length_map]
  rw [map_foldl' φ _ (fun s i => (List.range v.length).foldl (fun s2 j =>
      s2 + (v.map φ).toArray.getD i (ofRat 0) * ofRat (symEntry B i j : Rat) *
          (v.map φ).toArray.getD j (ofRat 0)) s)
      (fun s i => ?_), hφ.rat]
  rw [map_foldl' φ _ (fun s2 j =>
      s2 + (v.map φ).toArray.getD i (ofRat 0) * ofRat (symEntry B i j : Rat) *
          (v.map φ).toArray.getD j (ofRat 0))
      (fun s2 j => by rw [hφ.add, hφ.mul, hφ.mul, hφ.rat, SAHom.map_getD hφ, SAHom.map_getD hφ])]

lemma SAHom.map_sosVal (den : Rat) (B : Array (Array Int)) (parts : List (α × List α)) :
    φ (sosVal den B parts) = sosVal den B (parts.map fun wv => (φ wv.1, wv.2.map φ)) := by
  rw [sosVal_eq, sosVal_eq, hφ.mul, hφ.rat, List.foldl_map]
  congr 1
  rw [map_foldl' φ _ (fun acc (wv : α × List α) => acc + φ wv.1 * sosQ B (wv.2.map φ))
      (fun a wv => by rw [hφ.add, hφ.mul, SAHom.map_sosQ hφ]), hφ.rat]

lemma SAHom.map_sosFam (p : Prog) (c : Cert) (k : Nat) (x : List α) :
    φ (sosFam p c k x) = sosFam p c k (x.map φ) := by
  unfold sosFam
  rw [map_foldl' φ _ (fun acc (m : Mult) => acc + sosVal c.den (c.block m.name)
      (m.parts.map fun wv => (pev wv.1 (x.map φ), wv.2.map fun v => pev v (x.map φ))))
      (fun a m => ?_), hφ.rat]
  rw [hφ.add, SAHom.map_sosVal hφ, List.map_map]
  congr 3
  funext wv
  simp only [List.map_map, Function.comp_def, SAHom.map_pev hφ]

lemma SAHom.map_sosPair (c : Cert) (ci : Nat) (x : α) :
    φ (sosPair c ci x) = sosPair c ci (φ x) := by
  unfold sosPair
  simp only
  rw [hφ.add, SAHom.map_sosVal hφ, SAHom.map_sosVal hφ]
  simp only [List.map_cons, List.map_nil, List.map_map, Function.comp_def, hφ.rat, hφ.mul, hφ.sub,
    SAHom.map_cheb hφ]

lemma SAHom.map_ya (x : α) : φ (ya x) = ya (φ x) := by
  unfold ya; rw [hφ.add, hφ.mul, hφ.rat, hφ.rat]

lemma SAHom.map_gIdg (c : Cert) (x : α) : φ (gIdg c x) = gIdg c (φ x) := by
  unfold gIdg
  rw [map_foldl' φ _ (fun acc (i : Nat) => acc + ofRat ((c.freeZ s!"idg_{i + 9}" : Rat) * c.den) *
      cheb (ya (φ x)) (i + 9))
          (fun a i => by rw [hφ.add, hφ.mul, hφ.rat, SAHom.map_cheb hφ, SAHom.map_ya hφ]),
    hφ.rat]

lemma SAHom.map_h3 (c : Cert) (z1 z2 z3 : α) : φ (h3 c z1 z2 z3) = h3 c (φ z1) (φ z2) (φ z3) := by
  unfold h3
  refine (map_foldl' φ _ (fun acc (f : String × Int) => match id4Tup f.1 with
      | some (i, j, k) =>
        let T := fun (n : Nat) (z : β) => cheb (ya z) n
        acc + ofRat ((f.2 : Rat) * c.den) *
          (T i (φ z1) * T j (φ z2) * T k (φ z3) + T i (φ z1) * T k (φ z2) * T j (φ z3) +
            T j (φ z1) * T i (φ z2) * T k (φ z3) + T j (φ z1) * T k (φ z2) * T i (φ z3) +
            T k (φ z1) * T i (φ z2) * T j (φ z3) + T k (φ z1) * T j (φ z2) * T i (φ z3))
      | none => acc) ?_ _ _).trans (by rw [hφ.rat] <;> rfl)
  intro a f
  dsimp only
  split
  · rename_i heq; simp only [heq, hφ.add, hφ.mul, hφ.rat, SAHom.map_cheb hφ, SAHom.map_ya hφ]
  · rename_i heq; simp only [heq]

lemma SAHom.map_pW (t : α) : φ (pW t) = pW (φ t) := by
  unfold pW
  simp only [hφ.add, hφ.mul, hφ.sub, hφ.rat]

end D4Packing.Capture.Files
