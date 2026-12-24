/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MITNC-1.1 license, as described in the file LICENSE.md.
-/
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Weak.Foundation.Slicing.BoundaryFactors
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.ENNReal.BigOperators

/-!
# Slicings of a subcategory

A `RelativeSlicing C D` is a slicing of the objects of `C` satisfying the object property `D`,
written entirely inside `C`: the phase slices are object properties of `C` contained in `D`,
and every object of `D` has an HN filtration in `C` whose factors lie in the slices. No full
subcategory is formed.

This file also collects the elementary operations on HN filtrations used to glue slicings:

* `HNFiltration.mapPhase`: relabel the phases of a filtration along a strictly increasing map;
* `PostnikovTower.hom_eq_zero_of_factor` and `PostnikovTower.hom_eq_zero_to_of_factor`:
  morphisms out of (into) a filtered object vanish when they vanish on every factor;
* `HNFiltration.exists_last_triangle`: the triangle splitting off the factor of lowest phase;
* the factors, phases and factor sums of `HNFiltration.appendFactor`.

## Main definitions

* `CategoryTheory.Triangulated.RelativeSlicing`: a slicing of the objects of `D`.
* `CategoryTheory.Triangulated.RelativeSlicing.rotate`: the slicing with phases moved by `t`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped ZeroObject ENNReal

universe u v

namespace CategoryTheory.Triangulated

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

variable (C) in
/-- A slicing of the objects satisfying `D`: phase slices inside `D`, closed under
isomorphism, containing zero, compatible with the shift, with vanishing morphisms from higher
to lower phase, and an HN filtration in `C` of every object of `D`. -/
structure RelativeSlicing (D : ObjectProperty C) where
  /-- Semistable objects of phase `φ`. -/
  P : ℝ → ObjectProperty C
  /-- Every slice lies in `D`. -/
  le : ∀ φ, P φ ≤ D
  /-- Phase slices are invariant under isomorphism. -/
  closedUnderIso : ∀ φ, (P φ).IsClosedUnderIsomorphisms
  /-- The zero object belongs to every phase slice. -/
  zero_mem : ∀ φ, P φ (0 : C)
  /-- Shifting by one increases phase by one. -/
  shift_iff : ∀ φ X, P φ X ↔ P (φ + 1) (X⟦(1 : ℤ)⟧)
  /-- Morphisms from higher phase to lower phase vanish. -/
  hom_vanishing : ∀ φ₁ φ₂ A B,
    φ₂ < φ₁ → P φ₁ A → P φ₂ B → ∀ f : A ⟶ B, f = 0
  /-- Every object of `D` admits an HN filtration. -/
  hn_exists : ∀ E, D E → Nonempty (HNFiltration C P E)

namespace RelativeSlicing

variable {D : ObjectProperty C} (Q : RelativeSlicing C D)

attribute [instance] RelativeSlicing.closedUnderIso

/-- A zero object belongs to every phase slice. -/
theorem zero_mem_of_isZero (φ : ℝ) {X : C} (hX : IsZero X) : Q.P φ X :=
  ObjectProperty.prop_of_iso _ ((isZero_zero C).iso hX) (Q.zero_mem φ)

/-- Shifting down by one decreases phase by one. -/
theorem shift_neg_one (φ : ℝ) {X : C} (hX : Q.P (φ + 1) X) : Q.P φ (X⟦(-1 : ℤ)⟧) := by
  rw [Q.shift_iff]
  exact ObjectProperty.prop_of_iso _
    ((shiftFunctorCompIsoId C (-1 : ℤ) 1 (by lia)).app X).symm hX

/-- The relative slicing with every phase increased by `t`. -/
def rotate (t : ℝ) : RelativeSlicing C D where
  P φ := Q.P (φ - t)
  le φ := Q.le (φ - t)
  closedUnderIso φ := Q.closedUnderIso (φ - t)
  zero_mem φ := Q.zero_mem (φ - t)
  shift_iff φ X := by
    rw [Q.shift_iff (φ - t) X, show φ + 1 - t = φ - t + 1 by ring]
  hom_vanishing φ₁ φ₂ A B h hA hB f :=
    Q.hom_vanishing (φ₁ - t) (φ₂ - t) A B (by linarith) hA hB f
  hn_exists E hE := by
    obtain ⟨F⟩ := Q.hn_exists E hE
    exact ⟨{ F.toPostnikovTower with
      φ := fun i => F.φ i + t
      hφ := fun i j h => by simpa using F.hφ h
      semistable := fun i => by simpa using F.semistable i }⟩

@[simp]
theorem rotate_P (t φ : ℝ) : (Q.rotate t).P φ = Q.P (φ - t) := rfl

end RelativeSlicing

/-! ### Operations on HN filtrations -/

/-- Relabel the phases of an HN filtration along a strictly increasing map. -/
def HNFiltration.mapPhase {P P' : ℝ → ObjectProperty C} {E : C} (F : HNFiltration C P E)
    (g : ℝ → ℝ) (hg : StrictMono g) (h : ∀ φ X, P φ X → P' (g φ) X) :
    HNFiltration C P' E where
  toPostnikovTower := F.toPostnikovTower
  φ i := g (F.φ i)
  hφ _ _ hij := hg (F.hφ hij)
  semistable i := h _ _ (F.semistable i)

@[simp]
theorem HNFiltration.mapPhase_n {P P' : ℝ → ObjectProperty C} {E : C} (F : HNFiltration C P E)
    (g : ℝ → ℝ) (hg : StrictMono g) (h : ∀ φ X, P φ X → P' (g φ) X) :
    (F.mapPhase g hg h).n = F.n := rfl

/-- A filtration whose phases lie in a set of slices is a filtration for any larger slices. -/
def HNFiltration.mono {P P' : ℝ → ObjectProperty C} {E : C} (F : HNFiltration C P E)
    (h : ∀ φ X, P φ X → P' φ X) : HNFiltration C P' E :=
  F.mapPhase id strictMono_id h

private theorem PostnikovTower.chain_hom_eq_zero_of_factor {E Y : C}
    (T : PostnikovTower C E) (h : ∀ i (f : T.factor i ⟶ Y), f = 0) :
    ∀ (k : ℕ) (hk : k < T.n + 1) (f : T.chain.obj ⟨k, hk⟩ ⟶ Y), f = 0 := by
  intro k
  induction k with
  | zero =>
      intro _ f
      exact T.base_isZero.eq_of_src f 0
  | succ k ih =>
      intro hk f
      have hkn : k < T.n := by lia
      let Tk := T.triangle ⟨k, hkn⟩
      let e₁ := Classical.choice (T.triangle_obj₁ ⟨k, hkn⟩)
      let e₂ := Classical.choice (T.triangle_obj₂ ⟨k, hkn⟩)
      have hmor₁ : Tk.mor₁ ≫ (e₂.hom ≫ f) = 0 := by
        have h' : e₁.inv ≫ (Tk.mor₁ ≫ (e₂.hom ≫ f)) = 0 := by
          simp only [← Category.assoc]
          exact ih (by lia) _
        rw [← cancel_epi e₁.inv]
        simpa using h'
      obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ Tk
        (T.triangle_dist ⟨k, hkn⟩) (e₂.hom ≫ f) hmor₁
      have hg0 : g = 0 := h ⟨k, hkn⟩ g
      have hef : e₂.hom ≫ f = 0 := by rw [hg, hg0, comp_zero]
      rw [← cancel_epi e₂.hom]
      simpa using hef

/-- Morphisms out of an object with a Postnikov tower vanish when they vanish on every
factor. -/
theorem PostnikovTower.hom_eq_zero_of_factor {E Y : C} (T : PostnikovTower C E)
    (h : ∀ i (f : T.factor i ⟶ Y), f = 0) (f : E ⟶ Y) : f = 0 := by
  let e := Classical.choice T.top_iso
  have h' : e.hom ≫ f = 0 :=
    PostnikovTower.chain_hom_eq_zero_of_factor T h T.n (by lia) _
  rw [← cancel_epi e.hom]
  simpa using h'

private theorem PostnikovTower.chain_hom_eq_zero_to_of_factor {E Y : C}
    (T : PostnikovTower C E) (h : ∀ i (f : Y ⟶ T.factor i), f = 0) :
    ∀ (k : ℕ) (hk : k < T.n + 1) (f : Y ⟶ T.chain.obj ⟨k, hk⟩), f = 0 := by
  intro k
  induction k with
  | zero =>
      intro _ f
      exact T.base_isZero.eq_of_tgt f 0
  | succ k ih =>
      intro hk f
      have hkn : k < T.n := by lia
      let Tk := T.triangle ⟨k, hkn⟩
      let e₁ := Classical.choice (T.triangle_obj₁ ⟨k, hkn⟩)
      let e₂ := Classical.choice (T.triangle_obj₂ ⟨k, hkn⟩)
      have hcomp : (f ≫ e₂.inv) ≫ Tk.mor₂ = 0 := h ⟨k, hkn⟩ _
      obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ Tk
        (T.triangle_dist ⟨k, hkn⟩) (f ≫ e₂.inv) hcomp
      have hg0 : g ≫ e₁.hom = 0 := ih (by lia) (g ≫ e₁.hom)
      have hg_eq : g = 0 := by
        rw [← cancel_mono e₁.hom]
        simpa using hg0
      have hfe : f ≫ e₂.inv = 0 := by rw [hg, hg_eq, zero_comp]
      rw [← cancel_mono e₂.inv]
      simpa using hfe

/-- Morphisms into an object with a Postnikov tower vanish when they vanish into every
factor. -/
theorem PostnikovTower.hom_eq_zero_to_of_factor {E Y : C} (T : PostnikovTower C E)
    (h : ∀ i (f : Y ⟶ T.factor i), f = 0) (f : Y ⟶ E) : f = 0 := by
  let e := Classical.choice T.top_iso
  have h' : f ≫ e.inv = 0 :=
    PostnikovTower.chain_hom_eq_zero_to_of_factor T h T.n (by lia) _
  rw [← cancel_mono e.inv]
  simpa using h'

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The distinguished triangle splitting off the last factor of a nonempty HN filtration:
the object before the last step, filtered by the remaining factors, maps to `E` with cone the
last factor. -/
theorem HNFiltration.exists_last_triangle {P : ℝ → ObjectProperty C} {E : C}
    (F : HNFiltration C P E) (hn : 0 < F.n) :
    ∃ (f : F.chain.obj ⟨F.n - 1, by lia⟩ ⟶ E) (g : E ⟶ F.factor ⟨F.n - 1, by lia⟩)
      (h : F.factor ⟨F.n - 1, by lia⟩ ⟶ (F.chain.obj ⟨F.n - 1, by lia⟩)⟦(1 : ℤ)⟧),
      Triangle.mk f g h ∈ distTriang C := by
  let jLast : Fin F.n := ⟨F.n - 1, by lia⟩
  let T := F.triangle jLast
  let e₁ := Classical.choice (F.triangle_obj₁ jLast)
  let e₂ := Classical.choice (F.triangle_obj₂ jLast)
  have hchainN : F.chain.obj' (F.n - 1 + 1) (by lia) = F.chain.obj (Fin.last F.n) :=
    congrArg F.chain.obj (Fin.ext (by simp [Fin.last]; lia))
  let eE : T.obj₂ ≅ E := e₂.trans ((eqToIso hchainN).trans (Classical.choice F.top_iso))
  refine ⟨e₁.inv ≫ T.mor₁ ≫ eE.hom, eE.inv ≫ T.mor₂, T.mor₃ ≫ e₁.hom⟦(1 : ℤ)⟧', ?_⟩
  refine isomorphic_distinguished _ (F.triangle_dist jLast) _ ?_
  exact Triangle.isoMk _ _ e₁.symm eE.symm (Iso.refl _)
    (by simp [T]) (by simp [T]) (by simp [T])

section appendFactor

variable {P : ℝ → ObjectProperty C} {Y Z : C}
  (G : HNFiltration C P Y) (T : Triangle C) (hT : T ∈ distTriang C)
  (e₁ : T.obj₁ ≅ Y) (e₂ : T.obj₂ ≅ Z) (ψ : ℝ) (hψ : P ψ T.obj₃)
  (hψ_lt : ∀ i : Fin G.n, ψ < G.φ i)

@[simp]
theorem HNFiltration.appendFactor_n :
    (G.appendFactor C T hT e₁ e₂ ψ hψ hψ_lt).n = G.n + 1 := rfl

theorem HNFiltration.appendFactor_factor_castSucc (i : Fin G.n) :
    (G.appendFactor C T hT e₁ e₂ ψ hψ hψ_lt).factor (Fin.castSucc i) = G.factor i := by
  simp [HNFiltration.appendFactor, PostnikovTower.factor, i.is_lt]

theorem HNFiltration.appendFactor_factor_last :
    (G.appendFactor C T hT e₁ e₂ ψ hψ hψ_lt).factor (Fin.last G.n) = T.obj₃ := by
  simp [HNFiltration.appendFactor, PostnikovTower.factor]

theorem HNFiltration.appendFactor_φ_castSucc (i : Fin G.n) :
    (G.appendFactor C T hT e₁ e₂ ψ hψ hψ_lt).φ (Fin.castSucc i) = G.φ i := by
  simp [HNFiltration.appendFactor, i.is_lt]

theorem HNFiltration.appendFactor_φ_last :
    (G.appendFactor C T hT e₁ e₂ ψ hψ hψ_lt).φ (Fin.last G.n) = ψ := by
  simp [HNFiltration.appendFactor]

/-- The phases of an appended filtration are those of the original one together with the
new phase. -/
theorem HNFiltration.appendFactor_exists_φ_iff (x : ℝ) :
    (∃ j, (G.appendFactor C T hT e₁ e₂ ψ hψ hψ_lt).φ j = x) ↔
      (∃ i, G.φ i = x) ∨ ψ = x := by
  constructor
  · rintro ⟨j, hj⟩
    obtain ⟨i, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last (n := G.n) j
    · exact Or.inl ⟨i, by rwa [HNFiltration.appendFactor_φ_castSucc] at hj⟩
    · exact Or.inr (by rwa [HNFiltration.appendFactor_φ_last] at hj)
  · rintro (⟨i, rfl⟩ | rfl)
    · exact ⟨Fin.castSucc i, HNFiltration.appendFactor_φ_castSucc G T hT e₁ e₂ ψ hψ hψ_lt i⟩
    · exact ⟨Fin.last G.n, HNFiltration.appendFactor_φ_last G T hT e₁ e₂ ψ hψ hψ_lt⟩

/-- A sum over the factors of an appended filtration splits off the new factor. -/
theorem HNFiltration.appendFactor_sum (w : C → ℝ≥0∞) :
    ∑ j, w ((G.appendFactor C T hT e₁ e₂ ψ hψ hψ_lt).factor j) =
      ∑ i, w (G.factor i) + w T.obj₃ := by
  change ∑ j : Fin (G.n + 1), w ((G.appendFactor C T hT e₁ e₂ ψ hψ hψ_lt).factor j) = _
  rw [Fin.sum_univ_castSucc]
  simp only [HNFiltration.appendFactor_factor_castSucc, HNFiltration.appendFactor_factor_last]

end appendFactor

/-- A sum over the factors of a filtration splits into the prefix and the last factor. -/
theorem HNFiltration.sum_factor_eq_prefix_add {P : ℝ → ObjectProperty C} {E : C}
    (F : HNFiltration C P E) (hn : 0 < F.n) (w : C → ℝ≥0∞) :
    ∑ i, w (F.factor i) =
      ∑ i, w ((F.prefix C (F.n - 1) (by lia)).factor i) + w (F.factor ⟨F.n - 1, by lia⟩) := by
  obtain ⟨m, hm⟩ : ∃ m, F.n = m + 1 := ⟨F.n - 1, by lia⟩
  have key : ∀ (n : ℕ) (hn : n = m + 1) (f : Fin n → ℝ≥0∞),
      ∑ i, f i = ∑ i : Fin m, f ⟨i, by lia⟩ + f ⟨m, by lia⟩ := by
    rintro n rfl f
    rw [Fin.sum_univ_castSucc]
    rfl
  rw [key F.n hm]
  have hm' : F.n - 1 = m := by lia
  subst hm'
  rfl

/-- The phases of a filtration are those of its prefix together with the last phase. -/
theorem HNFiltration.exists_φ_iff_prefix {P : ℝ → ObjectProperty C} {E : C}
    (F : HNFiltration C P E) (hn : 0 < F.n) (x : ℝ) :
    (∃ i, F.φ i = x) ↔
      (∃ i, (F.prefix C (F.n - 1) (by lia)).φ i = x) ∨ F.φ ⟨F.n - 1, by lia⟩ = x := by
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hi : i.val < F.n - 1
    · exact Or.inl ⟨⟨i.val, hi⟩, rfl⟩
    · exact Or.inr (congrArg F.φ (Fin.ext (by simp; lia)))
  · rintro (⟨i, rfl⟩ | rfl)
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

end CategoryTheory.Triangulated
