/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MITNC-1.1 license, as described in the file LICENSE.md.
-/
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Gluing.StabilityCondition
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Symmetry.Autoequivalence.Slicing.Transport
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Support.Lattice

/-!
# Slicings of a full triangulated subcategory as relative slicings

A slicing `s` of the full subcategory of a triangulated, isomorphism-closed object property `D`
gives a relative slicing of `D` in `C` (`RelativeSlicing.ofSlicing`): the objects of phase `φ`
are those isomorphic to the image of an object of phase `φ` of the subcategory, and the HN
filtrations are the images of those of the subcategory under the inclusion.

For a stability condition `σ` of the subcategory, with class map `v'` to `Λ'`, and a map
`j : Λ' →+ Λ` matching `v'` with the class map `v` of `C` on the subcategory, a charge `Z` on
`Λ` extending `Z_σ` along `j` is compatible with the relative slicing
(`ofSlicing_isCompatible`), and the support property of `σ` along `ι ∘ j` gives that of the
relative slicing along `ι` (`ofSlicing_hasSupport`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped ZeroObject

universe u v

namespace CategoryTheory.Triangulated

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

namespace RelativeSlicing

variable (D : ObjectProperty C) [D.IsTriangulated] [D.IsClosedUnderIsomorphisms]

/-- **The relative slicing of a slicing of the full subcategory.** The objects of `C` of phase
`φ` are those isomorphic to the image of an object of phase `φ` of the subcategory. -/
def ofSlicing (s : Slicing D.FullSubcategory) : RelativeSlicing C D where
  P φ X := ∃ Y : D.FullSubcategory, s.P φ Y ∧ Nonempty (X ≅ Y.obj)
  le φ X := fun ⟨Y, _, ⟨e⟩⟩ => D.prop_of_iso e.symm Y.property
  closedUnderIso φ := ⟨fun e ⟨Y, hY, ⟨e'⟩⟩ => ⟨Y, hY, ⟨e.symm ≪≫ e'⟩⟩⟩
  zero_mem φ := ⟨0, s.zero_mem φ,
    ⟨(isZero_zero C).iso (D.ι.map_isZero (isZero_zero D.FullSubcategory))⟩⟩
  shift_iff φ X := by
    constructor
    · rintro ⟨Y, hY, ⟨e⟩⟩
      exact ⟨Y⟦(1 : ℤ)⟧, (s.shift_iff φ Y).1 hY,
        ⟨(shiftFunctor C (1 : ℤ)).mapIso e ≪≫ ((D.ι.commShiftIso (1 : ℤ)).app Y).symm⟩⟩
    · rintro ⟨Y, hY, ⟨e⟩⟩
      refine ⟨Y⟦(-1 : ℤ)⟧, (s.shift_iff φ _).2 ((s.P _).prop_of_iso
        ((shiftFunctorCompIsoId D.FullSubcategory (-1 : ℤ) 1 (by omega)).app Y).symm hY), ⟨?_⟩⟩
      exact ((shiftFunctorCompIsoId C (1 : ℤ) (-1) (by omega)).app X).symm ≪≫
        (shiftFunctor C (-1 : ℤ)).mapIso e ≪≫ ((D.ι.commShiftIso (-1 : ℤ)).app Y).symm
  hom_vanishing φ₁ φ₂ A B h := by
    rintro ⟨Y₁, hY₁, ⟨e₁⟩⟩ ⟨Y₂, hY₂, ⟨e₂⟩⟩ f
    have h0 := s.hom_vanishing φ₁ φ₂ Y₁ Y₂ h hY₁ hY₂
      (D.fullyFaithfulι.preimage (e₁.inv ≫ f ≫ e₂.hom))
    have h2 : e₁.inv ≫ f ≫ e₂.hom = 0 := by
      rw [← D.fullyFaithfulι.map_preimage (e₁.inv ≫ f ≫ e₂.hom), h0, Functor.map_zero]
    simpa using congrArg (fun k => e₁.hom ≫ k ≫ e₂.inv) h2
  hn_exists E hE := by
    obtain ⟨F⟩ := s.hn_exists ⟨E, hE⟩
    exact ⟨F.mapF D.ι (fun φ Y hY => ⟨Y, hY, ⟨Iso.refl _⟩⟩)⟩

theorem ofSlicing_P_obj (s : Slicing D.FullSubcategory) {φ : ℝ} {Y : D.FullSubcategory}
    (hY : s.P φ Y) : (ofSlicing D s).P φ Y.obj :=
  ⟨Y, hY, ⟨Iso.refl _⟩⟩

variable {D} {Λ' : Type*} [AddCommGroup Λ'] {v' : K₀ D.FullSubcategory →+ Λ'}
  {Λ : Type*} [AddCommGroup Λ] {v : K₀ C →+ Λ} {j : Λ' →+ Λ}

/-- The charge of a stability condition of the subcategory, extended to `Λ`, is compatible with
the relative slicing. -/
theorem ofSlicing_isCompatible (σ : StabilityCondition.WithClassMap D.FullSubcategory v')
    (hj : ∀ Y : D.FullSubcategory, v (K₀.of C Y.obj) = j (v' (K₀.of _ Y)))
    {Z : Λ →+ ℂ} (hZ : ∀ x, Z (j x) = σ.Z x) :
    (ofSlicing D σ.slicing).IsCompatible v Z := by
  rintro φ X ⟨Y, hY, ⟨e⟩⟩ hX
  have hYz : ¬IsZero Y := fun h => hX ((D.ι.map_isZero h).of_iso e)
  obtain ⟨m, hm, hZ'⟩ := σ.compatible φ Y hY hYz
  exact ⟨m, hm, by rw [K₀.of_iso C e, hj, hZ, ← hZ']⟩

/-- The support property of a stability condition of the subcategory along `ι ∘ j` gives the
support property of the relative slicing. -/
theorem ofSlicing_hasSupport {V : Type*} [NormedAddCommGroup V]
    (σ : StabilityCondition.WithClassMap D.FullSubcategory v')
    (hj : ∀ Y : D.FullSubcategory, v (K₀.of C Y.obj) = j (v' (K₀.of _ Y)))
    {Z : Λ →+ ℂ} (hZ : ∀ x, Z (j x) = σ.Z x) {ι : Λ →+ V}
    (hσ : σ.HasSupportPropertyAlong (ι.comp j)) :
    (ofSlicing D σ.slicing).HasSupport v Z ι := by
  obtain ⟨K, hK, hb⟩ := hσ
  refine ⟨K, hK, ?_⟩
  rintro φ X ⟨Y, hY, ⟨e⟩⟩ hX
  have hYz : ¬IsZero Y := fun h => hX ((D.ι.map_isZero h).of_iso e)
  rw [K₀.of_iso C e, hj, hZ]
  exact hb _ (σ.class_mem_semistableClasses hY hYz)

/-- A nonzero object of a piece has a nonzero semistable factor. -/
theorem exists_ofSlicing_semistable {D : ObjectProperty C} [D.IsTriangulated]
    [D.IsClosedUnderIsomorphisms]
    {Λ' : Type*} [AddCommGroup Λ'] {v' : K₀ D.FullSubcategory →+ Λ'}
    (σ : StabilityCondition.WithClassMap D.FullSubcategory v') {E : C} (hE : D E)
    (hE0 : ¬IsZero E) :
    ∃ (φ : ℝ) (S : C), (ofSlicing D σ.slicing).P φ S ∧ ¬IsZero S := by
  have hY : ¬IsZero (⟨E, hE⟩ : D.FullSubcategory) := fun h => hE0 (D.ι.map_isZero h)
  obtain ⟨F, hn, hF⟩ := σ.slicing.exists_hn_nonzero_first _ hY
  refine ⟨F.φ ⟨0, hn⟩, (F.factor ⟨0, hn⟩).obj,
    ofSlicing_P_obj D σ.slicing (F.semistable ⟨0, hn⟩), fun h => hF ?_⟩
  exact IsZero.of_full_of_faithful_of_isZero D.ι _ h

end RelativeSlicing

end CategoryTheory.Triangulated
