/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MITNC-1.1 license, as described in the file LICENSE.md.
-/
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.CategoryTheory.Localization.Adjunction
import DerivedAlgGeo.CategoryTheory.Triangulated.TStructure.Retracts

/-!
# Exact functors between derived categories

Exact functors between arbitrary abelian categories preserve strict complex
bounds and therefore preserve the canonical derived t-structure and its
bounded objects.  The file also records that `Functor.mapDerivedCategory` is
functorial up to natural isomorphism: it transports natural isomorphisms and
takes identities and composites to identities and composites.  No scheme,
sheaf, or other geometric input occurs here.

## Main definitions

* `NatIso.mapDerivedCategory` and `Functor.mapDerivedCategoryCompIsoOfIso`: with Mathlib's
  `Functor.mapDerivedCategoryIdIso`, the pseudofunctoriality of
  `Functor.mapDerivedCategory`, each obtained from the corresponding
  isomorphism on complexes through the universal property of the
  localization (`Localization.liftNatIso`);
* `Adjunction.mapHomologicalComplex` and `Adjunction.mapDerivedCategory`:
  additive adjunctions prolong degreewise to homological complexes, and exact
  adjunctions descend to derived categories;
* `Adjunction.isIso_unit_mapDerivedCategory`: the unit of the derived adjunction is invertible
  when the unit of the adjunction of exact functors is;
* `Functor.singleFunctorIsoOfFactors`: the degree-`n` embedding commutes with any functor on
  derived categories that factors degreewise through `F`;
* `DerivedCategory.isoOfFactors`, with `DerivedCategory.idFactors` and
  `DerivedCategory.compFactors`: functors on derived categories that factor degreewise through
  isomorphic functors are isomorphic.

## Main results

* `mapDerivedCategory_bounded`: an exact functor preserves bounded objects.

## Implementation notes

The identity isomorphism is Mathlib's `Functor.mapDerivedCategoryIdIso`, and Mathlib's
`Functor.mapDerivedCategoryCompIso` covers the composite `F ⋙ G` itself. The composite
isomorphism here takes an arbitrary factorization `F ⋙ G ≅ H` and is named
`Functor.mapDerivedCategoryCompIsoOfIso`.

## References

* Mathlib `Algebra/Homology/DerivedCategory/ExactFunctor.lean`, which defines
  `Functor.mapDerivedCategory` and its identity and composite isomorphisms.

## Tags

derived category, exact functor, t-structure, pseudofunctor
-/

attribute [local instance] HasDerivedCategory.standard

namespace CategoryTheory

open Limits Pretriangulated Triangulated

variable {A B C : Type*} [Category A] [Category B] [Category C] [Abelian A] [Abelian B]
  [Abelian C]

/-- An adjunction of additive functors prolongs degreewise to homological
complexes. -/
noncomputable def Adjunction.mapHomologicalComplex {F : A ⥤ B} {G : B ⥤ A}
    [F.Additive] [G.Additive] (adj : F ⊣ G) {I : Type*} (c : ComplexShape I) :
    F.mapHomologicalComplex c ⊣ G.mapHomologicalComplex c where
  unit :=
    { app := fun K ↦
        { f := fun i ↦ adj.unit.app (K.X i)
          comm' := fun i j _ ↦ (adj.unit.naturality (K.d i j)).symm }
      naturality := fun {K L} f ↦ by
        ext i
        exact adj.unit.naturality (f.f i) }
  counit :=
    { app := fun K ↦
        { f := fun i ↦ adj.counit.app (K.X i)
          comm' := fun i j _ ↦ (adj.counit.naturality (K.d i j)).symm }
      naturality := fun {K L} f ↦ by
        ext i
        exact adj.counit.naturality (f.f i) }
  left_triangle_components K := by
    ext i
    exact adj.left_triangle_components (K.X i)
  right_triangle_components K := by
    ext i
    exact adj.right_triangle_components (K.X i)

/-- An additive functor sends a strictly bounded-above cochain complex to a
strictly bounded-above cochain complex with the same bound. -/
lemma mapHomologicalComplex_isStrictlyLE (F : A ⥤ B) [F.Additive]
    (K : CochainComplex A ℤ) (n : ℤ) (hK : K.IsStrictlyLE n) :
    CochainComplex.IsStrictlyLE
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) n := by
  rw [CochainComplex.isStrictlyLE_iff] at hK ⊢
  intro i hi
  exact F.map_isZero (hK i hi)

/-- An additive functor sends a strictly bounded-below cochain complex to a
strictly bounded-below cochain complex with the same bound. -/
lemma mapHomologicalComplex_isStrictlyGE (F : A ⥤ B) [F.Additive]
    (K : CochainComplex A ℤ) (n : ℤ) (hK : K.IsStrictlyGE n) :
    CochainComplex.IsStrictlyGE
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) n := by
  rw [CochainComplex.isStrictlyGE_iff] at hK ⊢
  intro i hi
  exact F.map_isZero (hK i hi)

variable [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]

/-- An adjunction of exact functors descends to the corresponding derived
categories. -/
noncomputable def Adjunction.mapDerivedCategory {F : A ⥤ B} {G : B ⥤ A}
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (adj : F ⊣ G) : F.mapDerivedCategory ⊣ G.mapDerivedCategory := by
  letI : CatCommSq
      (F.mapHomologicalComplex (ComplexShape.up ℤ))
      (DerivedCategory.Q (C := A)) (DerivedCategory.Q (C := B))
      F.mapDerivedCategory :=
    ⟨F.mapDerivedCategoryFactors.symm⟩
  letI : CatCommSq
      (G.mapHomologicalComplex (ComplexShape.up ℤ))
      (DerivedCategory.Q (C := B)) (DerivedCategory.Q (C := A))
      G.mapDerivedCategory :=
    ⟨G.mapDerivedCategoryFactors.symm⟩
  exact (adj.mapHomologicalComplex (ComplexShape.up ℤ)).localization
    (DerivedCategory.Q (C := A))
    (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
    (DerivedCategory.Q (C := B))
    (HomologicalComplex.quasiIso B (ComplexShape.up ℤ))
    F.mapDerivedCategory G.mapDerivedCategory

/-- A natural transformation out of a derived category is invertible once it is invertible at the
localization of each complex, because every object is isomorphic to such an object. -/
lemma isIso_of_isIso_app_Q {D : Type*} [Category D] {F G : DerivedCategory A ⥤ D}
    (η : F ⟶ G) (h : ∀ K : CochainComplex A ℤ, IsIso (η.app (DerivedCategory.Q.obj K))) :
    IsIso η := by
  have : ∀ X, IsIso (η.app X) := fun X ↦ by
    let e := DerivedCategory.Q.objObjPreimageIso X
    have := h (DerivedCategory.Q.objPreimage X)
    have key : η.app X = F.map e.inv ≫
        η.app (DerivedCategory.Q.obj (DerivedCategory.Q.objPreimage X)) ≫ G.map e.hom := by
      rw [← η.naturality e.hom, ← Category.assoc, ← F.map_comp, e.inv_hom_id, F.map_id,
        Category.id_comp]
    rw [key]
    infer_instance
  exact NatIso.isIso_of_isIso_app η

/-- The unit of the derived adjunction of an adjunction of exact functors is invertible when the
unit of the adjunction is. -/
instance Adjunction.isIso_unit_mapDerivedCategory {F : A ⥤ B} {G : B ⥤ A}
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (adj : F ⊣ G) [IsIso adj.unit] : IsIso adj.mapDerivedCategory.unit := by
  refine isIso_of_isIso_app_Q _ fun K ↦ ?_
  have : IsIso ((adj.mapHomologicalComplex (ComplexShape.up ℤ)).unit.app K) := by
    have : ∀ i, IsIso (((adj.mapHomologicalComplex (ComplexShape.up ℤ)).unit.app K).f i) :=
      fun i ↦ (inferInstance : IsIso (adj.unit.app (K.X i)))
    exact HomologicalComplex.Hom.isIso_of_components _
  unfold Adjunction.mapDerivedCategory
  rw [Adjunction.localization_unit_app]
  infer_instance

/-- The functor on derived categories induced by an exact functor preserves
the canonical `≤ n` truncation bound. -/
lemma mapDerivedCategory_isLE (F : A ⥤ B) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (E : DerivedCategory A) (n : ℤ)
    (hE : (DerivedCategory.TStructure.t (C := A)).IsLE E n) :
    (DerivedCategory.TStructure.t (C := B)).IsLE
      (F.mapDerivedCategory.obj E) n := by
  obtain ⟨K, e, hK⟩ := hE
  exact ⟨(F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K,
    F.mapDerivedCategory.mapIso e ≪≫ F.mapDerivedCategoryFactors.app K,
    mapHomologicalComplex_isStrictlyLE F K n hK⟩

/-- The functor on derived categories induced by an exact functor preserves
the canonical `≥ n` truncation bound. -/
lemma mapDerivedCategory_isGE (F : A ⥤ B) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (E : DerivedCategory A) (n : ℤ)
    (hE : (DerivedCategory.TStructure.t (C := A)).IsGE E n) :
    (DerivedCategory.TStructure.t (C := B)).IsGE
      (F.mapDerivedCategory.obj E) n := by
  obtain ⟨K, e, hK⟩ := hE
  exact ⟨(F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K,
    F.mapDerivedCategory.mapIso e ≪≫ F.mapDerivedCategoryFactors.app K,
    mapHomologicalComplex_isStrictlyGE F K n hK⟩

/-- Exact functors preserve bounded objects in the canonical derived
t-structures. -/
lemma mapDerivedCategory_bounded (F : A ⥤ B) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (E : DerivedCategory A)
    (hE : (DerivedCategory.TStructure.t (C := A)).bounded E) :
    (DerivedCategory.TStructure.t (C := B)).bounded
      (F.mapDerivedCategory.obj E) :=
  ⟨⟨hE.1.choose, mapDerivedCategory_isGE F E hE.1.choose hE.1.choose_spec⟩,
    ⟨hE.2.choose, mapDerivedCategory_isLE F E hE.2.choose hE.2.choose_spec⟩⟩

/-- A natural isomorphism of exact functors induces a natural isomorphism of
the functors on derived categories, by the universal property of the
localization applied to `NatIso.mapHomologicalComplex`. -/
noncomputable def NatIso.mapDerivedCategory {F G : A ⥤ B} [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] (e : F ≅ G) :
    F.mapDerivedCategory ≅ G.mapDerivedCategory :=
  Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
    (F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    (G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    F.mapDerivedCategory G.mapDerivedCategory
    (Functor.isoWhiskerRight (NatIso.mapHomologicalComplex e (ComplexShape.up ℤ))
      DerivedCategory.Q)

-- The identity isomorphism is Mathlib's `Functor.mapDerivedCategoryIdIso`
-- (`Mathlib/Algebra/Homology/DerivedCategory/ExactFunctor.lean`).

/-- A factorization `F ⋙ G ≅ H` of exact functors induces the factorization of
the derived functors, in the shape of `Functor.mapHomologicalComplexCompIso`:
the composite is given as a third functor `H` so that a caller need not
elaborate `(F ⋙ G).mapDerivedCategory`, whose exactness instances
`comp_preservesFiniteLimits` does not supply by search. Mathlib's
`Functor.mapDerivedCategoryCompIso` is the special case `H = F ⋙ G`. -/
noncomputable def Functor.mapDerivedCategoryCompIsoOfIso {F : A ⥤ B} {G : B ⥤ C} {H : A ⥤ C}
    (e : F ⋙ G ≅ H)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H] :
    F.mapDerivedCategory ⋙ G.mapDerivedCategory ≅ H.mapDerivedCategory :=
  Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
    ((F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q) ⋙
      G.mapDerivedCategory)
    (H.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    (F.mapDerivedCategory ⋙ G.mapDerivedCategory) H.mapDerivedCategory
    (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (F.mapHomologicalComplex (ComplexShape.up ℤ))
        G.mapDerivedCategoryFactors ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight
        (Functor.mapHomologicalComplexCompIso e (ComplexShape.up ℤ)) DerivedCategory.Q)

/-- The degree-`n` embedding commutes with any functor `G` on derived categories that is
degreewise `F` on complexes, `DerivedCategory.Q ⋙ G ≅ F.mapHomologicalComplex _ ⋙ Q`.  This
is the argument of Mathlib's `Functor.mapDerivedCategorySingleFunctor`, whose `G` is
`F.mapDerivedCategory`, run on an arbitrary factorization, so that a contract carrying its
derived functor as data can use it. -/
noncomputable def Functor.singleFunctorIsoOfFactors (F : A ⥤ B) [F.PreservesZeroMorphisms]
    (G : DerivedCategory A ⥤ DerivedCategory B)
    (e : DerivedCategory.Q ⋙ G ≅
      F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q) (n : ℤ) :
    DerivedCategory.singleFunctor A n ⋙ G ≅ F ⋙ DerivedCategory.singleFunctor B n :=
  Functor.isoWhiskerRight (DerivedCategory.singleFunctorIsoCompQ A n) _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ e ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) n) _ ≪≫
    Functor.associator _ _ _ ≪≫
    (Functor.isoWhiskerLeft _ (DerivedCategory.singleFunctorIsoCompQ B n)).symm

/-- Two functors on derived categories that factor degreewise through naturally isomorphic
functors are isomorphic, by the universal property of the localization: the factorizations
are the `Localization.Lifting` data that `Localization.liftNatIso` needs.  This is how a
contract that carries its derived functor as data, with only a factorization
`Q ⋙ G ≅ F.mapHomologicalComplex _ ⋙ Q`, obtains identity and composition laws. -/
noncomputable def _root_.DerivedCategory.isoOfFactors {F₁ F₂ : A ⥤ B} [F₁.PreservesZeroMorphisms]
    [F₂.PreservesZeroMorphisms] {G₁ G₂ : DerivedCategory A ⥤ DerivedCategory B}
    (e₁ : DerivedCategory.Q ⋙ G₁ ≅
      F₁.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    (e₂ : DerivedCategory.Q ⋙ G₂ ≅
      F₂.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    (e : F₁ ≅ F₂) : G₁ ≅ G₂ :=
  letI : Localization.Lifting DerivedCategory.Q
    (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
    (F₁.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q) G₁ := ⟨e₁⟩
  letI : Localization.Lifting DerivedCategory.Q
    (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
    (F₂.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q) G₂ := ⟨e₂⟩
  Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
    (F₁.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    (F₂.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q) G₁ G₂
    (Functor.isoWhiskerRight (NatIso.mapHomologicalComplex e (ComplexShape.up ℤ))
      DerivedCategory.Q)

variable (A) in
/-- The identity of the derived category factors degreewise through the identity, by
`Functor.mapHomologicalComplexIdIso`; the input of `DerivedCategory.isoOfFactors` for an identity
law.  The category is explicit because nothing else determines it. -/
noncomputable def _root_.DerivedCategory.idFactors :
    DerivedCategory.Q ⋙ 𝟭 (DerivedCategory A) ≅
      (𝟭 A).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q :=
  Functor.rightUnitor _ ≪≫
    (Functor.isoWhiskerRight (Functor.mapHomologicalComplexIdIso A (ComplexShape.up ℤ))
      DerivedCategory.Q ≪≫ Functor.leftUnitor _).symm

/-- A composite of two functors that factor degreewise factors degreewise through the
composite; `(F₁ ⋙ F₂).mapHomologicalComplex` is definitionally the composite of the two, so
only associators enter.  The input of `DerivedCategory.isoOfFactors` for a composition law. -/
noncomputable def _root_.DerivedCategory.compFactors {F₁ : A ⥤ B} {F₂ : B ⥤ C}
    [F₁.PreservesZeroMorphisms] [F₂.PreservesZeroMorphisms]
    {G₁ : DerivedCategory A ⥤ DerivedCategory B}
    {G₂ : DerivedCategory B ⥤ DerivedCategory C}
    (e₁ : DerivedCategory.Q ⋙ G₁ ≅
      F₁.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    (e₂ : DerivedCategory.Q ⋙ G₂ ≅
      F₂.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q) :
    DerivedCategory.Q ⋙ (G₁ ⋙ G₂) ≅
      (F₁ ⋙ F₂).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q :=
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e₁ G₂ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ e₂ ≪≫ (Functor.associator _ _ _).symm

end CategoryTheory
