/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MITNC-1.1 license, as described in the file LICENSE.md.
-/
import DerivedAlgGeo.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.CategoryTheory.Localization.Bifunctor

/-!
# Derived bifunctors from K-flat resolutions

This file isolates the categorical core of the unbounded derived tensor product.

## Main definitions

Given a tensor bifunctor on cochain complexes, a `KFlatResolution C tensor` is a functorial
quasi-isomorphic replacement by objects for which tensoring in either variable sends
quasi-isomorphisms to isomorphisms after derived localization.

## Main results

`CategoryTheory.CochainComplex.isIso_Q_map_tensorRight_of_pointwiseReplacement` transports
inversion across one pointwise replacement. The resolution specializes this result in both slots.

## Implementation notes

Resolving both inputs makes the complex-level tensor bifunctor invert quasi-isomorphisms in both
variables. `CategoryTheory.Localization.lift₂` therefore constructs an honest bifunctor on the
unbounded derived category, together with its comparison to the underived bifunctor.

Only a bifunctor is required here, rather than a monoidal structure on complexes: associativity,
unit, and symmetry play no role in localization. Existence of K-flat resolutions is deliberately
separate. Scheme-module sheaves will supply the complex tensor and its resolutions through total
tensor, K-flat replacement, and descent.

## References

This construction uses Mathlib's derived localization and bifunctor localization.

## Tags

derived tensor, K-flat resolution, localization
-/

namespace CategoryTheory

open Limits

noncomputable section

universe v u

attribute [local instance] HasDerivedCategory.standard

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

private abbrev W : MorphismProperty (CochainComplex C ℤ) :=
  HomologicalComplex.quasiIso C (ComplexShape.up ℤ)

/-- A cochain complex is K-flat for `tensor` when tensoring with it in either variable sends
quasi-isomorphisms to isomorphisms after derived localization.

The two clauses are kept explicit because the supplied bifunctor need not carry a braiding. For
the total tensor of complexes of modules they agree by symmetry. -/
def IsKFlat (tensor : CochainComplex C ℤ ⥤ CochainComplex C ℤ ⥤ CochainComplex C ℤ)
    (K : CochainComplex C ℤ) : Prop :=
  W.IsInvertedBy (tensor.obj K ⋙ DerivedCategory.Q) ∧
    W.IsInvertedBy (tensor.flip.obj K ⋙ DerivedCategory.Q)

namespace IsKFlat

variable {tensor : CochainComplex C ℤ ⥤ CochainComplex C ℤ ⥤ CochainComplex C ℤ}
  {K : CochainComplex C ℤ} (hK : CochainComplex.IsKFlat tensor K)

include hK

/-- Left tensoring with a K-flat complex inverts quasi-isomorphisms. -/
lemma tensorLeft_inverts :
    W.IsInvertedBy (tensor.obj K ⋙ DerivedCategory.Q) :=
  hK.1

/-- Right tensoring with a K-flat complex inverts quasi-isomorphisms. -/
lemma tensorRight_inverts :
    W.IsInvertedBy (tensor.flip.obj K ⋙ DerivedCategory.Q) :=
  hK.2

end IsKFlat

namespace IsKFlat

universe w₁ w₂

section HomologyPreservingColimits

variable {J : Type w₁} [Category.{w₂} J]
  {C : Type u} [Category.{v} C] [Abelian C]
  [HasColimitsOfShape J C]
  {tensor : CochainComplex C ℤ ⥤ CochainComplex C ℤ ⥤ CochainComplex C ℤ}
  (F : J ⥤ CochainComplex C ℤ)

variable [∀ i, PreservesColimitsOfShape J
    (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) i)]
  [∀ L, PreservesColimit F (tensor.obj L)]
  [∀ L, PreservesColimit F (tensor.flip.obj L)]
  (hF : ∀ j, CochainComplex.IsKFlat tensor (F.obj j))

include hF in
/-- Homology-preserving colimits retain K-flatness when tensoring either slot
preserves this diagram's colimit. The tensor maps of a quasi-isomorphism are
pointwise quasi-isomorphisms, then remain so at the colimit. -/
theorem colimit_of_preservesHomology :
    CochainComplex.IsKFlat tensor (Limits.colimit F) := by
  constructor
  · intro L M f hf
    let α := tensor.flip.map f
    have hα (j : J) : QuasiIso ((F.whiskerLeft α).app j) := by
      rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
      change IsIso (DerivedCategory.Q.map ((tensor.obj (F.obj j)).map f))
      exact (hF j).1 f hf
    have h : QuasiIso (α.app (Limits.colimit F)) :=
      HomologicalComplex.quasiIso_app_colimit_of_preserves F α hα
    change IsIso (DerivedCategory.Q.map (α.app (Limits.colimit F)))
    rwa [DerivedCategory.isIso_Q_map_iff_quasiIso]
  · intro L M f hf
    let α := tensor.map f
    have hα (j : J) : QuasiIso ((F.whiskerLeft α).app j) := by
      rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
      change IsIso (DerivedCategory.Q.map ((tensor.flip.obj (F.obj j)).map f))
      exact (hF j).2 f hf
    have h : QuasiIso (α.app (Limits.colimit F)) :=
      HomologicalComplex.quasiIso_app_colimit_of_preserves F α hα
    change IsIso (DerivedCategory.Q.map (α.app (Limits.colimit F)))
    rwa [DerivedCategory.isIso_Q_map_iff_quasiIso]

end HomologyPreservingColimits

section ExactColimits

variable {J : Type w₁} [Category.{w₂} J]
  {C : Type u} [Category.{v} C] [Abelian C]
  [HasColimitsOfShape J C] [HasExactColimitsOfShape J C]
  {tensor : CochainComplex C ℤ ⥤ CochainComplex C ℤ ⥤ CochainComplex C ℤ}
  [∀ L, PreservesColimitsOfShape J (tensor.obj L)]
  [∀ L, PreservesColimitsOfShape J (tensor.flip.obj L)]
  (F : J ⥤ CochainComplex C ℤ)
  (hF : ∀ j, CochainComplex.IsKFlat tensor (F.obj j))

include hF in
/-- Exact colimits commute with homology, so the homology-preserving K-flat
closure applies. In an AB5 category this includes filtered diagrams once tensor
preservation is supplied in both slots. -/
theorem colimit : CochainComplex.IsKFlat tensor (Limits.colimit F) := by
  letI : ∀ i, PreservesColimitsOfShape J
      (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) i) :=
    fun _ => inferInstance
  exact colimit_of_preservesHomology F hF

end ExactColimits

end IsKFlat

/-- A pointwise replacement `q : P ⟶ M` transports right-slot tensor inversion from
`P` to `M` when tensoring by either endpoint inverts `q`. No functorial
resolution of arbitrary complexes is needed for this square. -/
theorem isIso_Q_map_tensorRight_of_pointwiseReplacement
    {tensor : CochainComplex C ℤ ⥤ CochainComplex C ℤ ⥤ CochainComplex C ℤ}
    {K L : CochainComplex C ℤ}
    (hK : W.IsInvertedBy (tensor.obj K ⋙ DerivedCategory.Q))
    (hL : W.IsInvertedBy (tensor.obj L ⋙ DerivedCategory.Q))
    (g : K ⟶ L) (hg : W g) (M P : CochainComplex C ℤ)
    (q : P ⟶ M) (hq : W q)
    (hP : W.IsInvertedBy (tensor.flip.obj P ⋙ DerivedCategory.Q)) :
    IsIso (DerivedCategory.Q.map ((tensor.map g).app M)) := by
  let a := (tensor.obj K).map q
  let b := (tensor.obj L).map q
  haveI ha : IsIso (DerivedCategory.Q.map a) := hK q hq
  haveI hb : IsIso (DerivedCategory.Q.map b) := hL q hq
  haveI ht : IsIso (DerivedCategory.Q.map ((tensor.map g).app P)) := hP g hg
  have heq : DerivedCategory.Q.map a ≫ DerivedCategory.Q.map ((tensor.map g).app M) =
      DerivedCategory.Q.map ((tensor.map g).app P) ≫ DerivedCategory.Q.map b := by
    simp only [← Functor.map_comp]
    exact congrArg (fun t => DerivedCategory.Q.map t) ((tensor.map g).naturality q)
  haveI hc : IsIso (DerivedCategory.Q.map a ≫ DerivedCategory.Q.map ((tensor.map g).app M)) := by
    rw [heq]
    exact IsIso.comp_isIso' ht hb
  exact (isIso_comp_left_iff (DerivedCategory.Q.map a) _).mp hc

/-- A functorial replacement of cochain complexes equipped with a
componentwise quasi-isomorphic comparison to the identity functor preserves
quasi-isomorphisms.

Only the comparison is used.  No K-flatness, K-projectivity, or exactness
hypothesis enters, so every functorial resolution interface in this library
can reuse the statement rather than reproving it. -/
lemma quasiIso_map_of_comparison
    {Res : CochainComplex C ℤ ⥤ CochainComplex C ℤ}
    (comparison : Res ⟶ 𝟭 (CochainComplex C ℤ))
    (hcomparison : ∀ K : CochainComplex C ℤ,
      HomologicalComplex.quasiIso C (ComplexShape.up ℤ) (comparison.app K))
    {K L : CochainComplex C ℤ} (f : K ⟶ L)
    (hf : HomologicalComplex.quasiIso C (ComplexShape.up ℤ) f) :
    HomologicalComplex.quasiIso C (ComplexShape.up ℤ) (Res.map f) := by
  have hf' : W ((𝟭 (CochainComplex C ℤ)).map f) := by
    simpa only [Functor.id_obj, Functor.id_map] using hf
  have hcomp : W (comparison.app K ≫ (𝟭 (CochainComplex C ℤ)).map f) :=
    W.comp_mem _ _ (hcomparison K) hf'
  have hcomp' : W (Res.map f ≫ comparison.app L) := by
    rw [comparison.naturality]
    exact hcomp
  exact W.of_postcomp _ _ (hcomparison L) hcomp'

end CochainComplex

/-- A functorial two-sided K-flat replacement for a complex-level tensor bifunctor. -/
structure KFlatResolution (C : Type u) [Category.{v} C] [Abelian C]
    (tensor : CochainComplex C ℤ ⥤ CochainComplex C ℤ ⥤ CochainComplex C ℤ) where
  /-- Functorial K-flat replacement. -/
  resolution : CochainComplex C ℤ ⥤ CochainComplex C ℤ
  /-- Comparison from the replacement to the original complex. -/
  comparison : resolution ⟶ 𝟭 (CochainComplex C ℤ)
  /-- Every comparison component is a quasi-isomorphism. -/
  comparison_quasiIso (K : CochainComplex C ℤ) :
    HomologicalComplex.quasiIso C (ComplexShape.up ℤ) (comparison.app K)
  /-- Every replacement is K-flat for the supplied tensor bifunctor. -/
  isKFlat (K : CochainComplex C ℤ) :
    CochainComplex.IsKFlat tensor (resolution.obj K)

namespace KFlatResolution

variable {C : Type u} [Category.{v} C] [Abelian C]
  {tensor : CochainComplex C ℤ ⥤ CochainComplex C ℤ ⥤ CochainComplex C ℤ}

private abbrev W : MorphismProperty (CochainComplex C ℤ) :=
  HomologicalComplex.quasiIso C (ComplexShape.up ℤ)

/-- The comparison component, with its identity-functor codomain normalized. -/
def comparisonApp (R : KFlatResolution C tensor) (K : CochainComplex C ℤ) :
    R.resolution.obj K ⟶ K :=
  R.comparison.app K

@[reassoc]
lemma comparisonApp_naturality (R : KFlatResolution C tensor)
    {K L : CochainComplex C ℤ} (f : K ⟶ L) :
    R.resolution.map f ≫ R.comparisonApp L = R.comparisonApp K ≫ f := by
  simpa only [comparisonApp, Functor.id_obj, Functor.id_map] using R.comparison.naturality f

/-- A K-flat replacement functor preserves quasi-isomorphisms. -/
lemma map_quasiIso (R : KFlatResolution C tensor) {K L : CochainComplex C ℤ}
    (f : K ⟶ L) (hf : W f) : W (R.resolution.map f) :=
  CochainComplex.quasiIso_map_of_comparison R.comparison R.comparison_quasiIso f hf

/-- The K-flat resolution supplies a pointwise replacement for right-slot
tensor transport; only the left-inversion clauses at the two endpoints are
needed. -/
theorem isIso_Q_map_tensorRight_of_inverts (R : KFlatResolution C tensor)
    {K L : CochainComplex C ℤ}
    (hK : W.IsInvertedBy (tensor.obj K ⋙ DerivedCategory.Q))
    (hL : W.IsInvertedBy (tensor.obj L ⋙ DerivedCategory.Q))
    (g : K ⟶ L) (hg : W g) (M : CochainComplex C ℤ) :
    IsIso (DerivedCategory.Q.map ((tensor.map g).app M)) :=
  CochainComplex.isIso_Q_map_tensorRight_of_pointwiseReplacement hK hL g hg
    M (R.resolution.obj M) (R.comparison.app M) (R.comparison_quasiIso M) (R.isKFlat M).2

/-- The flipped pointwise transport gives left-slot tensor inversion; only
the right-inversion clauses at the two endpoints are needed. -/
theorem isIso_Q_map_tensorLeft_of_inverts (R : KFlatResolution C tensor)
    {K L : CochainComplex C ℤ}
    (hK : W.IsInvertedBy (tensor.flip.obj K ⋙ DerivedCategory.Q))
    (hL : W.IsInvertedBy (tensor.flip.obj L ⋙ DerivedCategory.Q))
    (g : K ⟶ L) (hg : W g) (M : CochainComplex C ℤ) :
    IsIso (DerivedCategory.Q.map ((tensor.obj M).map g)) :=
  CochainComplex.isIso_Q_map_tensorRight_of_pointwiseReplacement
    (tensor := tensor.flip) hK hL g hg M (R.resolution.obj M)
    (R.comparison.app M) (R.comparison_quasiIso M) (R.isKFlat M).1

/-- Apply `tensor` after K-flat replacement in both inputs and then localize. -/
def resolvedTensor (R : KFlatResolution C tensor) :
    CochainComplex C ℤ ⥤ CochainComplex C ℤ ⥤ DerivedCategory C :=
  R.resolution ⋙ tensor ⋙
    (Functor.whiskeringLeft _ _ _).obj R.resolution ⋙
    (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q

@[simp]
lemma resolvedTensor_obj_obj (R : KFlatResolution C tensor)
    (K L : CochainComplex C ℤ) :
    ((R.resolvedTensor.obj K).obj L) =
      DerivedCategory.Q.obj ((tensor.obj (R.resolution.obj K)).obj (R.resolution.obj L)) :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Resolving both variables makes `tensor` invert quasi-isomorphisms in both variables. -/
lemma resolvedTensor_inverts (R : KFlatResolution C tensor) :
    MorphismProperty.IsInvertedBy₂ W W R.resolvedTensor := by
  rintro ⟨K₁, L₁⟩ ⟨K₂, L₂⟩ ⟨f, g⟩ ⟨hf, hg⟩
  have hRf := R.map_quasiIso f hf
  have hRg := R.map_quasiIso g hg
  haveI h₁ : IsIso (DerivedCategory.Q.map
      ((tensor.map (R.resolution.map f)).app (R.resolution.obj L₁))) := by
    change IsIso (DerivedCategory.Q.map
      ((tensor.flip.obj (R.resolution.obj L₁)).map (R.resolution.map f)))
    exact (R.isKFlat L₁).tensorRight_inverts _ hRf
  haveI h₂ : IsIso (DerivedCategory.Q.map
      ((tensor.obj (R.resolution.obj K₂)).map (R.resolution.map g))) :=
    (R.isKFlat K₂).tensorLeft_inverts _ hRg
  change IsIso
    (DerivedCategory.Q.map
        ((tensor.map (R.resolution.map f)).app (R.resolution.obj L₁)) ≫
      DerivedCategory.Q.map
        ((tensor.obj (R.resolution.obj K₂)).map (R.resolution.map g)))
  infer_instance

/-- The unbounded derived bifunctor constructed by resolving both inputs and descending through
quasi-isomorphism localization. -/
def derivedTensor (R : KFlatResolution C tensor) :
    DerivedCategory C ⥤ DerivedCategory C ⥤ DerivedCategory C :=
  Localization.lift₂ R.resolvedTensor R.resolvedTensor_inverts
    DerivedCategory.Q DerivedCategory.Q

/-- Pulling the derived bifunctor back to complexes recovers resolved tensor. -/
def derivedTensorFactors (R : KFlatResolution C tensor) :
    (((Functor.whiskeringLeft₂ (DerivedCategory C)).obj DerivedCategory.Q).obj
        DerivedCategory.Q).obj R.derivedTensor ≅ R.resolvedTensor := by
  change
    (((Functor.whiskeringLeft₂ (DerivedCategory C)).obj DerivedCategory.Q).obj
        DerivedCategory.Q).obj
        (Localization.lift₂ R.resolvedTensor R.resolvedTensor_inverts
          DerivedCategory.Q DerivedCategory.Q) ≅ R.resolvedTensor
  exact Localization.Lifting₂.iso DerivedCategory.Q DerivedCategory.Q W W
    R.resolvedTensor
    (Localization.lift₂ R.resolvedTensor R.resolvedTensor_inverts
      DerivedCategory.Q DerivedCategory.Q)

/-- The natural comparison from resolved tensor to the original bifunctor followed by derived
localization. -/
def resolvedTensorComparison (R : KFlatResolution C tensor) :
    R.resolvedTensor ⟶
      tensor ⋙ (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q where
  app K :=
    { app := fun L ↦ DerivedCategory.Q.map
        ((tensor.map (R.comparisonApp K)).app (R.resolution.obj L) ≫
          (tensor.obj K).map (R.comparisonApp L))
      naturality := fun {L M} f ↦ by
        change DerivedCategory.Q.map
              ((tensor.obj (R.resolution.obj K)).map (R.resolution.map f)) ≫
            DerivedCategory.Q.map
              ((tensor.map (R.comparisonApp K)).app (R.resolution.obj M) ≫
                (tensor.obj K).map (R.comparisonApp M)) =
          DerivedCategory.Q.map
              ((tensor.map (R.comparisonApp K)).app (R.resolution.obj L) ≫
                (tensor.obj K).map (R.comparisonApp L)) ≫
            DerivedCategory.Q.map ((tensor.obj K).map f)
        rw [← Functor.map_comp, ← Functor.map_comp]
        congr 1
        simp only [Category.assoc, NatTrans.naturality_assoc, ← Functor.map_comp]
        rw [R.comparisonApp_naturality] }
  naturality {K L} f := by
    ext M
    change DerivedCategory.Q.map
          ((tensor.map (R.resolution.map f)).app (R.resolution.obj M)) ≫
        DerivedCategory.Q.map
          ((tensor.map (R.comparisonApp L)).app (R.resolution.obj M) ≫
            (tensor.obj L).map (R.comparisonApp M)) =
      DerivedCategory.Q.map
          ((tensor.map (R.comparisonApp K)).app (R.resolution.obj M) ≫
            (tensor.obj K).map (R.comparisonApp M)) ≫
        DerivedCategory.Q.map ((tensor.map f).app M)
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    rw [← Category.assoc, ← NatTrans.comp_app, ← Functor.map_comp,
      R.comparisonApp_naturality]
    simp only [Functor.map_comp, NatTrans.comp_app]
    simp only [Category.assoc]
    rw [(tensor.map f).naturality]

/-- Comparison from the derived bifunctor evaluated on localized complexes to the original
bifunctor followed by localization. -/
def derivedTensorCounit (R : KFlatResolution C tensor) :
    (((Functor.whiskeringLeft₂ (DerivedCategory C)).obj DerivedCategory.Q).obj
        DerivedCategory.Q).obj R.derivedTensor ⟶
      tensor ⋙ (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q :=
  R.derivedTensorFactors.hom ≫ R.resolvedTensorComparison

end KFlatResolution

end

end CategoryTheory
