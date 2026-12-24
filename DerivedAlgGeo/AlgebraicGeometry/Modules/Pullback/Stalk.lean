/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MITNC-1.1 license, as described in the file LICENSE.md.
-/
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Category.ModuleCat.Descent
import Mathlib.Algebra.Category.ModuleCat.Presheaf.ColimitFunctor
import Mathlib.Algebra.Module.TransferInstance
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.CategoryTheory.Functor.ReflectsIso.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.Sheafify
import Mathlib.Topology.Sheaves.Skyscraper
import DerivedAlgGeo.CategoryTheory.Limits.Preserves.Reflective
import DerivedAlgGeo.Topology.Sheaves.ModuleStalkSheafification

/-!
# Module stalks and pullback

This file equips stalks of scheme-module sheaves with their canonical local-ring
module structure. These stalk functors preserve finite limits and coproducts and jointly
reflect isomorphisms.  Pullback followed by a module stalk is identified with
the source stalk followed by extension of scalars along the local-ring map.

The pullback comparison is first constructed for presheaves via a private
module-valued skyscraper adjunction, then transported through module
sheafification.  It assumes no flatness and does not assert that pullback along
an arbitrary scheme morphism is exact.

## Main definitions

`AlgebraicGeometry.Scheme.Modules.moduleStalkFunctor` bundles a sheaf stalk over the local ring.

## Main results

* `AlgebraicGeometry.Scheme.Modules.moduleStalkFunctor_preservesSmallColimits`
  preserves arbitrary small colimits; the existing coproduct theorem is its
  discrete-diagram specialization.
* `AlgebraicGeometry.Scheme.Modules.preservesFiniteLimits_of_stalkwise`
  reduces finite-limit preservation to
  module stalks.
* `AlgebraicGeometry.Scheme.Modules.presheafModulePullbackStalkIso`
  compares presheaf pullback with extension of
  scalars on stalks.
* `AlgebraicGeometry.Scheme.Modules.pullbackStalkIso`
  gives the corresponding comparison for module sheaves.
* `AlgebraicGeometry.Scheme.Modules.pullbackStalkIso_hom_app_germ_unit`
  computes it on germs: the germ of the adjunction unit applied to a section `s`
  goes to `1 ⊗ s`.
* `AlgebraicGeometry.Scheme.Modules.exists_sheaf_with_stalk`
  realizes any local-ring module as a sheaf stalk.

## Implementation notes

The realization sheaf is the sheafification of the existing module skyscraper
presheaf. The proof uses the module-stalk adjunction and its comparison with
the underlying additive stalk.

## References

The stalk and skyscraper constructions extend Mathlib's module-sheaf and
topological-sheaf APIs at the pinned revision.

## Tags

module stalk, scheme module sheaf, pullback, skyscraper
-/

namespace AlgebraicGeometry.Scheme.Modules

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry

noncomputable section

universe u v

/-- The cocone of underlying rings whose point is the local ring of `X` at
`x`, specialized from the topological module-stalk construction. -/
abbrev moduleStalkRingCocone (X : Scheme.{u}) (x : X) :
    Cocone ((OpenNhds.inclusion x).op ⋙ X.presheaf ⋙
      forget₂ CommRingCat RingCat) :=
  _root_.PresheafOfModules.stalkRingCocone X X.presheaf x

/-- Definitional specialization of `PresheafOfModules.stalkRingIsColimit` to
the scheme's structure presheaf. -/
abbrev moduleStalkRingIsColimit (X : Scheme.{u}) (x : X) :
    IsColimit (moduleStalkRingCocone X x) :=
  _root_.PresheafOfModules.stalkRingIsColimit X X.presheaf x

/-- Definitional specialization of `PresheafOfModules.commNeighborhoodStalkFunctor`,
using the scheme's local ring as its scalar ring. -/
abbrev neighborhoodModuleStalkFunctor (X : Scheme.{u}) (x : X) :
    _root_.PresheafOfModules.{u}
        ((OpenNhds.inclusion x).op ⋙ X.ringCatSheaf.obj) ⥤
      ModuleCat.{u} (X.presheaf.stalk x) :=
  _root_.PresheafOfModules.commNeighborhoodStalkFunctor X X.presheaf x

/-- The stalk of a presheaf of modules, bundled over the local ring. -/
abbrev presheafModuleStalkFunctor (X : Scheme.{u}) (x : X) :
    _root_.PresheafOfModules.{u} X.ringCatSheaf.obj ⥤
      ModuleCat.{u} (X.presheaf.stalk x) :=
  _root_.PresheafOfModules.commStalkFunctor X X.presheaf x

/-- The stalk of a sheaf of modules, bundled as a module over the local ring.

This refines the usual abelian-group-valued stalk functor with the canonical
local-ring module structure. -/
abbrev moduleStalkFunctor (X : Scheme.{u}) (x : X) :
    X.Modules ⥤ ModuleCat.{u} (X.presheaf.stalk x) :=
  _root_.PresheafOfModules.sheafStalkFunctor X X.ringCatSheaf.obj x
    (moduleStalkRingIsColimit X x) X.ringCatSheaf.property

/-- The module map on stalks induced by the unit from a presheaf of modules
to its module sheafification. -/
abbrev presheafModuleStalkToSheafificationApp
    (X : Scheme.{u}) (x : X)
    (M : _root_.PresheafOfModules.{u} X.ringCatSheaf.obj) :
    (presheafModuleStalkFunctor X x).obj M ⟶
      (moduleStalkFunctor X x).obj
        ((_root_.PresheafOfModules.sheafification
          (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj)).obj M) :=
  _root_.PresheafOfModules.stalkSheafificationApp X X.ringCatSheaf.obj x
    (moduleStalkRingIsColimit X x) X.ringCatSheaf.property M

/-- Module sheafification induces an isomorphism on every module stalk. -/
theorem presheafModuleStalkToSheafificationApp_isIso
    (X : Scheme.{u}) (x : X)
    (M : _root_.PresheafOfModules.{u} X.ringCatSheaf.obj) :
    IsIso (presheafModuleStalkToSheafificationApp X x M) :=
  _root_.PresheafOfModules.stalkSheafificationApp_isIso X X.ringCatSheaf.obj x
    (moduleStalkRingIsColimit X x) X.ringCatSheaf.property M

/-- Taking a module stalk commutes naturally with module sheafification. -/
abbrev presheafModuleStalkSheafificationIso
    (X : Scheme.{u}) (x : X) :
    presheafModuleStalkFunctor X x ≅
      _root_.PresheafOfModules.sheafification
          (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj) ⋙
        moduleStalkFunctor X x :=
  _root_.PresheafOfModules.stalkSheafificationIso X X.ringCatSheaf.obj x
    (moduleStalkRingIsColimit X x) X.ringCatSheaf.property

/-- Forgetting the local-ring action on
`AlgebraicGeometry.Scheme.Modules.moduleStalkFunctor` recovers the
usual stalk of the underlying sheaf of abelian groups. -/
def moduleStalkForgetIso (X : Scheme.{u}) (x : X) :
    moduleStalkFunctor X x ⋙
        forget₂ (ModuleCat.{u} (X.presheaf.stalk x)) AddCommGrpCat.{u} ≅
      SheafOfModules.toSheaf X.ringCatSheaf ⋙
        (TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙
          TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x) :=
  CategoryTheory.Functor.associator _ _ _

/-- Arbitrary small colimits of module sheaves are preserved by the underlying
additive sheaf stalk. The forgetful module functor reflects and preserves the
corresponding module colimits. -/
theorem moduleStalkFunctor_preservesSmallColimits
    (X : Scheme.{u}) (x : X) (J : Type u) [Category.{u} J] :
    PreservesColimitsOfShape J (moduleStalkFunctor X x) := by
  let forgetModule := forget₂ (ModuleCat.{u} (X.presheaf.stalk x)) AddCommGrpCat.{u}
  let α := 𝟙 X.ringCatSheaf.obj
  letI : PreservesColimitsOfShape J
      (PresheafOfModules.sheafification α ⋙ SheafOfModules.toSheaf X.ringCatSheaf) := by
    exact inferInstanceAs (PreservesColimitsOfShape J
      (PresheafOfModules.toPresheaf X.ringCatSheaf.obj ⋙
        presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}))
  have hF : PreservesColimitsOfShape J
      (SheafOfModules.toSheaf X.ringCatSheaf) :=
    (PresheafOfModules.sheafificationAdjunction α).preservesColimitsOfShape_of_comp_left
      (K := J) (SheafOfModules.toSheaf X.ringCatSheaf)
  let G := TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙
    TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x
  have hG : PreservesColimitsOfShape J G := inferInstance
  have hFG : PreservesColimitsOfShape J
      (SheafOfModules.toSheaf X.ringCatSheaf ⋙ G) := by
    exact @comp_preservesColimitsOfShape _ _ _ _ _ _ _ _
      (SheafOfModules.toSheaf X.ringCatSheaf) G hF hG
  letI : PreservesColimitsOfShape J
      (moduleStalkFunctor X x ⋙ forgetModule) :=
    (preservesColimitsOfShape_iff_of_natIso (moduleStalkForgetIso X x)).mpr hFG
  exact preservesColimitsOfShape_of_reflects_of_preserves
    (moduleStalkFunctor X x) forgetModule

/-- The established indexed-coproduct API is the discrete-diagram case of
general small-colimit preservation. -/
theorem moduleStalkFunctor_preservesColimitsOfShape
    (X : Scheme.{u}) (x : X) (I : Type u) :
    PreservesColimitsOfShape (Discrete I) (moduleStalkFunctor X x) :=
  moduleStalkFunctor_preservesSmallColimits X x (Discrete I)

/-- Finite colimits follow from the general small-colimit theorem after
transporting a finite indexing category to the scheme's universe. -/
theorem moduleStalkFunctor_preservesFiniteColimits
    (X : Scheme.{u}) (x : X) :
    PreservesFiniteColimits (moduleStalkFunctor X x) := by
  apply preservesFiniteColimits_of_preservesFiniteColimitsOfSize
  intro J _ _
  exact moduleStalkFunctor_preservesSmallColimits X x J

/-- Taking the stalk of a sheaf of modules preserves finite limits. -/
theorem moduleStalkFunctor_preservesFiniteLimits
    (X : Scheme.{u}) (x : X) :
    PreservesFiniteLimits (moduleStalkFunctor X x) := by
  let forgetModule :=
    forget₂ (ModuleCat.{u} (X.presheaf.stalk x)) AddCommGrpCat.{u}
  let F := SheafOfModules.toSheaf X.ringCatSheaf
  let G := TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙
    TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x
  have hF : PreservesFiniteLimits F := inferInstance
  have hG : PreservesFiniteLimits G := inferInstance
  have hFG : PreservesFiniteLimits (F ⋙ G) :=
    @comp_preservesFiniteLimits _ _ _ _ _ _ F G hF hG
  have hComposite :
      PreservesFiniteLimits (moduleStalkFunctor X x ⋙ forgetModule) :=
    @preservesFiniteLimits_of_natIso _ _ _ _ _ _
      (moduleStalkForgetIso X x).symm hFG
  letI := hComposite
  exact preservesFiniteLimits_of_reflects_of_preserves
    (moduleStalkFunctor X x) forgetModule

/-- The family of module-stalk functors over all points detects
isomorphisms of sheaves of modules. -/
theorem moduleStalkFunctors_jointlyReflectIsomorphisms (X : Scheme.{u}) :
    JointlyReflectIsomorphisms (moduleStalkFunctor X) where
  isIso {M N} f := by
    intro
    let M' : TopCat.Sheaf AddCommGrpCat.{u} X :=
      ⟨M.presheaf, M.isSheaf⟩
    let N' : TopCat.Sheaf AddCommGrpCat.{u} X :=
      ⟨N.presheaf, N.isSheaf⟩
    let g : M' ⟶ N' := { hom := f.mapPresheaf }
    haveI : IsIso g := by
      rw [TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso]
      intro x
      have : IsIso
          ((forget₂ (ModuleCat.{u} (X.presheaf.stalk x))
            AddCommGrpCat.{u}).map ((moduleStalkFunctor X x).map f)) :=
        inferInstance
      exact this
    rw [Scheme.Modules.Hom.isIso_iff_isIso_app]
    intro U
    change IsIso
      (((TopCat.Sheaf.forget AddCommGrpCat.{u} X).map g).app (op U))
    infer_instance

/-- A functor between categories of module sheaves preserves finite limits
as soon as all of its composites with module-stalk functors do. -/
theorem preservesFiniteLimits_of_stalkwise
    {X Y : Scheme.{u}} (F : Y.Modules ⥤ X.Modules)
    (hF : ∀ x : X,
      PreservesFiniteLimits (F ⋙ moduleStalkFunctor X x)) :
    PreservesFiniteLimits F where
  preservesFiniteLimits J _ _ := by
    letI (x : X) : PreservesFiniteLimits (moduleStalkFunctor X x) :=
      moduleStalkFunctor_preservesFiniteLimits X x
    letI (x : X) : PreservesFiniteLimits
        (F ⋙ moduleStalkFunctor X x) :=
      hF x
    refine { preservesLimit := fun {K} ↦
      { preserves := fun {c} hc ↦ ⟨?_⟩ } }
    exact (moduleStalkFunctors_jointlyReflectIsomorphisms X).jointlyReflectsLimit
      (fun x ↦ by
        change IsLimit ((F ⋙ moduleStalkFunctor X x).mapCone c)
        exact isLimitOfPreserves (F ⋙ moduleStalkFunctor X x) hc)

/-- The ring map on neighborhood diagrams induced by a scheme morphism at a
point. Its component over `V ∋ f(x)` is the restriction of the scheme map
from `Γ(V, 𝒪_Y)` to `Γ(f⁻¹(V), 𝒪_X)`. -/
def neighborhoodRingHom {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) :
    (OpenNhds.inclusion (f x)).op ⋙ Y.ringCatSheaf.obj ⟶
      (OpenNhds.map f.base x).op ⋙
        ((OpenNhds.inclusion x).op ⋙ X.ringCatSheaf.obj) where
  app V := (forget₂ CommRingCat RingCat).map (f.app V.unop.1)
  naturality V W g := by
    exact f.toRingCatSheafHom.hom.naturality
      ((OpenNhds.inclusion (f x)).op.map g)

/-- Pullback of modules along the induced map between the two neighborhood
ring diagrams. -/
abbrev neighborhoodModulePullback {X Y : Scheme.{u}}
    (f : X ⟶ Y) (x : X) :=
  _root_.PresheafOfModules.pullback (neighborhoodRingHom f x)

/-- The neighborhood ring map commutes with the two stalk cocones through the
scheme morphism's map on local rings. -/
lemma neighborhoodRingHom_comp_stalkCocone {X Y : Scheme.{u}}
    (f : X ⟶ Y) (x : X) (V : (OpenNhds (f x))ᵒᵖ) :
    (moduleStalkRingCocone Y (f x)).ι.app V ≫
        (forget₂ CommRingCat RingCat).map (f.stalkMap x) =
      (neighborhoodRingHom f x).app V ≫
        (moduleStalkRingCocone X x).ι.app
          ((OpenNhds.map f.base x).op.obj V) := by
  obtain ⟨⟨V, hxV⟩⟩ := V
  exact congr_arg (forget₂ CommRingCat RingCat).map
    (Scheme.Hom.germ_stalkMap f V x hxV)

/-- Objectwise comparison between the two right adjoints used to compute
pullback followed by the neighborhood colimit. -/
def constNeighborhoodPushforwardIsoApp {X Y : Scheme.{u}}
    (f : X ⟶ Y) (x : X) (N : ModuleCat.{u} (X.presheaf.stalk x)) :
    (_root_.PresheafOfModules.constFunctor (moduleStalkRingCocone X x) ⋙
      _root_.PresheafOfModules.pushforward (neighborhoodRingHom f x)).obj N ≅
    (ModuleCat.restrictScalars (f.stalkMap x).hom ⋙
      _root_.PresheafOfModules.constFunctor
        (moduleStalkRingCocone Y (f x))).obj N :=
  _root_.PresheafOfModules.isoMk
    (fun V ↦ ModuleCat.isoMk (Iso.refl _) (fun r ↦ by
      ext m
      exact congrArg (fun s : X.presheaf.stalk x ↦ s • (show N from m))
        (CategoryTheory.congr_fun
          (neighborhoodRingHom_comp_stalkCocone f x V) r)))
    (fun {V W} g ↦ by ext m; rfl)

/-- Natural comparison between constant neighborhood modules followed by
pushforward and restriction of scalars followed by constant modules. -/
def constNeighborhoodPushforwardIso {X Y : Scheme.{u}}
    (f : X ⟶ Y) (x : X) :
    _root_.PresheafOfModules.constFunctor (moduleStalkRingCocone X x) ⋙
        _root_.PresheafOfModules.pushforward (neighborhoodRingHom f x) ≅
      ModuleCat.restrictScalars (f.stalkMap x).hom ⋙
        _root_.PresheafOfModules.constFunctor
          (moduleStalkRingCocone Y (f x)) :=
  NatIso.ofComponents (constNeighborhoodPushforwardIsoApp f x)
    (fun {M N} g ↦ by ext V m; rfl)

/-- Pulling a module diagram back from neighborhoods of `f(x)` and taking its
neighborhood colimit agrees with first taking the stalk at `f(x)` and then
extending scalars along the local-ring map at `x`. -/
def neighborhoodModulePullbackStalkIso {X Y : Scheme.{u}}
    (f : X ⟶ Y) (x : X) :
    neighborhoodModulePullback f x ⋙ neighborhoodModuleStalkFunctor X x ≅
      neighborhoodModuleStalkFunctor Y (f x) ⋙
        ModuleCat.extendScalars (f.stalkMap x).hom := by
  letI : InitiallySmall.{u} (OpenNhds x) :=
    initiallySmall_of_essentiallySmall _
  letI : InitiallySmall.{u} (OpenNhds (f x)) :=
    initiallySmall_of_essentiallySmall _
  letI : CommRing (moduleStalkRingCocone X x).pt :=
    inferInstanceAs (CommRing (X.presheaf.stalk x))
  letI : CommRing (moduleStalkRingCocone Y (f x)).pt :=
    inferInstanceAs (CommRing (Y.presheaf.stalk (f x)))
  change neighborhoodModulePullback f x ⋙
      _root_.PresheafOfModules.colimitFunctor (moduleStalkRingIsColimit X x) ≅
    _root_.PresheafOfModules.colimitFunctor
        (moduleStalkRingIsColimit Y (f x)) ⋙
      ModuleCat.extendScalars (f.stalkMap x).hom
  exact Adjunction.leftAdjointCompIso
    (_root_.PresheafOfModules.pullbackPushforwardAdjunction
      (neighborhoodRingHom f x))
    (_root_.PresheafOfModules.colimitAdjunction (moduleStalkRingIsColimit X x))
    ((_root_.PresheafOfModules.colimitAdjunction
      (moduleStalkRingIsColimit Y (f x))).comp
        (ModuleCat.extendRestrictScalarsAdj (f.stalkMap x).hom))
    (constNeighborhoodPushforwardIso f x)

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- After taking a stalk, module-sheaf pullback reduces canonically to
presheaf-module pullback.  The sheafification step disappears because it
induces an isomorphism on every module stalk. -/
def pullbackStalkPresheafIso {X Y : Scheme.{u}}
    (f : X ⟶ Y) (x : X) :
    pullback f ⋙ moduleStalkFunctor X x ≅
      toPresheafOfModules Y ⋙
        _root_.PresheafOfModules.pullback f.toRingCatSheafHom.hom ⋙
          presheafModuleStalkFunctor X x :=
  CategoryTheory.Functor.isoWhiskerRight
        (SheafOfModules.pullbackIso f.toRingCatSheafHom)
        (moduleStalkFunctor X x) ≪≫
    CategoryTheory.Functor.associator _ _ _ ≪≫
    CategoryTheory.Functor.isoWhiskerLeft
      (toPresheafOfModules Y ⋙
        _root_.PresheafOfModules.pullback f.toRingCatSheafHom.hom)
      (presheafModuleStalkSheafificationIso X x).symm

/-! ### The presheaf pullback-to-stalk comparison

The implementation constructs the module-valued skyscraper presheaf at a
point, proves that it is right adjoint to the module stalk functor, and uses
uniqueness of left adjoints to identify pullback followed by a stalk with
extension of scalars along the induced local-ring map. The construction is
kept private; the resulting canonical comparison is exposed below.
-/

@[reducible] private def subsingletonModule (R M : Type u) [Ring R]
    [AddCommGroup M] [Subsingleton M] : Module R M := by
  letI : SMul R M := ⟨fun _ _ ↦ 0⟩
  letI : MulAction R M := {
    one_smul := fun _ ↦ Subsingleton.elim _ _
    mul_smul := fun _ _ _ ↦ Subsingleton.elim _ _ }
  letI : DistribMulAction R M := {
    smul_zero := fun _ ↦ Subsingleton.elim _ _
    smul_add := fun _ _ _ ↦ Subsingleton.elim _ _ }
  exact {
    add_smul := fun _ _ _ ↦ Subsingleton.elim _ _
    zero_smul := fun _ ↦ Subsingleton.elim _ _ }

private theorem terminalAddCommGrpSubsingleton :
    Subsingleton (terminal AddCommGrpCat.{u}) :=
  AddCommGrpCat.subsingleton_of_isZero
    ((isZero_zero AddCommGrpCat).of_iso
      (HasZeroObject.zeroIsoTerminal (C := AddCommGrpCat)).symm)

private def moduleSkyscraperUnderlying (X : Scheme.{u}) (x : X)
    (N : ModuleCat.{u} (X.presheaf.stalk x)) :
    (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u} := by
  classical
  exact skyscraperPresheaf x
    ((forget₂ (ModuleCat.{u} (X.presheaf.stalk x)) AddCommGrpCat.{u}).obj N)

private def moduleSkyscraperPositiveEquiv (X : Scheme.{u}) (x : X)
    (N : ModuleCat.{u} (X.presheaf.stalk x)) (U : (Opens X)ᵒᵖ)
    (hU : x ∈ U.unop) :
    ((moduleSkyscraperUnderlying X x N).obj U : Type u) ≃+ N := by
  classical
  exact (eqToIso (ite_eq_left hU)).addCommGroupIsoToAddEquiv

@[reducible] private def moduleSkyscraperModule (X : Scheme.{u}) (x : X)
    (N : ModuleCat.{u} (X.presheaf.stalk x)) (U : (Opens X)ᵒᵖ) :
    Module (X.ringCatSheaf.obj.obj U)
      ((moduleSkyscraperUnderlying X x N).obj U) := by
  classical
  by_cases hU : x ∈ U.unop
  · letI : Module (X.ringCatSheaf.obj.obj U) N :=
      Module.compHom N (X.presheaf.germ U.unop x hU).hom
    exact (moduleSkyscraperPositiveEquiv X x N U hU).module _
  · letI : Subsingleton (terminal AddCommGrpCat.{u}) :=
      terminalAddCommGrpSubsingleton
    letI : Module (X.ringCatSheaf.obj.obj U)
        (terminal AddCommGrpCat.{u}) :=
      subsingletonModule _ _
    exact (eqToIso (ite_eq_right hU)).addCommGroupIsoToAddEquiv.module _

private def moduleSkyscraperPresheaf (X : Scheme.{u}) (x : X)
    (N : ModuleCat.{u} (X.presheaf.stalk x)) : X.PresheafOfModules := by
  classical
  let G := moduleSkyscraperUnderlying X x N
  letI (U : (Opens X)ᵒᵖ) : Module (X.ringCatSheaf.obj.obj U) (G.obj U) :=
    moduleSkyscraperModule X x N U
  exact _root_.PresheafOfModules.ofPresheaf G (fun {U V} i r m ↦ by
    by_cases hV : x ∈ V.unop
    · have hU : x ∈ U.unop := i.unop.le hV
      let eU := moduleSkyscraperPositiveEquiv X x N U hU
      let eV := moduleSkyscraperPositiveEquiv X x N V hV
      letI : Module (X.ringCatSheaf.obj.obj U) N :=
        Module.compHom N (X.presheaf.germ U.unop x hU).hom
      letI : Module (X.ringCatSheaf.obj.obj V) N :=
        Module.compHom N (X.presheaf.germ V.unop x hV).hom
      have map_compat (z : G.obj U) : eV (G.map i z) = eU z := by
        have hmap : G.map i ≫
              (eqToIso (ite_eq_left hV) : G.obj V ≅
                (forget₂ (ModuleCat (X.presheaf.stalk x)) AddCommGrpCat).obj N).hom =
            (eqToIso (ite_eq_left hU) : G.obj U ≅
                (forget₂ (ModuleCat (X.presheaf.stalk x)) AddCommGrpCat).obj N).hom := by
          simp [G, moduleSkyscraperUnderlying, skyscraperPresheaf, hU, hV]
        exact CategoryTheory.congr_fun hmap z
      apply eV.injective
      calc
        eV (G.map i (r • m)) = eU (r • m) := map_compat _
        _ = r • eU m := by
          let smulActual (a : X.ringCatSheaf.obj.obj U) (z : G.obj U) : G.obj U :=
            letI : Module (X.ringCatSheaf.obj.obj U) (G.obj U) :=
              moduleSkyscraperModule X x N U
            a • z
          let smulTransfer (a : X.ringCatSheaf.obj.obj U) (z : G.obj U) : G.obj U :=
            letI : Module (X.ringCatSheaf.obj.obj U) (G.obj U) := eU.module _
            a • z
          have hmodule : moduleSkyscraperModule X x N U = eU.module _ := by
            simp [moduleSkyscraperModule, eU, hU]
          have hsmul : smulActual = smulTransfer := by
            unfold smulActual smulTransfer
            rw [hmodule]
          change eU (smulActual r m) = r • eU m
          rw [hsmul]
          simp [smulTransfer, Equiv.smul_def]
        _ = (X.ringCatSheaf.obj.map i).hom r • eU m := by
          change (X.presheaf.germ U.unop x hU).hom r • eU m =
            (X.presheaf.germ V.unop x hV).hom
              ((X.ringCatSheaf.obj.map i).hom r) • eU m
          exact congrArg (fun s : X.presheaf.stalk x ↦ s • eU m)
            (CategoryTheory.congr_fun (X.presheaf.germ_res' i x hV) r).symm
        _ = (X.ringCatSheaf.obj.map i).hom r • eV (G.map i m) := by
          rw [map_compat]
        _ = eV ((X.ringCatSheaf.obj.map i).hom r • G.map i m) := by
          let smulActual (a : X.ringCatSheaf.obj.obj V) (z : G.obj V) : G.obj V :=
            letI : Module (X.ringCatSheaf.obj.obj V) (G.obj V) :=
              moduleSkyscraperModule X x N V
            a • z
          let smulTransfer (a : X.ringCatSheaf.obj.obj V) (z : G.obj V) : G.obj V :=
            letI : Module (X.ringCatSheaf.obj.obj V) (G.obj V) := eV.module _
            a • z
          have hmodule : moduleSkyscraperModule X x N V = eV.module _ := by
            simp [moduleSkyscraperModule, eV, hV]
          have hsmul : smulActual = smulTransfer := by
            unfold smulActual smulTransfer
            rw [hmodule]
          change (X.ringCatSheaf.obj.map i).hom r • eV (G.map i m) =
            eV (smulActual ((X.ringCatSheaf.obj.map i).hom r) (G.map i m))
          rw [hsmul]
          simp [smulTransfer, Equiv.smul_def]
    · letI : Subsingleton (terminal AddCommGrpCat.{u}) :=
        terminalAddCommGrpSubsingleton
      apply (eqToIso (ite_eq_right hV) : G.obj V ≅
        terminal AddCommGrpCat).addCommGroupIsoToAddEquiv.injective
      exact Subsingleton.elim _ _)

private def moduleSkyscraperPresheafAppIso (X : Scheme.{u}) (x : X)
    (N : ModuleCat.{u} (X.presheaf.stalk x)) (U : (Opens X)ᵒᵖ)
    (hU : x ∈ U.unop) :
    (moduleSkyscraperPresheaf X x N).obj U ≅
      (ModuleCat.restrictScalars (X.presheaf.germ U.unop x hU).hom).obj N := by
  classical
  let e := moduleSkyscraperPositiveEquiv X x N U hU
  letI : Module (X.ringCatSheaf.obj.obj U) N :=
    Module.compHom N (X.presheaf.germ U.unop x hU).hom
  apply ModuleCat.isoMk
    (eqToIso (ite_eq_left hU))
  intro r
  ext m
  let smulActual (a : X.ringCatSheaf.obj.obj U)
      (z : (moduleSkyscraperUnderlying X x N).obj U) :=
    letI : Module (X.ringCatSheaf.obj.obj U)
        ((moduleSkyscraperUnderlying X x N).obj U) :=
      moduleSkyscraperModule X x N U
    a • z
  let smulTransfer (a : X.ringCatSheaf.obj.obj U)
      (z : (moduleSkyscraperUnderlying X x N).obj U) :=
    letI : Module (X.ringCatSheaf.obj.obj U)
        ((moduleSkyscraperUnderlying X x N).obj U) := e.module _
    a • z
  have hmodule : moduleSkyscraperModule X x N U = e.module _ := by
    simp [moduleSkyscraperModule, e, hU]
  have hsmul : smulActual = smulTransfer := by
    unfold smulActual smulTransfer
    rw [hmodule]
  change (X.presheaf.germ U.unop x hU).hom r • e m = e (smulActual r m)
  rw [hsmul]
  simp [smulTransfer, Equiv.smul_def]
  rfl

@[simp] private theorem moduleSkyscraperPresheafAppIso_hom_apply
    (X : Scheme.{u}) (x : X)
    (N : ModuleCat.{u} (X.presheaf.stalk x)) (U : (Opens X)ᵒᵖ)
    (hU : x ∈ U.unop) (m : (moduleSkyscraperPresheaf X x N).obj U) :
    (moduleSkyscraperPresheafAppIso X x N U hU).hom.hom m =
      moduleSkyscraperPositiveEquiv X x N U hU m := by
  rfl

@[simp] private theorem moduleSkyscraperPresheafAppIso_inv_apply
    (X : Scheme.{u}) (x : X)
    (N : ModuleCat.{u} (X.presheaf.stalk x)) (U : (Opens X)ᵒᵖ)
    (hU : x ∈ U.unop)
    (m : (ModuleCat.restrictScalars
      (X.presheaf.germ U.unop x hU).hom).obj N) :
    (moduleSkyscraperPresheafAppIso X x N U hU).inv.hom m =
      (moduleSkyscraperPositiveEquiv X x N U hU).symm m := by
  rfl

private theorem moduleSkyscraperPositiveEquiv_map
    (X : Scheme.{u}) (x : X)
    (N : ModuleCat.{u} (X.presheaf.stalk x)) {U V : (Opens X)ᵒᵖ}
    (i : U ⟶ V) (hV : x ∈ V.unop)
    (m : (moduleSkyscraperUnderlying X x N).obj U) :
    moduleSkyscraperPositiveEquiv X x N V hV
        ((moduleSkyscraperUnderlying X x N).map i m) =
      moduleSkyscraperPositiveEquiv X x N U (i.unop.le hV) m := by
  classical
  have hmap : (moduleSkyscraperUnderlying X x N).map i ≫
        (eqToIso (ite_eq_left hV) :
          (moduleSkyscraperUnderlying X x N).obj V ≅
            (forget₂ (ModuleCat (X.presheaf.stalk x)) AddCommGrpCat).obj N).hom =
      (eqToIso (ite_eq_left (i.unop.le hV)) :
          (moduleSkyscraperUnderlying X x N).obj U ≅
            (forget₂ (ModuleCat (X.presheaf.stalk x)) AddCommGrpCat).obj N).hom := by
    simp [moduleSkyscraperUnderlying, skyscraperPresheaf, hV, i.unop.le hV]
  exact CategoryTheory.congr_fun hmap m

private def moduleSkyscraperMapApp (X : Scheme.{u}) (x : X)
    {M N : ModuleCat.{u} (X.presheaf.stalk x)} (g : M ⟶ N) :
    ∀ U, (moduleSkyscraperPresheaf X x M).obj U ⟶
      (moduleSkyscraperPresheaf X x N).obj U := fun U ↦ by
  classical
  by_cases hU : x ∈ U.unop
  · exact (moduleSkyscraperPresheafAppIso X x M U hU).hom ≫
      (ModuleCat.restrictScalars
        (X.presheaf.germ U.unop x hU).hom).map g ≫
      (moduleSkyscraperPresheafAppIso X x N U hU).inv
  · exact 0

private def moduleSkyscraperUnderlyingMap (X : Scheme.{u}) (x : X)
    {M N : ModuleCat.{u} (X.presheaf.stalk x)} (g : M ⟶ N) :
    moduleSkyscraperUnderlying X x M ⟶
      moduleSkyscraperUnderlying X x N := by
  classical
  exact SkyscraperPresheafFunctor.map' x
    ((forget₂ (ModuleCat (X.presheaf.stalk x)) AddCommGrpCat).map g)

private theorem moduleSkyscraperMapApp_apply (X : Scheme.{u}) (x : X)
    {M N : ModuleCat.{u} (X.presheaf.stalk x)} (g : M ⟶ N)
    (U : (Opens X)ᵒᵖ) (m : (moduleSkyscraperPresheaf X x M).obj U) :
    moduleSkyscraperMapApp X x g U m =
      (moduleSkyscraperUnderlyingMap X x g).app U m := by
  classical
  by_cases hU : x ∈ U.unop
  · let eN := moduleSkyscraperPositiveEquiv X x N U hU
    apply eN.injective
    simp [eN, moduleSkyscraperMapApp,
      moduleSkyscraperPresheafAppIso,
      moduleSkyscraperUnderlyingMap, moduleSkyscraperPositiveEquiv,
      moduleSkyscraperPresheaf, moduleSkyscraperUnderlying, hU]
    rfl
  · letI : Subsingleton (terminal AddCommGrpCat.{u}) :=
      terminalAddCommGrpSubsingleton
    apply (eqToIso (ite_eq_right hU) :
      (moduleSkyscraperUnderlying X x N).obj U ≅
        terminal AddCommGrpCat).addCommGroupIsoToAddEquiv.injective
    exact Subsingleton.elim _ _

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
private def moduleSkyscraperMap (X : Scheme.{u}) (x : X)
    {M N : ModuleCat.{u} (X.presheaf.stalk x)} (g : M ⟶ N) :
    moduleSkyscraperPresheaf X x M ⟶
      moduleSkyscraperPresheaf X x N where
  app := moduleSkyscraperMapApp X x g
  naturality {U V} i := by
    classical
    ext m
    change moduleSkyscraperMapApp X x g V
        ((moduleSkyscraperPresheaf X x M).map i m) =
      (moduleSkyscraperPresheaf X x N).map i
        (moduleSkyscraperMapApp X x g U m)
    let g' := (forget₂ (ModuleCat (X.presheaf.stalk x)) AddCommGrpCat).map g
    have h := CategoryTheory.congr_fun
      ((SkyscraperPresheafFunctor.map' x g').naturality i) m
    rw [moduleSkyscraperMapApp_apply, moduleSkyscraperMapApp_apply]
    change (moduleSkyscraperUnderlyingMap X x g).app V
        ((moduleSkyscraperUnderlying X x M).map i m) =
      (moduleSkyscraperUnderlying X x N).map i
        ((moduleSkyscraperUnderlyingMap X x g).app U m)
    exact h

private def moduleSkyscraperPresheafFunctor (X : Scheme.{u}) (x : X) :
    ModuleCat.{u} (X.presheaf.stalk x) ⥤ X.PresheafOfModules where
  obj := moduleSkyscraperPresheaf X x
  map := moduleSkyscraperMap X x
  map_id M := by
    classical
    ext U m
    change moduleSkyscraperMapApp X x (𝟙 M) U m = m
    rw [moduleSkyscraperMapApp_apply]
    let M' := (forget₂ (ModuleCat (X.presheaf.stalk x)) AddCommGrpCat).obj M
    have h := CategoryTheory.congr_fun
      (congr_app (SkyscraperPresheafFunctor.map'_id (C := AddCommGrpCat) x) U) m
    change (moduleSkyscraperUnderlyingMap X x (𝟙 M)).app U m = m
    exact h
  map_comp {M N P} g h := by
    classical
    ext U m
    change moduleSkyscraperMapApp X x (g ≫ h) U m =
      moduleSkyscraperMapApp X x h U
        (moduleSkyscraperMapApp X x g U m)
    rw [moduleSkyscraperMapApp_apply]
    change (moduleSkyscraperUnderlyingMap X x (g ≫ h)).app U m =
      moduleSkyscraperMapApp X x h U
        (moduleSkyscraperMapApp X x g U m)
    rw [moduleSkyscraperMapApp_apply, moduleSkyscraperMapApp_apply]
    have q := CategoryTheory.congr_fun
      (congr_app (SkyscraperPresheafFunctor.map'_comp x
        ((forget₂ (ModuleCat (X.presheaf.stalk x)) AddCommGrpCat).map g)
        ((forget₂ (ModuleCat (X.presheaf.stalk x)) AddCommGrpCat).map h)) U) m
    exact q

private def neighborhoodModuleSkyscraperIso (X : Scheme.{u}) (x : X)
    (N : ModuleCat.{u} (X.presheaf.stalk x)) :
    (_root_.PresheafOfModules.pushforward₀ (OpenNhds.inclusion x)
        X.ringCatSheaf.obj).obj (moduleSkyscraperPresheaf X x N) ≅
      (_root_.PresheafOfModules.constFunctor (moduleStalkRingCocone X x)).obj N :=
  _root_.PresheafOfModules.isoMk
    (fun V ↦ moduleSkyscraperPresheafAppIso X x N
      ((OpenNhds.inclusion x).op.obj V) V.unop.2)
    (fun {V W} i ↦ by
    ext m
    change (moduleSkyscraperPresheafAppIso X x N
          ((OpenNhds.inclusion x).op.obj W) W.unop.2).hom.hom
        ((moduleSkyscraperPresheaf X x N).map
          ((OpenNhds.inclusion x).op.map i) m) =
      ((_root_.PresheafOfModules.constFunctor
          (moduleStalkRingCocone X x)).obj N).map i
        ((moduleSkyscraperPresheafAppIso X x N
          ((OpenNhds.inclusion x).op.obj V) V.unop.2).hom.hom m)
    change moduleSkyscraperPositiveEquiv X x N
          ((OpenNhds.inclusion x).op.obj W) W.unop.2
          ((moduleSkyscraperUnderlying X x N).map
            ((OpenNhds.inclusion x).op.map i) m) = _
    exact moduleSkyscraperPositiveEquiv_map X x N
      ((OpenNhds.inclusion x).op.map i) W.unop.2 m)

private def skyscraperHomToNeighborhoodHom (X : Scheme.{u}) (x : X)
    (M : X.PresheafOfModules) (N : ModuleCat.{u} (X.presheaf.stalk x))
    (φ : M ⟶ moduleSkyscraperPresheaf X x N) :
    (_root_.PresheafOfModules.pushforward₀ (OpenNhds.inclusion x)
        X.ringCatSheaf.obj).obj M ⟶
      (_root_.PresheafOfModules.constFunctor (moduleStalkRingCocone X x)).obj N :=
  (_root_.PresheafOfModules.pushforward₀ (OpenNhds.inclusion x)
    X.ringCatSheaf.obj).map φ ≫
      (neighborhoodModuleSkyscraperIso X x N).hom

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
private def neighborhoodHomToSkyscraperHom (X : Scheme.{u}) (x : X)
    (M : X.PresheafOfModules) (N : ModuleCat.{u} (X.presheaf.stalk x))
    (ψ : (_root_.PresheafOfModules.pushforward₀ (OpenNhds.inclusion x)
          X.ringCatSheaf.obj).obj M ⟶
        (_root_.PresheafOfModules.constFunctor
          (moduleStalkRingCocone X x)).obj N) :
    M ⟶ moduleSkyscraperPresheaf X x N where
  app U := by
    classical
    by_cases hU : x ∈ U.unop
    · exact (ψ ≫ (neighborhoodModuleSkyscraperIso X x N).inv).app
        (op (⟨U.unop, hU⟩ : OpenNhds x))
    · exact 0
  naturality {U V} i := by
    classical
    ext m
    by_cases hV : x ∈ V.unop
    · have hU : x ∈ U.unop := i.unop.le hV
      let j : op (⟨U.unop, hU⟩ : OpenNhds x) ⟶
          op (⟨V.unop, hV⟩ : OpenNhds x) :=
        (homOfLE i.unop.le).op
      let θ := ψ ≫ (neighborhoodModuleSkyscraperIso X x N).inv
      have hθ := CategoryTheory.congr_fun
        (θ.naturality j) m
      have hj : (OpenNhds.inclusion x).op.map j = i := Subsingleton.elim _ _
      change θ.app (op (⟨V.unop, hV⟩ : OpenNhds x))
          (M.map ((OpenNhds.inclusion x).op.map j) m) =
        (moduleSkyscraperPresheaf X x N).map
          ((OpenNhds.inclusion x).op.map j)
          (θ.app (op (⟨U.unop, hU⟩ : OpenNhds x)) m) at hθ
      rw [hj] at hθ
      simp only [dite_eq_left hU, dite_eq_left hV]
      change θ.app (op (⟨V.unop, hV⟩ : OpenNhds x)) (M.map i m) =
        (moduleSkyscraperPresheaf X x N).map i
          (θ.app (op (⟨U.unop, hU⟩ : OpenNhds x)) m)
      exact hθ
    · letI : Subsingleton (terminal AddCommGrpCat.{u}) :=
        terminalAddCommGrpSubsingleton
      apply (eqToIso (ite_eq_right hV) :
        (moduleSkyscraperUnderlying X x N).obj V ≅
          terminal AddCommGrpCat).addCommGroupIsoToAddEquiv.injective
      exact Subsingleton.elim _ _

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
private def skyscraperNeighborhoodHomEquiv (X : Scheme.{u}) (x : X)
    (M : X.PresheafOfModules) (N : ModuleCat.{u} (X.presheaf.stalk x)) :
    (M ⟶ moduleSkyscraperPresheaf X x N) ≃
      ((_root_.PresheafOfModules.pushforward₀ (OpenNhds.inclusion x)
          X.ringCatSheaf.obj).obj M ⟶
        (_root_.PresheafOfModules.constFunctor
          (moduleStalkRingCocone X x)).obj N) where
  toFun := skyscraperHomToNeighborhoodHom X x M N
  invFun := neighborhoodHomToSkyscraperHom X x M N
  left_inv φ := by
    classical
    ext U m
    by_cases hU : x ∈ U.unop
    · simp [skyscraperHomToNeighborhoodHom,
        neighborhoodHomToSkyscraperHom, hU]
      rfl
    · letI : Subsingleton (terminal AddCommGrpCat.{u}) :=
        terminalAddCommGrpSubsingleton
      apply (eqToIso (ite_eq_right hU) :
        (moduleSkyscraperUnderlying X x N).obj U ≅
          terminal AddCommGrpCat).addCommGroupIsoToAddEquiv.injective
      exact Subsingleton.elim _ _
  right_inv ψ := by
    ext V m
    obtain ⟨⟨V, hV⟩⟩ := V
    let Q : (OpenNhds x)ᵒᵖ := op ⟨V, hV⟩
    change (neighborhoodModuleSkyscraperIso X x N).hom.app Q
        ((neighborhoodHomToSkyscraperHom X x M N ψ).app (op V) m) =
      ψ.app Q m
    have happ : (neighborhoodHomToSkyscraperHom X x M N ψ).app (op V) =
        ψ.app Q ≫ (neighborhoodModuleSkyscraperIso X x N).inv.app Q := by
      dsimp only [neighborhoodHomToSkyscraperHom]
      rw [dite_eq_left hV]
      rfl
    rw [happ]
    have hc : ψ.app Q ≫
          (neighborhoodModuleSkyscraperIso X x N).inv.app Q ≫
          (neighborhoodModuleSkyscraperIso X x N).hom.app Q =
        ψ.app Q := by
      have hi : (neighborhoodModuleSkyscraperIso X x N).inv.app Q ≫
          (neighborhoodModuleSkyscraperIso X x N).hom.app Q = 𝟙 _ := by
        have hi' := (neighborhoodModuleSkyscraperIso X x N).inv_hom_id
        exact congrArg (fun k ↦ k.app Q) hi'
      calc
        ψ.app Q ≫ (neighborhoodModuleSkyscraperIso X x N).inv.app Q ≫
            (neighborhoodModuleSkyscraperIso X x N).hom.app Q =
          ψ.app Q ≫ 𝟙 _ := congrArg (fun k ↦ ψ.app Q ≫ k) hi
        _ = ψ.app Q := Category.comp_id _
    exact CategoryTheory.congr_fun hc m

private def neighborhoodModuleSkyscraperNatIso (X : Scheme.{u}) (x : X) :
    moduleSkyscraperPresheafFunctor X x ⋙
        _root_.PresheafOfModules.pushforward₀ (OpenNhds.inclusion x)
          X.ringCatSheaf.obj ≅
      _root_.PresheafOfModules.constFunctor (moduleStalkRingCocone X x) :=
  NatIso.ofComponents (neighborhoodModuleSkyscraperIso X x)
    (fun {M N} g ↦ by
      ext V m
      obtain ⟨⟨V, hV⟩⟩ := V
      change (moduleSkyscraperPresheafAppIso X x N (op V) hV).hom.hom
          (moduleSkyscraperMapApp X x g (op V) m) =
        ((ModuleCat.restrictScalars
          (X.presheaf.germ V x hV).hom).map g)
          ((moduleSkyscraperPresheafAppIso X x M (op V) hV).hom.hom m)
      simp [moduleSkyscraperMapApp, hV]
      exact (moduleSkyscraperPositiveEquiv X x N (op V) hV).apply_symm_apply _)

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
private theorem skyscraperNeighborhoodHomEquiv_naturality_left
    (X : Scheme.{u}) (x : X)
    {M M' : X.PresheafOfModules} (f : M' ⟶ M)
    {N : ModuleCat.{u} (X.presheaf.stalk x)}
    (g : M ⟶ moduleSkyscraperPresheaf X x N) :
    skyscraperNeighborhoodHomEquiv X x M' N (f ≫ g) =
      (_root_.PresheafOfModules.pushforward₀ (OpenNhds.inclusion x)
        X.ringCatSheaf.obj).map f ≫
        skyscraperNeighborhoodHomEquiv X x M N g := by
  simp [skyscraperNeighborhoodHomEquiv,
    skyscraperHomToNeighborhoodHom, CategoryTheory.Functor.map_comp, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
private theorem skyscraperNeighborhoodHomEquiv_naturality_right
    (X : Scheme.{u}) (x : X)
    {M : X.PresheafOfModules}
    {N N' : ModuleCat.{u} (X.presheaf.stalk x)}
    (f : M ⟶ moduleSkyscraperPresheaf X x N) (g : N ⟶ N') :
    skyscraperNeighborhoodHomEquiv X x M N'
        (f ≫ (moduleSkyscraperPresheafFunctor X x).map g) =
      skyscraperNeighborhoodHomEquiv X x M N f ≫
        (_root_.PresheafOfModules.constFunctor
          (moduleStalkRingCocone X x)).map g := by
  change (_root_.PresheafOfModules.pushforward₀ (OpenNhds.inclusion x)
        X.ringCatSheaf.obj).map
        (f ≫ (moduleSkyscraperPresheafFunctor X x).map g) ≫
      (neighborhoodModuleSkyscraperIso X x N').hom =
    (_root_.PresheafOfModules.pushforward₀ (OpenNhds.inclusion x)
        X.ringCatSheaf.obj).map f ≫
      (neighborhoodModuleSkyscraperIso X x N).hom ≫
        (_root_.PresheafOfModules.constFunctor
          (moduleStalkRingCocone X x)).map g
  have hn := (neighborhoodModuleSkyscraperNatIso X x).hom.naturality g
  change (_root_.PresheafOfModules.pushforward₀ (OpenNhds.inclusion x)
        X.ringCatSheaf.obj).map
          ((moduleSkyscraperPresheafFunctor X x).map g) ≫
      (neighborhoodModuleSkyscraperIso X x N').hom =
    (neighborhoodModuleSkyscraperIso X x N).hom ≫
      (_root_.PresheafOfModules.constFunctor
        (moduleStalkRingCocone X x)).map g at hn
  calc
    (_root_.PresheafOfModules.pushforward₀ (OpenNhds.inclusion x)
          X.ringCatSheaf.obj).map
          (f ≫ (moduleSkyscraperPresheafFunctor X x).map g) ≫
        (neighborhoodModuleSkyscraperIso X x N').hom =
      (_root_.PresheafOfModules.pushforward₀ (OpenNhds.inclusion x)
          X.ringCatSheaf.obj).map f ≫
        ((_root_.PresheafOfModules.pushforward₀ (OpenNhds.inclusion x)
            X.ringCatSheaf.obj).map
            ((moduleSkyscraperPresheafFunctor X x).map g) ≫
          (neighborhoodModuleSkyscraperIso X x N').hom) := by
        rw [CategoryTheory.Functor.map_comp, Category.assoc]
    _ = (_root_.PresheafOfModules.pushforward₀ (OpenNhds.inclusion x)
          X.ringCatSheaf.obj).map f ≫
        ((neighborhoodModuleSkyscraperIso X x N).hom ≫
          (_root_.PresheafOfModules.constFunctor
            (moduleStalkRingCocone X x)).map g) :=
      congrArg (fun k ↦
        (_root_.PresheafOfModules.pushforward₀ (OpenNhds.inclusion x)
          X.ringCatSheaf.obj).map f ≫ k) hn
    _ = _ := (Category.assoc _ _ _).symm

private def presheafModuleStalkSkyscraperHomEquiv (X : Scheme.{u}) (x : X)
    (M : X.PresheafOfModules) (N : ModuleCat.{u} (X.presheaf.stalk x)) :
    ((presheafModuleStalkFunctor X x).obj M ⟶ N) ≃
      (M ⟶ (moduleSkyscraperPresheafFunctor X x).obj N) := by
  letI : InitiallySmall.{u} (OpenNhds x) :=
    initiallySmall_of_essentiallySmall _
  exact ((_root_.PresheafOfModules.colimitAdjunction
    (moduleStalkRingIsColimit X x)).homEquiv
      ((_root_.PresheafOfModules.pushforward₀ (OpenNhds.inclusion x)
        X.ringCatSheaf.obj).obj M) N).trans
    (skyscraperNeighborhoodHomEquiv X x M N).symm

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
private def presheafModuleStalkSkyscraperAdjunction (X : Scheme.{u}) (x : X) :
    presheafModuleStalkFunctor X x ⊣
      moduleSkyscraperPresheafFunctor X x := by
  letI : InitiallySmall.{u} (OpenNhds x) :=
    initiallySmall_of_essentiallySmall _
  let a := _root_.PresheafOfModules.colimitAdjunction
    (moduleStalkRingIsColimit X x)
  apply Adjunction.mkOfHomEquiv
  refine {
    homEquiv := presheafModuleStalkSkyscraperHomEquiv X x
    homEquiv_naturality_left_symm := ?_
    homEquiv_naturality_right := ?_ }
  · intro M' M N f g
    change (a.homEquiv _ _).symm
        (skyscraperNeighborhoodHomEquiv X x M' N (f ≫ g)) =
      (presheafModuleStalkFunctor X x).map f ≫
        (a.homEquiv _ _).symm
          (skyscraperNeighborhoodHomEquiv X x M N g)
    rw [skyscraperNeighborhoodHomEquiv_naturality_left]
    exact a.homEquiv_naturality_left_symm _ _
  · intro M N N' f g
    change (skyscraperNeighborhoodHomEquiv X x M N').symm
        (a.homEquiv _ _ (f ≫ g)) =
      (skyscraperNeighborhoodHomEquiv X x M N).symm
          (a.homEquiv _ _ f) ≫
        (moduleSkyscraperPresheafFunctor X x).map g
    apply (skyscraperNeighborhoodHomEquiv X x M N').injective
    rw [Equiv.apply_symm_apply]
    let q := (skyscraperNeighborhoodHomEquiv X x M N).symm
      (a.homEquiv _ _ f)
    have hn := skyscraperNeighborhoodHomEquiv_naturality_right
      X x q g
    have hq : skyscraperNeighborhoodHomEquiv X x M N q =
        a.homEquiv _ _ f := Equiv.apply_symm_apply _ _
    exact (a.homEquiv_naturality_right f g).trans
      ((congrArg (fun k ↦ k ≫
        (_root_.PresheafOfModules.constFunctor
          (moduleStalkRingCocone X x)).map g) hq.symm).trans hn.symm)

private def moduleSkyscraperPushforwardIsoAppOfMem {X Y : Scheme.{u}}
    (f : X ⟶ Y) (x : X) (N : ModuleCat.{u} (X.presheaf.stalk x))
    (V : (Opens Y)ᵒᵖ) (hV : f x ∈ V.unop) :
    ((_root_.PresheafOfModules.pushforward f.toRingCatSheafHom.hom).obj
        (moduleSkyscraperPresheaf X x N)).obj V ≅
      (moduleSkyscraperPresheaf Y (f x)
        ((ModuleCat.restrictScalars (f.stalkMap x).hom).obj N)).obj V := by
  classical
  let a := (f.app V.unop).hom
  let b := (X.presheaf.germ (f ⁻¹ᵁ V.unop) x hV).hom
  let c := (Y.presheaf.germ V.unop (f x) hV).hom
  let d := (f.stalkMap x).hom
  let ba := b.comp a
  let dc := d.comp c
  have h : ba = dc := congrArg CommRingCat.Hom.hom
    (Scheme.Hom.germ_stalkMap f V.unop x hV).symm
  exact (ModuleCat.restrictScalars a).mapIso
        (moduleSkyscraperPresheafAppIso X x N
          (op (f ⁻¹ᵁ V.unop)) hV) ≪≫
      ((ModuleCat.restrictScalarsComp' a b ba rfl).app N).symm ≪≫
      (ModuleCat.restrictScalarsCongr h).app N ≪≫
      (ModuleCat.restrictScalarsComp' c d dc rfl).app N ≪≫
      (moduleSkyscraperPresheafAppIso Y (f x)
        ((ModuleCat.restrictScalars d).obj N) V hV).symm

private def moduleSkyscraperPushforwardIsoApp {X Y : Scheme.{u}}
    (f : X ⟶ Y) (x : X) (N : ModuleCat.{u} (X.presheaf.stalk x))
    (V : (Opens Y)ᵒᵖ) :
    ((_root_.PresheafOfModules.pushforward f.toRingCatSheafHom.hom).obj
        (moduleSkyscraperPresheaf X x N)).obj V ≅
      (moduleSkyscraperPresheaf Y (f x)
        ((ModuleCat.restrictScalars (f.stalkMap x).hom).obj N)).obj V := by
  classical
  by_cases hV : f x ∈ V.unop
  · exact moduleSkyscraperPushforwardIsoAppOfMem f x N V hV
  · letI : Subsingleton (terminal AddCommGrpCat.{u}) :=
      terminalAddCommGrpSubsingleton
    let L := ((_root_.PresheafOfModules.pushforward f.toRingCatSheafHom.hom).obj
      (moduleSkyscraperPresheaf X x N)).obj V
    let R := (moduleSkyscraperPresheaf Y (f x)
      ((ModuleCat.restrictScalars (f.stalkMap x).hom).obj N)).obj V
    let eL : (L : Type u) ≃+ (terminal AddCommGrpCat.{u} : Type u) :=
      (eqToIso (ite_eq_right hV) :
        (moduleSkyscraperUnderlying X x N).obj
            (op (f ⁻¹ᵁ V.unop)) ≅
          terminal AddCommGrpCat).addCommGroupIsoToAddEquiv
    let eR : (R : Type u) ≃+ (terminal AddCommGrpCat.{u} : Type u) :=
      (eqToIso (ite_eq_right hV) :
        (moduleSkyscraperUnderlying Y (f x)
          ((ModuleCat.restrictScalars (f.stalkMap x).hom).obj N)).obj V ≅
            terminal AddCommGrpCat).addCommGroupIsoToAddEquiv
    let e : (forget₂ (ModuleCat (Y.ringCatSheaf.obj.obj V)) AddCommGrpCat).obj L ≅
        (forget₂ (ModuleCat (Y.ringCatSheaf.obj.obj V)) AddCommGrpCat).obj R :=
      (eL.trans eR.symm).toAddCommGrpIso
    apply ModuleCat.isoMk e
    intro r
    ext m
    apply eR.injective
    exact Subsingleton.elim _ _

private theorem moduleSkyscraperPushforwardIsoApp_hom_apply {X Y : Scheme.{u}}
    (f : X ⟶ Y) (x : X) (N : ModuleCat.{u} (X.presheaf.stalk x))
    (V : (Opens Y)ᵒᵖ) (hV : f x ∈ V.unop)
    (m : ((_root_.PresheafOfModules.pushforward f.toRingCatSheafHom.hom).obj
      (moduleSkyscraperPresheaf X x N)).obj V) :
    moduleSkyscraperPositiveEquiv Y (f x)
        ((ModuleCat.restrictScalars (f.stalkMap x).hom).obj N) V hV
        ((moduleSkyscraperPushforwardIsoApp f x N V).hom m) =
      moduleSkyscraperPositiveEquiv X x N
        (op (f ⁻¹ᵁ V.unop)) hV m := by
  classical
  let a := (f.app V.unop).hom
  let b := (X.presheaf.germ (f ⁻¹ᵁ V.unop) x hV).hom
  let c := (Y.presheaf.germ V.unop (f x) hV).hom
  let d := (f.stalkMap x).hom
  let ba := b.comp a
  let dc := d.comp c
  have h : ba = dc := congrArg CommRingCat.Hom.hom
    (Scheme.Hom.germ_stalkMap f V.unop x hV).symm
  let eL := moduleSkyscraperPositiveEquiv X x N
    (op (f ⁻¹ᵁ V.unop)) hV
  let eR := moduleSkyscraperPositiveEquiv Y (f x)
    ((ModuleCat.restrictScalars d).obj N) V hV
  rw [show moduleSkyscraperPushforwardIsoApp f x N V =
      moduleSkyscraperPushforwardIsoAppOfMem f x N V hV by
    simp [moduleSkyscraperPushforwardIsoApp, hV]]
  change eR
      ((moduleSkyscraperPresheafAppIso Y (f x)
          ((ModuleCat.restrictScalars d).obj N) V hV).inv.hom
        ((ModuleCat.restrictScalarsComp' c d dc rfl).hom.app N
          ((ModuleCat.restrictScalarsCongr h).hom.app N
            ((ModuleCat.restrictScalarsComp' a b ba rfl).inv.app N
              ((ModuleCat.restrictScalars a).map
                (moduleSkyscraperPresheafAppIso X x N
                  (op (f ⁻¹ᵁ V.unop)) hV).hom m))))) = eL m
  simp [eL, eR]
  change eR (eR.symm (eL m)) = eL m
  exact eR.apply_symm_apply _

private def moduleSkyscraperPushforwardIsoObj {X Y : Scheme.{u}}
    (f : X ⟶ Y) (x : X) (N : ModuleCat.{u} (X.presheaf.stalk x)) :
    (_root_.PresheafOfModules.pushforward f.toRingCatSheafHom.hom).obj
        (moduleSkyscraperPresheaf X x N) ≅
      moduleSkyscraperPresheaf Y (f x)
        ((ModuleCat.restrictScalars (f.stalkMap x).hom).obj N) :=
  _root_.PresheafOfModules.isoMk (moduleSkyscraperPushforwardIsoApp f x N)
    (fun {V W} i ↦ by
      classical
      ext m
      by_cases hW : f x ∈ W.unop
      · have hV : f x ∈ V.unop := i.unop.le hW
        let NY :=
          (ModuleCat.restrictScalars (f.stalkMap x).hom).obj N
        let eW := moduleSkyscraperPositiveEquiv Y (f x) NY W hW
        let eV := moduleSkyscraperPositiveEquiv Y (f x) NY V hV
        let eXW := moduleSkyscraperPositiveEquiv X x N
          (op (f ⁻¹ᵁ W.unop)) hW
        let eXV := moduleSkyscraperPositiveEquiv X x N
          (op (f ⁻¹ᵁ V.unop)) hV
        apply eW.injective
        have hsource :
            eXW
                (((_root_.PresheafOfModules.pushforward
                    f.toRingCatSheafHom.hom).obj
                    (moduleSkyscraperPresheaf X x N)).map i m) =
              eXV m := by
          change eXW
              ((moduleSkyscraperUnderlying X x N).map
                ((Opens.map f.base).op.map i) m) = eXV m
          exact moduleSkyscraperPositiveEquiv_map X x N
            ((Opens.map f.base).op.map i) hW m
        have hVapp :
            eXV m =
              eV ((moduleSkyscraperPushforwardIsoApp f x N V).hom m) :=
          (moduleSkyscraperPushforwardIsoApp_hom_apply
            f x N V hV m).symm
        have htarget :
            eV ((moduleSkyscraperPushforwardIsoApp f x N V).hom m) =
              eW
                ((moduleSkyscraperPresheaf Y (f x) NY).map i
                  ((moduleSkyscraperPushforwardIsoApp f x N V).hom m)) :=
          (moduleSkyscraperPositiveEquiv_map Y (f x) NY i hW _).symm
        exact (moduleSkyscraperPushforwardIsoApp_hom_apply
          f x N W hW _).trans (hsource.trans (hVapp.trans htarget))
      · letI : Subsingleton (terminal AddCommGrpCat.{u}) :=
          terminalAddCommGrpSubsingleton
        apply (eqToIso (ite_eq_right hW) :
          (moduleSkyscraperUnderlying Y (f x)
            ((ModuleCat.restrictScalars (f.stalkMap x).hom).obj N)).obj W ≅
              terminal AddCommGrpCat).addCommGroupIsoToAddEquiv.injective
        exact Subsingleton.elim _ _)

private theorem moduleSkyscraperPositiveEquiv_mapApp
    (X : Scheme.{u}) (x : X)
    {M N : ModuleCat.{u} (X.presheaf.stalk x)} (g : M ⟶ N)
    (U : (Opens X)ᵒᵖ) (hU : x ∈ U.unop)
    (m : (moduleSkyscraperPresheaf X x M).obj U) :
    moduleSkyscraperPositiveEquiv X x N U hU
        (moduleSkyscraperMapApp X x g U m) =
      g (moduleSkyscraperPositiveEquiv X x M U hU m) := by
  classical
  rw [show moduleSkyscraperMapApp X x g U =
      (moduleSkyscraperPresheafAppIso X x M U hU).hom ≫
        (ModuleCat.restrictScalars
          (X.presheaf.germ U.unop x hU).hom).map g ≫
        (moduleSkyscraperPresheafAppIso X x N U hU).inv by
    simp [moduleSkyscraperMapApp, hU]]
  change moduleSkyscraperPositiveEquiv X x N U hU
      ((moduleSkyscraperPresheafAppIso X x N U hU).inv.hom
        (g ((moduleSkyscraperPresheafAppIso X x M U hU).hom.hom m))) = _
  exact (moduleSkyscraperPositiveEquiv X x N U hU).apply_symm_apply _

private def moduleSkyscraperPushforwardIso {X Y : Scheme.{u}}
    (f : X ⟶ Y) (x : X) :
    moduleSkyscraperPresheafFunctor X x ⋙
        _root_.PresheafOfModules.pushforward f.toRingCatSheafHom.hom ≅
      ModuleCat.restrictScalars (f.stalkMap x).hom ⋙
        moduleSkyscraperPresheafFunctor Y (f x) :=
  NatIso.ofComponents (moduleSkyscraperPushforwardIsoObj f x)
    (fun {M N} g ↦ by
      classical
      ext V m
      by_cases hV : f x ∈ V.unop
      · let eN := moduleSkyscraperPositiveEquiv Y (f x)
          ((ModuleCat.restrictScalars (f.stalkMap x).hom).obj N) V hV
        let eM := moduleSkyscraperPositiveEquiv Y (f x)
          ((ModuleCat.restrictScalars (f.stalkMap x).hom).obj M) V hV
        let eXN := moduleSkyscraperPositiveEquiv X x N
          (op (f ⁻¹ᵁ V.unop)) hV
        let eXM := moduleSkyscraperPositiveEquiv X x M
          (op (f ⁻¹ᵁ V.unop)) hV
        apply eN.injective
        have hleft :
            eN
                ((moduleSkyscraperPushforwardIsoApp f x N V).hom
                  (((_root_.PresheafOfModules.pushforward
                    f.toRingCatSheafHom.hom).map
                    (moduleSkyscraperMap X x g)).app V m)) =
              g (eXM m) := by
          rw [moduleSkyscraperPushforwardIsoApp_hom_apply]
          change eXN
              (moduleSkyscraperMapApp X x g
                (op (f ⁻¹ᵁ V.unop)) m) = g (eXM m)
          exact moduleSkyscraperPositiveEquiv_mapApp X x g
            (op (f ⁻¹ᵁ V.unop)) hV m
        have hright :
            eN
                (moduleSkyscraperMapApp Y (f x)
                  ((ModuleCat.restrictScalars (f.stalkMap x).hom).map g) V
                  ((moduleSkyscraperPushforwardIsoApp f x M V).hom m)) =
              g (eXM m) := by
          rw [moduleSkyscraperPositiveEquiv_mapApp]
          exact congrArg g
            (moduleSkyscraperPushforwardIsoApp_hom_apply
              f x M V hV m)
        exact hleft.trans hright.symm
      · letI : Subsingleton (terminal AddCommGrpCat.{u}) :=
          terminalAddCommGrpSubsingleton
        apply (eqToIso (ite_eq_right hV) :
          (moduleSkyscraperUnderlying Y (f x)
            ((ModuleCat.restrictScalars (f.stalkMap x).hom).obj N)).obj V ≅
              terminal AddCommGrpCat).addCommGroupIsoToAddEquiv.injective
        exact Subsingleton.elim _ _)



set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- Pulling back a presheaf of modules and then taking its stalk agrees with
first taking the stalk at the image point and extending scalars along the
induced local-ring map. -/
def presheafModulePullbackStalkIso {X Y : Scheme.{u}}
    (f : X ⟶ Y) (x : X) :
    _root_.PresheafOfModules.pullback f.toRingCatSheafHom.hom ⋙
        presheafModuleStalkFunctor X x ≅
      presheafModuleStalkFunctor Y (f x) ⋙
        ModuleCat.extendScalars (f.stalkMap x).hom :=
  Adjunction.leftAdjointCompIso
    (_root_.PresheafOfModules.pullbackPushforwardAdjunction
      f.toRingCatSheafHom.hom)
    (presheafModuleStalkSkyscraperAdjunction X x)
    ((presheafModuleStalkSkyscraperAdjunction Y (f x)).comp
      (ModuleCat.extendRestrictScalarsAdj (f.stalkMap x).hom))
    (moduleSkyscraperPushforwardIso f x)

/-- Pulling back a sheaf of modules and then taking its stalk agrees with
first taking the stalk at the image point and extending scalars along the
induced local-ring map. -/
def pullbackStalkIso {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) :
    pullback f ⋙ moduleStalkFunctor X x ≅
      moduleStalkFunctor Y (f x) ⋙
        ModuleCat.extendScalars (f.stalkMap x).hom :=
  pullbackStalkPresheafIso f x ≪≫
    CategoryTheory.Functor.isoWhiskerLeft (toPresheafOfModules Y)
      (presheafModulePullbackStalkIso f x) ≪≫
    (CategoryTheory.Functor.associator _ _ _).symm

private theorem isZero_moduleSkyscraperPresheaf_obj_of_notMem (X : Scheme.{u}) (x : X)
    (N : ModuleCat.{u} (X.presheaf.stalk x)) (U : (Opens X)ᵒᵖ) (hU : x ∉ U.unop) :
    IsZero ((moduleSkyscraperPresheaf X x N).obj U) := by
  classical
  letI : Subsingleton (terminal AddCommGrpCat.{u}) := terminalAddCommGrpSubsingleton
  let e : ((moduleSkyscraperUnderlying X x N).obj U : Type u) ≃+
      (terminal AddCommGrpCat.{u} : Type u) :=
    (eqToIso (ite_eq_right hU) : (moduleSkyscraperUnderlying X x N).obj U ≅
      terminal AddCommGrpCat).addCommGroupIsoToAddEquiv
  haveI : Subsingleton ((moduleSkyscraperUnderlying X x N).obj U : Type u) :=
    e.injective.subsingleton
  letI := moduleSkyscraperModule X x N U
  exact ModuleCat.isZero_of_subsingleton
    (ModuleCat.of (X.ringCatSheaf.obj.obj U) ((moduleSkyscraperUnderlying X x N).obj U))

/-- The module stalk at `y` of the presheaf pullback along a functor of open sets vanishes when
`y` lies in no open set of the form `F U`.

The stalk at `y` is left adjoint to the module skyscraper at `y`, so a morphism out of the stalk
corresponds to a morphism from the source presheaf into the pushforward of a skyscraper. That
pushforward has only zero sections, because every `F U` misses `y`. -/
theorem isZero_presheafModuleStalk_pullback_of_forall_notMem {X Y : Scheme.{u}}
    {F : Opens X ⥤ Opens Y}
    (φ : X.ringCatSheaf.obj ⟶ F.op ⋙ Y.ringCatSheaf.obj) (y : Y) (hy : ∀ U, y ∉ F.obj U)
    (M : _root_.PresheafOfModules.{u} X.ringCatSheaf.obj) :
    IsZero ((presheafModuleStalkFunctor Y y).obj
      ((_root_.PresheafOfModules.pullback φ).obj M)) := by
  let A := (presheafModuleStalkFunctor Y y).obj ((_root_.PresheafOfModules.pullback φ).obj M)
  let adj := (_root_.PresheafOfModules.pullbackPushforwardAdjunction φ).comp
    (presheafModuleStalkSkyscraperAdjunction Y y)
  have hzero (U : (Opens X)ᵒᵖ) : IsZero
      (((_root_.PresheafOfModules.pushforward φ).obj
        ((moduleSkyscraperPresheafFunctor Y y).obj A)).obj U) :=
    Functor.map_isZero (ModuleCat.restrictScalars (φ.app U).hom)
      (isZero_moduleSkyscraperPresheaf_obj_of_notMem Y y A (Opposite.op (F.obj U.unop))
        (hy U.unop))
  have hsub : Subsingleton (M ⟶ (moduleSkyscraperPresheafFunctor Y y ⋙
      _root_.PresheafOfModules.pushforward φ).obj A) :=
    ⟨fun a b ↦ _root_.PresheafOfModules.Hom.ext (funext fun U ↦ (hzero U).eq_of_tgt _ _)⟩
  rw [IsZero.iff_id_eq_zero]
  exact (adj.homEquiv M A).injective (Subsingleton.elim _ _)

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
private theorem skyscraperAdjunction_unit_app_apply (X : Scheme.{u}) (x : X)
    (M : X.PresheafOfModules) (U : (Opens X)ᵒᵖ) (hU : x ∈ U.unop) (m : M.obj U) :
    moduleSkyscraperPositiveEquiv X x ((presheafModuleStalkFunctor X x).obj M) U hU
        (((presheafModuleStalkSkyscraperAdjunction X x).unit.app M).app U m) =
      TopCat.Presheaf.germ M.presheaf U.unop x hU m := by
  let : InitiallySmall.{u} (OpenNhds x) := initiallySmall_of_essentiallySmall _
  change moduleSkyscraperPositiveEquiv X x _ U hU
    (((neighborhoodHomToSkyscraperHom X x M _
      (((_root_.PresheafOfModules.colimitAdjunction (moduleStalkRingIsColimit X x)).homEquiv
        _ _) (𝟙 _))).app U) m) = _
  dsimp only [neighborhoodHomToSkyscraperHom]
  rw [dite_eq_left hU]
  change moduleSkyscraperPositiveEquiv X x _ U hU
    ((moduleSkyscraperPresheafAppIso X x _ U hU).inv.hom
      ((((_root_.PresheafOfModules.colimitAdjunction (moduleStalkRingIsColimit X x)).homEquiv
        ((_root_.PresheafOfModules.pushforward₀ (OpenNhds.inclusion x) X.ringCatSheaf.obj).obj M)
          _) (𝟙 _)).app (op (⟨U.unop, hU⟩ : OpenNhds x)) m)) = _
  rw [moduleSkyscraperPresheafAppIso_inv_apply, AddEquiv.apply_symm_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- The presheaf pullback-to-stalk comparison sends the germ of the pullback unit applied to a
section `s` near `f x` to `1 ⊗ s`. The comparison is assembled from the skyscraper adjunction at
`x`, so the proof evaluates that adjunction's unit on germs. -/
theorem presheafModulePullbackStalkIso_hom_app_germ_unit {X Y : Scheme.{u}} (f : X ⟶ Y)
    (x : X) (P : Y.PresheafOfModules) (V : Y.Opens) (hV : f x ∈ V) (s : P.obj (op V)) :
    (presheafModulePullbackStalkIso f x).hom.app P
        (TopCat.Presheaf.germ
          ((_root_.PresheafOfModules.pullback f.toRingCatSheafHom.hom).obj P).presheaf
          (f ⁻¹ᵁ V) x hV
          (((_root_.PresheafOfModules.pullbackPushforwardAdjunction
            f.toRingCatSheafHom.hom).unit.app P).app (op V) s)) =
      (ModuleCat.extendRestrictScalarsAdj (f.stalkMap x).hom).unit.app
        ((presheafModuleStalkFunctor Y (f x)).obj P)
        (TopCat.Presheaf.germ P.presheaf V (f x) hV s) := by
  have h := unit_conjugateEquiv_symm
    ((presheafModuleStalkSkyscraperAdjunction Y (f x)).comp
      (ModuleCat.extendRestrictScalarsAdj (f.stalkMap x).hom))
    ((_root_.PresheafOfModules.pullbackPushforwardAdjunction f.toRingCatSheafHom.hom).comp
      (presheafModuleStalkSkyscraperAdjunction X x))
    (moduleSkyscraperPushforwardIso f x).inv P
  have h2 := congrArg (fun k => moduleSkyscraperPositiveEquiv X x _ (op (f ⁻¹ᵁ V)) hV
    ((k.app (op V)).hom s)) h
  let N := (ModuleCat.extendScalars (f.stalkMap x).hom).obj
    ((presheafModuleStalkFunctor Y (f x)).obj P)
  have hL : moduleSkyscraperPositiveEquiv X x N (op (f ⁻¹ᵁ V)) hV
      ((moduleSkyscraperPushforwardIsoApp f x N (op V)).inv.hom
        ((((presheafModuleStalkSkyscraperAdjunction Y (f x)).comp
          (ModuleCat.extendRestrictScalarsAdj (f.stalkMap x).hom)).unit.app P).app (op V) s)) =
      (ModuleCat.extendRestrictScalarsAdj (f.stalkMap x).hom).unit.app
        ((presheafModuleStalkFunctor Y (f x)).obj P)
        (TopCat.Presheaf.germ P.presheaf V (f x) hV s) := by
    rw [← moduleSkyscraperPushforwardIsoApp_hom_apply f x N (op V) hV, Iso.inv_hom_id_apply,
      Adjunction.comp_unit_app]
    change moduleSkyscraperPositiveEquiv Y (f x) _ (op V) hV
      (moduleSkyscraperMapApp Y (f x) _ (op V)
        (((presheafModuleStalkSkyscraperAdjunction Y (f x)).unit.app P).app (op V) s)) = _
    rw [moduleSkyscraperPositiveEquiv_mapApp, skyscraperAdjunction_unit_app_apply]
    rfl
  have hR : moduleSkyscraperPositiveEquiv X x
      ((presheafModuleStalkFunctor Y (f x) ⋙
        ModuleCat.extendScalars (f.stalkMap x).hom).obj P) (op (f ⁻¹ᵁ V)) hV
      (moduleSkyscraperMapApp X x ((presheafModulePullbackStalkIso f x).hom.app P)
        (op (f ⁻¹ᵁ V))
        ((((_root_.PresheafOfModules.pullbackPushforwardAdjunction
          f.toRingCatSheafHom.hom).comp (presheafModuleStalkSkyscraperAdjunction X x)).unit.app
            P).app (op V) s)) =
      (presheafModulePullbackStalkIso f x).hom.app P
        (TopCat.Presheaf.germ
          ((_root_.PresheafOfModules.pullback f.toRingCatSheafHom.hom).obj P).presheaf
          (f ⁻¹ᵁ V) x hV
          (((_root_.PresheafOfModules.pullbackPushforwardAdjunction
            f.toRingCatSheafHom.hom).unit.app P).app (op V) s)) := by
    rw [moduleSkyscraperPositiveEquiv_mapApp, Adjunction.comp_unit_app]
    change (presheafModulePullbackStalkIso f x).hom.app P
      (moduleSkyscraperPositiveEquiv X x _ (op (f ⁻¹ᵁ V)) hV
        (((presheafModuleStalkSkyscraperAdjunction X x).unit.app _).app (op (f ⁻¹ᵁ V))
          ((((_root_.PresheafOfModules.pullbackPushforwardAdjunction
            f.toRingCatSheafHom.hom).unit.app P).app (op V) s)))) = _
    exact congrArg ((presheafModulePullbackStalkIso f x).hom.app P).hom
      (skyscraperAdjunction_unit_app_apply X x _ (op (f ⁻¹ᵁ V)) hV _)
  exact hR.symm.trans (h2.symm.trans hL)

/-- A module-sheaf morphism acts on germs through its sections: the stalk functor on module
sheaves is the stalk functor of the underlying presheaf of abelian groups. -/
theorem moduleStalkFunctor_map_germ {X : Scheme.{u}} (x : X) {M N : X.Modules} (g : M ⟶ N)
    (U : X.Opens) (hx : x ∈ U) (z : Γ(M, U)) :
    (moduleStalkFunctor X x).map g (TopCat.Presheaf.germ M.presheaf U x hx z) =
      TopCat.Presheaf.germ N.presheaf U x hx (g.app U z) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx g.mapPresheaf z

/-- A presheaf-of-modules morphism acts on germs through its sections: the stalk functor on
presheaves of modules is the stalk functor of the underlying presheaf of abelian groups. -/
theorem presheafModuleStalkFunctor_map_germ {X : Scheme.{u}} (x : X)
    {M N : X.PresheafOfModules} (g : M ⟶ N) (U : X.Opens) (hx : x ∈ U) (z : M.obj (op U)) :
    (presheafModuleStalkFunctor X x).map g (TopCat.Presheaf.germ M.presheaf U x hx z) =
      TopCat.Presheaf.germ N.presheaf U x hx (g.app (op U) z) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx
    ((_root_.PresheafOfModules.toPresheaf _).map g) z

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- The comparison `pullbackStalkIso` sends the germ of the pullback unit applied to a section
`s` near `f x` to `1 ⊗ s`. Sheafification does not change stalks, so this reduces to the presheaf
statement. It is the step that computes the stalks of the tensor comparison of a pullback
(Stacks, Tag 01CD). -/
theorem pullbackStalkIso_hom_app_germ_unit {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X)
    (P : Y.Modules) (V : Y.Opens) (hV : f x ∈ V) (s : Γ(P, V)) :
    (pullbackStalkIso f x).hom.app P
        (TopCat.Presheaf.germ ((pullback f).obj P).presheaf (f ⁻¹ᵁ V) x hV
          (((pullbackPushforwardAdjunction f).unit.app P).app V s)) =
      (ModuleCat.extendRestrictScalarsAdj (f.stalkMap x).hom).unit.app
        ((moduleStalkFunctor Y (f x)).obj P)
        (TopCat.Presheaf.germ P.presheaf V (f x) hV s) := by
  let φ := f.toRingCatSheafHom
  let Q := (_root_.PresheafOfModules.pullback φ.hom).obj ((toPresheafOfModules Y).obj P)
  let u := (_root_.PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app Q
  let t := (((_root_.PresheafOfModules.pullbackPushforwardAdjunction φ.hom).unit.app
    ((toPresheafOfModules Y).obj P)).app (op V)).hom s
  have h1 : (((SheafOfModules.pullbackIso φ).hom.app P).val.app (op (f ⁻¹ᵁ V))).hom
      ((((pullbackPushforwardAdjunction f).unit.app P).val.app (op V)).hom s) =
      (u.app (op (f ⁻¹ᵁ V))).hom t :=
    congrArg (fun k => (k.val.app (op V)).hom s)
      (Adjunction.unit_leftAdjointUniq_hom_app (SheafOfModules.pullbackPushforwardAdjunction φ)
        (SheafOfModules.PullbackConstruction.adjunction φ) P)
  have h2 : (presheafModuleStalkSheafificationIso X x).inv.app Q
      (TopCat.Presheaf.germ ((toPresheafOfModules X).obj
        ((_root_.PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj Q)).presheaf
        (f ⁻¹ᵁ V) x hV ((u.app (op (f ⁻¹ᵁ V))).hom t)) =
      TopCat.Presheaf.germ Q.presheaf (f ⁻¹ᵁ V) x hV t := by
    exact (congrArg ((presheafModuleStalkSheafificationIso X x).inv.app Q).hom
      (presheafModuleStalkFunctor_map_germ x u (f ⁻¹ᵁ V) hV t).symm).trans
        (ConcreteCategory.congr_hom
          ((presheafModuleStalkSheafificationIso X x).hom_inv_id_app Q) _)
  change (presheafModulePullbackStalkIso f x).hom.app ((toPresheafOfModules Y).obj P)
    ((presheafModuleStalkSheafificationIso X x).inv.app Q
      ((moduleStalkFunctor X x).map ((SheafOfModules.pullbackIso φ).hom.app P)
        (TopCat.Presheaf.germ ((pullback f).obj P).presheaf (f ⁻¹ᵁ V) x hV
          (((pullbackPushforwardAdjunction f).unit.app P).app V s)))) = _
  refine (congrArg (fun z => (presheafModulePullbackStalkIso f x).hom.app _
    ((presheafModuleStalkSheafificationIso X x).inv.app Q z))
      (moduleStalkFunctor_map_germ x ((SheafOfModules.pullbackIso φ).hom.app P) (f ⁻¹ᵁ V) hV
        (((pullbackPushforwardAdjunction f).unit.app P).app V s))).trans ?_
  refine (congrArg (fun w => (presheafModulePullbackStalkIso f x).hom.app _
    ((presheafModuleStalkSheafificationIso X x).inv.app Q
      (TopCat.Presheaf.germ ((toPresheafOfModules X).obj
        ((_root_.PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj Q)).presheaf
        (f ⁻¹ᵁ V) x hV w))) h1).trans ?_
  refine (congrArg ((presheafModulePullbackStalkIso f x).hom.app _).hom h2).trans ?_
  exact presheafModulePullbackStalkIso_hom_app_germ_unit f x _ V hV s

private def skyscraperStalkMap (X : Scheme.{u}) (x : X)
    (N : ModuleCat.{u} (X.presheaf.stalk x)) :
    (presheafModuleStalkFunctor X x).obj (moduleSkyscraperPresheaf X x N) ⟶ N := by
  letI : InitiallySmall.{u} (OpenNhds x) := initiallySmall_of_essentiallySmall _
  exact ((_root_.PresheafOfModules.colimitAdjunction
    (moduleStalkRingIsColimit X x)).homEquiv _ _).symm
      (neighborhoodModuleSkyscraperIso X x N).hom

set_option backward.isDefEq.respectTransparency false in
private theorem skyscraperStalkMap_isIso (X : Scheme.{u}) (x : X)
    (N : ModuleCat.{u} (X.presheaf.stalk x)) :
    IsIso (skyscraperStalkMap X x N) := by
  classical
  letI : InitiallySmall.{u} (OpenNhds x) := initiallySmall_of_essentiallySmall _
  let e := skyscraperPresheafStalkOfSpecializes x
    ((forget₂ (ModuleCat (X.presheaf.stalk x)) AddCommGrpCat).obj N)
    (specializes_refl x)
  apply (isIso_iff_of_reflects_iso _
    (forget₂ (ModuleCat (X.presheaf.stalk x)) AddCommGrpCat)).mp
  have h : (forget₂ (ModuleCat (X.presheaf.stalk x)) AddCommGrpCat).map
      (skyscraperStalkMap X x N) = e.hom := by
    ext m
    obtain ⟨U, hxU, m, rfl⟩ :=
      TopCat.Presheaf.exists_germ_eq (moduleSkyscraperPresheaf X x N).presheaf m
    change skyscraperStalkMap X x N
        (TopCat.Presheaf.germ (moduleSkyscraperPresheaf X x N).presheaf U x hxU m) =
      e.hom (TopCat.Presheaf.germ (moduleSkyscraperPresheaf X x N).presheaf U x hxU m)
    exact (_root_.PresheafOfModules.colimitAdjunction_homEquiv_symm_apply
      (moduleStalkRingIsColimit X x) (neighborhoodModuleSkyscraperIso X x N).hom
      (X := op ⟨U, hxU⟩) m).trans
      (CategoryTheory.congr_fun
      (germ_skyscraperPresheafStalkOfSpecializes_hom x
        ((forget₂ (ModuleCat (X.presheaf.stalk x)) AddCommGrpCat).obj N)
        (specializes_refl x) U hxU) m).symm
  rw [h]
  infer_instance

/-- Every module over the local ring at a point is the stalk of some sheaf of
modules. The sheaf is obtained by sheafifying the existing module skyscraper
presheaf. -/
theorem exists_sheaf_with_stalk (X : Scheme.{u}) (x : X)
    (N : ModuleCat.{u} (X.presheaf.stalk x)) :
    ∃ M : X.Modules, Nonempty ((moduleStalkFunctor X x).obj M ≅ N) := by
  let P := moduleSkyscraperPresheaf X x N
  let M := (_root_.PresheafOfModules.sheafification
    (𝟙 X.ringCatSheaf.obj)).obj P
  letI := skyscraperStalkMap_isIso X x N
  exact ⟨M, ⟨((presheafModuleStalkSheafificationIso X x).app P).symm ≪≫
    asIso (skyscraperStalkMap X x N)⟩⟩

end

end AlgebraicGeometry.Scheme.Modules
