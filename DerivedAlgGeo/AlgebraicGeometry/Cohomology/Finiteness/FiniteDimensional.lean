/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MITNC-1.1 license, as described in the file LICENSE.md.
-/
import DerivedAlgGeo.AlgebraicGeometry.Modules.Affine.Equivalence
import DerivedAlgGeo.AlgebraicGeometry.Variety.Basic
import DerivedAlgGeo.AlgebraicGeometry.Modules.Coherent.Abelian.Basic
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Finite-dimensional coherent cohomology data

This file defines the output interface for the projective finiteness theorem independently of
eventual cohomological vanishing. The separation matters mathematically:

* finite-dimensionality of each `Hⁱ(X, F)` is the content of the finiteness theorem;
* a bound above which the groups vanish is separate content, supplied by a finite affine cover.

Mathlib currently exposes `Sheaf.H` only as an abelian group. For a scheme `Y` over `Spec k`,
with `k` any commutative ring, this file constructs its canonical functorial `k`-linear lift from
the central action of global functions and proves the natural comparison after forgetting
scalars. Over a base field, `LinearCohomology` records that lift on a variety, while
`FiniteDimensionalCohomology` adds exactly the still-geometric degreewise `Module.Finite`
conclusion. These are structures carrying explicit proof data, not global existence axioms.

## Main definitions

* `AlgebraicGeometry.Cohomology.coherentH`: Mathlib's abelian-group-valued degree-`i` cohomology
  functor on coherent sheaves.
* `AlgebraicGeometry.Cohomology.LinearCohomology`: a functorial base-field-linear realization of
  coherent sheaf cohomology, compared with `coherentH` after forgetting scalars.
* `AlgebraicGeometry.Cohomology.FiniteDimensionalCohomology`: a `LinearCohomology` whose groups
  are degreewise finite-dimensional.
* `AlgebraicGeometry.Cohomology.globalSectionSmul`, `globalSectionAction`: multiplication by a
  global function as an endomorphism of a sheaf of modules.
* `AlgebraicGeometry.Cohomology.baseFieldToGlobalSections`: the base ring `k` as global
  functions on a scheme over `Spec k`.
* `AlgebraicGeometry.Cohomology.varietyScalarAction`, `coherentScalarAction`: the canonical
  base-ring action on module and coherent sheaves over `Spec k`.
* `AlgebraicGeometry.Cohomology.coherentHModule`: the induced base-ring module structure on a
  cohomology group.
* `AlgebraicGeometry.Cohomology.linearCoherentH`: the canonical functorial `k`-linear
  realization, over any commutative ring `k`.
* `AlgebraicGeometry.Cohomology.canonicalLinearCohomology`: the same realization packaged as a
  `LinearCohomology` on a variety over a field.

## Main results

* `AlgebraicGeometry.Cohomology.globalSectionSmul_naturality`,
  `varietyScalarAction_naturality`, `coherentScalarAction_naturality`: the actions are central
  on morphisms.
* `AlgebraicGeometry.Cohomology.coherentH_map_smul`: every cohomology map respects the canonical
  base-ring action.
* `AlgebraicGeometry.Cohomology.linearCoherentHComparison`: forgetting scalars from
  `linearCoherentH` recovers Mathlib's derived cohomology functor.
* `AlgebraicGeometry.Cohomology.FiniteDimensionalCohomology.dimension_iso`: isomorphic coherent
  sheaves have equal cohomology dimensions.

## Implementation notes

The base-ring action uses only the ring map `k →+* Γ(Y, ⊤)` of the structure morphism, so it is
built over a commutative ring. Only the interfaces that speak of dimension, `LinearCohomology` and
`FiniteDimensionalCohomology`, fix a field and a variety.

The natural comparison in `LinearCohomology` rules out an unrelated family of vector spaces with
the desired dimensions: after forgetting scalars these are the actual `Sheaf.H` groups and maps.
The eventual-vanishing bound is added downstream by `FiniteCohomology`, so neither interface
repackages the other's data.

## References

The file cites no literature. It builds on Mathlib's `Sheaf.H` and `Sheaf.functorH`, and on
`Scheme.Modules.toSheaf`.

## Tags

sheaf cohomology, coherent sheaf, variety, finite-dimensional, base ring action
-/

universe u v w x

open CategoryTheory Opposite TopologicalSpace
open scoped AlgebraicGeometry

namespace AlgebraicGeometry.Cohomology

variable {k : Type u} [CommRing k]

/-- The existing abelian-group-valued degree-`i` cohomology functor on coherent sheaves.

The explicit `HasExt` instance is required by the current `Sheaf.H` API. -/
noncomputable def coherentH (X : Scheme.{u}) (i : ℕ) :
    Coh X ⥤ AddCommGrpCat.{u + 1} := by
  letI : HasExt.{u + 1}
      (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :=
    HasExt.standard _
  exact Coh.ι X ⋙ Scheme.Modules.toSheaf X ⋙
    Sheaf.functorH (Opens.grothendieckTopology X) i

variable {X : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- Multiplication by a global function as an endomorphism of a sheaf of modules. -/
noncomputable def globalSectionSmul (M : X.Modules)
    (r : Γ(X, (⊤ : X.Opens))) : M ⟶ M := by
  apply (SheafOfModules.fullyFaithfulForget X.ringCatSheaf).preimage
  exact
    { app := fun U ↦ ModuleCat.ofHom
        { toFun := fun m ↦
            (show X.ringCatSheaf.obj.obj U from
              X.presheaf.map
                (homOfLE (show U.unop ≤ (⊤ : X.Opens) from le_top)).op r) • m
          map_add' := by simp
          map_smul' := by
            intro s m
            simp only [RingHom.id_apply]
            rw [← mul_smul, ← mul_smul]
            apply congrArg (fun z : X.ringCatSheaf.obj.obj U ↦ z • m)
            change (_ : X.presheaf.obj U) * (show X.presheaf.obj U from s) =
              (show X.presheaf.obj U from s) * _
            exact mul_comm _ _ }
      naturality := by
        intro U V f
        ext m
        simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply,
          ModuleCat.restrictScalars.map_apply]
        let rU : X.ringCatSheaf.obj.obj U :=
          X.presheaf.map
            (homOfLE (show U.unop ≤ (⊤ : X.Opens) from le_top)).op r
        let rV : X.ringCatSheaf.obj.obj V :=
          X.presheaf.map
            (homOfLE (show V.unop ≤ (⊤ : X.Opens) from le_top)).op r
        change rV • (show M.val.obj V from M.val.map f m) =
          M.val.map f (rU • m)
        have hr : rV = X.ringCatSheaf.obj.map f rU := by
          change X.presheaf.map
              (homOfLE (show V.unop ≤ (⊤ : X.Opens) from le_top)).op r =
            X.presheaf.map f
              (X.presheaf.map
                (homOfLE (show U.unop ≤ (⊤ : X.Opens) from le_top)).op r)
          rw [← ConcreteCategory.comp_apply, ← X.presheaf.map_comp]
          congr
        rw [hr]
        exact (M.val.map_smul f rU m).symm }

/-- Evaluation of multiplication by a global function on an open set. -/
@[simp]
theorem globalSectionSmul_app (M : X.Modules) (r : Γ(X, (⊤ : X.Opens)))
    (U : X.Opens) (m : Γ(M, U)) :
    ((globalSectionSmul M r).val.app (op U)).hom m =
      (X.presheaf.map
        (homOfLE (show U ≤ (⊤ : X.Opens) from le_top)).op r) • m := by
  change (((SheafOfModules.forget X.ringCatSheaf).map
    (globalSectionSmul M r)).app (op U)).hom m = _
  simp [globalSectionSmul]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The ring action of global functions on a sheaf of modules. -/
noncomputable def globalSectionAction (M : X.Modules) :
    Γ(X, (⊤ : X.Opens)) →+* End M where
  toFun r := End.of (globalSectionSmul M r)
  map_one' := by
    apply End.ext
    change globalSectionSmul M 1 = 𝟙 M
    apply SheafOfModules.hom_ext
    change (globalSectionSmul M 1).val = 𝟙 M.val
    ext U m
    rw [globalSectionSmul_app (U := U.unop)]
    let a : X.ringCatSheaf.obj.obj U := X.presheaf.map
      (homOfLE (show U.unop ≤ (⊤ : X.Opens) from le_top)).op 1
    change a • m = m
    have ha : a = 1 := by
      change X.presheaf.map
        (homOfLE (show U.unop ≤ (⊤ : X.Opens) from le_top)).op 1 = 1
      rw [map_one]
    rw [ha]
    exact one_smul _ _
  map_mul' r s := by
    apply End.ext
    change globalSectionSmul M (r * s) = globalSectionSmul M s ≫ globalSectionSmul M r
    apply SheafOfModules.hom_ext
    change (globalSectionSmul M (r * s)).val =
      (globalSectionSmul M s).val ≫ (globalSectionSmul M r).val
    ext U m
    change ((globalSectionSmul M (r * s)).val.app U).hom m =
      ((globalSectionSmul M r).val.app U).hom
        (((globalSectionSmul M s).val.app U).hom m)
    rw [globalSectionSmul_app (U := U.unop),
      globalSectionSmul_app (U := U.unop),
      globalSectionSmul_app (U := U.unop)]
    let a : X.ringCatSheaf.obj.obj U := X.presheaf.map
      (homOfLE (show U.unop ≤ (⊤ : X.Opens) from le_top)).op r
    let b : X.ringCatSheaf.obj.obj U := X.presheaf.map
      (homOfLE (show U.unop ≤ (⊤ : X.Opens) from le_top)).op s
    let c : X.ringCatSheaf.obj.obj U := X.presheaf.map
      (homOfLE (show U.unop ≤ (⊤ : X.Opens) from le_top)).op (r * s)
    change c • m = a • (b • m)
    have hc : c = a * b := by
      change X.presheaf.map
          (homOfLE (show U.unop ≤ (⊤ : X.Opens) from le_top)).op (r * s) =
        X.presheaf.map
            (homOfLE (show U.unop ≤ (⊤ : X.Opens) from le_top)).op r *
          X.presheaf.map
            (homOfLE (show U.unop ≤ (⊤ : X.Opens) from le_top)).op s
      rw [map_mul]
    rw [hc, mul_smul]
  map_zero' := by
    apply End.ext
    change globalSectionSmul M 0 = 0
    apply SheafOfModules.hom_ext
    have hz : (0 : M ⟶ M).val = 0 := by rfl
    rw [hz]
    ext U m
    rw [PresheafOfModules.zero_app]
    rw [globalSectionSmul_app (U := U.unop)]
    let a : X.ringCatSheaf.obj.obj U := X.presheaf.map
      (homOfLE (show U.unop ≤ (⊤ : X.Opens) from le_top)).op 0
    change a • m = 0
    have ha : a = 0 := by
      change X.presheaf.map
        (homOfLE (show U.unop ≤ (⊤ : X.Opens) from le_top)).op 0 = 0
      rw [map_zero]
    rw [ha]
    exact zero_smul _ _
  map_add' r s := by
    apply End.ext
    change globalSectionSmul M (r + s) =
      globalSectionSmul M r + globalSectionSmul M s
    apply SheafOfModules.hom_ext
    change (globalSectionSmul M (r + s)).val =
      (globalSectionSmul M r).val + (globalSectionSmul M s).val
    ext U m
    rw [PresheafOfModules.add_app]
    change ((globalSectionSmul M (r + s)).val.app U).hom m =
      ((globalSectionSmul M r).val.app U).hom m +
        ((globalSectionSmul M s).val.app U).hom m
    rw [globalSectionSmul_app (U := U.unop),
      globalSectionSmul_app (U := U.unop),
      globalSectionSmul_app (U := U.unop)]
    let a : X.ringCatSheaf.obj.obj U := X.presheaf.map
      (homOfLE (show U.unop ≤ (⊤ : X.Opens) from le_top)).op r
    let b : X.ringCatSheaf.obj.obj U := X.presheaf.map
      (homOfLE (show U.unop ≤ (⊤ : X.Opens) from le_top)).op s
    let c : X.ringCatSheaf.obj.obj U := X.presheaf.map
      (homOfLE (show U.unop ≤ (⊤ : X.Opens) from le_top)).op (r + s)
    change c • m = a • m + b • m
    have hc : c = a + b := by
      change X.presheaf.map
          (homOfLE (show U.unop ≤ (⊤ : X.Opens) from le_top)).op (r + s) =
        X.presheaf.map
            (homOfLE (show U.unop ≤ (⊤ : X.Opens) from le_top)).op r +
          X.presheaf.map
            (homOfLE (show U.unop ≤ (⊤ : X.Opens) from le_top)).op s
      rw [map_add]
    rw [hc, add_smul]

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- Multiplication by a global function commutes with every morphism of module sheaves. -/
theorem globalSectionSmul_naturality {M N : X.Modules} (f : M ⟶ N)
    (r : Γ(X, (⊤ : X.Opens))) :
    globalSectionSmul M r ≫ f = f ≫ globalSectionSmul N r := by
  apply SheafOfModules.hom_ext
  change (globalSectionSmul M r).val ≫ f.val =
    f.val ≫ (globalSectionSmul N r).val
  ext U m
  change (f.val.app U).hom (((globalSectionSmul M r).val.app U).hom m) =
    ((globalSectionSmul N r).val.app U).hom ((f.val.app U).hom m)
  rw [globalSectionSmul_app (U := U.unop),
    globalSectionSmul_app (U := U.unop)]
  exact (f.val.app U).hom.map_smul _ _

/-- The structure morphism `Y ⟶ Spec k` realizes the base ring `k` as global functions on `Y`. -/
noncomputable def baseFieldToGlobalSections (Y : Scheme.{u}) [Y.Over (Spec (CommRingCat.of k))] :
    k →+* Γ(Y, (⊤ : Y.Opens)) :=
  ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
    (Y ↘ Spec (CommRingCat.of k)).appTop).hom

/-- The canonical base-ring action on a module sheaf over `Spec k`. -/
noncomputable def varietyScalarAction (Y : Scheme.{u}) [Y.Over (Spec (CommRingCat.of k))]
    (M : Y.Modules) : k →+* End M :=
  (globalSectionAction M).comp (baseFieldToGlobalSections Y)

/-- The canonical base-ring action is central on morphisms of module sheaves. -/
theorem varietyScalarAction_naturality (Y : Scheme.{u}) [Y.Over (Spec (CommRingCat.of k))]
    {M N : Y.Modules} (f : M ⟶ N) (r : k) :
    (varietyScalarAction Y M r).asHom ≫ f = f ≫ (varietyScalarAction Y N r).asHom :=
  globalSectionSmul_naturality f (baseFieldToGlobalSections Y r)

/-- The canonical base-ring action on a coherent sheaf. -/
noncomputable def coherentScalarAction (Y : Scheme.{u}) [Y.Over (Spec (CommRingCat.of k))]
    (F : Coh Y) : k →+* End F where
  toFun r := End.of (ObjectProperty.homMk
    (varietyScalarAction Y ((Coh.ι Y).obj F) r).asHom)
  map_one' := by
    apply End.ext
    apply ObjectProperty.hom_ext
    exact congrArg End.asHom (map_one (varietyScalarAction Y ((Coh.ι Y).obj F)))
  map_mul' r s := by
    apply End.ext
    apply ObjectProperty.hom_ext
    exact congrArg End.asHom (map_mul (varietyScalarAction Y ((Coh.ι Y).obj F)) r s)
  map_zero' := by
    apply End.ext
    apply ObjectProperty.hom_ext
    exact congrArg End.asHom (map_zero (varietyScalarAction Y ((Coh.ι Y).obj F)))
  map_add' r s := by
    apply End.ext
    apply ObjectProperty.hom_ext
    exact congrArg End.asHom (map_add (varietyScalarAction Y ((Coh.ι Y).obj F)) r s)

/-- The canonical base-ring action is central on coherent-sheaf morphisms. -/
theorem coherentScalarAction_naturality (Y : Scheme.{u}) [Y.Over (Spec (CommRingCat.of k))]
    {F G : Coh Y} (f : F ⟶ G) (r : k) :
    (coherentScalarAction Y F r).asHom ≫ f = f ≫ (coherentScalarAction Y G r).asHom := by
  apply ObjectProperty.hom_ext
  exact varietyScalarAction_naturality Y f.hom r

/-- An additive functor induces a ring homomorphism on endomorphism rings. -/
noncomputable def additiveMapEndRingHom {C : Type u} {D : Type v}
    [Category.{w} C] [Category.{x} D] [Preadditive C] [Preadditive D]
    (H : C ⥤ D) [H.Additive] (A : C) : End A →+* End (H.obj A) where
  __ := H.mapEnd A
  map_zero' := End.ext (H.map_zero A A)
  map_add' _ _ := End.ext H.map_add

/-- Endomorphisms of an abelian group in `AddCommGrpCat` are additive-monoid endomorphisms. -/
noncomputable def addCommGrpEndRingHom (A : AddCommGrpCat) :
    End A →+* AddMonoid.End A where
  toFun f := f.asHom.hom
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Derived coherent cohomology is additive, on any scheme. -/
noncomputable instance coherentH_additive (Y : Scheme.{u}) (i : ℕ) :
    (coherentH Y i).Additive := by
  dsimp [coherentH]
  infer_instance

variable (k) in
/-- The base-ring action induced on a derived coherent cohomology group. -/
noncomputable def coherentHScalarAction (Y : Scheme.{u}) [Y.Over (Spec (CommRingCat.of k))] (i : ℕ)
    (F : Coh Y) : k →+* AddMonoid.End ((coherentH Y i).obj F) :=
  (addCommGrpEndRingHom ((coherentH Y i).obj F)).comp
    ((additiveMapEndRingHom (coherentH Y i) F).comp
      (coherentScalarAction Y F))

variable (k) in
/-- The canonical base-ring module structure on a derived coherent cohomology group. -/
@[reducible]
noncomputable def coherentHModule (Y : Scheme.{u}) [Y.Over (Spec (CommRingCat.of k))] (i : ℕ)
    (F : Coh Y) : Module k ((coherentH Y i).obj F) :=
  Module.compHom _ (coherentHScalarAction k Y i F)

/-- Every derived coherent cohomology map respects the canonical base-ring action. -/
theorem coherentH_map_smul (Y : Scheme.{u}) [Y.Over (Spec (CommRingCat.of k))] (i : ℕ)
    {F G : Coh Y} (f : F ⟶ G) (r : k)
    (x : (coherentH Y i).obj F) :
    letI := coherentHModule k Y i F
    letI := coherentHModule k Y i G
    (coherentH Y i).map f (r • x) =
      r • (coherentH Y i).map f x := by
  let H := coherentH Y i
  have h := congrArg H.map (coherentScalarAction_naturality Y f r)
  rw [Functor.map_comp, Functor.map_comp] at h
  exact ConcreteCategory.congr_hom h x

set_option maxHeartbeats 400000 in
variable (k) in
/-- Coherent sheaf cohomology with its canonical functorial base-ring module structure. -/
noncomputable def linearCoherentH (Y : Scheme.{u}) [Y.Over (Spec (CommRingCat.of k))] (i : ℕ) :
    Coh Y ⥤ ModuleCat.{u + 1} k where
  obj F := letI := coherentHModule k Y i F
    ModuleCat.of k ((coherentH Y i).obj F)
  map {F G} f := by
    letI := coherentHModule k Y i F
    letI := coherentHModule k Y i G
    exact ModuleCat.ofHom
      { toFun := (coherentH Y i).map f
        map_add' := by simp
        map_smul' := coherentH_map_smul Y i f }
  map_id F := by
    apply (forget₂ (ModuleCat.{u + 1} k) AddCommGrpCat.{u + 1}).map_injective
    exact (coherentH Y i).map_id F
  map_comp f g := by
    apply (forget₂ (ModuleCat.{u + 1} k) AddCommGrpCat.{u + 1}).map_injective
    exact (coherentH Y i).map_comp f g

set_option maxHeartbeats 400000 in
variable (k) in
/-- Forgetting scalars from `linearCoherentH` recovers Mathlib's derived cohomology functor. -/
noncomputable def linearCoherentHComparison (Y : Scheme.{u}) [Y.Over (Spec (CommRingCat.of k))] (i : ℕ) :
    linearCoherentH k Y i ⋙ forget₂ (ModuleCat.{u + 1} k) AddCommGrpCat.{u + 1} ≅
      coherentH Y i :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _)

section Field

variable {k : Type u} [Field k]

variable (k) in
/-- A functorial base-field-linear realization of Mathlib's coherent sheaf cohomology.

The natural comparison rules out an unrelated family of vector spaces with the desired
dimensions: after forgetting scalars these are the actual `Sheaf.H` groups and maps. -/
structure LinearCohomology (X : Scheme.{u}) [X.Over (Spec (CommRingCat.of k))] [IsVariety k X] where
  /-- The base-field vector spaces `Hⁱ(X, F)`, functorial in the coherent sheaf `F`. -/
  moduleH : ℕ → Coh X ⥤ ModuleCat.{u + 1} k
  /-- Forgetting the vector-space structure recovers derived-functor sheaf cohomology. -/
  comparison : ∀ i,
    moduleH i ⋙ forget₂ (ModuleCat.{u + 1} k) AddCommGrpCat.{u + 1} ≅
      coherentH X i

variable (k) in
/-- Degreewise finite-dimensional coherent cohomology, with no eventual-vanishing claim.

This is the exact output interface for the projective finiteness theorem. A boundedness result
extends it without re-proving or repackaging the linear comparison. -/
structure FiniteDimensionalCohomology (X : Scheme.{u}) [X.Over (Spec (CommRingCat.of k))] [IsVariety k X] extends LinearCohomology k X where
  /-- Every coherent cohomology vector space is finite-dimensional. -/
  finite : ∀ (i : ℕ) (F : Coh X), Module.Finite k ((moduleH i).obj F)

/-- The canonical functorial linear realization of coherent sheaf cohomology on a variety. -/
noncomputable def canonicalLinearCohomology (Y : Scheme.{u}) [Y.Over (Spec (CommRingCat.of k))] [IsVariety k Y] :
    LinearCohomology k Y where
  moduleH := linearCoherentH k Y
  comparison := linearCoherentHComparison k Y

namespace FiniteDimensionalCohomology

variable {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))] [IsVariety k X]

/-- The dimension of degree-`i` coherent cohomology. -/
noncomputable abbrev dimension (D : FiniteDimensionalCohomology k X)
    (F : Coh X) (i : ℕ) : ℕ :=
  Module.finrank k ((D.moduleH i).obj F)

/-- Isomorphic coherent sheaves have equal cohomology dimensions in every degree. -/
theorem dimension_iso (D : FiniteDimensionalCohomology k X)
    {F G : Coh X} (e : F ≅ G) (i : ℕ) :
    D.dimension F i = D.dimension G i :=
  ((D.moduleH i).mapIso e).toLinearEquiv.finrank_eq

end FiniteDimensionalCohomology

end Field

end AlgebraicGeometry.Cohomology
