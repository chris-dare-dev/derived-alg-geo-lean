/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MITNC-1.1 license, as described in the file LICENSE.md.
-/
import DerivedAlgGeo.CategoryTheory.Sites.SheafCohomology.Cech.ComplexNaturality
import DerivedAlgGeo.AlgebraicGeometry.Cohomology.Finiteness.FiniteDimensional

/-!
# The base-ring-linear form of the Čech comparison

The Čech comparison `cechComparisonAddEquiv` is valued in `AddCommGrpCat`, and the interface a
finiteness theorem has to discharge is not: `Module.Finite k` needs the `k`-module structure that
`coherentScalarAction` supplies. This file makes the comparison `k`-linear, for a scheme over
`Spec k` and `k` any commutative ring.

## Main definitions

* `AlgebraicGeometry.Cohomology.cechCohomologyFunctor` is Čech cohomology of an abelian sheaf
  for a fixed cover, as an additive functor.
* `AlgebraicGeometry.Cohomology.cechScalarAction` and
  `AlgebraicGeometry.Cohomology.cechCohomologyModule` give the base-ring action on Čech
  cohomology of a module sheaf over `Spec k`.
* `AlgebraicGeometry.Cohomology.cechComparisonLinearEquiv` is the Čech comparison as a
  `k`-linear equivalence onto `linearCoherentH`.

## Main results

* `AlgebraicGeometry.Cohomology.cechComparisonAddEquiv_smul` and
  `AlgebraicGeometry.Cohomology.cechComparisonAddEquiv_coherentSmul` show that the comparison
  commutes with the scalar actions.
* `AlgebraicGeometry.Cohomology.module_finite_linearCoherentH_of_cech` transfers
  `Module.Finite` from Čech cohomology to `linearCoherentH`.

## Implementation notes

The `k`-action on a cohomology group is not extra data. For `r : k`, multiplication by `r` is an
endomorphism of the sheaf -- `varietyScalarAction`, built from the central action of global
functions through the structure morphism to `Spec k` -- and the action on cohomology is the map
that endomorphism induces. So both sides of the Čech comparison carry an action for the same
reason, and `k`-linearity of the comparison is exactly the statement that it commutes with the
maps induced by an endomorphism, which is `cechComparisonAddEquiv_naturality`.

## References

This builds on `cechComparisonAddEquiv` and `cechComparisonAddEquiv_naturality` and on the
scalar action `varietyScalarAction`.

## Tags

Čech cohomology, coherent sheaf, linear equivalence, finite-dimensional
-/

universe h u

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits TopologicalSpace Opposite

namespace AlgebraicGeometry.Cohomology

variable {k : Type u} [CommRing k]

/-- Čech cohomology of an abelian sheaf on a space, as a functor.

The comparison is stated against `cechCohomology`, which is an abbreviation for the same
homology group; naming the functor is what lets an endomorphism of the sheaf act. -/
noncomputable def cechCohomologyFunctor {X : TopCat.{u}} {ind : Type u}
    (U : ind → Opens X) (n : ℕ) :
    Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} ⥤ AddCommGrpCat.{u} :=
  sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} ⋙
    CategoryTheory.cechComplexFunctor U ⋙
      HomologicalComplex.homologyFunctor AddCommGrpCat.{u} (ComplexShape.up ℕ) n

noncomputable instance cechCohomologyFunctor_additive {X : TopCat.{u}} {ind : Type u}
    (U : ind → Opens X) (n : ℕ) : (cechCohomologyFunctor U n).Additive := by
  letI : (CategoryTheory.cechComplexFunctor (A := AddCommGrpCat.{u}) U).Additive :=
    CategoryTheory.Sheaf.cechComplexFunctor_additive U
  dsimp only [cechCohomologyFunctor]
  infer_instance

variable (k) in
/-- The base-ring action on the Čech cohomology of a module sheaf over `Spec k`.

It is the action of `varietyScalarAction` pushed through two additive functors: the forgetful
functor to abelian sheaves, and Čech cohomology. -/
noncomputable def cechScalarAction (Y : Scheme.{u}) [Y.Over (Spec (CommRingCat.of k))] (M : Y.Modules)
    {ind : Type u} (U : ind → Opens Y) (n : ℕ) :
    k →+* AddMonoid.End
      ((cechCohomologyFunctor U n).obj ((Scheme.Modules.toSheaf Y).obj M)) :=
  (addCommGrpEndRingHom _).comp
    (((additiveMapEndRingHom (cechCohomologyFunctor U n)
        ((Scheme.Modules.toSheaf Y).obj M)).comp
      (additiveMapEndRingHom (Scheme.Modules.toSheaf Y) M)).comp
        (varietyScalarAction Y M))

variable (k) in
/-- The base-ring module structure on Čech cohomology. -/
@[reducible]
noncomputable def cechCohomologyModule (Y : Scheme.{u}) [Y.Over (Spec (CommRingCat.of k))] (M : Y.Modules)
    {ind : Type u} (U : ind → Opens Y) (n : ℕ) :
    Module k ((cechCohomologyFunctor U n).obj ((Scheme.Modules.toSheaf Y).obj M)) :=
  Module.compHom _ (cechScalarAction k Y M U n)

/-- Scalar multiplication on Čech cohomology is the map induced by multiplication on the
sheaf. -/
lemma cechScalarAction_apply (Y : Scheme.{u}) [Y.Over (Spec (CommRingCat.of k))] (M : Y.Modules)
    {ind : Type u} (U : ind → Opens Y) (n : ℕ) (r : k)
    (x : (cechCohomologyFunctor U n).obj ((Scheme.Modules.toSheaf Y).obj M)) :
    cechScalarAction k Y M U n r x =
      ((cechCohomologyFunctor U n).map
        ((Scheme.Modules.toSheaf Y).map (varietyScalarAction Y M r).asHom)).hom x :=
  rfl

/-- **The Čech-to-derived comparison is `k`-linear.**

The scalar action on both sides is induced by one endomorphism of the sheaf, so this is the
naturality square of `cechComparisonAddEquiv` at multiplication by `r`, with the canonical
lift of that endomorphism to the chosen resolution. -/
theorem cechComparisonAddEquiv_smul (Y : Scheme.{u}) [Y.Over (Spec (CommRingCat.of k))] (M : Y.Modules)
    {ind : Type u} (U : ind → Opens Y)
    (I : InjectiveResolution ((Scheme.Modules.toSheaf Y).obj M))
    (hExt : HasExt.{h} (TopCat.Sheaf AddCommGrpCat.{u} Y))
    (hcover : @IsCechAcyclicCover (Opens Y) _
      (Opens.grothendieckTopology Y) _ hExt ind _ U
      ((Scheme.Modules.toSheaf Y).obj M))
    (n : ℕ) (r : k)
    (x : (cechCohomology U ((Scheme.Modules.toSheaf Y).obj M).obj n :
      AddCommGrpCat.{u})) :
    cechComparisonAddEquiv Limits.isTerminalTop U I hExt hcover n
        (cechScalarAction k Y M U n r x) =
      @Sheaf.H.map (Opens Y) _ (Opens.grothendieckTopology Y) _ hExt _ _
        ((Scheme.Modules.toSheaf Y).map (varietyScalarAction Y M r).asHom) n
        (cechComparisonAddEquiv Limits.isTerminalTop U I hExt hcover n x) :=
  cechComparisonAddEquiv_naturality Limits.isTerminalTop U
    ((Scheme.Modules.toSheaf Y).map (varietyScalarAction Y M r).asHom) I I
    (CategoryTheory.InjectiveResolution.descHom _ I I).hom'
    (CategoryTheory.InjectiveResolution.Hom.ι'_comp_hom' _) hExt hcover hcover n x

/-- **The Čech comparison against `coherentScalarAction`.**

This is the form the finiteness interface consumes: the target is the group `coherentH` names,
carrying the action `coherentScalarAction` supplies, and the comparison respects it.

The `HasExt` reconciliation is made here and is explicit. `coherentH` fixes its witness as
`HasExt.standard _` at `HasExt.{u + 1}`, while `cechComparisonAddEquiv` takes the witness
positionally so that instance search cannot pick `HasExt.{u}` -- a different group. The two
conventions meet by instantiating the positional witness at `HasExt.standard _`, written out
below rather than left to elaboration. -/
theorem cechComparisonAddEquiv_coherentSmul (Y : Scheme.{u}) [Y.Over (Spec (CommRingCat.of k))] (F : Coh Y)
    {ind : Type u} (U : ind → Opens Y)
    (I : InjectiveResolution
      ((Scheme.Modules.toSheaf Y).obj ((Coh.ι Y).obj F)))
    (hcover : @IsCechAcyclicCover (Opens Y) _
      (Opens.grothendieckTopology Y) _
      (HasExt.standard (Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}))
      ind _ U ((Scheme.Modules.toSheaf Y).obj ((Coh.ι Y).obj F)))
    (n : ℕ) (r : k)
    (x : (cechCohomology U
      ((Scheme.Modules.toSheaf Y).obj ((Coh.ι Y).obj F)).obj n :
        AddCommGrpCat.{u})) :
    cechComparisonAddEquiv Limits.isTerminalTop U I
        (HasExt.standard (Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}))
        hcover n
        (cechScalarAction k Y ((Coh.ι Y).obj F) U n r x) =
      coherentHScalarAction k Y n F r
        (cechComparisonAddEquiv Limits.isTerminalTop U I
          (HasExt.standard (Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}))
          hcover n x) :=
  cechComparisonAddEquiv_smul Y ((Coh.ι Y).obj F) U I
    (HasExt.standard (Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}))
    hcover n r x

/-- **The Čech comparison as a `k`-linear equivalence.**

This is the form the finiteness interface consumes: the underlying additive equivalence is the
Čech-to-derived comparison, and the scalar action it respects is `coherentScalarAction`. -/
noncomputable def cechComparisonLinearEquiv (Y : Scheme.{u}) [Y.Over (Spec (CommRingCat.of k))] (F : Coh Y)
    {ind : Type u} (U : ind → Opens Y)
    (I : InjectiveResolution
      ((Scheme.Modules.toSheaf Y).obj ((Coh.ι Y).obj F)))
    (hcover : @IsCechAcyclicCover (Opens Y) _
      (Opens.grothendieckTopology Y) _
      (HasExt.standard (Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}))
      ind _ U ((Scheme.Modules.toSheaf Y).obj ((Coh.ι Y).obj F)))
    (n : ℕ) :
    letI := cechCohomologyModule k Y ((Coh.ι Y).obj F) U n
    ((cechCohomologyFunctor U n).obj
        ((Scheme.Modules.toSheaf Y).obj ((Coh.ι Y).obj F))) ≃ₗ[k]
      ((linearCoherentH k Y n).obj F) :=
  letI := cechCohomologyModule k Y ((Coh.ι Y).obj F) U n
  { __ := cechComparisonAddEquiv Limits.isTerminalTop U I
      (HasExt.standard (Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}))
      hcover n
    map_smul' := cechComparisonAddEquiv_coherentSmul Y F U I hcover n }

/-- **`Module.Finite` transfers from the Čech complex to the interface group.**

`FiniteDimensionalCohomology` asks for `Module.Finite k ((moduleH i).obj F)`, and
`linearCoherentH` is the realization that supplies `moduleH`. The Čech side is where a finite
spanning set is actually available; this carries it across, and it is the `k`-linearity of the
comparison -- not the additive equivalence alone -- that makes the transfer legitimate. -/
theorem module_finite_linearCoherentH_of_cech (Y : Scheme.{u}) [Y.Over (Spec (CommRingCat.of k))] (F : Coh Y)
    {ind : Type u} (U : ind → Opens Y)
    (I : InjectiveResolution
      ((Scheme.Modules.toSheaf Y).obj ((Coh.ι Y).obj F)))
    (hcover : @IsCechAcyclicCover (Opens Y) _
      (Opens.grothendieckTopology Y) _
      (HasExt.standard (Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}))
      ind _ U ((Scheme.Modules.toSheaf Y).obj ((Coh.ι Y).obj F)))
    (n : ℕ)
    (hfin : letI := cechCohomologyModule k Y ((Coh.ι Y).obj F) U n
      Module.Finite k ((cechCohomologyFunctor U n).obj
        ((Scheme.Modules.toSheaf Y).obj ((Coh.ι Y).obj F)))) :
    Module.Finite k ((linearCoherentH k Y n).obj F) :=
  letI := cechCohomologyModule k Y ((Coh.ι Y).obj F) U n
  letI := hfin
  Module.Finite.equiv (cechComparisonLinearEquiv Y F U I hcover n)

end AlgebraicGeometry.Cohomology
