/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MITNC-1.1 license, as described in the file LICENSE.md.
-/
import DerivedAlgGeo.CategoryTheory.Triangulated.CompactlyGenerated
import DerivedAlgGeo.Algebra.Homology.DerivedCategory.CohomologyObjectProperty
import DerivedAlgGeo.Algebra.Homology.DerivedCategory.Coproducts
import DerivedAlgGeo.Algebra.Homology.DerivedCategory.Homology
import DerivedAlgGeo.AlgebraicGeometry.Modules.Quasicoherent.Extensions
import DerivedAlgGeo.AlgebraicGeometry.Modules.Quasicoherent.Coproducts
import DerivedAlgGeo.AlgebraicGeometry.Modules.AB
import DerivedAlgGeo.AlgebraicGeometry.DerivedCategory.Basic
import DerivedAlgGeo.AlgebraicGeometry.DerivedCategory.Coherent

/-!
# The quasi-coherent cohomology locus in a scheme-derived category

The ambient `SchemeDerivedCategory X` is the derived category of **all**
`𝒪_X`-module sheaves.  The category conventionally denoted `Dqc(X)` is the
full subcategory whose cohomology sheaves are quasi-coherent.  This file makes
that distinction part of the Lean type, proves that `Dqc(X)` is a triangulated
subcategory closed under coproducts, and maps the coherent, bounded-coherent and
perfect derived categories into it.

## Main definitions

* `AlgebraicGeometry.DerivedCategory.Dqc.schemeQuasicoherentCohomology` — the
  object property of having quasi-coherent cohomology in every degree.
* `AlgebraicGeometry.DerivedCategory.Dqc.SchemeQuasicoherentDerivedCategory` —
  `Dqc(X)`, its full subcategory, with inclusion `ι` and canonical zero `zero`.
* `AlgebraicGeometry.DerivedCategory.Dqc.coherentDerivedInclusion` and
  `coherentDerivedToDqc` — the derived coherent-sheaf inclusion and its lift
  into `Dqc(X)`.
* `AlgebraicGeometry.DerivedCategory.Dqc.SchemeBoundedQuasicoherentDerivedCategory`
  and `SchemeBoundedCoherentDqcCategory` — the bounded and the bounded-coherent
  loci in `Dqc(X)`.
* `AlgebraicGeometry.DerivedCategory.Dqc.boundedCoherentDerivedToDqc`,
  `perfectDerivedToDqc` and `schemePerfectInDqc` — the bounded-coherent and
  perfect comparisons into `Dqc(X)`.
* `AlgebraicGeometry.DerivedCategory.Dqc.BoundedCoherentDqcIdentification`,
  `HasBoundedCoherentDqcIdentification` and `PerfectObjectsAreCompactInDqc` —
  the unproved geometric identifications, stated as data and propositions.

## Main results

* The instance `(schemeQuasicoherentCohomology X).IsTriangulated` and
  `SchemeQuasicoherentDerivedCategory.ι_isTriangulated`: `Dqc(X)` is a
  triangulated subcategory on an arbitrary scheme.
* `SchemeQuasicoherentDerivedCategory.sigma_mem`,
  `isClosedUnderColimitsOfShape_discrete`, `ι_preservesCoproductsOfShape` and
  `ι_reflectsCoproductsOfShape`: `Dqc(X)` is closed under coproducts, and its
  inclusion preserves and reflects them.
* `AlgebraicGeometry.DerivedCategory.Dqc.coherentDerivedInclusion_mem_dqc`: the
  derived coherent-sheaf inclusion takes values in `Dqc(X)`.
* `AlgebraicGeometry.DerivedCategory.Dqc.perfectDerivedToDqc_obj_mem_schemePerfectInDqc`:
  every coherent-derived perfect object lies in the perfect locus of `Dqc(X)`.

## Implementation notes

### Triangulatedness without an abelian subcategory

The proof that `Dqc(X)` is triangulated does not need quasi-coherent sheaves to
be an abelian subcategory of `X.Modules`.  What is needed is only the **weak
Serre** property: closure under kernels, cokernels and extensions, which
`Modules/Quasicoherent/Kernels.lean` and
`Cohomology/Quasicoherent/Extensions.lean` supply on an arbitrary scheme.
`DerivedCategory.cohomologyIn` turns that into closure under cones via the
five-term long exact homology sequence, so `Pretriangulated` on the locus and
triangulatedness of the inclusion both follow from Mathlib.

### Comparisons kept as propositions

The bounded-coherent identification and the compact/perfect comparison remain
propositions with no unsupported inhabitant. `Dqc/Comparison.lean` turns them
into representatives and membership theorems only when a consumer passes the
evidence explicitly, so unsupported geometric cases are not silently identified
with the all-sheaf derived category.

The canonical zero object is different: it follows from the triangulated full
subcategory structure proved here, so this file constructs it for an arbitrary
scheme. Moduli consumers reuse that object and add their own locus membership
proofs.

Declarations in this file and the affine realization subtree use the
geometry-owned namespace `AlgebraicGeometry.DerivedCategory.Dqc`.

## References

* Neeman's theorem identifying the compact objects of `Dqc(X)` with the perfect
  complexes, for `X` quasi-compact and separated, is cited at
  `PerfectObjectsAreCompactInDqc`; it is not formalized here.
* Mathlib's `DerivedCategory`, `ObjectProperty.FullSubcategory` and
  `ObjectProperty.IsTriangulated`, and the repository's
  `DerivedCategory.cohomologyIn`.

## Tags

quasi-coherent cohomology, derived category of a scheme, Dqc, triangulated
subcategory, coproducts
-/

attribute [local instance] HasDerivedCategory.standard

namespace AlgebraicGeometry.DerivedCategory.Dqc
open AlgebraicGeometry.DerivedCategory

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Triangulated AlgebraicGeometry
open scoped ZeroObject

noncomputable section

universe u v w

attribute [local instance] Coh.ι_additive Coh.ι_preservesFiniteLimits
  Coh.ι_preservesFiniteColimits

/-- An object of the all-module-sheaf derived category has quasi-coherent
cohomology when every one of its canonical cohomology sheaves is
quasi-coherent. -/
def schemeQuasicoherentCohomology (X : Scheme.{u}) :
    ObjectProperty (SchemeDerivedCategory X) :=
  fun E ↦ ∀ n : ℤ,
    (SheafOfModules.isQuasicoherent X.ringCatSheaf)
      ((DerivedCategory.homologyFunctor X.Modules n).obj E)

instance (X : Scheme.{u}) :
    (schemeQuasicoherentCohomology X).IsClosedUnderIsomorphisms where
  of_iso e hE n :=
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
      ((DerivedCategory.homologyFunctor X.Modules n).mapIso e) (hE n)

/-- **`Dqc(X)` is a triangulated subcategory of the all-sheaf derived
category.**

Quasi-coherence is a weak Serre subcategory of `X.Modules` — closed under
kernels, cokernels and extensions, and containing zero — on an arbitrary
scheme, with no noetherian or quasi-compactness hypothesis.  That is exactly
the input `DerivedCategory.cohomologyIn_isTriangulated` requires, and it is why
closure under cones holds without quasi-coherent sheaves forming an abelian
subcategory: the five-term homology sequence pays for the missing subobject and
quotient closure.

Note that quasi-coherence is *not* a Serre class here — a subsheaf of a
quasi-coherent sheaf need not be quasi-coherent — so `IsSerreClass` and
Mathlib's three-term `prop_X₂_of_exact` are unavailable, and nothing below
uses them. -/
instance (X : Scheme.{u}) : (schemeQuasicoherentCohomology X).IsTriangulated :=
  inferInstanceAs ((DerivedCategory.cohomologyIn
    (SheafOfModules.isQuasicoherent X.ringCatSheaf)).IsTriangulated)

/-- The honest `Dqc(X)` object class: the full subcategory of the derived
category of all module sheaves cut out by quasi-coherent cohomology. -/
abbrev SchemeQuasicoherentDerivedCategory (X : Scheme.{u}) :=
  (schemeQuasicoherentCohomology X).FullSubcategory

namespace SchemeQuasicoherentDerivedCategory

variable (X : Scheme.{u})

/-- The inclusion of the quasi-coherent cohomology locus into the derived
category of all module sheaves. -/
abbrev ι : SchemeQuasicoherentDerivedCategory X ⥤ SchemeDerivedCategory X :=
  (schemeQuasicoherentCohomology X).ι

/-- **The inclusion `Dqc(X) ⥤ D(X.Modules)` is a triangulated functor.**  This
is a Mathlib instance once the object property is a triangulated subcategory; it
is recorded here because it is what `Dqc(X)` has to have for "compact object in
`Dqc(X)`" to be a statement one may make.  (`Pretriangulated` is data, not a
proposition, so it is left as the Mathlib instance rather than restated here.) -/
theorem ι_isTriangulated : (SchemeQuasicoherentDerivedCategory.ι X).IsTriangulated :=
  inferInstance

/-- The canonical zero object of `Dqc(X)`, owned by the `Dqc` root rather than
by any particular geometric consumer. -/
noncomputable def zero : SchemeQuasicoherentDerivedCategory X :=
  0

/-- The canonical `Dqc(X)` zero is a zero object in the full subcategory. -/
theorem zero_isZero : IsZero (zero X) :=
  isZero_zero _

/-- Forgetting the canonical `Dqc(X)` zero to the all-sheaf derived category
still gives a zero object. -/
theorem zero_obj_isZero : IsZero (zero X).obj :=
  (ι X).map_isZero (zero_isZero X)

/-- **The abelian-side inputs to `Dqc(X)`'s coproduct structure.**

Quasi-coherence is closed under `ι`-indexed coproducts on an arbitrary scheme
(`Modules/Quasicoherent/Coproducts.lean`), and `X.Modules` has those coproducts.
Closure under isomorphism is Mathlib's and is recorded alongside it. The
derived-category half, that `SchemeDerivedCategory X` has coproducts and every
`Hⁿ` preserves them, is `DerivedCategory.hasCoproductsOfShape` and
`DerivedCategory.homologyFunctor_preservesCoproductsOfShape` at `X.Modules`, whose
coproducts are exact (`Scheme.Modules.hasExactColimitsOfShape`). -/
theorem quasicoherent_isClosedUnderIsomorphisms :
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).IsClosedUnderIsomorphisms :=
  inferInstance

theorem quasicoherent_isClosedUnderCoproducts (ι : Type u) :
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).IsClosedUnderColimitsOfShape
      (Discrete ι) :=
  inferInstance

/-- **`Dqc(X)` is closed under coproducts.**

`SchemeDerivedCategory X` has coproducts indexed by any type in the universe of
`X`, and every `Hⁿ` preserves them, because coproducts in `X.Modules` are exact;
both are found by instance search, so closure needs no hypothesis beyond
membership of the summands.

One piece of plumbing here is deliberate. The `@` and the named
`quasicoherent_isClosedUnderCoproducts` are needed because
instance search cannot find that instance through this application even though
`quasicoherent_isClosedUnderCoproducts` two declarations above finds it by
`inferInstance`: unifying `A := X.Modules` routes the category through
`Scheme.Modules.instCategory`, and the goal it then poses does not match the
instance's own head.  Supplying it by name is not a workaround for an unproved fact —
it is the same instance, named. -/
theorem sigma_mem {ι : Type u} (E : ι → SchemeDerivedCategory X)
    (hE : ∀ i, schemeQuasicoherentCohomology X (E i)) :
    schemeQuasicoherentCohomology X (∐ E) :=
  @DerivedCategory.cohomologyIn_prop_coproduct X.Modules _ _ _
    (SheafOfModules.isQuasicoherent X.ringCatSheaf) ι
    (quasicoherent_isClosedUnderCoproducts X ι) E _ (fun _ => inferInstance) hE

/-- **`Dqc(X)` is closed under coproducts as an object property**, so Mathlib gives
`SchemeQuasicoherentDerivedCategory X` its coproducts and makes `ι` create them. -/
instance isClosedUnderColimitsOfShape_discrete (ι : Type u) :
    (schemeQuasicoherentCohomology X).IsClosedUnderColimitsOfShape (Discrete ι) :=
  @DerivedCategory.cohomologyIn_isClosedUnderColimitsOfShape_discrete X.Modules _ _ _
    (SheafOfModules.isQuasicoherent X.ringCatSheaf) ι
    (quasicoherent_isClosedUnderCoproducts X ι) (quasicoherent_isClosedUnderIsomorphisms X) _
    (fun _ => inferInstance)

/-- **The inclusion `Dqc(X) ⥤ D(X.Modules)` preserves coproducts.**  A Mathlib instance once
the object property is closed under them; recorded here, as `ι_isTriangulated` is, because it
says that coproducts in `Dqc(X)` are computed in the all-sheaf derived category. -/
theorem ι_preservesCoproductsOfShape (ι : Type u) :
    PreservesColimitsOfShape (Discrete ι) (SchemeQuasicoherentDerivedCategory.ι X) :=
  inferInstance

/-- **The inclusion `Dqc(X) ⥤ D(X.Modules)` reflects coproducts**, which is what a realization
functor *into* the locus needs and which preservation alone does not give.

Preservation says the image of a coproduct is a coproduct, and that is the statement a consumer
of `Dqc(X)` wants. A functor landing in `Dqc(X)` needs the converse direction: knowing that its
composite with `ι` preserves coproducts, conclude that it does. Reflection is exactly that step,
and it holds here because the closure above makes `ι` **create** these colimits — the coproduct
of a family in `Dqc(X)` is their coproduct in the all-sheaf derived category, carrying its
membership proof. Creation carries data rather than being a proposition, so it stays a local
term inside this proof; reflection is the proposition it implies. -/
theorem ι_reflectsCoproductsOfShape (ι : Type u) :
    ReflectsColimitsOfShape (Discrete ι) (SchemeQuasicoherentDerivedCategory.ι X) :=
  inferInstance

/-- Membership in `Dqc(X)` is exactly quasi-coherence of every cohomology
sheaf. -/
theorem mem_iff (E : SchemeDerivedCategory X) :
    schemeQuasicoherentCohomology X E ↔
      ∀ n : ℤ, (SheafOfModules.isQuasicoherent X.ringCatSheaf)
        ((DerivedCategory.homologyFunctor X.Modules n).obj E) :=
  Iff.rfl

end SchemeQuasicoherentDerivedCategory

/-- The exact inclusion of coherent sheaves induces a concrete functor from
their unbounded derived category to the all-module-sheaf derived category. -/
noncomputable def coherentDerivedInclusion
    (X : Scheme.{u}) [IsLocallyNoetherian X] :
    SchemeCoherentDerivedCategory X ⥤ SchemeDerivedCategory X :=
  by
    exact @Functor.mapDerivedCategory _ _ _ _ _ _ _ _ (Coh.ι X)
      (Coh.ι_additive X) (Coh.ι_preservesFiniteLimits X)
      (Coh.ι_preservesFiniteColimits X)

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- The derived coherent-sheaf inclusion has quasi-coherent cohomology in
every degree.  This is proved by exactness of `Coh.ι`, not postulated as a
geometric realization. -/
theorem coherentDerivedInclusion_mem_dqc
    (X : Scheme.{u}) [IsLocallyNoetherian X]
    (E : SchemeCoherentDerivedCategory X) :
    schemeQuasicoherentCohomology X ((coherentDerivedInclusion X).obj E) := by
  intro n
  let H := (DerivedCategory.homologyFunctor (Coh X) n).obj E
  have hfp : (SheafOfModules.isFinitePresentation X.ringCatSheaf)
      ((Coh.ι X).obj H) := H.property
  letI : (SheafOfModules.isFinitePresentation X.ringCatSheaf)
      ((Coh.ι X).obj H) := hfp
  have hqc : (SheafOfModules.isQuasicoherent X.ringCatSheaf) ((Coh.ι X).obj H) :=
    inferInstance
  exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    (mapDerivedCategoryHomologyIso (Coh.ι X) (Coh.ι_additive X)
      (Coh.ι_preservesFiniteLimits X) (Coh.ι_preservesFiniteColimits X) E n).symm hqc

/-- The genuine lift of the coherent derived category into the
quasi-coherent-cohomology locus. -/
noncomputable def coherentDerivedToDqc
    (X : Scheme.{u}) [IsLocallyNoetherian X] :
    SchemeCoherentDerivedCategory X ⥤ SchemeQuasicoherentDerivedCategory X :=
  (schemeQuasicoherentCohomology X).lift
    (coherentDerivedInclusion X) (coherentDerivedInclusion_mem_dqc X)

/-- Forgetting the quasi-coherent-cohomology proof recovers the derived
coherent-sheaf inclusion definitionally. -/
noncomputable def coherentDerivedToDqcCompInclusion
    (X : Scheme.{u}) [IsLocallyNoetherian X] :
    coherentDerivedToDqc X ⋙ SchemeQuasicoherentDerivedCategory.ι X ≅
      coherentDerivedInclusion X :=
  (schemeQuasicoherentCohomology X).liftCompιIso
    (coherentDerivedInclusion X) (coherentDerivedInclusion_mem_dqc X)

/-- Bounded objects in the honest `Dqc(X)` locus are detected by the
canonical t-structure of the ambient all-sheaf derived category. -/
def schemeBoundedQuasicoherent
    (X : Scheme.{u}) : ObjectProperty (SchemeQuasicoherentDerivedCategory X) :=
  fun E ↦ (DerivedCategory.TStructure.t (C := X.Modules)).bounded E.obj

instance (X : Scheme.{u}) :
    (schemeBoundedQuasicoherent X).IsClosedUnderIsomorphisms where
  of_iso e hE :=
    (DerivedCategory.TStructure.t (C := X.Modules)).bounded.prop_of_iso
      ((SchemeQuasicoherentDerivedCategory.ι X).mapIso e) hE

/-- The bounded part of `Dqc(X)`, defined by ambient cohomological
boundedness. -/
abbrev SchemeBoundedQuasicoherentDerivedCategory (X : Scheme.{u}) :=
  (schemeBoundedQuasicoherent X).FullSubcategory

namespace SchemeBoundedQuasicoherentDerivedCategory

variable (X : Scheme.{u})

/-- The inclusion of bounded quasi-coherent complexes into `Dqc(X)`. -/
abbrev ι : SchemeBoundedQuasicoherentDerivedCategory X ⥤
    SchemeQuasicoherentDerivedCategory X :=
  (schemeBoundedQuasicoherent X).ι

/-- Boundedness is detected after the two honest inclusions into the ambient
derived category. -/
theorem mem_iff (E : SchemeQuasicoherentDerivedCategory X) :
    schemeBoundedQuasicoherent X E ↔
      (DerivedCategory.TStructure.t (C := X.Modules)).bounded E.obj :=
  Iff.rfl

end SchemeBoundedQuasicoherentDerivedCategory

/-- The intrinsic bounded-coherent locus in `Dqc(X)`: ambient boundedness and
finite presentation of every cohomology sheaf.  On a locally Noetherian
scheme this is the expected objectwise description of `Dᵇ(Coh X)`. -/
def schemeBoundedCoherentCohomology
    (X : Scheme.{u}) :
    ObjectProperty (SchemeQuasicoherentDerivedCategory X) :=
  fun E ↦
    (DerivedCategory.TStructure.t (C := X.Modules)).bounded E.obj ∧
      ∀ n : ℤ, (SheafOfModules.isFinitePresentation X.ringCatSheaf)
        ((DerivedCategory.homologyFunctor X.Modules n).obj E.obj)

instance (X : Scheme.{u}) :
    (schemeBoundedCoherentCohomology X).IsClosedUnderIsomorphisms where
  of_iso e hE := by
    constructor
    · exact (DerivedCategory.TStructure.t (C := X.Modules)).bounded.prop_of_iso
        ((SchemeQuasicoherentDerivedCategory.ι X).mapIso e) hE.1
    · intro n
      exact (SheafOfModules.isFinitePresentation X.ringCatSheaf).prop_of_iso
        ((DerivedCategory.homologyFunctor X.Modules n).mapIso
          ((SchemeQuasicoherentDerivedCategory.ι X).mapIso e)) (hE.2 n)

/-- The full subcategory of `Dqc(X)` with bounded coherent cohomology. -/
abbrev SchemeBoundedCoherentDqcCategory
    (X : Scheme.{u}) :=
  (schemeBoundedCoherentCohomology X).FullSubcategory

/-- Bounded coherent cohomology implies ambient boundedness. -/
theorem schemeBoundedCoherentCohomology_le_bounded
    (X : Scheme.{u}) :
    schemeBoundedCoherentCohomology X ≤ schemeBoundedQuasicoherent X :=
  fun _ hE ↦ hE.1

/-- The bounded coherent category maps concretely into the intrinsic
bounded-coherent locus in `Dqc(X)`. -/
noncomputable def boundedCoherentDerivedToDqc
    (X : Scheme.{u}) [IsLocallyNoetherian X] :
    SchemeBoundedCoherentDerivedCategory X ⥤
      SchemeBoundedCoherentDqcCategory X :=
  by
    exact (schemeBoundedCoherentCohomology X).lift
      (DerivedCategory.Bounded.ι ⋙ coherentDerivedToDqc X)
      (fun E ↦ by
        constructor
        · exact @mapDerivedCategory_bounded _ _ _ _ _ _ _ _ (Coh.ι X)
            (Coh.ι_additive X) (Coh.ι_preservesFiniteLimits X)
            (Coh.ι_preservesFiniteColimits X) E.obj E.property
        · intro n
          let H := (DerivedCategory.homologyFunctor (Coh X) n).obj E.obj
          have hfp : (SheafOfModules.isFinitePresentation X.ringCatSheaf)
              ((Coh.ι X).obj H) := H.property
          exact (SheafOfModules.isFinitePresentation X.ringCatSheaf).prop_of_iso
            (mapDerivedCategoryHomologyIso (Coh.ι X) (Coh.ι_additive X)
              (Coh.ι_preservesFiniteLimits X) (Coh.ι_preservesFiniteColimits X)
              E.obj n).symm hfp)

/-- Forget bounded-coherent cohomology to the ambient `Dqc(X)` locus. -/
abbrev SchemeBoundedCoherentDqcCategory.ι
    (X : Scheme.{u}) :
    SchemeBoundedCoherentDqcCategory X ⥤
      SchemeQuasicoherentDerivedCategory X :=
  (schemeBoundedCoherentCohomology X).ι

/-- The perfect thick envelope maps through bounded coherent complexes into
the bounded coherent `Dqc` locus. -/
noncomputable def perfectDerivedToDqc
    (X : Scheme.{u}) [IsLocallyNoetherian X] :
    SchemePerfectDerivedCategory X ⥤
      SchemeBoundedCoherentDqcCategory X :=
  SchemePerfectDerivedCategory.toBounded X ⋙ boundedCoherentDerivedToDqc X

/-- Perfect objects inside `Dqc(X)`, defined without circular use of
compactness as the essential image of the repository's finite-locally-free
thick envelope. -/
def schemePerfectInDqc
    (X : Scheme.{u}) [IsLocallyNoetherian X] :
    ObjectProperty (SchemeQuasicoherentDerivedCategory X) :=
  (perfectDerivedToDqc X ⋙ SchemeBoundedCoherentDqcCategory.ι X).essImage

/-- Every object of the coherent-derived perfect category maps into the
perfect essential image in `Dqc(X)`. This is the canonical absolute-perfect
comparison and requires no bounded-coherent equivalence hypothesis. -/
theorem perfectDerivedToDqc_obj_mem_schemePerfectInDqc
    (X : Scheme.{u}) [IsLocallyNoetherian X]
    (E : SchemePerfectDerivedCategory X) :
    schemePerfectInDqc X
      ((SchemeBoundedCoherentDqcCategory.ι X).obj
        ((perfectDerivedToDqc X).obj E)) :=
  Functor.obj_mem_essImage _ E

/-- The exact missing general-scheme identification behind the standard
notation `Dᵇ(Coh X) ⊂ Dqc(X)`.  The comparison field forces the equivalence
to be the concrete derived inclusion constructed above.  No unsupported
scheme is marked as satisfying this proposition. -/
structure BoundedCoherentDqcIdentification
    (X : Scheme.{u}) [IsLocallyNoetherian X] where
  /-- The bounded coherent derived category is equivalent to the intrinsic
  bounded coherent cohomology locus. -/
  equivalence : SchemeBoundedCoherentDerivedCategory X ≌
    SchemeBoundedCoherentDqcCategory X
  /-- The equivalence is the concrete exact derived inclusion. -/
  comparison : equivalence.functor ≅ boundedCoherentDerivedToDqc X

/-- Existence of the general-scheme bounded-coherent identification, kept as
an explicit proposition rather than a typeclass instance. -/
def HasBoundedCoherentDqcIdentification
    (X : Scheme.{u}) [IsLocallyNoetherian X] : Prop :=
  Nonempty (BoundedCoherentDqcIdentification X)

/-- The exact compact/perfect comparison still required by the scheme-level
A.14 realization. This file supplies no unsupported inhabitant. `Dqc(X)` has coproducts
(`SchemeQuasicoherentDerivedCategory.isClosedUnderColimitsOfShape_discrete`); the
remaining input is compact generation by perfect complexes (`RΓ` commuting with
coproducts), a separate obligation.

**This is not Neeman's compact-equals-perfect theorem, and `IsLocallyNoetherian`
is not enough to inhabit it.** Two gaps, both about the left-hand side. Neeman's
theorem identifies the compact objects of `Dqc(X)` with the *perfect* complexes,
those locally quasi-isomorphic to a bounded complex of finite locally free
sheaves, for `X` quasi-compact and separated. The left side here is
`schemePerfectInDqc`, the essential image of the **absolute** thick envelope of
finite locally free sheaves (`schemePerfect`, `DerivedCategory/Coherent.lean`),
and that envelope is all of `Perf(X)` only when `X` has the resolution property.
So an inhabitant must carry quasi-compactness, separatedness, and the resolution
property; none of the three is in this signature, and the repository has no
vocabulary for the third. The `.{0}` is a third narrowing: it tests compactness
against `Type`-indexed coproducts only.

Left at this generality on purpose — it names the comparison the realization
needs without inventing a resolution-property class before a consumer exists for
one. Do not cite it as the literature's theorem, and do not inhabit it without
first adding the hypotheses. -/
def PerfectObjectsAreCompactInDqc
    (X : Scheme.{u}) [IsLocallyNoetherian X] : Prop :=
  schemePerfectInDqc X = ObjectProperty.compactObjects.{0}

end

end AlgebraicGeometry.DerivedCategory.Dqc
