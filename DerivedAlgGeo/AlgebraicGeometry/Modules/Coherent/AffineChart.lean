/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MITNC-1.1 license, as described in the file LICENSE.md.
-/
import DerivedAlgGeo.AlgebraicGeometry.Modules.Coherent.Descent.Locality
import DerivedAlgGeo.AlgebraicGeometry.Modules.Affine.Finiteness
import DerivedAlgGeo.Algebra.Category.ModuleCat.Sheaf.GeneratingSections

/-!
# Sections of a coherent sheaf over an affine open

Over an affine open, the sections of a coherent sheaf form a finite module over the chart's
coordinate ring. Serre's global generation needs, for each chart of a finite affine cover,
*finitely many* sections of a coherent `F` generating it there; this file supplies the
module-level half of that.

## Main definitions

This file introduces no new definitions. Its import supplies the categorical reduction
`SheafOfModules.GeneratingSections.ofFreeEpi` described below.

## Main results

* `AlgebraicGeometry.moduleFinite_sections_restrict_of_isCoherent` — sections of a coherent sheaf
  over an affine open form a finite module.

## Implementation notes

### No Noetherian hypothesis, and that is the point

The natural guess is that this needs the chart's ring to be Noetherian, and it does not.
`moduleFinite_globalSections` concludes `Module.Finite R Γ(M)` from finite presentation alone —
the affine comparison does all the work and there is nothing left for a chain condition to do.
An `[IsLocallyNoetherian X]` hypothesis here would be dead weight, and the `unusedArguments`
linter flags it.

Where Noetherianity does enter, it is for a different reason: `Coh.affineEquivalence` requires
`[IsNoetherianRing R]` because it identifies the *category* `Coh (Spec R)` with `FGModuleCat R`,
and that needs coherence to be preserved under kernels. Finite generation of one module's sections
needs none of it. Keeping the two apart is worth the sentence, because `Pⁿ` satisfies both and a
reader who sees them arrive together will assume the wrong dependency.

### The two inputs

* **Coherence restricts along an open immersion.**
  `Scheme.Modules.IsCoherent.restrict_of_isOpenImmersion` carries coherence along `hU.fromSpec`,
  which is an open immersion because `U` is affine. This is a **theorem, not an instance**, so
  `infer_instance` will not find the finite presentation of the restricted sheaf and every caller
  must pass coherence explicitly. That is the one non-obvious step in the file.
* **Finite presentation gives finite sections.** `moduleFinite_globalSections` is the affine
  comparison's finiteness consequence, stated for `Spec R` — which is why the restriction has to
  happen first.

### Why the statement is about `F.restrict hU.fromSpec`

`Γ(F, U)` and the sections of the restricted sheaf on the affine model are the same module, but
only the latter is what `moduleFinite_globalSections` is stated about, and restating it against
`Γ(F, U)` means transporting along `Scheme.Modules.restrictAppIso`. That transport is genuine work
and it belongs with the `GeneratingSections` half, so this file says what it can prove directly
and no more.

### The categorical reduction: generating sections ARE an epi from a free sheaf

The categorical owner
`Algebra/Category/ModuleCat/Sheaf/GeneratingSections.lean` supplies
`GeneratingSections.ofFreeEpi`: a `SheafOfModules.GeneratingSections` carries no information
beyond an epimorphism `free I ⟶ M`. Mathlib has the other three directions — `ofEpi` along a map
out of `M`, `equivOfIso`, `map` along a functor — but not this one, and without it producing
generating sections means opening the structure by hand.

It is stated at full site generality in that categorical module rather than here, because nothing
in it is about schemes. This affine-chart consumer imports the owner directly.

With it, producing finitely many generating sections over `U` is exactly producing

> an epimorphism `free I ⟶ F.over U` with `I` finite,

and `ofFreeEpi` does the rest.

### What this file does not do

**It produces no such epimorphism.** `Module.Finite` gives a finite generating *set* of the module
of sections, and turning a spanning set into an epi of *sheaves* is the real content: on `Spec R`
it means checking surjectivity on each basic open, where quasi-coherence identifies the sections
with a localization and a spanning set stays spanning. On a degree-one chart of `Proj`, the local
generation this requires is `Proj.exists_finite_generators_of_isCoherent`.

## References

The file cites no literature. It builds on
`AlgebraicGeometry.Scheme.Modules.moduleFinite_globalSections`,
`AlgebraicGeometry.Scheme.Modules.IsCoherent.restrict_of_isOpenImmersion` and
`SheafOfModules.GeneratingSections.ofFreeEpi`.

## Tags

coherent sheaf, affine open, finite module, global sections, generating sections
-/

universe u

open CategoryTheory AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry

variable {X : Scheme.{u}}

/-- **Sections of a coherent sheaf over an affine open form a finite module.**

`U` affine is what makes `hU.fromSpec` an open immersion, so that coherence restricts along it,
and it is what puts the conclusion on `Spec Γ(X, U)` where the affine comparison applies. No
Noetherian hypothesis is needed — see the module docstring, where the reason is recorded along
with where Noetherianity does enter.

Coherence is an explicit argument rather than an instance because
`Scheme.Modules.IsCoherent.restrict_of_isOpenImmersion` is a theorem; nothing in the tree makes
the restricted sheaf's finite presentation available to instance search. -/
theorem moduleFinite_sections_restrict_of_isCoherent
    (F : X.Modules) (U : X.Opens) (hU : IsAffineOpen U)
    (hF : Scheme.Modules.IsCoherent X F) :
    Module.Finite Γ(X, U) (moduleSpecΓFunctor.obj (F.restrict hU.fromSpec)) :=
  moduleFinite_globalSections _
    (Scheme.Modules.IsCoherent.restrict_of_isOpenImmersion hU.fromSpec F hF)

end AlgebraicGeometry
