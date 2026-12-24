/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MITNC-1.1 license, as described in the file LICENSE.md.
-/
import DerivedAlgGeo.Algebra.Homology.DGCategory.Basic
import DerivedAlgGeo.Algebra.Homology.DGCategory.Adjunction
import DerivedAlgGeo.Algebra.Homology.DGCategory.AdjunctionH0
import DerivedAlgGeo.Algebra.Homology.DGCategory.AdjunctionH0Presentation
import DerivedAlgGeo.Algebra.Homology.DGCategory.Copower
import DerivedAlgGeo.Algebra.Homology.DGCategory.Functor
import DerivedAlgGeo.Algebra.Homology.DGCategory.FullSubcategory
import DerivedAlgGeo.Algebra.Homology.DGCategory.FunctorCategoryH0
import DerivedAlgGeo.Algebra.Homology.DGCategory.NaturalTransformation
import DerivedAlgGeo.Algebra.Homology.DGCategory.NaturalTransformationH0
import DerivedAlgGeo.Algebra.Homology.DGCategory.H0
import DerivedAlgGeo.Algebra.Homology.DGCategory.Instances
import DerivedAlgGeo.Algebra.Homology.DGCategory.Linear
import DerivedAlgGeo.Algebra.Homology.DGCategory.LinearHomFunctor
import DerivedAlgGeo.Algebra.Homology.DGCategory.LinearCopower
import DerivedAlgGeo.Algebra.Homology.DGCategory.LinearCopowerFunctor
import DerivedAlgGeo.Algebra.Homology.DGCategory.LinearCopowerAdjunction
import DerivedAlgGeo.Algebra.Homology.DGCategory.LinearCopowerUnit
import DerivedAlgGeo.Algebra.Homology.DGCategory.LinearEvaluation
import DerivedAlgGeo.Algebra.Homology.DGCategory.LinearH0
import DerivedAlgGeo.Algebra.Homology.DGCategory.LinearH0Homology
import DerivedAlgGeo.Algebra.Homology.DGCategory.Opposite
import DerivedAlgGeo.Algebra.Homology.DGCategory.Product
import DerivedAlgGeo.Algebra.Homology.DGCategory.QuasiEquivalence
import DerivedAlgGeo.Algebra.Homology.DGCategory.Shift
import DerivedAlgGeo.Algebra.Homology.DGCategory.HorizontalComposition
import DerivedAlgGeo.Algebra.Homology.DGCategory.Whiskering
import DerivedAlgGeo.Algebra.Homology.DGCategory.Pretriangulated
import DerivedAlgGeo.Algebra.Homology.DGCategory.FullSubcategory.Pretriangulated
import DerivedAlgGeo.Algebra.Homology.DGCategory.Model

/-!
# Dg categories

Dg categories, their dg functors and elementary constructions, their internal
pretriangulated refinement, and raw dg models.

## Main definitions

None: this umbrella re-exports its children. The class itself is
`CategoryTheory.DGCategory`.

## Main results

None; this module re-exports its children.

## Implementation notes

### Placement

`DGCategory` is a bespoke class built on Mathlib's `CochainComplex.HomComplex`;
it does not extend `EnrichedCategory`, because the ℤ-graded cochain complexes it
would enrich over are not monoidal at the pin. By definition site it therefore
lives here, beside the homotopy category it enhances, and not under
`CategoryTheory/Enriched/`. An encoding that did extend `EnrichedCategory` would
belong under `CategoryTheory/Enriched/` instead.

### The triangulated structure on `H⁰`

The triangulated category carried by `H⁰` of a pretriangulated dg category is
owned here, under `DGCategory/Pretriangulated/H0/`: the shift, the distinguished
triangles built from dg cones, the functorial cone diagrams, and the exactness
of the functors `DGFunctor.h0` produces are intrinsic to the dg category and
mention no other category.

Comparing that structure with a *specified* ordinary or triangulated category is
`DerivedAlgGeo.CategoryTheory.Triangulated.DGEnhancement`, which owns both the
underlying H⁰ presentation and its exact refinement. Nothing in this tree
imports it.

## References

This tree builds on Mathlib's `CochainComplex.HomComplex` and
`HomotopyCategory`.

## Tags

dg category, dg functor, pretriangulated, homotopy category
-/
