/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MITNC-1.1 license, as described in the file LICENSE.md.
-/
import DerivedAlgGeo.CategoryTheory.Triangulated.PretriangulatedAxioms
import DerivedAlgGeo.CategoryTheory.Triangulated.PretriangulatedBiproduct
import DerivedAlgGeo.CategoryTheory.Triangulated.ShiftFunctor
import DerivedAlgGeo.CategoryTheory.Triangulated.TriangleFunctorNormalization
import DerivedAlgGeo.CategoryTheory.Monoidal.Triangulated
import DerivedAlgGeo.CategoryTheory.Triangulated.TStructure
import DerivedAlgGeo.CategoryTheory.Triangulated.CompactlyGenerated.Coaisle
import DerivedAlgGeo.CategoryTheory.Triangulated.CompactlyGenerated.Polishchuk
import DerivedAlgGeo.CategoryTheory.Triangulated.CompactlyGenerated.Thick
import DerivedAlgGeo.CategoryTheory.Triangulated.PostnikovTower
import DerivedAlgGeo.CategoryTheory.Triangulated.ExtensionClosure
import DerivedAlgGeo.CategoryTheory.Triangulated.Generators
import DerivedAlgGeo.CategoryTheory.Triangulated.Dimension
import DerivedAlgGeo.CategoryTheory.Triangulated.ExactFunctorFamily
import DerivedAlgGeo.CategoryTheory.Triangulated.FunctorIsoShiftCompatibility
import DerivedAlgGeo.CategoryTheory.Triangulated.FullSubcategory
import DerivedAlgGeo.CategoryTheory.Triangulated.SemiorthogonalDecomposition
import DerivedAlgGeo.CategoryTheory.Triangulated.SerreFunctor
import DerivedAlgGeo.CategoryTheory.Triangulated.GrothendieckGroup
import DerivedAlgGeo.CategoryTheory.Triangulated.GrothendieckGroup.EulerForm
import DerivedAlgGeo.CategoryTheory.Triangulated.GrothendieckGroup.HomFiniteWitness
import DerivedAlgGeo.CategoryTheory.Triangulated.SphericalTwist
import DerivedAlgGeo.CategoryTheory.Triangulated.FourierMukai
import DerivedAlgGeo.CategoryTheory.Triangulated.LinearCoyoneda
import DerivedAlgGeo.CategoryTheory.Triangulated.LinearYoneda
import DerivedAlgGeo.CategoryTheory.Triangulated.DGEnhancement
import DerivedAlgGeo.CategoryTheory.Triangulated.Families
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Weak
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition
import DerivedAlgGeo.CategoryTheory.Triangulated.CompactObject
import DerivedAlgGeo.CategoryTheory.Triangulated.CompactlyGenerated
import DerivedAlgGeo.CategoryTheory.Triangulated.CompactlyGenerated.IndFilteredColimits
import DerivedAlgGeo.CategoryTheory.Triangulated.Opposite

/-!
# Triangulated categories

The compatibility interface for monoidal tensor products, the
pretriangulated axioms with rotation only forward, sign-correct exactness of
integral shift functors, t-structures, objectwise
triangle lifts to full triangulated subcategories, first-map normalization of
triangle-valued functors, compact generation,
Postnikov towers, strict morphisms, semiorthogonal sequences,
extension closures, envelope composition, generation time, the Grothendieck group, the spherical
twist on `K₀`, Fourier--Mukai kernel functors, dg enhancements, and stability conditions on
triangulated categories.

## Main definitions

None; this module re-exports its children.

## Main results

None; this module re-exports its children.

## Implementation notes

Everything above `StabilityCondition` in this list is generic: it mentions no
stability condition, and a module that needs it does not have to import the
stability tree to get it.

## References

The subtree extends Mathlib's `CategoryTheory.Pretriangulated` and
`CategoryTheory.IsTriangulated`.

## Tags

triangulated category, t-structure, semiorthogonal decomposition, Grothendieck group,
dg enhancement, stability condition
-/
