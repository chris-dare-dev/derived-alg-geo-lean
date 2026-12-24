/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MITNC-1.1 license, as described in the file LICENSE.md.
-/
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Weak.Foundation.Slicing
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Weak.Foundation.Slicing.BoundaryFactors
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Weak.Foundation.Slicing.BoundaryTruncation
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Weak.Foundation.Slicing.CoreConsequences
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Weak.Foundation.Slicing.CutoffTruncation
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Weak.Foundation.Slicing.FiltrationOperations
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Weak.Foundation.Slicing.HeadTail
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Weak.Foundation.Slicing.IntrinsicPhaseBounds
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Weak.Foundation.Slicing.IntrinsicPhases
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Weak.Foundation.Slicing.PhaseBounds
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Weak.Foundation.Slicing.PhaseCutClosure
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Weak.Foundation.Slicing.PhaseShift
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Weak.Foundation.Slicing.PhaseTruncation
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Weak.Foundation.IntervalCategory
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Weak.Foundation.HeartDatum
import DerivedAlgGeo.CategoryTheory.Abelian.Stability

/-!
# Foundations shared by weak and Bridgeland stability

Slicings and their generic consequences, interval categories, and the heart
class datum, all needed before imposing the stronger open-ray and
local-finiteness conditions.

## Main definitions

None in this module. Its children define `CategoryTheory.Triangulated.Slicing`
(`Foundation/Slicing.lean`), the interval categories
`CategoryTheory.Triangulated.Slicing.IntervalCat`
(`Foundation/IntervalCategory.lean`) and the heart class datum
`CategoryTheory.Triangulated.heartDatum` (`Foundation/HeartDatum.lean`).

## Main results

None; this module re-exports its children under `Foundation/` and the abelian
stability theory of `CategoryTheory/Abelian/Stability.lean`.

## Implementation notes

The stability functions themselves are not owned here. They are abelian, and
live in `CategoryTheory/Abelian/Stability/`; this umbrella re-exports that
owner so the triangulated weak theory keeps one import surface.
`HeartDatum.lean` is the adapter that instantiates the abelian `ClassDatum` at
the heart of a t-structure, and is the only part of the stability-function
foundations that mentions a triangulated category at all.

## References

This module cites no literature. It builds on Mathlib's
`CategoryTheory.Triangulated.TStructure` and the abelian `ClassDatum`.

## Tags

slicing, interval category, heart, class datum, stability function
-/
