/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MITNC-1.1 license, as described in the file LICENSE.md.
-/
import DerivedAlgGeo.Algebra.Homology.HomotopyCategory.DGEnhancement.Pretriangulated
import DerivedAlgGeo.Algebra.Homology.HomotopyCategory.DGEnhancement.KInjective
import DerivedAlgGeo.Algebra.Homology.HomotopyCategory.DGEnhancement.KProjective
import DerivedAlgGeo.Algebra.Homology.HomotopyCategory.DGEnhancement.DerivedSeam
import DerivedAlgGeo.Algebra.Homology.HomotopyCategory.DGEnhancement.Seam
import DerivedAlgGeo.Algebra.Homology.HomotopyCategory.DGEnhancement.ShiftComparison
import DerivedAlgGeo.Algebra.Homology.HomotopyCategory.DGEnhancement.CommShift
import DerivedAlgGeo.Algebra.Homology.HomotopyCategory.DGEnhancement.Enhancement
import DerivedAlgGeo.Algebra.Homology.HomotopyCategory.DGEnhancement.Agreement
import DerivedAlgGeo.Algebra.Homology.HomotopyCategory.DGEnhancement.LinearCopower
import DerivedAlgGeo.Algebra.Homology.HomotopyCategory.DGEnhancement.LinearCopowerFiniteFree
import DerivedAlgGeo.Algebra.Homology.HomotopyCategory.DGEnhancement.FiniteCohomologyCopower
import DerivedAlgGeo.Algebra.Homology.HomotopyCategory.DGEnhancement.FiniteCohomologyCopowerK0
import DerivedAlgGeo.Algebra.Homology.HomotopyCategory.DGEnhancement.HomComplexFiniteCohomologyPresentation
import DerivedAlgGeo.Algebra.Homology.HomotopyCategory.DGEnhancement.LinearEvaluationK0
import DerivedAlgGeo.Algebra.Homology.HomotopyCategory.DGEnhancement.LinearObjectTwistK0

/-!
# The dg enhancement of the homotopy category

The dg category of cochain complexes is pretriangulated and its `H⁰` is
equivalent to the ordinary homotopy category, compatibly with shifts and the
triangulated structures.
-/
