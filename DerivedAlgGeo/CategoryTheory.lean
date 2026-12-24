/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MITNC-1.1 license, as described in the file LICENSE.md.
-/
import DerivedAlgGeo.CategoryTheory.Abelian
import DerivedAlgGeo.CategoryTheory.Bicategory
import DerivedAlgGeo.CategoryTheory.FiniteFiltration
import DerivedAlgGeo.CategoryTheory.Generator
import DerivedAlgGeo.CategoryTheory.GrothendieckGroup
import DerivedAlgGeo.CategoryTheory.Limits
import DerivedAlgGeo.CategoryTheory.Monoidal
import DerivedAlgGeo.CategoryTheory.ObjectProperty
import DerivedAlgGeo.CategoryTheory.Shift
import DerivedAlgGeo.CategoryTheory.Sites
import DerivedAlgGeo.CategoryTheory.Subobject
import DerivedAlgGeo.CategoryTheory.SubobjectCorrespondence
import DerivedAlgGeo.CategoryTheory.SubobjectEquivalence
import DerivedAlgGeo.CategoryTheory.Triangulated
import DerivedAlgGeo.CategoryTheory.Moduli
import DerivedAlgGeo.CategoryTheory.Linear
import DerivedAlgGeo.CategoryTheory.Localization
import DerivedAlgGeo.CategoryTheory.MorphismProperty
import DerivedAlgGeo.CategoryTheory.Preadditive

/-! # Category theory

Bicategories and their adjunctions; ordinary categories, limits, abelian and
monoidal categories; the pointwise shift on a functor category;
t-structures, dg enhancements, Cat-valued pseudofunctors,
neutral moduli interfaces, site-theoretic sheaves, and the categorical
foundations of Bridgeland stability conditions. Derived categories, the
homotopy category, spectral sequences, and dg categories extend Mathlib's
homological algebra and live under `Algebra/Homology/`.
-/
