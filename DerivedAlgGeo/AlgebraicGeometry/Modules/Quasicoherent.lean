/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MITNC-1.1 license, as described in the file LICENSE.md.
-/
import DerivedAlgGeo.AlgebraicGeometry.Modules.Quasicoherent.BasicOpen
import DerivedAlgGeo.AlgebraicGeometry.Modules.Quasicoherent.Coproducts
import DerivedAlgGeo.AlgebraicGeometry.Modules.Quasicoherent.Descent
import DerivedAlgGeo.AlgebraicGeometry.Modules.Quasicoherent.Descent.Fpqc
import DerivedAlgGeo.AlgebraicGeometry.Modules.Quasicoherent.Extensions
import DerivedAlgGeo.AlgebraicGeometry.Modules.Quasicoherent.Kernels
import DerivedAlgGeo.AlgebraicGeometry.Modules.Quasicoherent.Pullback
import DerivedAlgGeo.AlgebraicGeometry.Modules.Quasicoherent.Stalk

/-! # Quasi-coherent module sheaves

Closure properties of quasi-coherence in the ambient category of all module
sheaves, proved affine-locally and transported along an affine open cover, and
the localization of quasi-coherent sections on basic opens of affine opens.
Quasi-coherent sheaves form a Zariski stack (`Descent`) and an fpqc stack
(`Descent/Fpqc`).
-/
