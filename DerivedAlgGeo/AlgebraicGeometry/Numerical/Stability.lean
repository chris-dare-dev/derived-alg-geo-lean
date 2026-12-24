/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MITNC-1.1 license, as described in the file LICENSE.md.
-/
import DerivedAlgGeo.AlgebraicGeometry.Numerical.Stability.BMT
import DerivedAlgGeo.AlgebraicGeometry.Numerical.Stability.BogomolovGieseker
import DerivedAlgGeo.AlgebraicGeometry.Numerical.Stability.Slope
import DerivedAlgGeo.AlgebraicGeometry.Numerical.Stability.SlopeK3
import DerivedAlgGeo.AlgebraicGeometry.Numerical.Stability.SurfaceChargeNumerical
import DerivedAlgGeo.AlgebraicGeometry.Numerical.Stability.DivisorialChargeNumerical
import DerivedAlgGeo.AlgebraicGeometry.Numerical.Stability.DivisorialChargeScalarExtension
import DerivedAlgGeo.AlgebraicGeometry.Numerical.Stability.DivisorialDiscriminant
import DerivedAlgGeo.AlgebraicGeometry.Numerical.Stability.DivisorialMukai
import DerivedAlgGeo.AlgebraicGeometry.Numerical.Stability.DivisorialSupport
import DerivedAlgGeo.AlgebraicGeometry.Numerical.Stability.DivisorialWallCircle
import DerivedAlgGeo.AlgebraicGeometry.Numerical.Stability.DivisorialWallTransport
import DerivedAlgGeo.AlgebraicGeometry.Numerical.Stability.PolarisedMukaiTransport
import DerivedAlgGeo.AlgebraicGeometry.Numerical.Stability.PolarisedWallTransport
import DerivedAlgGeo.AlgebraicGeometry.Numerical.Stability.PolarisedWallTransportComparison
import DerivedAlgGeo.AlgebraicGeometry.Numerical.Stability.ThreefoldTiltTransport
import DerivedAlgGeo.AlgebraicGeometry.Numerical.Stability.ThreefoldWallTransport
import DerivedAlgGeo.AlgebraicGeometry.Numerical.Stability.TwistedChern
import DerivedAlgGeo.AlgebraicGeometry.Numerical.Stability.ExponentialTwist
import DerivedAlgGeo.AlgebraicGeometry.Numerical.Stability.WallTransport

/-! # Polarised numerical data

The polarisation and the Mumford slope; the generic surface charge coordinates;
the two `H`-discriminants; the twisted Chern character; and the two supplied
inequalities.

The inequalities are not alike. `BogomolovGiesekerData` is true and merely out
of reach here. `BMTData` is **false in general** — it fails on the blow-up of
`ℙ³` at a point — so it can only ever be hypothesised for one threefold at a
time. See `BMT.lean`.
-/
