/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MITNC-1.1 license, as described in the file LICENSE.md.
-/
import DerivedAlgGeo.AlgebraicGeometry.DerivedCategory.Stability.K3MukaiTilt
import DerivedAlgGeo.AlgebraicGeometry.Moduli.PerfectComplex.Boundedness
import DerivedAlgGeo.Analysis.Complex.NormSum
import DerivedAlgGeo.Analysis.Convex.ComplexPolygonalPath.Perimeter
import DerivedAlgGeo.Analysis.StableNorm.Basic
import DerivedAlgGeo.Analysis.StableNorm.Extension
import DerivedAlgGeo.CategoryTheory.Abelian.Stability.HNPolygon
import DerivedAlgGeo.CategoryTheory.Abelian.Stability.SimpleCharge
import DerivedAlgGeo.CategoryTheory.Triangulated.SphericalTwist.Mukai
import DerivedAlgGeo.CategoryTheory.Triangulated.SphericalTwist.StabilityAction
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.CentralCharge.Mukai.Positivity
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Foundation.Deformation.LocalComparison
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Foundation.Deformation.LocalHomeomorphism
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Foundation.Deformation.SeminormComparison
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Foundation.Deformation.SlicingDistance
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Foundation.Deformation.Theorem
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Gluing.Slicing
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Gluing.StabilityCondition
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Gluing.Subcategory
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Mass.Basic
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Mass.DirectSum
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Mass.Equality
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Mass.Generator
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Mass.Subadditivity.Triangle.Consequences
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Mass.Subadditivity.Triangle.HeartObservable
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Mass.Subadditivity.Triangle.MassTransport
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Metric.Distance.Basic
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Metric.Distance.Separation
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Metric.Distance.Topology
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Support.Deformation
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Support.Lattice
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Support.LocallyFinite
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Support.Near
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Symmetry.Autoequivalence.Slicing.Transport
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Symmetry.Autoequivalence.Stability.Transport
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Symmetry.Combined.Action
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Symmetry.Complex
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Symmetry.GLTilde.Action.Stability
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Weak.Heart.Equivalence
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Weak.Heart.EquivalenceReverse
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Weak.Support.Predicate.Finite
import DerivedAlgGeo.LinearAlgebra.Matrix.GeneralLinearGroup.UniversalCover.Surjectivity
import DerivedAlgGeo.LinearAlgebra.QuadraticForm.PositiveFrameOpen

/-!
# Names cited by an external ledger

An external ledger of results cites these 77 declarations by name. Each `#check` stops elaborating
when its declaration is renamed or removed, so a change which breaks a citation fails the build of
this file instead of leaving the ledger stale. The file is generated from the ledger: a rename
changes the ledger and this file together.
-/

#guard_msgs (drop info) in #check @AlgebraicGeometry.DerivedCategory.Stability.K3MukaiTilt.SlopeNormalization.tiltStabilityFunction
#guard_msgs (drop info) in #check @AlgebraicGeometry.PointwiseFiniteTypeCover
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.AbelianHNFiltration.hnPolygon_le_of_polygonVertex_isMax
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.AbelianHNFiltration.polygonLength_eq_mass
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.AbelianHNFiltration.subobjectCharge_exists_strict_support
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.AbelianHNFiltration.subobjectCharge_le_of_polygonVertex_isMax
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.ComplexPolygonalPath.length_le_of_convexHull_subset
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.HNFiltration.mapF
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap.isLocallyFinite_of_hasSupportProperty
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.RelativeSlicing.ofSlicing
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.RelativeSlicing.ofSlicing_hasSupport
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.RelativeSlicing.ofSlicing_isCompatible
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.SlicingGluingData.phiPlus_eq_max
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.SlicingGluingData.slicing
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.SlicingGluingData.stabilityCondition
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.SlicingGluingData.stabilityMass_eq_add
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.SphericalTwist.MukaiRealization.map_twistK₀
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.SphericalTwist.TwistShaped.act_Z
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.SphericalTwist.TwistShaped.lam_lam
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.StabilityCondition.WithClassMap.ComplexQuotient
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.StabilityCondition.WithClassMap.HasSupportPropertyAlong
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.StabilityCondition.WithClassMap.componentQuotient
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.StabilityCondition.WithClassMap.deformation
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.StabilityCondition.WithClassMap.deformedOfSupport
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.StabilityCondition.WithClassMap.eq_of_same_Z_near
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.StabilityCondition.WithClassMap.hasSupportPropertyAlong_of_near
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.StabilityCondition.WithClassMap.mem_slicing_of_heart_isSemistable
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.StabilityCondition.WithClassMap.mul_supportConstant_le_supportConstant_of_near
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.StabilityCondition.WithClassMap.mul_supportConstant_mul_norm_le_of_near
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.StabilityCondition.WithClassMap.observableStabilityFunctionOnHeart
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.StabilityCondition.WithClassMap.observableStabilityFunctionOnHeart_isSemistable_of_mem_P
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.StabilityCondition.WithClassMap.semistableClasses
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.StabilityCondition.WithClassMap.slicingDist_deformed_le
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.StabilityCondition.WithClassMap.stabilitySeminorm_le_of_norm_le
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.StabilityCondition.WithClassMap.supportConstant
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.StabilityCondition.WithClassMap.supportConstant_pos
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.WeakStabilityCondition.FiniteLength.chargeOf
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.WeakStabilityCondition.StabilityCondition.GroupAction.AutPair.act_stabilityMass
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.WeakStabilityCondition.StabilityCondition.GroupAction.AutPair.act_stabilityMass_functor_obj
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.WeakStabilityCondition.StabilityCondition.GroupAction.exact_deckHom_toMatHom
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.WeakStabilityCondition.StabilityCondition.GroupAction.smulCommClassGLTildeAutPairQuot
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.WeakStabilityCondition.StabilityCondition.GroupAction.stabMulAction
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.WeakStabilityCondition.Support.HasSupportProperty.finite_classes
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.WeakStabilityCondition.WeakPreStabilityCondition.weakStabilityFunctionOnHeart_isSemistable_iff
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.WeakStabilityCondition.WeakStabilityFunction.ReverseSlicingObligations.toSlicing
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.actStabAut
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.basisNhd_subset_connectedComponent_small
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.centralChargeIsLocalHomeomorphOnConnectedComponents
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.charge_eq_norm_mul_exp
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.exists_stabilityMass_le_mul_of_le
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.exists_stabilityMass_le_mul_of_le_of_retracts
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.intervalProp_of_semistable_slicingDist
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.isTriangulated_massBoundedBy
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.massBoundedBy
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.massDist_le_stabilityDist
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.norm_Z_le_of_tau_semistable
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.norm_charge_eq_stabilityMass_toReal_iff
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.norm_charge_le_stabilityMass_toReal
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.norm_le_of_hn_width
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.stabilityDist
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.stabilityDist_eq_zero_iff
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.stabilityDistanceTopologyCompatible
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.stabilityMassTriangleInequality
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.stabilityMass_shift
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.stabilityMass_toReal_biprod
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.stabilityMass_toReal_le_of_mem_basisNhd
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.stabilityMass_toReal_le_of_retract
#guard_msgs (drop info) in #check @Complex.exp_pi_mul_I_eq_exp_pi_mul_I_iff
#guard_msgs (drop info) in #check @Complex.norm_sum_eq_sum_norm_iff
#guard_msgs (drop info) in #check @Mukai.re_expCharge_pos_of_neg_one
#guard_msgs (drop info) in #check @Mukai.two_mul_re_expCharge
#guard_msgs (drop info) in #check @PeriodDomain.isOpen_setOf_isPositiveFrame
#guard_msgs (drop info) in #check @StableNorm.IsExtendable.extendSeminorm
#guard_msgs (drop info) in #check @StableNorm.IsExtendable.extend_eq_extend
#guard_msgs (drop info) in #check @StableNorm.IsExtendable.le_extend_of_cobounded
#guard_msgs (drop info) in #check @StableNorm.IsSymmSubadditive.tendsto_stableNorm
#guard_msgs (drop info) in #check @StableNorm.stableNorm
