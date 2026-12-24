/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MITNC-1.1 license, as described in the file LICENSE.md.
-/
import DerivedAlgGeo.Algebra.Homology.DerivedCategory.Ext.FiniteGenerators
import DerivedAlgGeo.AlgebraicGeometry.Cohomology.Finiteness.RestrictedTwistExt
import DerivedAlgGeo.AlgebraicGeometry.Modules.Coherent.Linear

/-!
# Coherent Ext-finiteness from restricted-twist presentations

This file connects projective presentations of a variety to the generic quotient-generator
dévissage for Ext. It gives two reductions:

1. coherent presentations whose middle terms have finite ambient Ext imply degreewise finite
   ambient Ext between arbitrary coherent sheaves;
2. the restricted-twist presentations constructed by a `ProjectivePresentation`, together with
   restricted-twist Ext-finiteness, reduce that hypothesis to the closed-immersion
   pullback/pushforward counit being epi.

That counit premise is discharged in `RestrictedTwistPresentation` through faithfulness of
closed-immersion pushforward. The reductions here remain useful independently, while
`module_finite_ambientExt` gives their unconditional projective-variety specialization.

## Main definitions

This file introduces no new definitions.

## Main results

* `AlgebraicGeometry.ProjectivePresentation.module_finite_ambientExt_of_coherent_presentations`
  derives degreewise finite ambient Ext from coherent quotient presentations.
* `AlgebraicGeometry.ProjectivePresentation.module_finite_ambientExt_of_restrictedTwists`
  reduces this to the closed-immersion counit and Ext-finiteness of restricted twists.
* `AlgebraicGeometry.ProjectivePresentation.module_finite_ambientExt_of_counit_epi`
  needs only the counit premise.
* `AlgebraicGeometry.ProjectivePresentation.module_finite_ambientExt` is the unconditional
  statement for a projective variety.

## Implementation notes

### Remaining geometric boundary

The restricted-twist premise is discharged by `module_finite_restrictedTwistExt`, and the counit
epimorphism follows without the unavailable stronger comparison `ι^* ι_* F ≅ F`. Two geometric
inputs are not supplied here:

* these theorems concern Ext in `X.Modules`. Passing to Ext internal to `Coh X` still requires
  the non-affine `CoherentExtComparison X`;
* degreewise finiteness alone does not give the finite degree support required by
  `DerivedCategory.ExtFiniteBounded.of_ext`.  A geometric regularity/global-dimension bound
  remains necessary.

The file therefore assumes no Grothendieck boundedness, postulates no class map, and installs no
`MuHNInput` instance.

## References

The dévissage is `Ext.module_finite_of_quotient_generators`; the presentations come from
`ProjectivePresentation.exists_shortExact_coproduct_restrictedTwist_of_counit_epi`, and the
counit is epi by `Scheme.Modules.pullbackPushforwardAdjunction_counit_epi_of_isClosedImmersion`.

## Tags

Ext, coherent sheaf, projective variety, restricted twist, finite-dimensional
-/

universe u

open CategoryTheory CategoryTheory.Limits Abelian
open scoped AlgebraicGeometry

namespace AlgebraicGeometry.ProjectivePresentation

attribute [local instance] HasDerivedCategory.standard
  CategoryTheory.hasExt_of_hasDerivedCategory

variable {k : Type u} [Field k] {X : Scheme.{u}}
  [X.Over (Spec (CommRingCat.of k))] [IsVariety k X]

/-- Degreewise ambient Ext-finiteness follows from coherent quotient presentations whose middle
terms have finite ambient Ext against every coherent target.

The kernel stays coherent because the presentation lives in `Coh X`; exactness is transported to
`X.Modules` by the exact inclusion. -/
theorem module_finite_ambientExt_of_coherent_presentations
    (hpresentation : ∀ F : Coh X,
      ∃ (S : ShortComplex (Coh X)) (_ : S.ShortExact) (_ : S.X₃ ≅ F),
        ∀ (G : Coh X) (n : ℕ), Module.Finite k
          (Ext.{u + 1} ((Coh.ι X).obj S.X₂) ((Coh.ι X).obj G) n))
    (F G : Coh X) (n : ℕ) :
    Module.Finite k (Ext.{u + 1} ((Coh.ι X).obj F) ((Coh.ι X).obj G) n) := by
  letI hExtStandard : HasExt.{u + 1} X.Modules := HasExt.standard X.Modules
  apply Ext.module_finite_of_quotient_generators (Q := Scheme.coherent X) ?_
    ((Coh.ι X).obj F) ((Coh.ι X).obj G) F.property G.property n
  intro M hM
  obtain ⟨S, hS, e, hfinite⟩ := hpresentation ⟨M, hM⟩
  refine ⟨S.map (Coh.ι X), Coh.shortExact_map_ι X hS, (Coh.ι X).mapIso e,
    S.X₁.property, ?_⟩
  intro N hN j
  exact hfinite ⟨N, hN⟩ j

/-- **Projective coherent Ext-finiteness reduced to the two missing restricted-twist inputs.**

The counit premise turns Serre's ambient projective-space quotient into a quotient on `X`.
The second premise asks only for degreewise ambient Ext-finiteness from the negative restricted
twists that occur in that quotient.  Finite coproduct compatibility and the long exact Ext
sequence then give the conclusion for all coherent source and target sheaves. -/
theorem module_finite_ambientExt_of_restrictedTwists
    (P : AlgebraicGeometry.ProjectivePresentation k X) [Nontrivial P.index]
    (hcounit : ∀ F : Coh X, Epi
      ((Scheme.Modules.pullbackPushforwardAdjunction P.embedding).counit.app
        ((Coh.ι X).obj F)))
    (htwist : ∀ (N : ℕ), 1 ≤ N → ∀ (G : Coh X) (n : ℕ), Module.Finite k
      (Ext.{u + 1}
        ((Coh.ι X).obj (P.restrictedTwist (-(N : ℤ)))) ((Coh.ι X).obj G) n))
    (F G : Coh X) (n : ℕ) :
    Module.Finite k (Ext.{u + 1} ((Coh.ι X).obj F) ((Coh.ι X).obj G) n) := by
  letI hExtStandard : HasExt.{u + 1} X.Modules := HasExt.standard X.Modules
  apply module_finite_ambientExt_of_coherent_presentations ?_ F G n
  intro E
  obtain ⟨S, hS, e, N, hN, I, hI, hmiddle⟩ :=
    P.exists_shortExact_coproduct_restrictedTwist_of_counit_epi E (hcounit E)
  refine ⟨S, hS, e, ?_⟩
  intro T j
  letI := Fintype.ofFinite I
  let A : I → X.Modules :=
    fun _ ↦ (Coh.ι X).obj (P.restrictedTwist (-(N : ℤ)))
  let eMiddle : (Coh.ι X).obj S.X₂ ≅ ∐ A :=
    (Coh.ι X).mapIso (eqToIso hmiddle) ≪≫
      PreservesCoproduct.iso (Coh.ι X)
        (fun _ : I ↦ P.restrictedTwist (-(N : ℤ)))
  letI : Module.Finite k (Ext.{u + 1} (∐ A) ((Coh.ι X).obj T) j) :=
    @Ext.module_finite_coproduct_left k _ X.Modules _ _ _ hExtStandard I inferInstance
      A ((Coh.ι X).obj T) j (fun _ ↦ htwist N hN T j)
  exact Module.Finite.equiv (Ext.precompLinearEquiv (S := k) eMiddle ((Coh.ι X).obj T) j)

/-- **Projective coherent ambient Ext-finiteness assembled from the closed-immersion counit.**

Restricted twists have finite ambient Ext by `module_finite_restrictedTwistExt`, so the only
explicit premise of this reduction is that the pullback/pushforward counit of the chosen
projective closed immersion is epi on coherent sheaves. That premise is discharged by
`Scheme.Modules.pullbackPushforwardAdjunction_counit_epi_of_isClosedImmersion`; the theorem below
packages the unconditional specialization. -/
theorem module_finite_ambientExt_of_counit_epi
    (P : AlgebraicGeometry.ProjectivePresentation k X) [Nontrivial P.index]
    (hcounit : ∀ F : Coh X, Epi
      ((Scheme.Modules.pullbackPushforwardAdjunction P.embedding).counit.app
        ((Coh.ι X).obj F)))
    (F G : Coh X) (n : ℕ) :
    Module.Finite k (Ext.{u + 1} ((Coh.ι X).obj F) ((Coh.ι X).obj G) n) :=
  P.module_finite_ambientExt_of_restrictedTwists hcounit
    (fun N _hN T j ↦ P.module_finite_restrictedTwistExt (-(N : ℤ)) T j) F G n

/-- **Ambient Ext between coherent sheaves on a projective variety is finite-dimensional in
every degree.**

The restricted-twist generator calculation supplies finite Ext for each presentation term, and
faithfulness of pushforward along the chosen projective closed immersion makes the adjunction
counit epic. This is degreewise finiteness only: no finite cohomological-amplitude claim is made. -/
theorem module_finite_ambientExt
    (P : AlgebraicGeometry.ProjectivePresentation k X) [Nontrivial P.index]
    (F G : Coh X) (n : ℕ) :
    Module.Finite k (Ext.{u + 1} ((Coh.ι X).obj F) ((Coh.ι X).obj G) n) :=
  P.module_finite_ambientExt_of_counit_epi
    (fun E ↦
      Scheme.Modules.pullbackPushforwardAdjunction_counit_epi_of_isClosedImmersion
        P.embedding ((Coh.ι X).obj E)) F G n

end AlgebraicGeometry.ProjectivePresentation
