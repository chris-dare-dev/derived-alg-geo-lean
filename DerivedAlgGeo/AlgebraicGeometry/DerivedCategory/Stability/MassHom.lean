/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MITNC-1.1 license, as described in the file LICENSE.md.
-/
import DerivedAlgGeo.AlgebraicGeometry.DerivedCategory.Coherent
import DerivedAlgGeo.AlgebraicGeometry.DerivedCategory.Families.CoherentPullback
import DerivedAlgGeo.AlgebraicGeometry.DerivedCategory.Families.FlatPullback
import DerivedAlgGeo.AlgebraicGeometry.DerivedCategory.Stability.BoundedCoherentPullback
import DerivedAlgGeo.AlgebraicGeometry.DerivedCategory.Stability.BoundedCoherentPushforward
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.MassHom.Stable
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.MassHom.Transfer

/-!
# Mass--Hom bounds on bounded coherent derived categories

This file only identifies the geometric test class.  It does not manufacture
Hom-finiteness: a consumer must supply the appropriate geometric finiteness
input before forming a mass--Hom bound.
-/

attribute [local instance] HasDerivedCategory.standard

namespace AlgebraicGeometry.DerivedCategory

open AlgebraicGeometry.DerivedCategory.Families
open AlgebraicGeometry.DerivedCategory.Families.SchemeBaseChange
open CategoryTheory CategoryTheory.Triangulated AlgebraicGeometry

noncomputable section

universe w u u'

/-- Perfect objects viewed inside `Dᵇ(Coh X)`.  The property is the inverse
image of `schemePerfect X` along the fully faithful bounded inclusion. -/
def boundedSchemePerfect (X : Scheme.{u}) [IsLocallyNoetherian X] :
    ObjectProperty (SchemeBoundedCoherentDerivedCategory X) :=
  (schemePerfect X).inverseImage DerivedCategory.Bounded.ι

@[simp]
theorem boundedSchemePerfect_iff (X : Scheme.{u}) [IsLocallyNoetherian X]
    (E : SchemeBoundedCoherentDerivedCategory X) :
    boundedSchemePerfect X E ↔
      schemePerfect X (DerivedCategory.Bounded.ι.obj E) :=
  Iff.rfl

/-- The mass--Hom predicate specialized to perfect test objects in
`Dᵇ(Coh X)`. Hom-finiteness and `k`-linearity stay explicit inputs. -/
abbrev HasPerfectMassHomBound {k : Type w} [Field k]
    (X : Scheme.{u}) [IsLocallyNoetherian X]
    [Linear k (SchemeBoundedCoherentDerivedCategory X)]
    [CategoryTheory.SerreFunctor.HomFinite k
      (SchemeBoundedCoherentDerivedCategory X)]
    {Λ : Type u'} [AddCommGroup Λ]
    {v : K₀ (SchemeBoundedCoherentDerivedCategory X) →+ Λ}
    (σ : StabilityCondition.WithClassMap
      (SchemeBoundedCoherentDerivedCategory X) v) : Prop :=
  σ.HasMassHomBound (k := k) (boundedSchemePerfect X)

/-- Remark 7.2: stable-target bounds on a classically generating collection
give the perfect mass--Hom bound.  Classical generation is kept as the
explicit equality `G.triangEnvelope = boundedSchemePerfect X`; this abstract
adapter does not manufacture a geometric generating theorem. -/
theorem hasPerfectMassHomBound_of_stable_generators
    {k : Type w} [Field k]
    (X : Scheme.{u}) [IsLocallyNoetherian X]
    [Linear k (SchemeBoundedCoherentDerivedCategory X)]
    [∀ n : ℤ,
      (shiftFunctor (SchemeBoundedCoherentDerivedCategory X) n).Linear k]
    [CategoryTheory.SerreFunctor.HomFinite k
      (SchemeBoundedCoherentDerivedCategory X)]
    {Λ : Type u'} [AddCommGroup Λ]
    {v : K₀ (SchemeBoundedCoherentDerivedCategory X) →+ Λ}
    (σ : StabilityCondition.WithClassMap
      (SchemeBoundedCoherentDerivedCategory X) v)
    (G : ObjectProperty (SchemeBoundedCoherentDerivedCategory X))
    (hG : G.triangEnvelope = boundedSchemePerfect X)
    (hJH : σ.slicing.HasJordanHolderFiltrations)
    (hstable : σ.HasStableMassHomBound (k := k) G) :
    HasPerfectMassHomBound (k := k) X σ := by
  change σ.HasMassHomBound (k := k) (boundedSchemePerfect X)
  rw [← hG]
  exact hstable.triangEnvelope hJH

/-! ## Finite pullback transfer -/

/-- **The finite-morphism pullback half of Lemma 7.4, with its two unfinished
geometric inputs explicit.**

For a finite morphism, `boundedCoherentDerivedPushforward f` is the actual
exact direct image through which `f^♯σ` is constructed.  Any linear left adjoint `pull`
transfers the mass--Hom bound provided its perfect images classically generate
the source perfect test class.

The repository does not construct the required bounded coherent derived
pullback for an arbitrary finite morphism: `perfectDerivedPullback` is defined
only under the exact coherent-pullback contract and has domain `Perf`, whereas
the adjunction here is against all of `Dᵇ(Coh)`.  Accordingly `pull`, `adj`, and
the generation containment are parameters rather than manufactured instances. -/
theorem hasPerfectMassHomBound_finitePullback
    {S : Scheme.{u}} {T U : SchemeBaseChange S} (f : T ⟶ U)
    [IsLocallyNoetherian T.left] [IsLocallyNoetherian U.left]
    [IsFinite f.left]
    {k : Type w} [Field k]
    [Linear k T.BoundedCoherentDerivedFiber]
    [Linear k U.BoundedCoherentDerivedFiber]
    [∀ n : ℤ, (shiftFunctor T.BoundedCoherentDerivedFiber n).Linear k]
    [CategoryTheory.SerreFunctor.HomFinite k T.BoundedCoherentDerivedFiber]
    [CategoryTheory.SerreFunctor.HomFinite k U.BoundedCoherentDerivedFiber]
    {Λ : Type u'} [AddCommGroup Λ]
    {v : K₀ U.BoundedCoherentDerivedFiber →+ Λ}
    (σ : StabilityCondition.WithClassMap U.BoundedCoherentDerivedFiber v)
    (hσ : HasPerfectMassHomBound (k := k) U.left σ)
    (hpre : BoundedCoherentPushforwardPreimageData f σ.slicing)
    (pull : U.BoundedCoherentDerivedFiber ⥤ T.BoundedCoherentDerivedFiber)
    [pull.Additive] [pull.Linear k]
    (adj : pull ⊣ boundedCoherentDerivedPushforward f)
    (hgen : boundedSchemePerfect T.left ≤
      ((boundedSchemePerfect U.left).map pull).triangEnvelope) :
    HasPerfectMassHomBound (k := k) T.left
      (σ.boundedCoherentPullback f hpre) := by
  change (σ.preimage (boundedCoherentDerivedPushforward f)
    hpre.preimageData).HasMassHomBound (k := k) (boundedSchemePerfect T.left)
  exact hσ.preimage adj hpre.preimageData hgen

/-! ## Flat pushforward transfer -/

/-- **The transfer core of the faithfully-flat half of Lemma 7.4, with the
lower shriek and its generation input explicit.**

Flatness is the hypothesis this statement uses: it supplies the exact bounded
coherent pullback `f^*` that detects `f_♯σ`, through `isExactPullbackOfFlat`
and `hasCoherentPullbackOfIsExactPullback`.  Given a linear left adjoint
`lowerShriek ⊣ f^*`, the abstract preimage theorem transfers a perfect
mass--Hom bound once the `lowerShriek` images of perfect tests generate the
target perfect class.

**Why surjectivity is not a hypothesis here.**  Lemma 7.4(2) assumes `f`
faithfully flat with relative dualizing complex `ω_f^•` in `D_perf`, and those
two extra assumptions do exactly two jobs.  The dualizing complex builds
`f_! = f_*(- ⊗ ω_f^•)` together with its adjunction against `f^*`; surjectivity
makes `f^*` conservative on `Dqc`, which is what the Neeman--Ravenel criterion
turns into the statement that `f_!` carries a classical generator of `Perf T`
to one of `Perf U`.  Both jobs are discharged into explicit parameters here --
`lowerShriek` and `adj` for the first, `hgen` for the second -- because the
repository owns neither construction.  A `Surjective f.left` binder would
therefore be inert: it is the hypothesis of results this statement assumes
rather than proves, and carrying it would claim a geometric input the proof
never consumes.  Those two constructions -- `f_!` with its adjunction, and the
generation statement -- are the remaining geometric inputs; discharging them is
what earns back the faithfully flat hypothesis, and the name, on a downstream
theorem. -/
theorem hasPerfectMassHomBound_flatPushforward
    {S : Scheme.{u}} {T U : SchemeBaseChange S} (f : T ⟶ U)
    [IsLocallyNoetherian T.left] [IsLocallyNoetherian U.left]
    [Flat f.left]
    {k : Type w} [Field k]
    [Linear k T.BoundedCoherentDerivedFiber]
    [Linear k U.BoundedCoherentDerivedFiber]
    [∀ n : ℤ, (shiftFunctor U.BoundedCoherentDerivedFiber n).Linear k]
    [CategoryTheory.SerreFunctor.HomFinite k T.BoundedCoherentDerivedFiber]
    [CategoryTheory.SerreFunctor.HomFinite k U.BoundedCoherentDerivedFiber]
    {Λ : Type u'} [AddCommGroup Λ]
    {v : K₀ T.BoundedCoherentDerivedFiber →+ Λ}
    (σ : StabilityCondition.WithClassMap T.BoundedCoherentDerivedFiber v)
    (hσ : HasPerfectMassHomBound (k := k) T.left σ)
    (hpre : BoundedCoherentPullbackPreimageData f σ.slicing)
    (lowerShriek : T.BoundedCoherentDerivedFiber ⥤
      U.BoundedCoherentDerivedFiber)
    [lowerShriek.Additive] [lowerShriek.Linear k]
    (adj : lowerShriek ⊣ boundedCoherentDerivedPullback f)
    (hgen : boundedSchemePerfect U.left ≤
      ((boundedSchemePerfect T.left).map lowerShriek).triangEnvelope) :
    HasPerfectMassHomBound (k := k) U.left
      (σ.boundedCoherentPushforward f hpre) := by
  change (σ.preimage (boundedCoherentDerivedPullback f)
    hpre.preimageData).HasMassHomBound (k := k) (boundedSchemePerfect U.left)
  exact hσ.preimage adj hpre.preimageData hgen

end


end AlgebraicGeometry.DerivedCategory
