/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MITNC-1.1 license, as described in the file LICENSE.md.
-/
import DerivedAlgGeo.AlgebraicGeometry.Modules.Coherent.Affine.Comparison
import DerivedAlgGeo.AlgebraicGeometry.Modules.Coherent.Basic.Isomorphism
import DerivedAlgGeo.AlgebraicGeometry.Modules.Pushforward.Affine

/-!
# Coherence is preserved by pushforward along a finite map of affine schemes

A finite morphism of schemes pushes coherent sheaves to coherent sheaves, and in particular so
does a closed immersion. This file proves the affine case, for a finite ring map
`φ : R ⟶ S`, which is where the mathematical content is: everything else is the descent already
in `Coherent/Descent/Locality.lean` and the chart argument in `Pushforward/Finite.lean`.

## Main definitions

This file introduces no new definitions.

## Main results

* `AlgebraicGeometry.moduleFinite_gammaPushforward_of_finite`,
  `AlgebraicGeometry.isCoherent_pushforward_of_finite` — the finite-ring-map statements.
* `AlgebraicGeometry.moduleFinite_gammaPushforward`,
  `AlgebraicGeometry.isCoherent_pushforward_of_surjective` — their surjective corollaries, the
  closed-immersion case.

## Implementation notes

### The route

Three facts do the work:

* a coherent sheaf on an affine scheme is the tilde of its global sections
  (`Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent`);
* being a tilde is preserved by pushforward along `Spec.map`
  (`AlgebraicGeometry.isIso_fromTildeΓ_pushforward`);
* the global sections of the pushforward are the global sections of the original, with the base
  ring acting through `φ` (`AlgebraicGeometry.gammaPushforwardIso`).

So the pushforward is the tilde of an `R`-module, and coherence reduces to that module being
finitely generated over `R`. That is the only place the hypothesis on `φ` is used, and it is
used through `Module.Finite R S`, so the natural hypothesis is `φ.hom.Finite`, which is what a
finite morphism of schemes supplies chart by chart (`Scheme.Hom.finite_appTop`). Surjectivity,
what a closed immersion supplies, is the corollary `isCoherent_pushforward_of_surjective`.

### Noetherian hypotheses

`R` must be noetherian: finite generation of the pushed-forward module gives finite
*presentation* only there, and coherence in this repository is finite presentation. `S` needs no
hypothesis — `moduleFinite_globalSections` reads finiteness straight off the presentation.

## References

The file cites no literature. It builds on
`AlgebraicGeometry.Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent`,
`AlgebraicGeometry.isIso_fromTildeΓ_pushforward` and `AlgebraicGeometry.gammaPushforwardIso`.

## Tags

coherent sheaf, pushforward, finite morphism, affine scheme, closed immersion
-/

universe u

open CategoryTheory Opposite

namespace AlgebraicGeometry

variable {R S : CommRingCat.{u}} (φ : R ⟶ S)

/-- Global sections of a coherent sheaf stay finitely generated after restriction of scalars
along a finite ring map: `S` is a finite `R`-module, and finiteness composes down the tower.
This is the hypothesis a finite morphism of schemes supplies chart by chart
(`IsFinite.finite_app`); the surjective case below is the closed-immersion special case. -/
theorem moduleFinite_gammaPushforward_of_finite (hφ : φ.hom.Finite)
    (M : (Spec S).Modules) (hM : Scheme.Modules.IsCoherent (Spec S) M) :
    Module.Finite R
      (moduleSpecΓFunctor.obj ((Scheme.Modules.pushforward (Spec.map φ)).obj M)) := by
  have hM' : SheafOfModules.IsFinitePresentation.{u, u, u} M := hM
  haveI : Module.Finite S (moduleSpecΓFunctor.obj M) :=
    Scheme.Modules.moduleFinite_globalSections M hM'
  algebraize [φ.hom]
  haveI : Module.Finite R S := hφ
  -- The tower is not an instance: `ModuleCat.restrictScalars` leaves the carrier alone, so
  -- Mathlib's `RestrictScalars.isScalarTower` does not match. It is `mul_smul` all the same.
  letI : IsScalarTower R S
      ((ModuleCat.restrictScalars φ.hom).obj (moduleSpecΓFunctor.obj M)) :=
    ⟨fun r s x ↦ by
      show (r • s) • (show moduleSpecΓFunctor.obj M from x) = _
      rw [Algebra.smul_def, mul_smul]
      rfl⟩
  haveI : Module.Finite S
      ((ModuleCat.restrictScalars φ.hom).obj (moduleSpecΓFunctor.obj M)) :=
    inferInstanceAs (Module.Finite S (moduleSpecΓFunctor.obj M))
  haveI : Module.Finite R ((ModuleCat.restrictScalars φ.hom).obj (moduleSpecΓFunctor.obj M)) :=
    Module.Finite.trans (R := R) S _
  exact Module.Finite.equiv (gammaPushforwardIso φ M).symm.toLinearEquiv

/-- The surjective case of `moduleFinite_gammaPushforward_of_finite`, which is what a closed
immersion supplies. -/
theorem moduleFinite_gammaPushforward (hφ : Function.Surjective φ.hom)
    (M : (Spec S).Modules) (hM : Scheme.Modules.IsCoherent (Spec S) M) :
    Module.Finite R
      (moduleSpecΓFunctor.obj ((Scheme.Modules.pushforward (Spec.map φ)).obj M)) :=
  moduleFinite_gammaPushforward_of_finite φ (RingHom.Finite.of_surjective φ.hom hφ) M hM

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- **Coherence is preserved by pushforward along a finite map of affine schemes.**

The tilde identification is what makes this true rather than merely plausible: the pushforward
is not coherent because coherence is somehow local along `φ`, it is coherent because it *is* the
tilde of a finitely generated module over a noetherian ring. -/
theorem isCoherent_pushforward_of_finite [IsNoetherianRing R]
    (hφ : φ.hom.Finite) (M : (Spec S).Modules)
    (hM : Scheme.Modules.IsCoherent (Spec S) M) :
    Scheme.Modules.IsCoherent (Spec R)
      ((Scheme.Modules.pushforward (Spec.map φ)).obj M) := by
  have hM' : SheafOfModules.IsFinitePresentation.{u, u, u} M := hM
  haveI : M.IsQuasicoherent := inferInstance
  haveI : IsIso M.fromTildeΓ := Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent M
  haveI : IsIso ((Scheme.Modules.pushforward (Spec.map φ)).obj M).fromTildeΓ :=
    isIso_fromTildeΓ_pushforward φ M
  haveI : Module.Finite R
      (moduleSpecΓFunctor.obj ((Scheme.Modules.pushforward (Spec.map φ)).obj M)) :=
    moduleFinite_gammaPushforward_of_finite φ hφ M hM
  exact (Scheme.coherent (Spec R)).prop_of_iso
    (asIso ((Scheme.Modules.pushforward (Spec.map φ)).obj M).fromTildeΓ)
    (isCoherent_tilde_of_finite
      (moduleSpecΓFunctor.obj ((Scheme.Modules.pushforward (Spec.map φ)).obj M)))

/-- **Coherence is preserved by pushforward along an affine closed immersion**, the surjective
case of `isCoherent_pushforward_of_finite`. -/
theorem isCoherent_pushforward_of_surjective [IsNoetherianRing R]
    (hφ : Function.Surjective φ.hom) (M : (Spec S).Modules)
    (hM : Scheme.Modules.IsCoherent (Spec S) M) :
    Scheme.Modules.IsCoherent (Spec R)
      ((Scheme.Modules.pushforward (Spec.map φ)).obj M) :=
  isCoherent_pushforward_of_finite φ (RingHom.Finite.of_surjective φ.hom hφ) M hM

end AlgebraicGeometry
