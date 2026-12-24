/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MITNC-1.1 license, as described in the file LICENSE.md.
-/
import DerivedAlgGeo.AlgebraicGeometry.Variety.Basic
import DerivedAlgGeo.AlgebraicGeometry.Modules.Coherent.Abelian.Basic
import DerivedAlgGeo.CategoryTheory.GrothendieckGroup.Abelian
import DerivedAlgGeo.AlgebraicGeometry.Cohomology.EulerCharacteristic.Basic
import DerivedAlgGeo.AlgebraicGeometry.Numerical.Core.CharacteristicClasses
import DerivedAlgGeo.AlgebraicGeometry.Numerical.Core.Definitions

/-!
# Realizing a geometric variety numerically

`Variety.NumericalHypotheses` is the first explicit bridge from the geometric half of
DerivedAlgGeo to the numerical half. Its source is a genuine variety over `k` and coherent
sheaves on its underlying scheme. Its target is a numerical intersection ring `A`, a numerical
Grothendieck group `N`, and ultimately a `NumericalVarietyData n A N`.

## Main definitions

* `Variety.NumericalHypotheses`: the supplied realization inputs -- a numerical ring
  presentation, a class map out of `K₀Ab (Coh X)`, rank, Chern classes of numerical classes and
  of coherent sheaves, tangent Chern classes, and an Euler characteristic, with their
  compatibilities.
* `Variety.NumericalHypotheses.SatisfiesHRR`: Hirzebruch--Riemann--Roch, kept as a separate
  property.
* `Variety.NumericalHypotheses.toNumericalVariety`: the `NumericalVarietyData` whose
  Chern-character and Todd components are the universal expressions in the supplied Chern
  classes.
* `Variety.NumericalHypotheses.classOf` and
  `Variety.NumericalHypotheses.coherentEulerCharacteristic`: the numerical class and the
  geometric Euler characteristic of a coherent sheaf.

## Main results

* `Variety.NumericalHypotheses.toNumericalVariety_satisfiesHRR`: a geometric HRR proof gives
  the numerical HRR witness.
* `Variety.NumericalHypotheses.toNumericalVariety_chComp_two` through `_four` and
  `Variety.NumericalHypotheses.toNumericalVariety_toddComp_two` through `_four`: the explicit
  component formulas.
* `Variety.NumericalHypotheses.classOf_iso` and `Variety.NumericalHypotheses.classOf_shortExact`:
  the numerical class is isomorphism invariant and additive in short exact sequences.
* `Variety.NumericalHypotheses.chernCharacter_classOf` and
  `Variety.NumericalHypotheses.chi_classOf`: the numerical Chern character and Euler
  characteristic of a coherent sheaf are its geometric ones.
* `Variety.NumericalHypotheses.coherentChernCharacter_shortExact` and
  `Variety.NumericalHypotheses.coherentEulerCharacteristic_shortExact`, with their `_iso`
  companions: the geometric invariants descend through the Grothendieck group.

## Implementation notes

### Direction of construction

The important direction of construction is encoded in the fields:

* coherent sheaves map to numerical classes through `K₀Ab (Coh X)`, hence invariant under
  isomorphism and additive in short exact sequences;
* Chern classes are primary inputs;
* `chComp` is computed from those Chern classes by the universal formulas in
  `AlgebraicGeometry/Numerical/Core/CharacteristicClasses.lean`;
* `toddComp` is computed from the Chern classes of the tangent bundle;
* geometric Chern classes and Euler characteristics agree with their numerical descendants.

### What remains to be proved

The remaining hard mathematics is visible rather than hidden. A realization must still prove
gradedness, additivity of the computed Chern character, and Hirzebruch--Riemann--Roch. Those
proofs need geometric Chern-class and Riemann--Roch theories that this file does not provide.

### The codimension bound

The characteristic-class API is complete through codimension four, so this structure records
`n ≤ 4`. Extending the universal power-series implementation removes that bound without
changing the realization structure conceptually.

## References

This file targets `Numerical.NumericalVarietyData` and uses `Numerical.ChernClassData`,
`CategoryTheory.K₀Ab` and `Cohomology.FiniteCohomology.eulerCharacteristic`.

## Tags

numerical variety, Chern class, Chern character, Todd class, Grothendieck group,
Hirzebruch-Riemann-Roch
-/

universe u v

open CategoryTheory

namespace AlgebraicGeometry

namespace Variety

open Numerical Numerical.NumericalRingData

variable {k : Type u} [Field k]

variable (k) in
/-- Supplied hypotheses exhibiting how a geometric variety descends to a numerical variety.

`NumericalRingData n A` is an input because constructing the numerical intersection ring is a
separate geometric task. This structure then derives the numerical Chern character and Todd
components from Chern-class data and packages all compatibility obligations needed for
`NumericalVarietyData`. -/
structure NumericalHypotheses (X : Scheme.{u}) [X.Over (Spec (CommRingCat.of k))] [IsVariety k X] (n : ℕ) (A : Type u) (N : Type v)
    [CommRing A] [Algebra ℚ A] [AddCommGroup N] where
  /-- The selected numerical intersection-ring presentation. -/
  ring : NumericalRingData n A
  /-- The component formulas currently supplied cover every codimension of `X`. -/
  dimension_le_four : n ≤ 4
  /-- The numerical class, as a hom out of the Grothendieck group of `Coh X`.

  Isomorphism invariance and short-exact additivity of the numerical class are
  not separate inputs: they are `K₀Ab.of_iso` and `K₀Ab.of_shortExact` composed
  with this hom, proved below as `classOf_iso` and `classOf_shortExact`. -/
  classOfHom : K₀Ab (Coh X) →+ N
  /-- Rank on the numerical Grothendieck group. -/
  rank : N →+ ℤ
  /-- Chern classes of a numerical class. -/
  chernClasses : N → ChernClassData A
  /-- The rank stored with the Chern classes agrees with numerical rank. -/
  chernClasses_rank : ∀ E : N, (chernClasses E).rank = rank E
  /-- Chern classes constructed geometrically for coherent sheaves. -/
  coherentChernClasses : Coh X → ChernClassData A
  /-- Geometric Chern classes descend through the numerical class map. -/
  coherentChernClasses_classOf : ∀ F : Coh X,
    chernClasses (classOfHom (K₀Ab.of F)) = coherentChernClasses F
  /-- The universally computed Chern-character components have the expected grading. -/
  chernCharacter_mem : ∀ (E : N) (i : ℕ),
    ChernClassData.chernCharacterComponent (chernClasses E) i ∈ ring.piece i
  /-- The universally computed Chern character is additive on numerical classes. -/
  chernCharacter_add : ∀ (E F : N) (i : ℕ),
    ChernClassData.chernCharacterComponent (chernClasses (E + F)) i =
      ChernClassData.chernCharacterComponent (chernClasses E) i +
        ChernClassData.chernCharacterComponent (chernClasses F) i
  /-- Chern classes of the tangent bundle, used to compute the Todd class. -/
  tangentChernClasses : ChernClassData A
  /-- The universally computed Todd components have the expected grading. -/
  todd_mem : ∀ i : ℕ,
    ChernClassData.toddComponent tangentChernClasses i ∈ ring.piece i
  /-- Euler characteristic on numerical classes. -/
  chi : N →+ ℤ
  /-- Finite-dimensional derived cohomology from which the geometric Euler characteristic is
  constructed. -/
  finiteCohomology : Cohomology.FiniteCohomology k X
  /-- The cohomological Euler characteristic descends through the numerical class map. -/
  coherentEulerCharacteristic_classOf : ∀ F : Coh X,
    chi (classOfHom (K₀Ab.of F)) = finiteCohomology.eulerCharacteristic F

namespace NumericalHypotheses

variable {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))] [IsVariety k X] {n : ℕ} {A : Type u} {N : Type v}
variable [CommRing A] [Algebra ℚ A] [AddCommGroup N]

/-- Hirzebruch--Riemann--Roch as a property of the supplied numerical hypotheses, kept
separate from the selected realization. -/
structure SatisfiesHRR (D : NumericalHypotheses k X n A N) : Prop where
  eq : ∀ E : N, (D.chi E : ℚ) = D.ring.degree
    ((∑ i ∈ Finset.range (n + 1),
        ChernClassData.chernCharacterComponent (D.chernClasses E) i) *
      (∑ j ∈ Finset.range (n + 1),
        ChernClassData.toddComponent D.tangentChernClasses j))

/-- The geometric Euler characteristic used by a numerical realization, constructed from its
finite-dimensional derived cohomology. -/
noncomputable abbrev coherentEulerCharacteristic (D : NumericalHypotheses k X n A N) :
    Coh X → ℤ :=
  D.finiteCohomology.eulerCharacteristic

/-- Construct the numerical variety certified by geometric `NumericalHypotheses`.

The Chern-character and Todd components are not independent fields here: they are
definitionally the universal expressions in the supplied Chern classes. -/
@[reducible]
noncomputable def toNumericalVariety (D : NumericalHypotheses k X n A N) : NumericalVarietyData n A N where
  ring := D.ring
  rank := D.rank
  chComp := fun E i => ChernClassData.chernCharacterComponent (D.chernClasses E) i
  chComp_mem := D.chernCharacter_mem
  chComp_zero := by
    intro E
    rw [ChernClassData.chernCharacterComponent_zero, D.chernClasses_rank]
  chComp_add := D.chernCharacter_add
  toddComp := ChernClassData.toddComponent D.tangentChernClasses
  toddComp_mem := D.todd_mem
  toddComp_zero := ChernClassData.toddComponent_zero _
  chi := D.chi

/-- A geometric HRR proof induces the proposition-valued numerical HRR witness. -/
theorem toNumericalVariety_satisfiesHRR (D : NumericalHypotheses k X n A N)
    (hD : SatisfiesHRR D) : D.toNumericalVariety.SatisfiesHRR :=
  ⟨hD.eq⟩

@[simp] theorem toNumericalVariety_rank (D : NumericalHypotheses k X n A N) :
    D.toNumericalVariety.rank = D.rank := rfl

@[simp] theorem toNumericalVariety_chComp (D : NumericalHypotheses k X n A N) (E : N) (i : ℕ) :
    D.toNumericalVariety.chComp E i =
      ChernClassData.chernCharacterComponent (D.chernClasses E) i := rfl

@[simp] theorem toNumericalVariety_toddComp (D : NumericalHypotheses k X n A N) (i : ℕ) :
    D.toNumericalVariety.toddComp i =
      ChernClassData.toddComponent D.tangentChernClasses i := rfl

/-- The second Chern-character component produced by a realization. -/
theorem toNumericalVariety_chComp_two (D : NumericalHypotheses k X n A N) (E : N) :
    D.toNumericalVariety.chComp E 2 = algebraMap ℚ A (1 / 2) *
      ((D.chernClasses E).c 1 ^ 2 - 2 * (D.chernClasses E).c 2) := rfl

/-- The third Chern-character component produced by a realization. -/
theorem toNumericalVariety_chComp_three (D : NumericalHypotheses k X n A N) (E : N) :
    D.toNumericalVariety.chComp E 3 = algebraMap ℚ A (1 / 6) *
      ((D.chernClasses E).c 1 ^ 3
        - 3 * (D.chernClasses E).c 1 * (D.chernClasses E).c 2
        + 3 * (D.chernClasses E).c 3) := rfl

/-- The fourth Chern-character component produced by a realization. -/
theorem toNumericalVariety_chComp_four (D : NumericalHypotheses k X n A N) (E : N) :
    D.toNumericalVariety.chComp E 4 = algebraMap ℚ A (1 / 24) *
      ((D.chernClasses E).c 1 ^ 4
        - 4 * (D.chernClasses E).c 1 ^ 2 * (D.chernClasses E).c 2
        + 2 * (D.chernClasses E).c 2 ^ 2
        + 4 * (D.chernClasses E).c 1 * (D.chernClasses E).c 3
        - 4 * (D.chernClasses E).c 4) := rfl

/-- The second Todd component produced from the tangent Chern classes. -/
theorem toNumericalVariety_toddComp_two (D : NumericalHypotheses k X n A N) :
    D.toNumericalVariety.toddComp 2 = algebraMap ℚ A (1 / 12) *
      (D.tangentChernClasses.c 1 ^ 2 + D.tangentChernClasses.c 2) := rfl

/-- The third Todd component produced from the tangent Chern classes. -/
theorem toNumericalVariety_toddComp_three (D : NumericalHypotheses k X n A N) :
    D.toNumericalVariety.toddComp 3 = algebraMap ℚ A (1 / 24) *
      (D.tangentChernClasses.c 1 * D.tangentChernClasses.c 2) := rfl

/-- The fourth Todd component produced from the tangent Chern classes. -/
theorem toNumericalVariety_toddComp_four (D : NumericalHypotheses k X n A N) :
    D.toNumericalVariety.toddComp 4 = algebraMap ℚ A (1 / 720) *
      (-D.tangentChernClasses.c 1 ^ 4
        + 4 * D.tangentChernClasses.c 1 ^ 2 * D.tangentChernClasses.c 2
        + 3 * D.tangentChernClasses.c 2 ^ 2
        + D.tangentChernClasses.c 1 * D.tangentChernClasses.c 3
        - D.tangentChernClasses.c 4) := rfl

@[simp] theorem toNumericalVariety_chi (D : NumericalHypotheses k X n A N) :
    D.toNumericalVariety.chi = D.chi := rfl

/-- The numerical class of a coherent sheaf. -/
noncomputable abbrev classOf (D : NumericalHypotheses k X n A N) (F : Coh X) : N :=
  D.classOfHom (K₀Ab.of F)

@[simp]
theorem classOf_apply (D : NumericalHypotheses k X n A N) (F : Coh X) :
    D.classOf F = D.classOfHom (K₀Ab.of F) := rfl

theorem classOfHom_of_iso (D : NumericalHypotheses k X n A N) {F G : Coh X} (e : F ≅ G) :
    D.classOfHom (K₀Ab.of F) = D.classOfHom (K₀Ab.of G) := by
  rw [K₀Ab.of_iso e]

theorem classOfHom_of_shortExact (D : NumericalHypotheses k X n A N)
    (S : ShortComplex (Coh X)) (hS : S.ShortExact) :
    D.classOfHom (K₀Ab.of S.X₂) =
      D.classOfHom (K₀Ab.of S.X₁) + D.classOfHom (K₀Ab.of S.X₃) := by
  rw [K₀Ab.of_shortExact S hS, map_add]

/-! ### The two formal laws of the numerical class

`classOf_iso` and `classOf_shortExact` are `K₀Ab.of_iso` and `K₀Ab.of_shortExact`
composed with `classOfHom`. -/

theorem classOf_iso (D : NumericalHypotheses k X n A N) {F G : Coh X} (e : F ≅ G) :
    D.classOf F = D.classOf G := by
  rw [classOf, classOf, K₀Ab.of_iso e]

theorem classOf_shortExact (D : NumericalHypotheses k X n A N)
    (S : ShortComplex (Coh X)) (hS : S.ShortExact) :
    D.classOf S.X₂ = D.classOf S.X₁ + D.classOf S.X₃ := by
  rw [classOf, classOf, classOf, K₀Ab.of_shortExact S hS, map_add]

/-- The numerical Chern character of a coherent sheaf is computed from its geometric Chern
classes. -/
theorem chernCharacter_classOf (D : NumericalHypotheses k X n A N) (F : Coh X) (i : ℕ) :
    D.toNumericalVariety.chComp (D.classOf F) i =
      ChernClassData.chernCharacterComponent (D.coherentChernClasses F) i := by
  rw [toNumericalVariety_chComp, D.coherentChernClasses_classOf]

/-- Numerical and geometric Euler characteristics agree on coherent sheaves. -/
theorem chi_classOf (D : NumericalHypotheses k X n A N) (F : Coh X) :
    D.toNumericalVariety.chi (D.classOf F) = D.coherentEulerCharacteristic F :=
  D.coherentEulerCharacteristic_classOf F

/-- Geometric Chern-character components are invariant under isomorphism of coherent sheaves. -/
theorem coherentChernCharacter_iso (D : NumericalHypotheses k X n A N) {F G : Coh X}
    (e : F ≅ G) (i : ℕ) :
    ChernClassData.chernCharacterComponent (D.coherentChernClasses F) i =
      ChernClassData.chernCharacterComponent (D.coherentChernClasses G) i := by
  rw [← D.coherentChernClasses_classOf, ← D.coherentChernClasses_classOf,
    D.classOfHom_of_iso e]

/-- Geometric Chern-character components are additive in short exact sequences. This is the
characteristic-class form of descent through the numerical Grothendieck group. -/
theorem coherentChernCharacter_shortExact (D : NumericalHypotheses k X n A N)
    (S : ShortComplex (Coh X)) (hS : S.ShortExact) (i : ℕ) :
    ChernClassData.chernCharacterComponent (D.coherentChernClasses S.X₂) i =
      ChernClassData.chernCharacterComponent (D.coherentChernClasses S.X₁) i +
        ChernClassData.chernCharacterComponent (D.coherentChernClasses S.X₃) i := by
  rw [← D.coherentChernClasses_classOf, ← D.coherentChernClasses_classOf,
    ← D.coherentChernClasses_classOf, D.classOfHom_of_shortExact S hS, D.chernCharacter_add]

/-- Geometric Euler characteristic is invariant under isomorphism of coherent sheaves. -/
theorem coherentEulerCharacteristic_iso (D : NumericalHypotheses k X n A N) {F G : Coh X}
    (e : F ≅ G) : D.coherentEulerCharacteristic F = D.coherentEulerCharacteristic G := by
  exact D.finiteCohomology.eulerCharacteristic_iso e

/-- Geometric Euler characteristic is additive in short exact sequences. -/
theorem coherentEulerCharacteristic_shortExact (D : NumericalHypotheses k X n A N)
    (S : ShortComplex (Coh X)) (hS : S.ShortExact) :
    D.coherentEulerCharacteristic S.X₂ =
      D.coherentEulerCharacteristic S.X₁ + D.coherentEulerCharacteristic S.X₃ := by
  change D.finiteCohomology.eulerCharacteristic S.X₂ =
    D.finiteCohomology.eulerCharacteristic S.X₁ +
      D.finiteCohomology.eulerCharacteristic S.X₃
  rw [← D.coherentEulerCharacteristic_classOf, ← D.coherentEulerCharacteristic_classOf,
    ← D.coherentEulerCharacteristic_classOf, D.classOfHom_of_shortExact S hS, map_add]

end NumericalHypotheses

end Variety

end AlgebraicGeometry
