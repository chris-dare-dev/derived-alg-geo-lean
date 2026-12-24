/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MITNC-1.1 license, as described in the file LICENSE.md.
-/
import DerivedAlgGeo.CategoryTheory.Abelian.Stability.Slope
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.CentralCharge.Mukai.Charge
import DerivedAlgGeo.CategoryTheory.GrothendieckGroup.Abelian

/-!
# The exponential charge `Z(β,ω)` carried by a Mukai class map

Bridgeland's Lemma 6.2 (`math/0307164`, §6) says that `Z(β,ω)` is a stability
function on the tilted heart `𝒜(β,ω)`.  `CentralCharge/Mukai/Positivity.lean`
proves the numerical core of the one hard case, with no category in sight.  This
file is the bridge: it carries a Mukai class map from an abelian category into
the real Mukai extension, so that `Z(β,ω)` becomes a charge on objects.

## Main definitions

* `CategoryTheory.Triangulated.MukaiChargeData` — a Mukai class map, as a
  single additive hom `K₀Ab A →+ Mukai.RealExtension V`.
* `CategoryTheory.Triangulated.MukaiChargeData.chargeHom` — `Z(β,ω)` as an
  additive homomorphism on the Grothendieck group.
* `CategoryTheory.Triangulated.MukaiChargeData.charge` — `Z(β,ω)` as a charge
  on objects.

## Main results

* `CategoryTheory.Triangulated.MukaiChargeData.charge_zero`,
  `CategoryTheory.Triangulated.MukaiChargeData.charge_iso`,
  `CategoryTheory.Triangulated.MukaiChargeData.charge_additive` — the charge
  vanishes on zero objects, is invariant under isomorphism, and is additive on
  short exact sequences.
* `CategoryTheory.Triangulated.expCharge_zero`,
  `CategoryTheory.Triangulated.expCharge_add`,
  `CategoryTheory.Triangulated.expCharge_neg` — the categorical-namespace names
  of the numerical additivity of `Mukai.expCharge`.

## Implementation notes

### What this file is, and what it is deliberately not

It is the mechanical half of the passage from the numerical charge to a
stability function: `charge_zero`, `charge_iso` and `charge_additive`, all of
which follow from additivity of the charge in the class together with the
corresponding property of the class map.

It is **not** the case analysis.  `MukaiChargeData` carries *only* the class
map; it has no field asserting anything about torsion, rank, slope, or the
Mukai square.  That is deliberate.  Bundling the case discriminants as
hypotheses would make `nonzero_mem` a one-line case split over invented
assumptions — it would compile, pass every gate, and prove nothing.  The four
cases of Lemma 6.2 have to be *proved* from the tilted heart's own description
(`hnTilt_heart_iff`, `mem_hnTors_of_rank_zero`, `degree_pos_of_rank_zero`), and
that work is not in this file.

So there is no `toStabilityFunction` here.  `SlopeData.toStabilityFunction`
exists because `SlopeData`'s geometric fields genuinely discharge
`nonzero_mem`; the analogous step for `Z(β,ω)` is taken downstream, in
`Mukai/Assembly.lean`, from the geometric contracts of
`Mukai/GeometricInput.lean`.

### The sign convention, which no gate catches

Bridgeland's §6 states every sign for the **sheaf**, not for the object of the
heart.  In the boundary case `E` is torsion-free with `μ_ω(E) = β·ω`, so
`E ∈ F(β)` and the object of the tilted heart is `E⟦1⟧`, with
`Z(E⟦1⟧) = -Z(E)`.  `CentralCharge/Mukai/Positivity.lean` concludes
`Re Z(E) > 0` for the sheaf; the heart object therefore has `Im = 0` and
`Re < 0`, which is the `{z | z.im = 0 ∧ z.re < 0}` half of
`semiClosedUpperHalfPlane`.  The two apparent sign reversals cancel, and
getting this backwards yields a false statement that compiles.

### Additivity of the charge

`Mukai.expChargeHom` owns additivity at the numerical layer.  This file only
composes that homomorphism with a Mukai class map and then evaluates it on
Grothendieck classes of objects.

## References

* Bridgeland, <https://arxiv.org/abs/math/0307164>, Lemma 6.2 and §6.

## Tags

Mukai vector, central charge, Grothendieck group, tilted heart, K3 surface
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Complex QuadraticMap

universe u v

namespace CategoryTheory.Triangulated

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable (b : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (β ω : V)

/-!
The following names in the categorical namespace are kept for API stability.
Their canonical numerical owners are `Mukai.expCharge_zero`,
`Mukai.expCharge_add`, and `Mukai.expCharge_neg`.
-/

/-- The exponential charge kills the zero class. -/
theorem expCharge_zero : Mukai.expCharge b β ω 0 = 0 :=
  Mukai.expCharge_zero b β ω

/-- The exponential charge is additive in the Mukai class. -/
theorem expCharge_add (v w : Mukai.RealExtension V) :
    Mukai.expCharge b β ω (v + w) =
      Mukai.expCharge b β ω v + Mukai.expCharge b β ω w :=
  Mukai.expCharge_add b β ω v w

/-- The exponential charge negates on negated classes. -/
theorem expCharge_neg (v : Mukai.RealExtension V) :
    Mukai.expCharge b β ω (-v) = -Mukai.expCharge b β ω v :=
  Mukai.expCharge_neg b β ω v

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- **A Mukai class map**, as a single hom out of the Grothendieck group.

Vanishing on zero objects, invariance under isomorphism and additivity on
short exact sequences are the universal property of `K₀Ab`, so they are not
fields: the one field is the hom, and the three formal properties come from
`AddMonoidHom` and `K₀Ab.of_isZero` / `of_iso` / `of_shortExact`.

This generic carrier deliberately accepts any such hom.  Concrete geometric
consumers must construct it from their numerical class map; the K3 numerical
model does so in
`AlgebraicGeometry/Numerical/GrothendieckGroup/CategoricalChargeK3.lean`, where
the resulting charge is proved definitionally equal to `numericalCharge`. -/
structure MukaiChargeData (A : Type u) [Category.{v} A] [Abelian A]
    (V : Type*) [AddCommGroup V] [Module ℝ V] where
  /-- The Mukai class, as a hom out of the Grothendieck group. -/
  mukai : K₀Ab A →+ Mukai.RealExtension V

namespace MukaiChargeData

variable (D : MukaiChargeData A V)

/-- `Z(β,ω)` as an additive homomorphism on the heart's Grothendieck group. -/
noncomputable def chargeHom : K₀Ab A →+ ℂ :=
  (Mukai.expChargeHom b β ω).comp D.mukai

@[simp]
theorem chargeHom_apply (x : K₀Ab A) :
    D.chargeHom b β ω x = Mukai.expCharge b β ω (D.mukai x) := rfl

/-- `Z(β,ω)` as a charge on objects. -/
def charge (E : A) : ℂ := D.chargeHom b β ω (K₀Ab.of E)

@[simp]
theorem charge_apply (E : A) :
    D.charge b β ω E = Mukai.expCharge b β ω (D.mukai (K₀Ab.of E)) := rfl

theorem charge_zero {E : A} (hE : IsZero E) : D.charge b β ω E = 0 := by
  rw [charge_apply, K₀Ab.of_isZero hE, map_zero, expCharge_zero]

theorem charge_iso {E F : A} (e : E ≅ F) : D.charge b β ω E = D.charge b β ω F := by
  rw [charge_apply, charge_apply, K₀Ab.of_iso e]

theorem charge_additive (S : ShortComplex A) (hS : S.ShortExact) :
    D.charge b β ω S.X₂ = D.charge b β ω S.X₁ + D.charge b β ω S.X₃ := by
  rw [charge_apply, charge_apply, charge_apply, K₀Ab.of_shortExact S hS, map_add,
    expCharge_add]

end MukaiChargeData

end CategoryTheory.Triangulated
