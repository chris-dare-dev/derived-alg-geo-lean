/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Compactification.EvenShift

/-!
# Geometric stability conditions with one central charge

Fix a set `P` of objects (the skyscraper sheaves of the points of a surface). A stability
condition is **geometric** for `P` if every object of `P` is stable at it, all of one phase.
The chamber of geometric stability conditions of a set `S` is **rigid** if two geometric points
of `S` with the same central charge differ by an even shift.

For a projective K3 surface rigidity is a theorem of Bridgeland (*Stability conditions on K3
surfaces*, Proposition 10.3 and Corollary 11.3), which enters a consumer as the hypothesis
`GeometricChamberRigid S P`. For the local projective plane it follows from the
parametrization of the geometric chamber by Bayer and Macrì (*The space of stability conditions
on the local projective plane*, Theorem 2.5): every geometric stability condition is
`z · σ_{a,b}` for some `z ∈ ℂ` and some `σ_{a,b}` with central charge
`Z_{a,b} = -c + a d + b r`. The structure `ChargeFamilyParametrization` records that
parametrization for three additive functions `r, d, c` on the lattice, and
`ChargeFamilyParametrization.geometricChamberRigid` derives rigidity: comparing the
coefficients of `c` shows that the two multipliers agree, so the two parameters agree, and the
remaining element of `ℂ` fixes a nonzero central charge.

## Main definitions

* `IsGeometric P σ`: every object of `P` is stable at `σ`, all of one phase.
* `GeometricChamberRigid S P`: two geometric points of `S` with one central charge differ by an
  even shift.
* `ChargeFamilyParametrization S P r d c`: the geometric points of `S` are the `ℂ`-translates
  of a family `σ_{a,b}` with charges `-c + a d + b r`.

## Main statements

* `ChargeFamilyParametrization.geometricChamberRigid`.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Triangulated
open CategoryTheory.Triangulated.WeakStabilityCondition.StabilityCondition.GroupAction

namespace CategoryTheory.Triangulated.StabilityCondition.WithClassMap

noncomputable section

universe w u u'

variable {C : Type u} [Category.{w} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
variable {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ}

/-- `σ` is **geometric** for the set of objects `P`: all objects of `P` are stable at `σ`, of
one common phase. -/
def IsGeometric (P : Set C) (σ : StabilityCondition.WithClassMap C v) : Prop :=
  ∃ φ : ℝ, ∀ E ∈ P, σ.slicing.IsStableAt φ E

/-- The geometric chamber of `S` is **rigid**: two geometric points of `S` with the same
central charge differ by an even shift. -/
def GeometricChamberRigid (S : Set (StabilityCondition.WithClassMap C v)) (P : Set C) : Prop :=
  ∀ σ ∈ S, ∀ σ' ∈ S, IsGeometric P σ → IsGeometric P σ' → σ'.Z = σ.Z → IsEvenShiftOf σ' σ

/-- The charge `Z_{a,b} = -c + a d + b r` for additive functions `r, d, c` on the lattice. -/
def chargeFamily (r d c : Λ →+ ℤ) (p : ℂ × ℂ) : Λ →+ ℂ :=
  -((Int.castAddHom ℂ).comp c) + p.1 • (Int.castAddHom ℂ).comp d +
    p.2 • (Int.castAddHom ℂ).comp r

@[simp]
theorem chargeFamily_apply (r d c : Λ →+ ℤ) (p : ℂ × ℂ) (x : Λ) :
    chargeFamily r d c p x = -(c x : ℂ) + p.1 * d x + p.2 * r x := by
  simp [chargeFamily, smul_eq_mul]

/-- **The parametrization of a geometric chamber by a family of charges** (Bayer–Macrì, *The
space of stability conditions on the local projective plane*, Theorem 2.5, with `r, d, c` the
rank, degree and second Chern character). A family `σ_{a,b}` of stability conditions, indexed by
a set of parameters, with central charges `-c + a d + b r`, such that every geometric point of
`S` is `z · σ_{a,b}` for some parameter and some `z ∈ ℂ`. The classes `eR, eD, eC` have
co-ordinates `(1,0,0)`, `(0,1,0)` and `(0,0,1)` in `(r, d, c)`. -/
structure ChargeFamilyParametrization (S : Set (StabilityCondition.WithClassMap C v)) (P : Set C)
    (r d c : Λ →+ ℤ) where
  /-- Classes dual to the three co-ordinates. -/
  eR : Λ
  /-- Classes dual to the three co-ordinates. -/
  eD : Λ
  /-- Classes dual to the three co-ordinates. -/
  eC : Λ
  r_eR : r eR = 1
  d_eR : d eR = 0
  c_eR : c eR = 0
  r_eD : r eD = 0
  d_eD : d eD = 1
  c_eD : c eD = 0
  r_eC : r eC = 0
  d_eC : d eC = 0
  c_eC : c eC = 1
  /-- The parameters `(a, b)` of the family. -/
  params : Set (ℂ × ℂ)
  /-- The stability conditions `σ_{a,b}`. -/
  family : params → StabilityCondition.WithClassMap C v
  /-- `σ_{a,b}` has central charge `-c + a d + b r`. -/
  family_Z : ∀ p, (family p).Z = chargeFamily r d c p.1
  /-- Every geometric point of `S` is a `ℂ`-translate of some `σ_{a,b}` (Bayer–Macrì,
  Theorem 2.5). -/
  exists_eq : ∀ σ ∈ S, IsGeometric P σ →
    ∃ p : params, ∃ z : ℂ, GLTilde.ofComplex (Multiplicative.ofAdd z) • family p = σ

namespace ChargeFamilyParametrization

variable {S : Set (StabilityCondition.WithClassMap C v)} {P : Set C} {r d c : Λ →+ ℤ}

/-- **Rigidity of a parametrized geometric chamber.** Two geometric points with the same central
charge differ by an even shift. -/
theorem geometricChamberRigid (H : ChargeFamilyParametrization S P r d c) :
    GeometricChamberRigid S P := by
  intro σ hσ σ' hσ' hg hg' hZ
  obtain ⟨p, z, rfl⟩ := H.exists_eq σ hσ hg
  obtain ⟨p', z', rfl⟩ := H.exists_eq σ' hσ' hg'
  have hval : ∀ x : Λ, Complex.exp (Real.pi * Complex.I * z') * chargeFamily r d c p'.1 x =
      Complex.exp (Real.pi * Complex.I * z) * chargeFamily r d c p.1 x := by
    intro x
    have := congrArg (fun W : Λ →+ ℂ => W x) hZ
    simpa only [ofComplex_smul_Z, H.family_Z] using this
  -- The coefficient of `c`.
  have hmul : Complex.exp (Real.pi * Complex.I * z') = Complex.exp (Real.pi * Complex.I * z) := by
    have := hval H.eC
    simp only [chargeFamily_apply, H.r_eC, H.d_eC, H.c_eC] at this
    simpa using this
  have hne : Complex.exp (Real.pi * Complex.I * z) ≠ 0 := Complex.exp_ne_zero _
  have hcharge : ∀ x, chargeFamily r d c p'.1 x = chargeFamily r d c p.1 x := fun x =>
    mul_left_cancel₀ hne ((congrArg (· * _) hmul).symm.trans (hval x))
  have hp : p = p' := by
    have ha := hcharge H.eD
    have hb := hcharge H.eR
    simp only [chargeFamily_apply, H.r_eD, H.d_eD, H.c_eD, H.r_eR, H.d_eR, H.c_eR] at ha hb
    apply Subtype.ext
    ext <;> simp_all
  subst hp
  -- The remaining element `z' - z` of `ℂ` fixes the central charge of `σ`.
  set σ := GLTilde.ofComplex (Multiplicative.ofAdd z) • H.family p with hσdef
  have hσ' : GLTilde.ofComplex (Multiplicative.ofAdd z') • H.family p =
      GLTilde.ofComplex (Multiplicative.ofAdd (z' - z)) • σ := by
    rw [hσdef, ← mul_smul, ← map_mul, ← ofAdd_add, sub_add_cancel]
  have hσZ : σ.Z ≠ 0 := by
    intro h0
    have := congrArg (fun W : Λ →+ ℂ => W H.eC) h0
    simp only [hσdef, ofComplex_smul_Z, H.family_Z, chargeFamily_apply, H.r_eC, H.d_eC, H.c_eC,
      AddMonoidHom.zero_apply] at this
    simp at this
  rw [hσ'] at hZ ⊢
  exact isEvenShiftOf_of_ofComplex_smul_Z_eq hσZ hZ

end ChargeFamilyParametrization

end

end CategoryTheory.Triangulated.StabilityCondition.WithClassMap
