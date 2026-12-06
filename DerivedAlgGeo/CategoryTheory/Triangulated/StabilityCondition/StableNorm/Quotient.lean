/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Symmetry.Complex
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.StableNorm.Coordinates
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The co-ordinates on stability conditions modulo `ℂ`

`z ∈ ℂ` multiplies every mass by `exp (-π im z)` (`stabilityMass_ofComplex_smul`), so it
multiplies the least mass of each class, the stable norm on the lattice and the stable norm on `V`
by the same factor (`classMass_ofComplex_smul`, `stableNormLattice_ofComplex_smul`,
`stableNorm_ofComplex_smul`). The normalized masses and the normalized stable norm are therefore
invariant, and the normalized charge is multiplied by the unit `exp (i π re z)`
(`normalizedCharge_ofComplex_smul`).

Taking the normalized charge modulo rotations (`ChargeModRotation Λ`), the three co-ordinates
become a function on `ComplexQuotient C v` (`ComplexQuotient.coordinates`). Two stability
conditions with the same central charge and the same mass on every object have the same image
(`ComplexQuotient.coordinates_mk_eq_of_Z_eq`), for every choice of `G` and of the marked objects.

## Main definitions

* `ChargeModRotation Λ` — maps `Λ → ℂ` modulo the action of the unit circle.
* `periodCoordinates σ ι G obj` — normalized masses, normalized charge modulo rotations and
  normalized stable norm.
* `ComplexQuotient.coordinates ι G obj` — the same, on stability conditions modulo `ℂ`.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Triangulated.WeakStabilityCondition.StabilityCondition.GroupAction
open scoped Pointwise

namespace CategoryTheory.Triangulated.StabilityCondition.WithClassMap

noncomputable section

universe w u u' u'' u'''

variable {C : Type u} [Category.{w} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
variable {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ}
variable {V : Type u''} [NormedAddCommGroup V]
variable {S : Type u'''}

local notation "g" z => GLTilde.ofComplex (Multiplicative.ofAdd z)

/-- The masses of a class scale by `exp (-π im z)`. -/
theorem classMasses_ofComplex_smul (z : ℂ) (σ : StabilityCondition.WithClassMap C v) (x : Λ) :
    ((g z) • σ).classMasses x = Real.exp (-(Real.pi * z.im)) • σ.classMasses x := by
  ext r
  simp only [classMasses, stabilityMass_toReal_ofComplex_smul, Set.mem_smul_set, Set.mem_image,
    smul_eq_mul]
  constructor
  · rintro ⟨E, hE, rfl⟩
    exact ⟨_, ⟨E, hE, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨E, hE, rfl⟩, rfl⟩
    exact ⟨E, hE, rfl⟩

/-- The least mass of a class scales by `exp (-π im z)`. -/
theorem classMass_ofComplex_smul (z : ℂ) (σ : StabilityCondition.WithClassMap C v) :
    ((g z) • σ).classMass = fun x => Real.exp (-(Real.pi * z.im)) * σ.classMass x := by
  funext x
  rw [classMass, classMasses_ofComplex_smul, Real.sInf_smul_of_nonneg (Real.exp_pos _).le,
    smul_eq_mul, classMass]

/-- The stable norm on the lattice scales by `exp (-π im z)`. -/
theorem stableNormLattice_ofComplex_smul (z : ℂ) (σ : StabilityCondition.WithClassMap C v) :
    ((g z) • σ).stableNormLattice =
      fun x => Real.exp (-(Real.pi * z.im)) * σ.stableNormLattice x := by
  funext x
  rw [stableNormLattice, classMass_ofComplex_smul,
    StableNorm.stableNorm_const_mul (Real.exp_pos _).le, stableNormLattice]

/-- The stable norm on `V` scales by `exp (-π im z)`. -/
theorem stableNorm_ofComplex_smul (z : ℂ) (σ : StabilityCondition.WithClassMap C v)
    (ι : Λ →+ V) (u : V) :
    ((g z) • σ).stableNorm ι u = Real.exp (-(Real.pi * z.im)) * σ.stableNorm ι u := by
  rw [stableNorm, stableNormLattice_ofComplex_smul,
    StableNorm.stableExtend_const_mul (Real.exp_pos _), stableNorm]

/-- `exp (i π z) / exp (-π im z)` is the unit `exp (i π re z)`. -/
theorem exp_pi_I_mul_div (z : ℂ) :
    Complex.exp (Real.pi * Complex.I * z) / (Real.exp (-(Real.pi * z.im)) : ℂ) =
      (Circle.exp (Real.pi * z.re) : ℂ) := by
  rw [Circle.coe_exp, Complex.ofReal_exp, ← Complex.exp_sub]
  congr 1
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

/-- The normalized masses are `ℂ`-invariant. -/
theorem normalizedMasses_ofComplex_smul (z : ℂ) (σ : StabilityCondition.WithClassMap C v)
    (G : C) (obj : S → C) :
    ((g z) • σ).normalizedMasses G obj = σ.normalizedMasses G obj := by
  funext s
  simp only [normalizedMasses, stabilityMass_toReal_ofComplex_smul]
  exact mul_div_mul_left _ _ (Real.exp_pos _).ne'

/-- The normalized stable norm is `ℂ`-invariant. -/
theorem normalizedStableNorm_ofComplex_smul (z : ℂ) (σ : StabilityCondition.WithClassMap C v)
    (ι : Λ →+ V) (G : C) :
    ((g z) • σ).normalizedStableNorm ι G = σ.normalizedStableNorm ι G := by
  funext u
  simp only [normalizedStableNorm, stabilityMass_toReal_ofComplex_smul, stableNorm_ofComplex_smul]
  exact mul_div_mul_left _ _ (Real.exp_pos _).ne'

/-- `z` rotates the normalized charge by `exp (i π re z)`. -/
theorem normalizedCharge_ofComplex_smul (z : ℂ) (σ : StabilityCondition.WithClassMap C v)
    (G : C) :
    ((g z) • σ).normalizedCharge G = Circle.exp (Real.pi * z.re) • σ.normalizedCharge G := by
  funext x
  simp only [normalizedCharge, ofComplex_smul_Z, stabilityMass_toReal_ofComplex_smul,
    Pi.smul_apply, Circle.smul_def, ← exp_pi_I_mul_div z]
  push_cast
  rw [mul_div_mul_comm]
  rfl

variable (Λ) in
/-- Maps `Λ → ℂ` modulo the rotations of `ℂ`. -/
abbrev ChargeModRotation : Type u' :=
  _root_.Quotient (MulAction.orbitRel Circle (Λ → ℂ))

/-- The co-ordinates with the charge taken modulo rotations. -/
def periodCoordinates (σ : StabilityCondition.WithClassMap C v) (ι : Λ →+ V) (G : C)
    (obj : S → C) : (S → ℝ) × ChargeModRotation Λ × (V → ℝ) :=
  (σ.normalizedMasses G obj, _root_.Quotient.mk _ (σ.normalizedCharge G),
    σ.normalizedStableNorm ι G)

/-- The co-ordinates with the charge modulo rotations are `ℂ`-invariant. -/
theorem periodCoordinates_ofComplex_smul (z : ℂ) (σ : StabilityCondition.WithClassMap C v)
    (ι : Λ →+ V) (G : C) (obj : S → C) :
    ((g z) • σ).periodCoordinates ι G obj = σ.periodCoordinates ι G obj := by
  simp only [periodCoordinates, normalizedMasses_ofComplex_smul,
    normalizedStableNorm_ofComplex_smul, normalizedCharge_ofComplex_smul]
  congr 2
  exact _root_.Quotient.sound ⟨_, rfl⟩

/-- The co-ordinates on `Stab/ℂ`. -/
def ComplexQuotient.coordinates (ι : Λ →+ V) (G : C) (obj : S → C) :
    ComplexQuotient C v → (S → ℝ) × ChargeModRotation Λ × (V → ℝ) :=
  ComplexQuotient.lift (fun σ => σ.periodCoordinates ι G obj)
    fun z σ => periodCoordinates_ofComplex_smul z σ ι G obj

/-- The co-ordinates of a class are those of any representative. -/
theorem ComplexQuotient.coordinates_mk (ι : Λ →+ V) (G : C) (obj : S → C)
    (σ : StabilityCondition.WithClassMap C v) :
    ComplexQuotient.coordinates ι G obj (ComplexQuotient.mk σ) = σ.periodCoordinates ι G obj :=
  rfl

/-- **Charges and masses determine the co-ordinates on the quotient.** Two stability
conditions with the same central charge and the same mass on every object have classes with the
same co-ordinates, for every choice of `G` and of the marked objects. -/
theorem ComplexQuotient.coordinates_mk_eq_of_Z_eq {σ τ : StabilityCondition.WithClassMap C v}
    (hZ : σ.Z = τ.Z) (hm : ∀ E : C, stabilityMass σ E = stabilityMass τ E) (ι : Λ →+ V)
    (G : C) (obj : S → C) :
    ComplexQuotient.coordinates ι G obj (ComplexQuotient.mk σ) =
      ComplexQuotient.coordinates ι G obj (ComplexQuotient.mk τ) := by
  have h := normalizedCoordinates_eq_of_Z_eq hZ hm ι G obj
  simp only [normalizedCoordinates, Prod.mk.injEq] at h
  simp only [ComplexQuotient.coordinates_mk, periodCoordinates, h]

end

end CategoryTheory.Triangulated.StabilityCondition.WithClassMap
