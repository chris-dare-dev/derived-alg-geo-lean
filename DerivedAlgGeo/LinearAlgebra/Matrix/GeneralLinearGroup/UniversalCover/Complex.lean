/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MITNC-1.1 license, as described in the file LICENSE.md.
-/
import DerivedAlgGeo.LinearAlgebra.Matrix.GeneralLinearGroup.UniversalCover.SourceTopology
import DerivedAlgGeo.LinearAlgebra.Complex.Coordinates

/-!
# The lift of `ℂ` to the universal cover

The additive group `ℂ` maps to `G̃L⁺(2, ℝ)`: `z = a + b i` goes to the pair whose matrix is
multiplication by `exp (i π z)` in the basis `1, I` and whose phase map is translation by `a`
(`GLTilde.ofComplex`). Acting on stability conditions, it multiplies every central charge by
`exp (i π z)` and adds `a` to every phase.

## Main definitions

* `complexMulMatrix w` — multiplication by `w` as a real `2 × 2` matrix.
* `complexMulGLPos : ℂˣ →* GL⁺(2, ℝ)`.
* `expIPi : Multiplicative ℂ →* ℂˣ`, `z ↦ exp (i π z)`.
* `GLTilde.ofComplex : Multiplicative ℂ →* GLTilde`.

## Main results

* `actC_complexMulGLPos` — the matrix acts on `ℂ` as multiplication by `w`.
* `GLTilde.ofComplex_shift_apply` — the phase map is translation by `re z`.
* `GLTilde.continuous_ofComplex` — the lift is continuous.
-/

namespace CategoryTheory.Triangulated.WeakStabilityCondition.StabilityCondition.GroupAction

open Matrix

noncomputable section

/-- Multiplication by `w` as a real matrix in the basis `1, I`. -/
def complexMulMatrix (w : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![w.re, -w.im; w.im, w.re]

theorem complexMulMatrix_mul (w w' : ℂ) :
    complexMulMatrix (w * w') = complexMulMatrix w * complexMulMatrix w' := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [complexMulMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem complexMulMatrix_one : complexMulMatrix 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [complexMulMatrix]

theorem det_complexMulMatrix (w : ℂ) : (complexMulMatrix w).det = Complex.normSq w := by
  simp [complexMulMatrix, Matrix.det_fin_two_of, Complex.normSq_apply]

/-- Multiplication by a nonzero complex number, as an element of `GL⁺(2, ℝ)`. -/
def complexMulGLPos : ℂˣ →* Matrix.GLPos (Fin 2) ℝ where
  toFun w := ⟨⟨complexMulMatrix w, complexMulMatrix ↑w⁻¹,
      by rw [← complexMulMatrix_mul, Units.mul_inv, complexMulMatrix_one],
      by rw [← complexMulMatrix_mul, Units.inv_mul, complexMulMatrix_one]⟩, by
    rw [Matrix.mem_glpos]
    show 0 < (complexMulMatrix w).det
    rw [det_complexMulMatrix]
    exact Complex.normSq_pos.mpr w.ne_zero⟩
  map_one' := by
    apply Subtype.ext; apply Units.ext
    exact complexMulMatrix_one
  map_mul' w w' := by
    apply Subtype.ext; apply Units.ext
    exact complexMulMatrix_mul w w'

@[simp]
theorem toMat_complexMulGLPos (w : ℂˣ) : toMat (complexMulGLPos w) = complexMulMatrix w := rfl

theorem actC_complexMulGLPos (w : ℂˣ) (z : ℂ) : actC (complexMulGLPos w) z = w * z := by
  apply cplxCoord.injective
  rw [actC_apply, LinearEquiv.apply_symm_apply, toMat_complexMulGLPos]
  simp only [cplxCoord_apply]
  ext i
  fin_cases i <;>
    simp [complexMulMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.mul_re,
      Complex.mul_im] <;> ring

/-- `exp (i π z)` as a unit. -/
def expIPi : Multiplicative ℂ →* ℂˣ where
  toFun z := Units.mk0 (Complex.exp (Real.pi * Complex.I * z.toAdd)) (Complex.exp_ne_zero _)
  map_one' := by ext; simp
  map_mul' z z' := by ext; simp [mul_add, Complex.exp_add]

/-- Phase translations compose additively. -/
theorem phaseTranslation_add (a b : ℝ) :
    phaseTranslation (a + b) = phaseTranslation a * phaseTranslation b := by
  ext φ
  simp [NormalizedShift.mul_apply]
  ring

theorem complexMulMatrix_expIPi_mulVec_rayVec (z : ℂ) (φ : ℝ) :
    complexMulMatrix (expIPi (Multiplicative.ofAdd z) : ℂ) *ᵥ rayVec φ =
      Real.exp (-(Real.pi * z.im)) • rayVec (φ + z.re) := by
  ext i
  fin_cases i <;>
    simp [expIPi, complexMulMatrix, rayVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Complex.exp_re, Complex.exp_im, Complex.mul_re, Complex.mul_im, mul_add,
      Real.cos_add, Real.sin_add] <;> ring

theorem compatible_ofComplex (z : ℂ) :
    Compatible (complexMulGLPos (expIPi (Multiplicative.ofAdd z)))
      (phaseTranslation z.re) := by
  intro φ
  refine ⟨Real.exp (-(Real.pi * z.im)), Real.exp_pos _, ?_⟩
  rw [toMat_complexMulGLPos, complexMulMatrix_expIPi_mulVec_rayVec, phaseTranslation_apply]

/-- The action of `ℂ`: `z = a + b i` multiplies central charges by `exp (i π z)` and adds `a`
to every phase. -/
def GLTilde.ofComplex : Multiplicative ℂ →* GLTilde where
  toFun z := ⟨complexMulGLPos (expIPi z), phaseTranslation z.toAdd.re, compatible_ofComplex z.toAdd⟩
  map_one' := by
    apply GLTilde.ext'
    · simp
    · ext φ; simp [NormalizedShift.one_apply]
  map_mul' z z' := by
    apply GLTilde.ext'
    · simp
    · simp [phaseTranslation_add]

@[simp]
theorem GLTilde.ofComplex_mat (z : ℂ) :
    toMat (GLTilde.ofComplex (Multiplicative.ofAdd z)).mat =
      complexMulMatrix (Complex.exp (Real.pi * Complex.I * z)) := rfl

@[simp]
theorem GLTilde.ofComplex_shift_apply (z : ℂ) (φ : ℝ) :
    (GLTilde.ofComplex (Multiplicative.ofAdd z)).shift.toOrderIso φ = φ + z.re := rfl

theorem alignedMatrix_ofComplex (z : ℂ) :
    alignedMatrix (GLTilde.ofComplex (Multiplicative.ofAdd z)) =
      !![Real.exp (-(Real.pi * z.im)), 0; 0, Real.exp (-(Real.pi * z.im))] := by
  have h := Real.sin_sq_add_cos_sq (Real.pi * z.re)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [alignedMatrix, rotationMatrix, complexMulMatrix, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.exp_re, Complex.exp_im, Complex.mul_re, Complex.mul_im]
  all_goals first | ring1 | linear_combination Real.exp (-(Real.pi * z.im)) * h

/-- The lift of `ℂ` is continuous. -/
theorem GLTilde.continuous_ofComplex :
    Continuous fun z : ℂ => GLTilde.ofComplex (Multiplicative.ofAdd z) := by
  have hpos : ∀ z : ℂ, 0 < Real.exp (-(Real.pi * z.im)) := fun z => Real.exp_pos _
  have hcoord : ∀ z : ℂ, glTildeCoordinates (GLTilde.ofComplex (Multiplicative.ofAdd z)) =
      (z.re, ⟨_, hpos z⟩, 0, ⟨_, hpos z⟩) := by
    intro z
    simp only [glTildeCoordinates, alignedMatrix_ofComplex, GLTilde.ofComplex_shift_apply,
      zero_add]
    rfl
  refine continuous_induced_rng.2 ?_
  have : (glTildeCoordinateEquiv ∘ fun z : ℂ => GLTilde.ofComplex (Multiplicative.ofAdd z)) =
      fun z : ℂ => ((z.re, ⟨_, hpos z⟩, 0, ⟨_, hpos z⟩) : GLTildeCoordinates) := by
    funext z
    exact (glTildeCoordinateEquiv_apply _).trans (hcoord z)
  rw [this]
  have hc : Continuous fun z : ℂ => Real.exp (-(Real.pi * z.im)) := by fun_prop
  exact Complex.continuous_re.prodMk ((hc.subtype_mk _).prodMk
    (continuous_const.prodMk (hc.subtype_mk _)))

end

end CategoryTheory.Triangulated.WeakStabilityCondition.StabilityCondition.GroupAction
