/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Compactification.Fibre
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.StableNorm.Quotient

/-!
# Even shifts inside the action of `ℂ`

The element `2k` of `ℂ` acts on stability conditions as the even shift `deck k`, and these are
the only elements of `ℂ` which fix a nonzero central charge. Consequently two stability
conditions with the same nonzero central charge and the same class in `Stab/ℂ` differ by an
even shift, and even shifts act trivially on `Stab/ℂ`, on its co-ordinates and on connected
components.

## Main statements

* `GLTilde.ofComplex_two_mul_intCast`: `2k ∈ ℂ` is the deck transformation `deck k`.
* `isEvenShiftOf_of_ofComplex_smul_Z_eq`: an element of `ℂ` fixing a nonzero central charge
  acts as an even shift.
* `isEvenShiftOf_of_mk_eq`: same class modulo `ℂ` and same nonzero charge give an even shift.
* `IsEvenShiftOf.mk_eq`, `IsEvenShiftOf.mem_connectedComponent`,
  `IsEvenShiftOf.periodCoordinates_eq`.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Triangulated

namespace CategoryTheory.Triangulated.WeakStabilityCondition.StabilityCondition.GroupAction

noncomputable section

/-- `exp (i π z) = 1` exactly when `z` is an even integer. -/
theorem exists_int_eq_two_mul_of_exp_eq_one {z : ℂ}
    (h : Complex.exp (Real.pi * Complex.I * z) = 1) : ∃ k : ℤ, z = 2 * k := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
  refine ⟨n, ?_⟩
  have hπ : (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) Complex.I_ne_zero
  apply mul_left_cancel₀ hπ
  rw [hn]
  ring

/-- `exp (i π · 2k) = 1`. -/
theorem exp_pi_I_mul_two_mul_intCast (k : ℤ) :
    Complex.exp (Real.pi * Complex.I * (2 * k)) = 1 :=
  Complex.exp_eq_one_iff.2 ⟨k, by ring⟩

/-- The element `2k` of `ℂ` is the deck transformation `deck k` of `G̃L⁺(2, ℝ)`. -/
theorem GLTilde.ofComplex_two_mul_intCast (k : ℤ) :
    GLTilde.ofComplex (Multiplicative.ofAdd (2 * k : ℂ)) = deck k := by
  apply GLTilde.ext'
  · apply Subtype.ext
    apply Units.ext
    change toMat (GLTilde.ofComplex (Multiplicative.ofAdd (2 * k : ℂ))).mat = toMat 1
    rw [GLTilde.ofComplex_mat, exp_pi_I_mul_two_mul_intCast, complexMulMatrix_one]
    rfl
  · ext φ
    simp [deckShift_apply]

end

end CategoryTheory.Triangulated.WeakStabilityCondition.StabilityCondition.GroupAction

namespace CategoryTheory.Triangulated.StabilityCondition.WithClassMap

open CategoryTheory.Triangulated.WeakStabilityCondition.StabilityCondition.GroupAction

noncomputable section

universe w u u' u'' u'''

variable {C : Type u} [Category.{w} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
variable {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ}

/-- The even shift `deck k` is the action of `2k ∈ ℂ`. -/
theorem deck_smul_eq_ofComplex_smul (k : ℤ) (σ : StabilityCondition.WithClassMap C v) :
    deck k • σ = GLTilde.ofComplex (Multiplicative.ofAdd (2 * k : ℂ)) • σ := by
  rw [GLTilde.ofComplex_two_mul_intCast]

/-- **The stabiliser of a nonzero central charge.** If `z ∈ ℂ` fixes a nonzero central
charge, then `z` acts as an even shift. -/
theorem isEvenShiftOf_of_ofComplex_smul_Z_eq {σ : StabilityCondition.WithClassMap C v} {z : ℂ}
    (hσ : σ.Z ≠ 0) (h : (GLTilde.ofComplex (Multiplicative.ofAdd z) • σ).Z = σ.Z) :
    IsEvenShiftOf (GLTilde.ofComplex (Multiplicative.ofAdd z) • σ) σ := by
  obtain ⟨a, ha⟩ : ∃ a, σ.Z a ≠ 0 :=
    not_forall.1 fun hne => hσ (AddMonoidHom.ext hne)
  have h1 : Complex.exp (Real.pi * Complex.I * z) = 1 := by
    have := congrArg (fun W : Λ →+ ℂ => W a) h
    simp only [ofComplex_smul_Z] at this
    exact (mul_eq_right₀ ha).1 this
  obtain ⟨k, rfl⟩ := exists_int_eq_two_mul_of_exp_eq_one h1
  exact ⟨k, by rw [GLTilde.ofComplex_two_mul_intCast]⟩

/-- Two stability conditions with the same class modulo `ℂ` and the same nonzero central charge
differ by an even shift. -/
theorem isEvenShiftOf_of_mk_eq {η τ : StabilityCondition.WithClassMap C v} (hτ : τ.Z ≠ 0)
    (hmk : ComplexQuotient.mk η = ComplexQuotient.mk τ) (hZ : η.Z = τ.Z) :
    IsEvenShiftOf η τ := by
  obtain ⟨z, rfl⟩ := ComplexQuotient.mk_eq_mk_iff.1 hmk
  exact isEvenShiftOf_of_ofComplex_smul_Z_eq hτ hZ

end

end CategoryTheory.Triangulated.StabilityCondition.WithClassMap

namespace CategoryTheory.Triangulated.WeakStabilityCondition.StabilityCondition.GroupAction

open CategoryTheory.Triangulated.StabilityCondition.WithClassMap

noncomputable section

universe w u u' u'' u'''

variable {C : Type u} [Category.{w} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
variable {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ}

namespace IsEvenShiftOf

variable {η τ : StabilityCondition.WithClassMap C v}

/-- Even shifts act trivially on `Stab/ℂ`. -/
theorem mk_eq (h : IsEvenShiftOf η τ) : ComplexQuotient.mk η = ComplexQuotient.mk τ := by
  obtain ⟨k, rfl⟩ := h
  exact ComplexQuotient.mk_eq_mk_iff.2 ⟨_, (deck_smul_eq_ofComplex_smul k τ).symm⟩

/-- An even shift stays in the connected component. -/
theorem mem_connectedComponent (h : IsEvenShiftOf η τ) : η ∈ connectedComponent τ := by
  obtain ⟨k, rfl⟩ := h
  rw [deck_smul_eq_ofComplex_smul]
  exact ofComplex_smul_mem_connectedComponent _ τ

/-- Even shifts do not change the co-ordinates. -/
theorem periodCoordinates_eq {V : Type u''} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : Type u'''} (h : IsEvenShiftOf η τ) (ι : Λ →+ V) (G : C) (obj : S → C) :
    η.periodCoordinates ι G obj = τ.periodCoordinates ι G obj := by
  rw [← ComplexQuotient.coordinates_mk, ← ComplexQuotient.coordinates_mk, h.mk_eq]

end IsEvenShiftOf

end

end CategoryTheory.Triangulated.WeakStabilityCondition.StabilityCondition.GroupAction
