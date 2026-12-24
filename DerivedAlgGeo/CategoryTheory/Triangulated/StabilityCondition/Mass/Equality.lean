/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MITNC-1.1 license, as described in the file LICENSE.md.
-/
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Mass.Uniqueness
import DerivedAlgGeo.Analysis.Complex.NormSum

/-!
# When the mass equals the norm of the central charge

For every object `E`, `‖Z(E)‖ ≤ m_σ(E)` (`norm_charge_le_stabilityMass_toReal`). Equality holds
exactly when the phases of the nonzero Harder–Narasimhan factors of `E` differ by even
integers: then their charges lie on one ray, and conversely.

## Main statements

* `norm_charge_eq_stabilityMass_toReal_iff`: the equality case, for any HN filtration of `E`.
-/

open CategoryTheory.Triangulated
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped ENNReal BigOperators ZeroObject

namespace CategoryTheory.Triangulated

noncomputable section

universe w u u'

variable {C : Type u} [Category.{w} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [IsTriangulated C]
variable {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ}

omit [IsTriangulated C] in
/-- A nonzero object of `P(φ)` has charge `‖Z(A)‖ e^{iπφ}`. -/
theorem charge_eq_norm_mul_exp (σ : StabilityCondition.WithClassMap C v) {φ : ℝ} {A : C}
    (hP : σ.slicing.P φ A) (hA : ¬IsZero A) :
    σ.charge A = ‖σ.charge A‖ * Complex.exp ((Real.pi * φ : ℝ) * Complex.I) := by
  obtain ⟨m, hm, hc⟩ := σ.compat φ A hP hA
  rw [hc, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hm.le]

/-- **The equality case of `‖Z(E)‖ ≤ m_σ(E)`.** For an HN filtration of `E`, the norm of the
central charge equals the mass exactly when any two nonzero factors have phases differing by an
even integer. -/
theorem norm_charge_eq_stabilityMass_toReal_iff (σ : StabilityCondition.WithClassMap C v)
    {E : C} (F : HNFiltration C σ.slicing.P E) :
    ‖σ.charge E‖ = (stabilityMass σ E).toReal ↔
      ∀ i j : Fin F.n, ¬IsZero (F.factor i) → ¬IsZero (F.factor j) →
        ∃ k : ℤ, F.φ i - F.φ j = 2 * k := by
  rw [σ.charge_postnikovTower_eq_sum F.toPostnikovTower, stabilityMass_toReal_eq_sum σ F,
    Complex.norm_sum_eq_sum_norm_iff]
  have hexp : ∀ i, ¬IsZero (F.factor i) → σ.charge (F.factor i) =
      ‖σ.charge (F.factor i)‖ * Complex.exp ((Real.pi * F.φ i : ℝ) * Complex.I) :=
    fun i hi => charge_eq_norm_mul_exp σ (F.semistable i) hi
  have hnorm : ∀ i, ¬IsZero (F.factor i) → (‖σ.charge (F.factor i)‖ : ℂ) ≠ 0 := by
    intro i hi
    obtain ⟨m, hm, hc⟩ := σ.compat (F.φ i) _ (F.semistable i) hi
    rw [hc, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hm.le]
    exact Complex.ofReal_ne_zero.2 hm.ne'
  constructor
  · rintro ⟨u, -, hw⟩ i j hi hj
    have hu : ∀ i, ¬IsZero (F.factor i) →
        Complex.exp ((Real.pi * F.φ i : ℝ) * Complex.I) = u := by
      intro i hi
      have h := (hexp i hi).symm.trans (hw i (Finset.mem_univ i))
      exact mul_left_cancel₀ (hnorm i hi) h
    exact (Complex.exp_pi_mul_I_eq_exp_pi_mul_I_iff _ _).1 ((hu i hi).trans (hu j hj).symm)
  · intro h
    by_cases hex : ∃ j, ¬IsZero (F.factor j)
    · obtain ⟨j, hj⟩ := hex
      refine ⟨Complex.exp ((Real.pi * F.φ j : ℝ) * Complex.I),
        Complex.norm_exp_ofReal_mul_I _, fun i _ => ?_⟩
      by_cases hi : IsZero (F.factor i)
      · simp [σ.charge_isZero hi]
      · rw [← (Complex.exp_pi_mul_I_eq_exp_pi_mul_I_iff _ _).2 (h i j hi hj)]
        exact hexp i hi
    · push Not at hex
      exact ⟨1, by simp, fun i _ => by simp [σ.charge_isZero (hex i)]⟩

end

end CategoryTheory.Triangulated
