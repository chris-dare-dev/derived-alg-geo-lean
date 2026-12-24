/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MITNC-1.1 license, as described in the file LICENSE.md.
-/
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Mass.Subadditivity.Triangle.MassTransport
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Foundation.Deformation.StabilitySeminorm

/-!
# The support property along a lattice, and the support constant

Let `v : K₀ C →+ Λ` be a class map into an abelian group `Λ` (in practice a lattice of finite
rank) and `ι : Λ →+ V` a map into a real normed space (in practice `Λ → Λ ⊗ ℝ`). A stability
condition `σ` with charge `Z : Λ →+ ℂ` has the *support property along `ι`* if there is
`K > 0` with `‖ι x‖ ≤ K ‖Z x‖` for the class `x` of every nonzero semistable object.

The *support constant* is `c_σ = inf ‖Z x‖ / ‖ι x‖` over those classes with `ι x ≠ 0`. It
satisfies `c_σ ‖ι x‖ ≤ ‖Z x‖` on semistable classes, it is positive under the support property,
and summing over the Harder--Narasimhan factors gives `c_σ ‖ι (v E)‖ ≤ m_σ(E)` for every object.
It bounds the stability seminorm: if `‖ξ x‖ ≤ B ‖ι x‖` for all `x` then `‖ξ‖_σ ≤ B / c_σ`.

## Main definitions and statements

* `StabilityCondition.WithClassMap.semistableClasses`
* `StabilityCondition.WithClassMap.HasSupportPropertyAlong`
* `StabilityCondition.WithClassMap.supportConstant`
* `StabilityCondition.WithClassMap.supportConstant_mul_norm_le`,
  `StabilityCondition.WithClassMap.supportConstant_pos`,
  `StabilityCondition.WithClassMap.supportConstant_mul_norm_le_mass`,
  `StabilityCondition.WithClassMap.stabilitySeminorm_le_of_norm_le`.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped ENNReal

namespace CategoryTheory.Triangulated.StabilityCondition.WithClassMap

noncomputable section

universe w u u' u''

variable {C : Type u} [Category.{w} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
variable {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ}
variable {V : Type u''} [NormedAddCommGroup V]

/-- The classes of the nonzero semistable objects of `σ`. -/
def semistableClasses (σ : StabilityCondition.WithClassMap C v) : Set Λ :=
  {x | ∃ (φ : ℝ) (E : C), σ.slicing.P φ E ∧ ¬IsZero E ∧ x = classOf C v E}

theorem class_mem_semistableClasses (σ : StabilityCondition.WithClassMap C v)
    {φ : ℝ} {E : C} (hP : σ.slicing.P φ E) (hE : ¬IsZero E) :
    classOf C v E ∈ σ.semistableClasses :=
  ⟨φ, E, hP, hE, rfl⟩

/-- The charge of a semistable class is nonzero. -/
theorem norm_Z_pos_of_mem_semistableClasses (σ : StabilityCondition.WithClassMap C v)
    {x : Λ} (hx : x ∈ σ.semistableClasses) : 0 < ‖σ.Z x‖ := by
  obtain ⟨φ, E, hP, hE, rfl⟩ := hx
  exact WeakStabilityCondition.StabilityCondition.Deformation.charge_norm_pos C σ hP hE

/-- **The support property along `ι`.** There is `K > 0` with `‖ι x‖ ≤ K ‖Z x‖` for the class
`x` of every nonzero semistable object. For `ι : Λ → Λ ⊗ ℝ` this is the support property of
Kontsevich and Soibelman in the norm form. -/
def HasSupportPropertyAlong (σ : StabilityCondition.WithClassMap C v) (ι : Λ →+ V) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ x ∈ σ.semistableClasses, ‖ι x‖ ≤ K * ‖σ.Z x‖

/-- **The support constant** `c_σ = inf ‖Z x‖ / ‖ι x‖` over the semistable classes `x` with
`ι x ≠ 0` (zero when there are none). -/
def supportConstant (σ : StabilityCondition.WithClassMap C v) (ι : Λ →+ V) : ℝ :=
  sInf ((fun x => ‖σ.Z x‖ / ‖ι x‖) '' {x | x ∈ σ.semistableClasses ∧ ι x ≠ 0})

theorem supportConstant_nonneg (σ : StabilityCondition.WithClassMap C v) (ι : Λ →+ V) :
    0 ≤ σ.supportConstant ι :=
  Real.sInf_nonneg (by rintro _ ⟨x, -, rfl⟩; positivity)

/-- `c_σ ‖ι x‖ ≤ ‖Z x‖` on the semistable classes. -/
theorem supportConstant_mul_norm_le (σ : StabilityCondition.WithClassMap C v) (ι : Λ →+ V)
    {x : Λ} (hx : x ∈ σ.semistableClasses) :
    σ.supportConstant ι * ‖ι x‖ ≤ ‖σ.Z x‖ := by
  by_cases hι : ‖ι x‖ = 0
  · rw [hι, mul_zero]
    exact norm_nonneg _
  · have hιpos : 0 < ‖ι x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hι)
    have hle : σ.supportConstant ι ≤ ‖σ.Z x‖ / ‖ι x‖ :=
      csInf_le ⟨0, by rintro _ ⟨y, -, rfl⟩; positivity⟩
        ⟨x, ⟨hx, fun h => hι (by rw [h, norm_zero])⟩, rfl⟩
    rwa [le_div_iff₀ hιpos] at hle

/-- Under the support property with constant `K`, the support constant is at least `1 / K`,
provided some semistable class has `ι x ≠ 0`. -/
theorem inv_le_supportConstant (σ : StabilityCondition.WithClassMap C v) (ι : Λ →+ V)
    {K : ℝ} (hK : 0 < K) (hsupp : ∀ x ∈ σ.semistableClasses, ‖ι x‖ ≤ K * ‖σ.Z x‖)
    (hne : ∃ x ∈ σ.semistableClasses, ι x ≠ 0) :
    K⁻¹ ≤ σ.supportConstant ι := by
  obtain ⟨x₀, hx₀, hι₀⟩ := hne
  refine le_csInf ⟨_, x₀, ⟨hx₀, hι₀⟩, rfl⟩ ?_
  rintro _ ⟨x, ⟨hx, hιx⟩, rfl⟩
  have hιpos : 0 < ‖ι x‖ := norm_pos_iff.mpr hιx
  rw [le_div_iff₀ hιpos, inv_mul_le_iff₀ hK]
  exact hsupp x hx

/-- **Positivity of the support constant.** Under the support property, `c_σ > 0` as soon as
some semistable class has `ι x ≠ 0`. -/
theorem supportConstant_pos (σ : StabilityCondition.WithClassMap C v) {ι : Λ →+ V}
    (hσ : σ.HasSupportPropertyAlong ι) (hne : ∃ x ∈ σ.semistableClasses, ι x ≠ 0) :
    0 < σ.supportConstant ι := by
  obtain ⟨K, hK, hsupp⟩ := hσ
  exact lt_of_lt_of_le (inv_pos.mpr hK) (σ.inv_le_supportConstant ι hK hsupp hne)

/-- A positive support constant gives the support property, with `K = c_σ⁻¹`. -/
theorem hasSupportPropertyAlong_of_supportConstant_pos
    (σ : StabilityCondition.WithClassMap C v) {ι : Λ →+ V} (hc : 0 < σ.supportConstant ι) :
    σ.HasSupportPropertyAlong ι := by
  refine ⟨(σ.supportConstant ι)⁻¹, inv_pos.mpr hc, fun x hx => ?_⟩
  rw [inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
  exact σ.supportConstant_mul_norm_le ι hx

/-- **The stability seminorm and the norm.** If `‖ξ x‖ ≤ B ‖ι x‖` for all `x`, `B ≥ 0` and
`c_σ > 0`, then `‖ξ‖_σ ≤ B / c_σ`. -/
theorem stabilitySeminorm_le_of_norm_le (σ : StabilityCondition.WithClassMap C v)
    {ι : Λ →+ V} (hc : 0 < σ.supportConstant ι) (ξ : Λ →+ ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hξ : ∀ x, ‖ξ x‖ ≤ B * ‖ι x‖) :
    WeakStabilityCondition.StabilityCondition.Deformation.stabilitySeminorm C σ ξ ≤
      ENNReal.ofReal (B / σ.supportConstant ι) := by
  refine iSup_le fun E => iSup_le fun φ => iSup_le fun hP => iSup_le fun hE => ?_
  apply ENNReal.ofReal_le_ofReal
  have hZ : 0 < ‖σ.charge E‖ :=
    WeakStabilityCondition.StabilityCondition.Deformation.charge_norm_pos C σ hP hE
  have hmem := σ.class_mem_semistableClasses hP hE
  have h1 := σ.supportConstant_mul_norm_le ι hmem
  rw [div_le_div_iff₀ hZ hc]
  calc ‖ξ (classOf C v E)‖ * σ.supportConstant ι
      ≤ B * ‖ι (classOf C v E)‖ * σ.supportConstant ι :=
        mul_le_mul_of_nonneg_right (hξ _) (le_of_lt hc)
    _ = B * (σ.supportConstant ι * ‖ι (classOf C v E)‖) := by ring
    _ ≤ B * ‖σ.charge E‖ := mul_le_mul_of_nonneg_left h1 hB

section Mass

variable [IsTriangulated C]

/-- **The support constant bounds the mass.** `c_σ ‖ι (v E)‖ ≤ m_σ(E)` for every object `E`:
the classes of the Harder--Narasimhan factors add up to the class of `E`. -/
theorem supportConstant_mul_norm_le_mass (σ : StabilityCondition.WithClassMap C v)
    (ι : Λ →+ V) (E : C) :
    σ.supportConstant ι * ‖ι (classOf C v E)‖ ≤ (stabilityMass σ E).toReal := by
  obtain ⟨F⟩ := σ.slicing.hn_exists E
  rw [stabilityMass_toReal_eq_sum σ F, classOf_postnikovTower_eq_sum C v F.toPostnikovTower,
    map_sum]
  calc σ.supportConstant ι * ‖∑ i : Fin F.n, ι (classOf C v (F.factor i))‖
      ≤ σ.supportConstant ι * ∑ i : Fin F.n, ‖ι (classOf C v (F.factor i))‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (σ.supportConstant_nonneg ι)
    _ = ∑ i : Fin F.n, σ.supportConstant ι * ‖ι (classOf C v (F.factor i))‖ :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ i : Fin F.n, ‖σ.charge (F.factor i)‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hz : IsZero (F.factor i)
        · simp [classOf_isZero C v hz]
        · exact σ.supportConstant_mul_norm_le ι
            (σ.class_mem_semistableClasses (F.semistable i) hz)

end Mass

end

end CategoryTheory.Triangulated.StabilityCondition.WithClassMap
