/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MITNC-1.1 license, as described in the file LICENSE.md.
-/
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Support.Lattice
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Foundation.Deformation.SeminormComparison

/-!
# The support property survives a small deformation

Let `σ` have the support property along `ι : Λ →+ V`, with support constant `c_σ > 0`, and let
`τ` be a stability condition whose slicing is within `ε < 1/2` of that of `σ` and whose charge
satisfies `‖(Z_τ - Z_σ)(A)‖ ≤ θ ‖Z_σ(A)‖` on the `σ`-semistable objects, with
`θ < cos (π ε)`. Then for every `τ`-semistable object `E`

  `(cos (π ε) - θ) c_σ ‖ι (v E)‖ ≤ ‖Z_τ(E)‖`,

so `τ` has the support property along `ι` and `c_τ ≥ (cos (π ε) - θ) c_σ`. The proof: the
`σ`-phases of `E` lie in a window of width `2ε`, so the sector estimate bounds
`c_σ ‖ι (v E)‖` by `‖Z_σ(E)‖ / cos (π ε)`, and `‖Z_σ(E)‖` by `‖Z_τ(E)‖ / (1 - θ / cos (π ε))`.

The sector estimate is stated here for an additive map into any normed group
(`norm_le_of_hn_width`), extending the charge-valued form of the deformation theory.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Complex Real
open scoped ZeroObject ENNReal

namespace CategoryTheory.Triangulated

open CategoryTheory.Triangulated.WeakStabilityCondition.StabilityCondition.Deformation

universe w u u' u''

variable {C : Type u} [Category.{w} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
variable {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ}
variable {V : Type u''} [SeminormedAddCommGroup V]

/-- **The sector estimate for an additive map.** If `‖U (v A)‖ ≤ M ‖Z(A)‖` on the semistable
objects and the Harder--Narasimhan phases of `E` lie in a window of width `η < 1`, then
`‖U (v E)‖ ≤ M / cos (π η / 2) · ‖Z(E)‖`. -/
theorem norm_le_of_hn_width (σ : StabilityCondition.WithClassMap C v) (U : Λ →+ V)
    {E : C} (hE : ¬IsZero E) {η : ℝ} (hη : 0 ≤ η) (hη1 : η < 1)
    (hwidth : σ.slicing.phiPlus C E hE - σ.slicing.phiMinus C E hE ≤ η)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (A : C) (φ : ℝ), σ.slicing.P φ A → ¬IsZero A →
      ‖U (classOf C v A)‖ ≤ M * ‖σ.charge A‖) :
    ‖U (classOf C v E)‖ ≤ M / Real.cos (Real.pi * η / 2) * ‖σ.charge E‖ := by
  obtain ⟨F, hn, hPl, hMi'⟩ := σ.slicing.exists_hn_intrinsic_width C hE
  have hwidth' : F.φ ⟨0, hn⟩ - F.φ ⟨F.n - 1, by omega⟩ ≤ η := by
    simp only [HNFiltration.phiPlus] at hPl
    simp only [HNFiltration.phiMinus] at hMi'
    rw [hPl, hMi']
    exact hwidth
  set P := F.toPostnikovTower
  have hUE : U (classOf C v E) = ∑ i : Fin F.n, U (classOf C v (P.factor i)) := by
    rw [classOf_postnikovTower_eq_sum C v P, map_sum]
  have hZE := σ.charge_postnikovTower_eq_sum P
  have hMi : ∀ i : Fin F.n,
      ‖U (classOf C v (P.factor i))‖ ≤ M * ‖σ.charge (P.factor i)‖ := by
    intro i
    by_cases hi : IsZero (P.factor i)
    · simp [σ.charge_isZero hi, classOf_isZero (C := C) (v := v) hi]
    · exact hM _ _ (F.semistable i) hi
  have hZi : ∀ i : Fin F.n,
      σ.charge (P.factor i) =
      ↑(‖σ.charge (P.factor i)‖) * exp (↑(Real.pi * F.φ i) * I) := by
    intro i
    by_cases hi : IsZero (P.factor i)
    · simp [σ.charge_isZero hi]
    · obtain ⟨m, hm, hmZ⟩ :=
        σ.compat (F.φ i) (P.factor i) (F.semistable i) hi
      rw [hmZ]; congr 1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm,
        Complex.norm_exp_ofReal_mul_I, mul_one]
  set α := Real.pi * F.φ ⟨F.n - 1, by omega⟩
  set w := Real.pi * η
  have hwπ : w < Real.pi := by
    change Real.pi * η < Real.pi; nlinarith [Real.pi_pos]
  have hw0 : 0 ≤ w := by change 0 ≤ Real.pi * η; positivity
  have hθ : ∀ i : Fin F.n, Real.pi * F.φ i ∈ Set.Icc α (α + w) := by
    intro i; simp only [Set.mem_Icc, α, w]; constructor
    · exact mul_le_mul_of_nonneg_left
        (F.hφ.antitone (Fin.mk_le_mk.mpr (by omega))) (le_of_lt Real.pi_pos)
    · calc Real.pi * F.φ i
          ≤ Real.pi * F.φ ⟨0, hn⟩ := mul_le_mul_of_nonneg_left
            (F.hφ.antitone (Fin.mk_le_mk.mpr (Nat.zero_le _))) (le_of_lt Real.pi_pos)
        _ ≤ Real.pi * F.φ ⟨F.n - 1, by omega⟩ + Real.pi * η := by nlinarith
  have hcos_pos : 0 < Real.cos (w / 2) := by
    apply Real.cos_pos_of_mem_Ioo; constructor <;> [linarith; linarith]
  have hsector : Real.cos (w / 2) * ∑ i : Fin F.n, ‖σ.charge (P.factor i)‖ ≤
      ‖σ.charge E‖ := by
    calc Real.cos (w / 2) * ∑ i : Fin F.n, ‖σ.charge (P.factor i)‖
        ≤ ‖∑ i : Fin F.n,
            ↑(‖σ.charge (P.factor i)‖) * exp (↑(Real.pi * F.φ i) * I)‖ :=
          norm_sum_exp_ge_cos_mul_sum (fun i _ ↦ norm_nonneg _) hw0 hwπ (fun i _ ↦ hθ i)
      _ = ‖∑ i : Fin F.n, σ.charge (P.factor i)‖ := by
          congr 1; exact Finset.sum_congr rfl (fun i _ ↦ (hZi i).symm)
      _ = ‖σ.charge E‖ := by rw [← hZE]
  have hsum_bound : ∑ i : Fin F.n, ‖σ.charge (P.factor i)‖ ≤
      ‖σ.charge E‖ / Real.cos (w / 2) := by
    rw [le_div_iff₀ hcos_pos, mul_comm]; exact hsector
  calc ‖U (classOf C v E)‖
      = ‖∑ i : Fin F.n, U (classOf C v (P.factor i))‖ := by rw [hUE]
    _ ≤ ∑ i : Fin F.n, ‖U (classOf C v (P.factor i))‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin F.n, M * ‖σ.charge (P.factor i)‖ :=
        Finset.sum_le_sum (fun i _ ↦ hMi i)
    _ = M * ∑ i : Fin F.n, ‖σ.charge (P.factor i)‖ :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ M * (‖σ.charge E‖ / Real.cos (w / 2)) :=
        mul_le_mul_of_nonneg_left hsum_bound hM0
    _ = M / Real.cos (Real.pi * η / 2) * ‖σ.charge E‖ := by
        change M * (‖σ.charge E‖ / Real.cos (Real.pi * η / 2)) =
          M / Real.cos (Real.pi * η / 2) * ‖σ.charge E‖
        ring

namespace StabilityCondition.WithClassMap

/-- **The support property under a small deformation**, the key inequality: for every
`τ`-semistable `E`, `(cos (π ε) - θ) c_σ ‖ι (v E)‖ ≤ ‖Z_τ(E)‖`. -/
theorem mul_supportConstant_mul_norm_le_of_near {V : Type u''} [NormedAddCommGroup V]
    (σ τ : StabilityCondition.WithClassMap C v) (ι : Λ →+ V)
    (hc : 0 < σ.supportConstant ι) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1 / 2)
    (hd : slicingDist C σ.slicing τ.slicing < ENNReal.ofReal ε) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ : θ < Real.cos (Real.pi * ε))
    (hbound : ∀ (A : C) (ψ : ℝ), σ.slicing.P ψ A → ¬IsZero A →
      ‖(τ.Z - σ.Z) (classOf C v A)‖ ≤ θ * ‖σ.charge A‖)
    {x : Λ} (hx : x ∈ τ.semistableClasses) :
    (Real.cos (Real.pi * ε) - θ) * σ.supportConstant ι * ‖ι x‖ ≤ ‖τ.Z x‖ := by
  obtain ⟨φ, E, hP, hE, rfl⟩ := hx
  have hcos : 0 < Real.cos (Real.pi * ε) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  -- the `σ`-phases of `E` lie in a window of width `2ε`
  have hbounds := intrinsicPhaseBounds_of_semistable_slicingDist C σ.slicing τ.slicing hE hP hε hd
  have hwidth : σ.slicing.phiPlus C E hE - σ.slicing.phiMinus C E hE ≤ 2 * ε := by
    have h1 := hbounds.1
    have h2 := hbounds.2
    rw [Set.mem_Ioo] at h1 h2
    linarith
  -- the support constant bounds `ι` on `σ`-semistable objects
  have hM : ∀ (A : C) (ψ : ℝ), σ.slicing.P ψ A → ¬IsZero A →
      ‖ι (classOf C v A)‖ ≤ (σ.supportConstant ι)⁻¹ * ‖σ.charge A‖ := by
    intro A ψ hA hA0
    rw [inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
    exact σ.supportConstant_mul_norm_le ι (σ.class_mem_semistableClasses hA hA0)
  have h1 := norm_le_of_hn_width σ ι hE (by linarith) (by linarith) hwidth
    (inv_nonneg.mpr hc.le) hM
  have hcos_eq : Real.pi * (2 * ε) / 2 = Real.pi * ε := by ring
  rw [hcos_eq] at h1
  have h2 := norm_Z_le_of_tau_semistable C σ τ hE hP hε hε1 hd hθ0 hbound
  -- combine
  have hτ : (1 - θ / Real.cos (Real.pi * ε)) * ‖σ.charge E‖ ≤ ‖τ.charge E‖ := h2
  have key : (Real.cos (Real.pi * ε) - θ) * ‖σ.charge E‖ ≤
      Real.cos (Real.pi * ε) * ‖τ.charge E‖ := by
    have := mul_le_mul_of_nonneg_left hτ hcos.le
    rw [← mul_assoc, mul_sub, mul_one, mul_div_cancel₀ _ hcos.ne'] at this
    exact this
  have h1' : σ.supportConstant ι * Real.cos (Real.pi * ε) * ‖ι (classOf C v E)‖ ≤
      ‖σ.charge E‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hcos] at h1
    have := mul_le_mul_of_nonneg_left h1 hc.le
    rw [mul_inv_cancel_left₀ hc.ne'] at this
    linarith [this]
  have hθ' : 0 ≤ Real.cos (Real.pi * ε) - θ := by linarith
  calc (Real.cos (Real.pi * ε) - θ) * σ.supportConstant ι * ‖ι (classOf C v E)‖
      = ((Real.cos (Real.pi * ε) - θ) *
          (σ.supportConstant ι * Real.cos (Real.pi * ε) * ‖ι (classOf C v E)‖)) /
            Real.cos (Real.pi * ε) := by field_simp
    _ ≤ ((Real.cos (Real.pi * ε) - θ) * ‖σ.charge E‖) / Real.cos (Real.pi * ε) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1' hθ') hcos.le
    _ ≤ (Real.cos (Real.pi * ε) * ‖τ.charge E‖) / Real.cos (Real.pi * ε) :=
        div_le_div_of_nonneg_right key hcos.le
    _ = ‖τ.charge E‖ := by field_simp

/-- **The support property survives a small deformation.** -/
theorem hasSupportPropertyAlong_of_near {V : Type u''} [NormedAddCommGroup V]
    (σ τ : StabilityCondition.WithClassMap C v) (ι : Λ →+ V)
    (hc : 0 < σ.supportConstant ι) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1 / 2)
    (hd : slicingDist C σ.slicing τ.slicing < ENNReal.ofReal ε) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ : θ < Real.cos (Real.pi * ε))
    (hbound : ∀ (A : C) (ψ : ℝ), σ.slicing.P ψ A → ¬IsZero A →
      ‖(τ.Z - σ.Z) (classOf C v A)‖ ≤ θ * ‖σ.charge A‖) :
    τ.HasSupportPropertyAlong ι := by
  set K := (Real.cos (Real.pi * ε) - θ) * σ.supportConstant ι
  have hK : 0 < K := mul_pos (by linarith) hc
  refine ⟨K⁻¹, inv_pos.mpr hK, fun x hx => ?_⟩
  rw [inv_mul_eq_div, le_div_iff₀ hK, mul_comm]
  exact σ.mul_supportConstant_mul_norm_le_of_near τ ι hc hε hε1 hd hθ0 hθ hbound hx

/-- **The support constant under a small deformation**: `(cos (π ε) - θ) c_σ ≤ c_τ`, provided
some `τ`-semistable class has `ι x ≠ 0`. -/
theorem mul_supportConstant_le_supportConstant_of_near {V : Type u''} [NormedAddCommGroup V]
    (σ τ : StabilityCondition.WithClassMap C v) (ι : Λ →+ V)
    (hc : 0 < σ.supportConstant ι) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1 / 2)
    (hd : slicingDist C σ.slicing τ.slicing < ENNReal.ofReal ε) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ : θ < Real.cos (Real.pi * ε))
    (hbound : ∀ (A : C) (ψ : ℝ), σ.slicing.P ψ A → ¬IsZero A →
      ‖(τ.Z - σ.Z) (classOf C v A)‖ ≤ θ * ‖σ.charge A‖)
    (hne : ∃ x ∈ τ.semistableClasses, ι x ≠ 0) :
    (Real.cos (Real.pi * ε) - θ) * σ.supportConstant ι ≤ τ.supportConstant ι := by
  obtain ⟨x₀, hx₀, hι₀⟩ := hne
  refine le_csInf ⟨_, x₀, ⟨hx₀, hι₀⟩, rfl⟩ ?_
  rintro _ ⟨x, ⟨hx, hιx⟩, rfl⟩
  rw [le_div_iff₀ (norm_pos_iff.mpr hιx)]
  exact σ.mul_supportConstant_mul_norm_le_of_near τ ι hc hε hε1 hd hθ0 hθ hbound hx

end StabilityCondition.WithClassMap

end CategoryTheory.Triangulated
