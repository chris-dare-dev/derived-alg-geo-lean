/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import DerivedAlgGeo.Analysis.StableNorm.Extension
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.StableNorm.Basic
import Mathlib.Analysis.Normed.Operator.Basic

/-!
# The stable norm of a stability condition on the real class space

Let `σ` be a stability condition with a surjective class map `v : K₀ C →+ Λ`, and `ι : Λ →+ V`
a map into a real normed space for which `Λ` has bounded coordinates (in practice
`Λ → Λ ⊗ ℝ` for a lattice `Λ` of finite rank). The stable norm `μ̄_σ` on `Λ`
(`stableNormLattice`) extends to a seminorm on `V` (`stableNorm`, `stableNormSeminorm`), which
agrees with `μ̄_σ` on `ι Λ`. When `ι Λ` is cobounded in `V`:

* `‖Z u‖ ≤ ν(u)` for every real-linear extension `Z` of the central charge;
* `c_σ ‖u‖ ≤ ν(u)`, and `c_σ` is the least value of `ν` on the unit sphere, so `ν` is a norm
  under the support property;
* `ν_τ ≤ e^ε ν_σ` whenever the distance from `σ` to `τ` is less than `ε`.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped ENNReal

namespace CategoryTheory.Triangulated.StabilityCondition.WithClassMap

noncomputable section

universe w u u' u''

variable {C : Type u} [Category.{w} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
variable {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ}
variable {V : Type u''} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem isSymmSubadditive_stableNormLattice (σ : StabilityCondition.WithClassMap C v)
    (hv : Function.Surjective v) : StableNorm.IsSymmSubadditive σ.stableNormLattice :=
  ⟨σ.stableNormLattice_nonneg hv, σ.stableNormLattice_neg hv, σ.stableNormLattice_add_le hv⟩

omit [NormedSpace ℝ V] in
theorem isExtendable_stableNormLattice (σ : StabilityCondition.WithClassMap C v)
    (hv : Function.Surjective v) {ι : Λ →+ V} (hι : StableNorm.HasBoundedCoordinates ι) :
    StableNorm.IsExtendable σ.stableNormLattice ι
      (StableNorm.extendConst σ.stableNormLattice ι) :=
  StableNorm.isExtendable_extendConst (σ.isSymmSubadditive_stableNormLattice hv)
    (σ.stableNormLattice_nsmul hv) hι

/-- **The stable norm of `σ` on `V`**: the extension of `μ̄_σ` from `ι Λ` to `V`. -/
def stableNorm (σ : StabilityCondition.WithClassMap C v) (ι : Λ →+ V) : V → ℝ :=
  StableNorm.stableExtend σ.stableNormLattice ι

/-- The stable norm of `σ` as a seminorm on `V`. -/
def stableNormSeminorm (σ : StabilityCondition.WithClassMap C v) (hv : Function.Surjective v)
    {ι : Λ →+ V} (hι : StableNorm.HasBoundedCoordinates ι) : Seminorm ℝ V :=
  (σ.isExtendable_stableNormLattice hv hι).extendSeminorm

@[simp]
theorem stableNormSeminorm_apply (σ : StabilityCondition.WithClassMap C v)
    (hv : Function.Surjective v) {ι : Λ →+ V} (hι : StableNorm.HasBoundedCoordinates ι)
    (u : V) : σ.stableNormSeminorm hv hι u = σ.stableNorm ι u :=
  rfl

omit [NormedSpace ℝ V] in
/-- The stable norm on `V` extends the stable norm on `Λ`. -/
theorem stableNorm_apply (σ : StabilityCondition.WithClassMap C v) (hv : Function.Surjective v)
    {ι : Λ →+ V} (hι : StableNorm.HasBoundedCoordinates ι) (x : Λ) :
    σ.stableNorm ι (ι x) = σ.stableNormLattice x :=
  (σ.isExtendable_stableNormLattice hv hι).extend_apply x

theorem continuous_stableNorm (σ : StabilityCondition.WithClassMap C v)
    (hv : Function.Surjective v) {ι : Λ →+ V} (hι : StableNorm.HasBoundedCoordinates ι) :
    Continuous (σ.stableNorm ι) :=
  (σ.isExtendable_stableNormLattice hv hι).continuous_extend

omit [NormedSpace ℝ V] in
theorem stableNorm_le_mul_norm (σ : StabilityCondition.WithClassMap C v)
    (hv : Function.Surjective v) {ι : Λ →+ V} (hι : StableNorm.HasBoundedCoordinates ι)
    (u : V) : σ.stableNorm ι u ≤ StableNorm.extendConst σ.stableNormLattice ι * ‖u‖ :=
  (σ.isExtendable_stableNormLattice hv hι).extend_le_norm u

/-- **The charge is bounded by the stable norm** on `V`: `‖Z u‖ ≤ ν(u)` for a continuous
real-linear map `Z` which agrees with the central charge on `Λ`. -/
theorem norm_le_stableNorm (σ : StabilityCondition.WithClassMap C v)
    (hv : Function.Surjective v) {ι : Λ →+ V} (hι : StableNorm.HasBoundedCoordinates ι)
    (hcob : StableNorm.IsCobounded ι) (Z : V →L[ℝ] ℂ) (hZ : ∀ x, Z (ι x) = σ.Z x) (u : V) :
    ‖Z u‖ ≤ σ.stableNorm ι u := by
  let g : Seminorm ℝ V := (normSeminorm ℝ ℂ).comp Z.toLinearMap
  have := (σ.isExtendable_stableNormLattice hv hι).le_extend_of_cobounded hcob g
    (fun x => by simpa [g, hZ] using σ.norm_Z_le_stableNormLattice hv x) (norm_nonneg Z)
    (fun w => by simpa [g] using Z.le_opNorm w) u
  simpa [g, stableNorm, StableNorm.stableExtend] using this

/-- **The support constant bounds the stable norm below** on `V`: `c_σ ‖u‖ ≤ ν(u)`. -/
theorem supportConstant_mul_norm_le_stableNorm (σ : StabilityCondition.WithClassMap C v)
    (hv : Function.Surjective v) {ι : Λ →+ V} (hι : StableNorm.HasBoundedCoordinates ι)
    (hcob : StableNorm.IsCobounded ι) (u : V) :
    σ.supportConstant ι * ‖u‖ ≤ σ.stableNorm ι u := by
  have hc := σ.supportConstant_nonneg ι
  let g : Seminorm ℝ V := (σ.supportConstant ι).toNNReal • normSeminorm ℝ V
  have hg : ∀ w, g w = σ.supportConstant ι * ‖w‖ := fun w => by
    simp only [g, smul_apply, coe_normSeminorm, NNReal.smul_def, smul_eq_mul,
      Real.coe_toNNReal _ hc]
  have := (σ.isExtendable_stableNormLattice hv hι).le_extend_of_cobounded hcob g
    (fun x => by rw [hg]; exact σ.supportConstant_mul_norm_le_stableNormLattice hv ι x) hc
    (fun w => (hg w).le) u
  rwa [hg] at this

/-- **The support constant is the least value of the stable norm on the unit sphere**, provided
some semistable class `w` has `ι w ≠ 0`. -/
theorem supportConstant_eq_sInf_stableNorm_sphere (σ : StabilityCondition.WithClassMap C v)
    (hv : Function.Surjective v) {ι : Λ →+ V} (hι : StableNorm.HasBoundedCoordinates ι)
    (hcob : StableNorm.IsCobounded ι) (hne : ∃ w ∈ σ.semistableClasses, ι w ≠ 0) :
    σ.supportConstant ι = sInf (σ.stableNorm ι '' Metric.sphere (0 : V) 1) := by
  obtain ⟨w₀, hw₀, hι₀⟩ := hne
  have hunit : ∀ w : Λ, ι w ≠ 0 → ‖ι w‖⁻¹ • ι w ∈ Metric.sphere (0 : V) 1 := fun w hw => by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  have hval : ∀ w : Λ, ι w ≠ 0 →
      σ.stableNorm ι (‖ι w‖⁻¹ • ι w) = σ.stableNormLattice w / ‖ι w‖ := fun w hw => by
    rw [← σ.stableNormSeminorm_apply hv hι, map_smul_eq_mul, σ.stableNormSeminorm_apply,
      σ.stableNorm_apply hv hι, norm_inv, norm_norm, inv_mul_eq_div]
  apply le_antisymm
  · refine le_csInf ⟨_, _, hunit w₀ hι₀, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    have := σ.supportConstant_mul_norm_le_stableNorm hv hι hcob u
    rwa [mem_sphere_zero_iff_norm.mp hu, mul_one] at this
  · refine le_csInf ⟨_, w₀, ⟨hw₀, hι₀⟩, rfl⟩ ?_
    rintro _ ⟨w, ⟨hw, hιw⟩, rfl⟩
    refine (csInf_le (s := σ.stableNorm ι '' Metric.sphere (0 : V) 1) ⟨0, ?_⟩
      ⟨_, hunit w hιw, rfl⟩).trans (le_of_eq ?_)
    · rintro _ ⟨u, -, rfl⟩
      exact (σ.isExtendable_stableNormLattice hv hι).extend_nonneg u
    · rw [hval w hιw, σ.stableNormLattice_eq_norm_Z_of_mem_semistableClasses hv hw]

/-- Under the support property the stable norm on `V` is a norm: it vanishes only at `0`. -/
theorem stableNorm_pos (σ : StabilityCondition.WithClassMap C v)
    (hv : Function.Surjective v) {ι : Λ →+ V} (hι : StableNorm.HasBoundedCoordinates ι)
    (hcob : StableNorm.IsCobounded ι) (hc : 0 < σ.supportConstant ι) {u : V} (hu : u ≠ 0) :
    0 < σ.stableNorm ι u :=
  lt_of_lt_of_le (mul_pos hc (norm_pos_iff.mpr hu))
    (σ.supportConstant_mul_norm_le_stableNorm hv hι hcob u)

/-- **Stable norms of nearby stability conditions** on `V`: if `d(σ, τ) < ε` then
`ν_τ ≤ e^ε ν_σ`. -/
theorem stableNorm_le_exp_mul (σ τ : StabilityCondition.WithClassMap C v)
    (hv : Function.Surjective v) {ι : Λ →+ V} (hι : StableNorm.HasBoundedCoordinates ι)
    (hcob : StableNorm.IsCobounded ι) {ε : ℝ} (hε : 0 < ε)
    (hd : stabilityDist σ τ < ENNReal.ofReal ε) (u : V) :
    τ.stableNorm ι u ≤ Real.exp ε * σ.stableNorm ι u := by
  have he := Real.exp_pos (-ε)
  let g : Seminorm ℝ V := (Real.exp (-ε)).toNNReal • τ.stableNormSeminorm hv hι
  have hg : ∀ w, g w = Real.exp (-ε) * τ.stableNorm ι w := fun w => by
    simp only [g, smul_apply, NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ he.le,
      stableNormSeminorm_apply]
  have hlat : ∀ x : Λ, g (ι x) ≤ σ.stableNormLattice x := fun x => by
    rw [hg, τ.stableNorm_apply hv hι]
    have := σ.stableNormLattice_le_exp_mul τ hv hε hd x
    calc Real.exp (-ε) * τ.stableNormLattice x
        ≤ Real.exp (-ε) * (Real.exp ε * σ.stableNormLattice x) :=
          mul_le_mul_of_nonneg_left this he.le
      _ = σ.stableNormLattice x := by
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hCτ := (τ.isExtendable_stableNormLattice hv hι).nonneg
  have := (σ.isExtendable_stableNormLattice hv hι).le_extend_of_cobounded hcob g hlat
    (G := Real.exp (-ε) * StableNorm.extendConst τ.stableNormLattice ι)
    (mul_nonneg he.le hCτ) (fun w => by
      rw [hg, mul_assoc]
      exact mul_le_mul_of_nonneg_left (τ.stableNorm_le_mul_norm hv hι w) he.le) u
  rw [hg] at this
  change Real.exp (-ε) * τ.stableNorm ι u ≤ σ.stableNorm ι u at this
  calc τ.stableNorm ι u = Real.exp ε * (Real.exp (-ε) * τ.stableNorm ι u) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp ε * σ.stableNorm ι u := mul_le_mul_of_nonneg_left this (Real.exp_pos _).le

/-- **Stable norms and the distance**: `ν_τ ≤ e^{d(σ, τ)} ν_σ` when the distance is finite. -/
theorem stableNorm_le_exp_stabilityDist_mul (σ τ : StabilityCondition.WithClassMap C v)
    (hv : Function.Surjective v) {ι : Λ →+ V} (hι : StableNorm.HasBoundedCoordinates ι)
    (hcob : StableNorm.IsCobounded ι) (hd : stabilityDist σ τ ≠ ⊤) (u : V) :
    τ.stableNorm ι u ≤ Real.exp (stabilityDist σ τ).toReal * σ.stableNorm ι u := by
  set d := (stabilityDist σ τ).toReal
  have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
  have hev : ∀ᶠ ε in nhdsWithin d (Set.Ioi d),
      τ.stableNorm ι u ≤ Real.exp ε * σ.stableNorm ι u := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : 0 < ε := lt_of_le_of_lt hd0 hε
    have hlt : stabilityDist σ τ < ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_toReal hd]
      exact (ENNReal.ofReal_lt_ofReal_iff hε0).mpr hε
    exact σ.stableNorm_le_exp_mul τ hv hι hcob hε0 hlt u
  have ht : Filter.Tendsto (fun ε => Real.exp ε * σ.stableNorm ι u) (nhdsWithin d (Set.Ioi d))
      (nhds (Real.exp d * σ.stableNorm ι u)) :=
    ((Real.continuous_exp.tendsto d).mono_left nhdsWithin_le_nhds).mul_const _
  exact ge_of_tendsto ht hev

omit [IsTriangulated C] [NormedSpace ℝ V] in
/-- Equal masses on every object give equal stable norms on `V`. -/
theorem stableNorm_congr {σ τ : StabilityCondition.WithClassMap C v}
    (h : ∀ E : C, stabilityMass σ E = stabilityMass τ E) (ι : Λ →+ V) :
    σ.stableNorm ι = τ.stableNorm ι := by
  simp only [stableNorm, stableNormLattice_congr h]

end

end CategoryTheory.Triangulated.StabilityCondition.WithClassMap
