/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Compactification.EvenShift
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.StableNorm.Closure
import DerivedAlgGeo.Analysis.Seminorm.Sphere

/-!
# Sequences in a fibre along which the co-ordinates converge

Let `η i` be stability conditions with the central charge of `τ` whose co-ordinates
`(masses of the marked objects, charge modulo rotation, stable norm)`, all divided by the mass
of `G`, converge to those of `τ`. Since the charges agree, the charge co-ordinate is the class of
`Z_τ / m_{η i}(G)`, so the masses of `G` converge; then the stable norms converge pointwise, and
the support constants, the least values of the stable norms on the unit sphere, converge.

This gives the criterion of finitely many sheets for the co-ordinates themselves
(`isIsolatedInFibre_periodCoordinates_of_finite_sheets`): if the co-ordinates are injective on
`Stab°/ℂ` and, for every `B`, the points of the fibre of `τ` with `m(G) ≤ B` and `c ≥ 1/B` lie
in finitely many orbits of the even shifts, then `τ` is isolated in its fibre.

## Main statements

* `exists_mem_semistableClasses_ne_zero`, `Z_ne_zero_of_not_isZero`.
* `tendsto_supportConstant_of_tendsto_stableNorm`.
* `tendsto_stabilityMass_of_tendsto_periodCoordinates`,
  `tendsto_stableNorm_of_tendsto_periodCoordinates`,
  `tendsto_supportConstant_of_tendsto_periodCoordinates`.
* `isIsolatedInFibre_periodCoordinates_of_finite_sheets`.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Triangulated.WeakStabilityCondition.StabilityCondition.GroupAction
open Filter Topology

namespace CategoryTheory.Triangulated.StabilityCondition.WithClassMap

noncomputable section

universe w u u' u'' u'''

variable {C : Type u} [Category.{w} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
variable {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ}
variable {V : Type u''} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {S : Type u'''}

omit [IsTriangulated C] [NormedSpace ℝ V] in
/-- If `ι` does not vanish on `Λ` and `v` is surjective, some semistable class has nonzero
image under `ι`: every class is a sum of classes of semistable factors. -/
theorem exists_mem_semistableClasses_ne_zero (hv : Function.Surjective v) {ι : Λ →+ V}
    (hι : ∃ x, ι x ≠ 0) (σ : StabilityCondition.WithClassMap C v) :
    ∃ w ∈ σ.semistableClasses, ι w ≠ 0 := by
  obtain ⟨x, hx⟩ := hι
  obtain ⟨E, rfl⟩ := exists_classOf_eq hv x
  obtain ⟨F⟩ := σ.slicing.hn_exists E
  by_contra h
  push Not at h
  apply hx
  rw [classOf_postnikovTower_eq_sum C v F.toPostnikovTower, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : IsZero (F.factor i)
  · rw [classOf_isZero C v hi, map_zero]
  · exact h _ (σ.class_mem_semistableClasses (F.semistable i) hi)

/-- A stability condition on a category with a nonzero object has nonzero central charge. -/
theorem Z_ne_zero_of_not_isZero (σ : StabilityCondition.WithClassMap C v) {G : C}
    (hG : ¬IsZero G) : σ.Z ≠ 0 := by
  obtain ⟨F⟩ := σ.slicing.hn_exists G
  by_contra h0
  apply hG
  have hall : ∀ i, IsZero (F.factor i) := fun i => by
    by_contra hi
    have := σ.norm_Z_pos_of_mem_semistableClasses
      (σ.class_mem_semistableClasses (F.semistable i) hi)
    rw [h0, AddMonoidHom.zero_apply, norm_zero] at this
    exact lt_irrefl _ this
  have hm := stabilityMass_toReal_eq_sum σ F
  have hz : (stabilityMass σ G).toReal = 0 := by
    rw [hm]
    exact Finset.sum_eq_zero fun i _ => by rw [σ.charge_isZero (hall i), norm_zero]
  by_contra hG'
  exact (stabilityMass_toReal_pos σ hG').ne' hz

/-- **The support constants converge with the stable norms.** If the stable norms of `η i`
converge pointwise on the finite-dimensional space `V` to that of `τ`, then the support constants
converge. -/
theorem tendsto_supportConstant_of_tendsto_stableNorm [FiniteDimensional ℝ V]
    (hv : Function.Surjective v) {ι : Λ →+ V} (hι : StableNorm.HasBoundedCoordinates ι)
    (hcob : StableNorm.IsCobounded ι) (hne : ∃ x, ι x ≠ 0) {α : Type*} {l : Filter α}
    {η : α → StabilityCondition.WithClassMap C v} {τ : StabilityCondition.WithClassMap C v}
    (h : ∀ u, Tendsto (fun i => (η i).stableNorm ι u) l (𝓝 (τ.stableNorm ι u))) :
    Tendsto (fun i => (η i).supportConstant ι) l (𝓝 (τ.supportConstant ι)) := by
  have hcoe : ∀ σ : StabilityCondition.WithClassMap C v,
      ((σ.stableNormSeminorm hv hι : Seminorm ℝ V) : V → ℝ) = σ.stableNorm ι :=
    fun σ => funext fun u => σ.stableNormSeminorm_apply hv hι u
  have key := Seminorm.tendsto_sInf_image_sphere (p := fun i => (η i).stableNormSeminorm hv hι)
    (q := τ.stableNormSeminorm hv hι) fun u => by simpa only [hcoe] using h u
  simp only [hcoe] at key
  rw [τ.supportConstant_eq_sInf_stableNorm_sphere hv hι hcob
    (exists_mem_semistableClasses_ne_zero hv hne τ)]
  refine key.congr fun i => ?_
  rw [(η i).supportConstant_eq_sInf_stableNorm_sphere hv hι hcob
    (exists_mem_semistableClasses_ne_zero hv hne (η i))]

omit [NormedSpace ℝ V] in
/-- In the fibre of `τ`, the mass of `G` is read off the charge co-ordinate: for a class `x` with
`Z_τ(x) ≠ 0`, `m_σ(G) = ‖Z_τ(x)‖ / √(re ⟨W, W⟩(x, x))` where `W` is the class of `Z_τ / m_σ(G)`
modulo rotation. -/
theorem stabilityMass_eq_of_Z_eq {σ τ : StabilityCondition.WithClassMap C v} (hZ : σ.Z = τ.Z)
    {G : C} (hG : ¬IsZero G) {x : Λ} (hx : τ.Z x ≠ 0) (ι : Λ →+ V) (obj : S → C) :
    (stabilityMass σ G).toReal = ‖τ.Z x‖ /
      Real.sqrt (chargePairing (σ.periodCoordinates ι G obj).2.1 (x, x)).re := by
  have ha := stabilityMass_toReal_pos σ hG
  set a := (stabilityMass σ G).toReal
  have hpair : chargePairing (σ.periodCoordinates ι G obj).2.1 (x, x) =
      σ.normalizedCharge G x * (starRingEnd ℂ) (σ.normalizedCharge G x) := rfl
  rw [hpair, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _), normalizedCharge, hZ, norm_div, Complex.norm_real,
    Real.norm_of_nonneg ha.le, div_div_cancel₀ (norm_ne_zero_iff.2 hx)]

omit [NormedSpace ℝ V] in
/-- **Masses of `G` along a fibre.** If `η i` have the central charge of `τ` and their
co-ordinates converge to those of `τ`, then `m_{η i}(G) → m_τ(G)`. -/
theorem tendsto_stabilityMass_of_tendsto_periodCoordinates {ι : Λ →+ V} {G : C}
    (hG : ¬IsZero G) {obj : S → C} {α : Type*} {l : Filter α}
    {η : α → StabilityCondition.WithClassMap C v} {τ : StabilityCondition.WithClassMap C v}
    (hZ : ∀ i, (η i).Z = τ.Z)
    (h : Tendsto (fun i => (η i).periodCoordinates ι G obj) l
      (𝓝 (τ.periodCoordinates ι G obj))) :
    Tendsto (fun i => (stabilityMass (η i) G).toReal) l (𝓝 (stabilityMass τ G).toReal) := by
  obtain ⟨x, hx⟩ : ∃ x, τ.Z x ≠ 0 :=
    not_forall.1 fun h0 => τ.Z_ne_zero_of_not_isZero hG (AddMonoidHom.ext h0)
  set g : (S → ℝ) × ChargeModRotation Λ × (V → ℝ) → ℝ :=
    fun p => ‖τ.Z x‖ / Real.sqrt (chargePairing p.2.1 (x, x)).re with hg
  have hcont : Continuous fun p : (S → ℝ) × ChargeModRotation Λ × (V → ℝ) =>
      Real.sqrt (chargePairing p.2.1 (x, x)).re :=
    Real.continuous_sqrt.comp (Complex.continuous_re.comp
      ((continuous_apply (x, x)).comp (continuous_chargePairing.comp
        (continuous_fst.comp continuous_snd))))
  have hne : Real.sqrt (chargePairing (τ.periodCoordinates ι G obj).2.1 (x, x)).re ≠ 0 := by
    intro h0
    have := stabilityMass_eq_of_Z_eq rfl hG hx ι obj
    rw [h0, div_zero] at this
    exact (stabilityMass_toReal_pos τ hG).ne' this
  have hgc : ContinuousAt g (τ.periodCoordinates ι G obj) :=
    continuousAt_const.div hcont.continuousAt hne
  have := hgc.tendsto.comp h
  rw [stabilityMass_eq_of_Z_eq rfl hG hx ι obj]
  refine this.congr fun i => ?_
  exact (stabilityMass_eq_of_Z_eq (hZ i) hG hx ι obj).symm

omit [NormedSpace ℝ V] in
/-- **Stable norms along a fibre.** Under the same hypotheses, the stable norms of `η i` converge
pointwise to that of `τ`. -/
theorem tendsto_stableNorm_of_tendsto_periodCoordinates {ι : Λ →+ V} {G : C}
    (hG : ¬IsZero G) {obj : S → C} {α : Type*} {l : Filter α}
    {η : α → StabilityCondition.WithClassMap C v} {τ : StabilityCondition.WithClassMap C v}
    (hZ : ∀ i, (η i).Z = τ.Z)
    (h : Tendsto (fun i => (η i).periodCoordinates ι G obj) l
      (𝓝 (τ.periodCoordinates ι G obj))) (u : V) :
    Tendsto (fun i => (η i).stableNorm ι u) l (𝓝 (τ.stableNorm ι u)) := by
  have hm := tendsto_stabilityMass_of_tendsto_periodCoordinates hG hZ h
  have hn : Tendsto (fun i => (η i).normalizedStableNorm ι G u) l
      (𝓝 (τ.normalizedStableNorm ι G u)) :=
    ((continuous_apply u).comp (continuous_snd.comp continuous_snd)).continuousAt.tendsto.comp h
  have key := hn.mul hm
  have hval : ∀ σ : StabilityCondition.WithClassMap C v,
      σ.normalizedStableNorm ι G u * (stabilityMass σ G).toReal = σ.stableNorm ι u :=
    fun σ => div_mul_cancel₀ _ (stabilityMass_toReal_pos σ hG).ne'
  rw [hval] at key
  exact key.congr fun i => hval (η i)

/-- **Support constants along a fibre.** Under the same hypotheses, `c_{η i} → c_τ`. -/
theorem tendsto_supportConstant_of_tendsto_periodCoordinates [FiniteDimensional ℝ V]
    (hv : Function.Surjective v) {ι : Λ →+ V} (hι : StableNorm.HasBoundedCoordinates ι)
    (hcob : StableNorm.IsCobounded ι) (hne : ∃ x, ι x ≠ 0) {G : C} (hG : ¬IsZero G)
    {obj : S → C} {α : Type*} {l : Filter α}
    {η : α → StabilityCondition.WithClassMap C v} {τ : StabilityCondition.WithClassMap C v}
    (hZ : ∀ i, (η i).Z = τ.Z)
    (h : Tendsto (fun i => (η i).periodCoordinates ι G obj) l
      (𝓝 (τ.periodCoordinates ι G obj))) :
    Tendsto (fun i => (η i).supportConstant ι) l (𝓝 (τ.supportConstant ι)) :=
  tendsto_supportConstant_of_tendsto_stableNorm hv hι hcob hne
    (tendsto_stableNorm_of_tendsto_periodCoordinates hG hZ h)

/-- **Finitely many sheets give isolation**, for the co-ordinates `Ψ^ν` on a connected component
`Stab°` of stability conditions with the support property. Suppose that `Ψ^ν` is injective on
`Stab°/ℂ` and that for every `B > 0` the points `η` of the fibre of `τ` with `m_η(G) ≤ B` and
`c_η ≥ 1/B` are even shifts of finitely many stability conditions. Then `τ` is isolated in its
fibre. -/
theorem isIsolatedInFibre_periodCoordinates_of_finite_sheets [FiniteDimensional ℝ V]
    (hv : Function.Surjective v) {ι : Λ →+ V} (hι : StableNorm.HasBoundedCoordinates ι)
    (hcob : StableNorm.IsCobounded ι) (hne : ∃ x, ι x ≠ 0) {G : C} (hG : ¬IsZero G)
    (obj : S → C) {σ₀ τ : StabilityCondition.WithClassMap C v}
    (hτ : τ ∈ connectedComponent σ₀) (hsupp : τ.HasSupportPropertyAlong ι)
    (hinj : Set.InjOn (ComplexQuotient.coordinates (C := C) (v := v) ι G obj)
      (componentQuotient σ₀))
    (hfin : ∀ B : ℝ, 0 < B → ∃ F : Finset (StabilityCondition.WithClassMap C v),
      ∀ η ∈ connectedComponent σ₀, η.Z = τ.Z → (stabilityMass η G).toReal ≤ B →
        1 / B ≤ η.supportConstant ι → ∃ η₀ ∈ F, IsEvenShiftOf η η₀) :
    IsIsolatedInFibre (connectedComponent σ₀) (fun σ => σ.periodCoordinates ι G obj) τ := by
  refine isIsolatedInFibre_of_finite_sheets (fun k σ hσ => ?_) (fun k σ => ?_)
    (fun σ => (stabilityMass σ G).toReal) (fun σ => σ.supportConstant ι)
    (τ.supportConstant_pos hsupp (exists_mem_semistableClasses_ne_zero hv hne τ))
    (fun η _ hηZ hΨ => ⟨tendsto_stabilityMass_of_tendsto_periodCoordinates hG hηZ hΨ,
      tendsto_supportConstant_of_tendsto_periodCoordinates hv hι hcob hne hG hηZ hΨ⟩)
    (fun η hη hηZ hΨ => ?_) hfin
  · rw [connectedComponent_eq hσ]
    exact IsEvenShiftOf.mem_connectedComponent ⟨k, rfl⟩
  · exact IsEvenShiftOf.periodCoordinates_eq ⟨k, rfl⟩ ι G obj
  · refine isEvenShiftOf_of_mk_eq (τ.Z_ne_zero_of_not_isZero hG) ?_ hηZ
    exact hinj ((mk_mem_componentQuotient_iff).2 hη) ((mk_mem_componentQuotient_iff).2 hτ) hΨ

end

end CategoryTheory.Triangulated.StabilityCondition.WithClassMap
