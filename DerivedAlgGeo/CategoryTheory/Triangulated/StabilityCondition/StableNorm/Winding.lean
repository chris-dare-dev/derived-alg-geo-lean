/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.StableNorm.Quotient

/-!
# Families along which the co-ordinates do not separate points

A `PhaseWindingFamily` is a family `σ_t`, `t ≥ 0`, of stability conditions such that

* the central charge is `2`-periodic in `t`;
* the mass of every object does not depend on `t`;
* the highest and lowest phases of every object are `1`-Lipschitz in `t`;
* for two fixed nonzero objects `S₁` and `S₂`, `φ⁺_{σ_t}(S₂) - φ⁺_{σ_t}(S₁) = t + c`.

Gluing stability conditions along a semiorthogonal decomposition `⟨D₁, D₂⟩` with the second
piece rotated by `t` (central charge `Z₁(E₁) + exp (i π t) Z₂(E₂)`, slicing
`P₁(φ) ⊕ P₂(φ - t)`) gives such a family for `t` large, with `Sᵢ` stable objects of the two
pieces: the masses add over the pieces and the phases of the second piece move with `t`. That
gluing is `WindingGluingData.phaseWindingFamily` in `StabilityCondition/Gluing/`; the structure
here records only what the results below use.

For such a family the stability conditions lie in one connected component
(`PhaseWindingFamily.mem_connectedComponent`), and the classes `x_k` of `σ_{2k}` in
`Stab°/ℂ` (`PhaseWindingFamily.point`)

* are pairwise distinct (`point_injective`);
* leave every compact subset of `Stab/ℂ` and of `Stab°/ℂ` (`tendsto_point_cocompact`,
  `tendsto_point_cocompact_componentQuotient`);
* all have the same co-ordinates, for every choice of the generator `G` and of the marked
  objects (`coordinates_point`).

The phase gap `φ⁺(S₂) - φ⁺(S₁)` is a continuous function on `Stab/ℂ` that takes the value
`2k + c` at `x_k`; a continuous function is bounded on a compact set.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Filter
open scoped Topology

namespace CategoryTheory.Triangulated.StabilityCondition.WithClassMap

noncomputable section

universe w u u' u'' u'''

variable {C : Type u} [Category.{w} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
variable {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ}

variable (C v) in
/-- A family of stability conditions whose charge is `2`-periodic, whose masses are constant,
whose phases move at most at unit speed, and along which the phase gap between two objects grows
like the parameter. -/
structure PhaseWindingFamily where
  /-- The stability conditions, indexed by `t ≥ 0`. -/
  σ : ℝ → StabilityCondition.WithClassMap C v
  /-- The central charge is `2`-periodic. -/
  Z_add_two : ∀ t, 0 ≤ t → (σ (t + 2)).Z = (σ t).Z
  /-- The masses do not depend on the parameter. -/
  mass_eq : ∀ t, 0 ≤ t → ∀ t', 0 ≤ t' → ∀ E : C, stabilityMass (σ t) E = stabilityMass (σ t') E
  /-- The highest phases are `1`-Lipschitz. -/
  abs_phiPlus_sub_le : ∀ t, 0 ≤ t → ∀ t', 0 ≤ t' → ∀ (E : C) (hE : ¬IsZero E),
    |(σ t).slicing.phiPlus C E hE - (σ t').slicing.phiPlus C E hE| ≤ |t - t'|
  /-- The lowest phases are `1`-Lipschitz. -/
  abs_phiMinus_sub_le : ∀ t, 0 ≤ t → ∀ t', 0 ≤ t' → ∀ (E : C) (hE : ¬IsZero E),
    |(σ t).slicing.phiMinus C E hE - (σ t').slicing.phiMinus C E hE| ≤ |t - t'|
  /-- The first marked object. -/
  {S₁ : C}
  /-- The second marked object. -/
  {S₂ : C}
  /-- The first object is nonzero. -/
  hS₁ : ¬IsZero S₁
  /-- The second object is nonzero. -/
  hS₂ : ¬IsZero S₂
  /-- The offset of the phase gap. -/
  c : ℝ
  /-- The phase gap grows like the parameter. -/
  phaseGap_eq : ∀ t, 0 ≤ t → phaseGap hS₁ hS₂ (σ t) = t + c

namespace PhaseWindingFamily

variable (F : PhaseWindingFamily C v)

omit [IsTriangulated C] in
/-- The family moves at most at unit speed for the stability distance. -/
theorem stabilityDist_le {t t' : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t') :
    stabilityDist (F.σ t) (F.σ t') ≤ ENNReal.ofReal |t - t'| := by
  refine iSup₂_le fun E hE => max_le ?_ (max_le ?_ ?_)
  · exact ENNReal.ofReal_le_ofReal (F.abs_phiPlus_sub_le t ht t' ht' E hE)
  · exact ENNReal.ofReal_le_ofReal (F.abs_phiMinus_sub_le t ht t' ht' E hE)
  · rw [massDist, F.mass_eq t ht t' ht' E, logMassDist_self]
    exact bot_le

/-- The family is continuous. -/
theorem continuousOn : ContinuousOn F.σ (Set.Ici 0) :=
  continuousOn_of_stabilityDist_le fun _ ha _ hb => F.stabilityDist_le ha hb

/-- The family lies in one connected component. -/
theorem mem_connectedComponent {t : ℝ} (ht : 0 ≤ t) :
    F.σ t ∈ connectedComponent (F.σ 0) :=
  (isPreconnected_Ici.image _ F.continuousOn).subset_connectedComponent
    ⟨0, Set.self_mem_Ici, rfl⟩ ⟨t, ht, rfl⟩

omit [IsTriangulated C] in
/-- `σ_{2k}` has the central charge of `σ_0`. -/
theorem Z_two_mul (k : ℕ) : (F.σ (2 * k)).Z = (F.σ 0).Z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, mul_add, mul_one, F.Z_add_two _ (by positivity), ih]

/-- The class `x_k` of `σ_{2k}` modulo `ℂ`. -/
def point (k : ℕ) : ComplexQuotient C v := ComplexQuotient.mk (F.σ (2 * k))

/-- The points lie in `Stab°/ℂ`. -/
theorem point_mem_componentQuotient (k : ℕ) : F.point k ∈ componentQuotient (F.σ 0) :=
  mk_mem_componentQuotient_iff.2 (F.mem_connectedComponent (by positivity))

/-- The phase gap at `x_k` is `2k + c`. -/
theorem phaseGap_point (k : ℕ) :
    ComplexQuotient.phaseGap F.hS₁ F.hS₂ (F.point k) = 2 * k + F.c :=
  F.phaseGap_eq _ (by positivity)

/-- The points are pairwise distinct. -/
theorem point_injective : Function.Injective F.point := by
  intro k l h
  have := congrArg (ComplexQuotient.phaseGap F.hS₁ F.hS₂) h
  rw [phaseGap_point, phaseGap_point] at this
  exact_mod_cast (by linarith : (k : ℝ) = l)

/-- The points leave every compact subset of `Stab/ℂ`. -/
theorem tendsto_point_cocompact : Tendsto F.point atTop (cocompact _) := by
  refine (hasBasis_cocompact.tendsto_right_iff).2 fun K hK => ?_
  obtain ⟨B, hB⟩ := (hK.image (ComplexQuotient.continuous_phaseGap F.hS₁ F.hS₂)).bddAbove
  obtain ⟨N, hN⟩ := exists_nat_gt ((B - F.c) / 2)
  filter_upwards [eventually_ge_atTop N] with k hk hkK
  have h1 := hB ⟨_, hkK, rfl⟩
  rw [phaseGap_point] at h1
  have : (N : ℝ) ≤ k := by exact_mod_cast hk
  linarith

/-- The points leave every compact subset of `Stab°/ℂ`. -/
theorem tendsto_point_cocompact_componentQuotient :
    Tendsto (fun k => (⟨F.point k, F.point_mem_componentQuotient k⟩ :
      componentQuotient (F.σ 0))) atTop (cocompact _) := by
  have h : Tendsto (Subtype.val ∘ fun k => (⟨F.point k, F.point_mem_componentQuotient k⟩ :
      componentQuotient (F.σ 0))) atTop (cocompact _) := F.tendsto_point_cocompact
  exact (tendsto_comap_iff.2 h).mono_right (comap_cocompact_le continuous_subtype_val)

omit [IsTriangulated C] in
/-- The representatives `σ_{2k}` all have the same co-ordinates. -/
theorem normalizedCoordinates_point {V : Type u''} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : Type u'''} (k : ℕ) (ι : Λ →+ V) (G : C) (obj : S → C) :
    (F.σ (2 * k)).normalizedCoordinates ι G obj = (F.σ 0).normalizedCoordinates ι G obj :=
  normalizedCoordinates_eq_of_Z_eq (F.Z_two_mul k)
    (F.mass_eq _ (by positivity) _ le_rfl) ι G obj

/-- The points all have the same co-ordinates. -/
theorem coordinates_point {V : Type u''} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : Type u'''} (k : ℕ) (ι : Λ →+ V) (G : C) (obj : S → C) :
    ComplexQuotient.coordinates ι G obj (F.point k) =
      ComplexQuotient.coordinates ι G obj (F.point 0) := by
  have h := ComplexQuotient.coordinates_mk_eq_of_Z_eq (F.Z_two_mul k)
    (F.mass_eq _ (by positivity) _ le_rfl) ι G obj
  simpa [point] using h

end PhaseWindingFamily

end

end CategoryTheory.Triangulated.StabilityCondition.WithClassMap
