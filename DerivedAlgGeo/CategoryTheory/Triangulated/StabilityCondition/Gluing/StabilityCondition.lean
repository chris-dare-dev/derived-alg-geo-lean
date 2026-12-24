/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MITNC-1.1 license, as described in the file LICENSE.md.
-/
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Gluing.Slicing
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Support.LocallyFinite
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Mass.Uniqueness
import DerivedAlgGeo.CategoryTheory.Triangulated.GrothendieckGroup.Biproduct

/-!
# Gluing stability conditions along a semiorthogonal decomposition

Let `𝒢` glue slicings `Q₁`, `Q₂` of the pieces of a semiorthogonal decomposition
`⟨D₁, D₂⟩` (`SlicingGluingData`). A central charge `Z : Λ →+ ℂ` compatible with both
(`RelativeSlicing.IsCompatible`: the charge of a nonzero object of `Qᵢ(φ)` lies on the ray of
phase `φ`) is compatible with the glued slicing, since the charges of `A ∈ Q₁(φ)` and
`B ∈ Q₂(φ)` lie on one ray; this gives a pre-stability condition
(`SlicingGluingData.preStabilityCondition`).

If moreover both slicings satisfy the support property for `Z` along a lattice map
`ι : Λ →+ V` with discrete image (`RelativeSlicing.HasSupport`), so does the glued one: the
norm of the charge of `A ⊞ B` is the sum of the norms. The glued slicing is then locally
finite, and the pieces glue to a stability condition
(`SlicingGluingData.stabilityCondition`).

The mass of an object is the sum of the masses of its two pieces
(`SlicingGluingData.stabilityMass_eq_add`), each computed from an HN filtration of the piece
(`SlicingGluingData.stabilityMass_eq_sum`).

For the phases, `SlicingGluingData.exists_hn_phases` gives an HN filtration of a nonzero
object with nonzero factors whose phases are those of the nonzero factors of the pieces; the
highest and lowest phases are its first and last phases
(`Slicing.phiPlus_eq_of_forall_not_isZero`). `Slicing.abs_phiPlus_sub_le_of_phases` compares
the extreme phases for two slicings whose phase sets are close.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped ZeroObject ENNReal

universe u v

namespace CategoryTheory.Triangulated

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-! ### HN filtrations without zero factors -/

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Every HN filtration can be replaced by one without zero factors whose phases are the
phases of the nonzero factors of the original one. -/
theorem HNFiltration.exists_forall_not_isZero {P : ℝ → ObjectProperty C} :
    ∀ (n : ℕ) {E : C} (F : HNFiltration C P E), F.n = n →
      ∃ G : HNFiltration C P E, (∀ j, ¬IsZero (G.factor j)) ∧
        ∀ x, (∃ j, G.φ j = x) ↔ ∃ i, ¬IsZero (F.factor i) ∧ F.φ i = x := by
  intro n
  induction n with
  | zero =>
    intro E F hn
    refine ⟨F, fun j => (Fin.elim0 (j.cast hn)), fun x => ?_⟩
    constructor
    · rintro ⟨j, -⟩
      exact Fin.elim0 (j.cast hn)
    · rintro ⟨i, -⟩
      exact Fin.elim0 (i.cast hn)
  | succ n ih =>
    intro E F hn
    have hpos : 0 < F.n := by lia
    obtain ⟨f, g, h, hT⟩ := F.exists_last_triangle hpos
    obtain ⟨G', hG'z, hG'φ⟩ := ih (F.prefix C (F.n - 1) (by lia)) (by
      change F.n - 1 = n
      lia)
    by_cases hz : IsZero (F.factor ⟨F.n - 1, by lia⟩)
    · haveI : IsIso f := (Triangle.isZero₃_iff_isIso₁ _ hT).mp hz
      refine ⟨G'.ofIso C (asIso f), hG'z, fun x => ?_⟩
      change (∃ j, G'.φ j = x) ↔ _
      rw [hG'φ]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, by have := i.is_lt; change (i : ℕ) < F.n - 1 at this; lia⟩, hi, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        have hi' : i.val < F.n - 1 := by
          by_contra hge
          apply hi
          have : i = ⟨F.n - 1, by lia⟩ := Fin.ext (by lia)
          rw [this]
          exact hz
        exact ⟨⟨i, hi'⟩, hi, rfl⟩
    · have hlt : ∀ j : Fin G'.n, F.φ ⟨F.n - 1, by lia⟩ < G'.φ j := by
        intro j
        obtain ⟨i, -, hi⟩ := (hG'φ (G'.φ j)).1 ⟨j, rfl⟩
        rw [← hi]
        exact F.hφ (Fin.mk_lt_mk.mpr i.is_lt)
      refine ⟨G'.appendFactor C _ hT (Iso.refl _) (Iso.refl _) _ (F.semistable _) hlt,
        ?_, fun x => ?_⟩
      · intro j
        obtain ⟨i, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last (n := G'.n) j
        · rw [HNFiltration.appendFactor_factor_castSucc]
          exact hG'z i
        · rw [HNFiltration.appendFactor_factor_last]
          exact hz
      · rw [HNFiltration.appendFactor_exists_φ_iff, hG'φ]
        constructor
        · rintro (⟨i, hi, rfl⟩ | rfl)
          · exact ⟨⟨i, by have := i.is_lt; change (i : ℕ) < F.n - 1 at this; lia⟩, hi, rfl⟩
          · exact ⟨_, hz, rfl⟩
        · rintro ⟨i, hi, rfl⟩
          by_cases hi' : i.val < F.n - 1
          · exact Or.inl ⟨⟨i, hi'⟩, hi, rfl⟩
          · exact Or.inr (congrArg F.φ (Fin.ext (by simp; lia)))

/-- An HN filtration of a nonzero object without zero factors computes the highest phase. -/
theorem Slicing.phiPlus_eq_of_forall_not_isZero (s : Slicing C) {E : C} (hE : ¬IsZero E)
    (G : HNFiltration C s.P E) (hG : ∀ j, ¬IsZero (G.factor j)) :
    s.phiPlus C E hE = G.φ ⟨0, G.n_pos C hE⟩ :=
  s.phiPlus_eq C E hE G (G.n_pos C hE) (hG _)

/-- An HN filtration of a nonzero object without zero factors computes the lowest phase. -/
theorem Slicing.phiMinus_eq_of_forall_not_isZero (s : Slicing C) {E : C} (hE : ¬IsZero E)
    (G : HNFiltration C s.P E) (hG : ∀ j, ¬IsZero (G.factor j)) :
    s.phiMinus C E hE = G.φ ⟨G.n - 1, by have := G.n_pos C hE; lia⟩ :=
  s.phiMinus_eq C E hE G (G.n_pos C hE) (hG _)

/-- **Comparing extreme phases.** If every phase of an HN filtration without zero factors for
`s` lies within `δ` of a phase of one for `s'`, and conversely, then the highest phases of the
object for `s` and `s'` differ by at most `δ`. -/
theorem Slicing.abs_phiPlus_sub_le_of_phases (s s' : Slicing C) {E : C} (hE : ¬IsZero E)
    (G : HNFiltration C s.P E) (hG : ∀ j, ¬IsZero (G.factor j))
    (G' : HNFiltration C s'.P E) (hG' : ∀ j, ¬IsZero (G'.factor j)) {δ : ℝ}
    (h : ∀ j, ∃ j', |G.φ j - G'.φ j'| ≤ δ) (h' : ∀ j', ∃ j, |G.φ j - G'.φ j'| ≤ δ) :
    |s.phiPlus C E hE - s'.phiPlus C E hE| ≤ δ := by
  have hn := G.n_pos C hE
  have hn' := G'.n_pos C hE
  rw [s.phiPlus_eq_of_forall_not_isZero hE G hG, s'.phiPlus_eq_of_forall_not_isZero hE G' hG',
    abs_le]
  obtain ⟨j', hj'⟩ := h ⟨0, hn⟩
  obtain ⟨j, hj⟩ := h' ⟨0, hn'⟩
  have h1 := (G'.phase_mem_range C hn' j').2
  have h2 := (G.phase_mem_range C hn j).2
  simp only [HNFiltration.phiPlus] at h1 h2
  rw [abs_le] at hj hj'
  constructor <;> linarith

/-- Lowest-phase companion of `Slicing.abs_phiPlus_sub_le_of_phases`. -/
theorem Slicing.abs_phiMinus_sub_le_of_phases (s s' : Slicing C) {E : C} (hE : ¬IsZero E)
    (G : HNFiltration C s.P E) (hG : ∀ j, ¬IsZero (G.factor j))
    (G' : HNFiltration C s'.P E) (hG' : ∀ j, ¬IsZero (G'.factor j)) {δ : ℝ}
    (h : ∀ j, ∃ j', |G.φ j - G'.φ j'| ≤ δ) (h' : ∀ j', ∃ j, |G.φ j - G'.φ j'| ≤ δ) :
    |s.phiMinus C E hE - s'.phiMinus C E hE| ≤ δ := by
  have hn := G.n_pos C hE
  have hn' := G'.n_pos C hE
  rw [s.phiMinus_eq_of_forall_not_isZero hE G hG, s'.phiMinus_eq_of_forall_not_isZero hE G' hG',
    abs_le]
  obtain ⟨j', hj'⟩ := h ⟨G.n - 1, by lia⟩
  obtain ⟨j, hj⟩ := h' ⟨G'.n - 1, by lia⟩
  have h1 := (G'.phase_mem_range C hn' j').1
  have h2 := (G.phase_mem_range C hn j).1
  simp only [HNFiltration.phiMinus] at h1 h2
  rw [abs_le] at hj hj'
  constructor <;> linarith

/-! ### Central charges on relative slicings -/

namespace RelativeSlicing

variable {D : ObjectProperty C} (Q : RelativeSlicing C D) {Λ : Type*} [AddCommGroup Λ]
  (v : K₀ C →+ Λ) (Z : Λ →+ ℂ)

/-- The charge of every nonzero object of `Q(φ)` lies on the open ray of phase `φ`. -/
def IsCompatible : Prop :=
  ∀ φ X, Q.P φ X → ¬IsZero X →
    ∃ m : ℝ, 0 < m ∧ Z (v (K₀.of C X)) = (m : ℂ) * Complex.exp ((Real.pi * φ : ℝ) * Complex.I)

variable {Q v Z} in
/-- The charge of every object of `Q(φ)` lies on the closed ray of phase `φ`. -/
theorem IsCompatible.exists_nonneg (h : Q.IsCompatible v Z) {φ : ℝ} {X : C} (hX : Q.P φ X) :
    ∃ m : ℝ, 0 ≤ m ∧
      Z (v (K₀.of C X)) = (m : ℂ) * Complex.exp ((Real.pi * φ : ℝ) * Complex.I) := by
  by_cases hz : IsZero X
  · exact ⟨0, le_rfl, by simp [K₀.of_isZero C hz]⟩
  · obtain ⟨m, hm, hZ⟩ := h φ X hX hz
    exact ⟨m, hm.le, hZ⟩

variable {V : Type*} [NormedAddCommGroup V] (ι : Λ →+ V)

/-- The support property of `Q` for the charge `Z`, with classes measured in `V` through `ι`:
the norm of the class of a nonzero semistable object is bounded by a fixed multiple of the norm
of its charge. -/
def HasSupport : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ φ X, Q.P φ X → ¬IsZero X →
    ‖ι (v (K₀.of C X))‖ ≤ K * ‖Z (v (K₀.of C X))‖

variable {Q v Z ι} in
theorem HasSupport.exists_le (h : Q.HasSupport v Z ι) :
    ∃ K : ℝ, 0 < K ∧ ∀ φ X, Q.P φ X → ‖ι (v (K₀.of C X))‖ ≤ K * ‖Z (v (K₀.of C X))‖ := by
  obtain ⟨K, hK, hb⟩ := h
  refine ⟨K, hK, fun φ X hX => ?_⟩
  by_cases hz : IsZero X
  · simp [K₀.of_isZero C hz]
  · exact hb φ X hX hz

end RelativeSlicing

/-- Two charges on one closed ray add in norm. -/
theorem norm_add_of_sameRay {m₁ m₂ : ℝ} (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂) (φ : ℝ) :
    ‖(m₁ : ℂ) * Complex.exp ((Real.pi * φ : ℝ) * Complex.I) +
        (m₂ : ℂ) * Complex.exp ((Real.pi * φ : ℝ) * Complex.I)‖ =
      ‖(m₁ : ℂ) * Complex.exp ((Real.pi * φ : ℝ) * Complex.I)‖ +
        ‖(m₂ : ℂ) * Complex.exp ((Real.pi * φ : ℝ) * Complex.I)‖ := by
  rw [← add_mul, ← Complex.ofReal_add]
  simp only [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
    Real.norm_of_nonneg h₁, Real.norm_of_nonneg h₂, Real.norm_of_nonneg (add_nonneg h₁ h₂)]

namespace SlicingGluingData

variable [IsTriangulated C] {D₁ D₂ : ObjectProperty C} (𝒢 : SlicingGluingData C D₁ D₂)
  {Λ : Type*} [AddCommGroup Λ] {v : K₀ C →+ Λ} {Z : Λ →+ ℂ}

omit [IsTriangulated C] in
/-- The class of a glued semistable object is the sum of the classes of its two parts, and the
charges of the parts lie on the ray of its phase. -/
theorem exists_charge_of_P (h₁ : 𝒢.Q₁.IsCompatible v Z) (h₂ : 𝒢.Q₂.IsCompatible v Z)
    {φ : ℝ} {X : C} (hX : 𝒢.P φ X) :
    ∃ A B, 𝒢.Q₁.P φ A ∧ 𝒢.Q₂.P φ B ∧ Nonempty (X ≅ A ⊞ B) ∧
      v (K₀.of C X) = v (K₀.of C A) + v (K₀.of C B) ∧
      ∃ m₁ m₂ : ℝ, 0 ≤ m₁ ∧ 0 ≤ m₂ ∧
        Z (v (K₀.of C A)) = (m₁ : ℂ) * Complex.exp ((Real.pi * φ : ℝ) * Complex.I) ∧
        Z (v (K₀.of C B)) = (m₂ : ℂ) * Complex.exp ((Real.pi * φ : ℝ) * Complex.I) := by
  obtain ⟨A, B, hA, hB, ⟨e⟩⟩ := hX
  obtain ⟨m₁, hm₁, hZ₁⟩ := h₁.exists_nonneg hA
  obtain ⟨m₂, hm₂, hZ₂⟩ := h₂.exists_nonneg hB
  exact ⟨A, B, hA, hB, ⟨e⟩, by rw [K₀.of_iso C e, K₀.of_biprod, map_add],
    m₁, m₂, hm₁, hm₂, hZ₁, hZ₂⟩

/-- A charge compatible with both pieces is compatible with the glued slicing. -/
theorem compatible (h₁ : 𝒢.Q₁.IsCompatible v Z) (h₂ : 𝒢.Q₂.IsCompatible v Z) :
    ∀ φ E, 𝒢.slicing.P φ E → ¬IsZero E →
      ∃ m : ℝ, 0 < m ∧
        Z (v (K₀.of C E)) = (m : ℂ) * Complex.exp ((Real.pi * φ : ℝ) * Complex.I) := by
  intro φ E hE hz
  obtain ⟨A, B, hA, hB, ⟨e⟩, hv, -⟩ := 𝒢.exists_charge_of_P h₁ h₂ hE
  rw [hv, map_add]
  by_cases hAz : IsZero A
  · have hBz : ¬IsZero B := fun hBz => hz (hAz.of_iso (e ≪≫ (isoBiprodZero hBz).symm))
    obtain ⟨m, hm, hZ⟩ := h₂ φ B hB hBz
    exact ⟨m, hm, by rw [K₀.of_isZero C hAz, map_zero, map_zero, zero_add, hZ]⟩
  · obtain ⟨m, hm, hZ⟩ := h₁ φ A hA hAz
    obtain ⟨m', hm', hZ'⟩ := h₂.exists_nonneg hB
    exact ⟨m + m', by linarith, by rw [hZ, hZ', Complex.ofReal_add, add_mul]⟩

/-- **The glued pre-stability condition.** -/
def preStabilityCondition (Z : Λ →+ ℂ) (h₁ : 𝒢.Q₁.IsCompatible v Z)
    (h₂ : 𝒢.Q₂.IsCompatible v Z) : PreStabilityCondition.WithClassMap C v :=
  PreStabilityCondition.WithClassMap.ofStrict 𝒢.slicing Z (𝒢.compatible h₁ h₂)

@[simp]
theorem preStabilityCondition_slicing (h₁ : 𝒢.Q₁.IsCompatible v Z)
    (h₂ : 𝒢.Q₂.IsCompatible v Z) : (𝒢.preStabilityCondition Z h₁ h₂).slicing = 𝒢.slicing :=
  rfl

@[simp]
theorem preStabilityCondition_Z (h₁ : 𝒢.Q₁.IsCompatible v Z)
    (h₂ : 𝒢.Q₂.IsCompatible v Z) : (𝒢.preStabilityCondition Z h₁ h₂).Z = Z :=
  rfl

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ι : Λ →+ V}

omit [FiniteDimensional ℝ V] in
/-- The glued slicing satisfies the support property when both pieces do. -/
theorem hasSupportProperty (h₁ : 𝒢.Q₁.IsCompatible v Z) (h₂ : 𝒢.Q₂.IsCompatible v Z)
    (Zlin : V →ₗ[ℝ] ℂ) (hZ : ∀ x, Zlin (ι x) = Z x) (hs₁ : 𝒢.Q₁.HasSupport v Z ι)
    (hs₂ : 𝒢.Q₂.HasSupport v Z ι) :
    WeakStabilityCondition.Support.HasSupportProperty Zlin
      {x | ∃ (φ : ℝ) (E : C), (𝒢.preStabilityCondition Z h₁ h₂).slicing.P φ E ∧
        ¬IsZero E ∧ x = (ι.comp v) (K₀.of C E)} := by
  obtain ⟨K₁, hK₁, hb₁⟩ := hs₁.exists_le
  obtain ⟨K₂, hK₂, hb₂⟩ := hs₂.exists_le
  refine ⟨max K₁ K₂, lt_max_of_lt_left hK₁, ?_⟩
  rintro _ ⟨φ, E, hE, -, rfl⟩
  replace hE : 𝒢.P φ E := hE
  obtain ⟨A, B, hA, hB, -, hv, m₁, m₂, hm₁, hm₂, hZA, hZB⟩ := 𝒢.exists_charge_of_P h₁ h₂ hE
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, hZ, hv, map_add]
  rw [hZA, hZB, norm_add_of_sameRay hm₁ hm₂, ← hZA, ← hZB, mul_add]
  calc ‖ι (v (K₀.of C A)) + ι (v (K₀.of C B))‖
      ≤ ‖ι (v (K₀.of C A))‖ + ‖ι (v (K₀.of C B))‖ := norm_add_le _ _
    _ ≤ K₁ * ‖Z (v (K₀.of C A))‖ + K₂ * ‖Z (v (K₀.of C B))‖ :=
        add_le_add (hb₁ φ A hA) (hb₂ φ B hB)
    _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

/-- **The glued stability condition.** Charges compatible with, and satisfying the support
property on, both pieces give a locally finite glued slicing. -/
def stabilityCondition (Z : Λ →+ ℂ) (h₁ : 𝒢.Q₁.IsCompatible v Z)
    (h₂ : 𝒢.Q₂.IsCompatible v Z) (ι : Λ →+ V) (hι : DiscreteTopology (Set.range ι))
    (Zlin : V →ₗ[ℝ] ℂ) (hZ : ∀ x, Zlin (ι x) = Z x) (hs₁ : 𝒢.Q₁.HasSupport v Z ι)
    (hs₂ : 𝒢.Q₂.HasSupport v Z ι) : StabilityCondition.WithClassMap C v where
  toWithClassMap := 𝒢.preStabilityCondition Z h₁ h₂
  locallyFinite :=
    PreStabilityCondition.WithClassMap.isLocallyFinite_of_hasSupportProperty _ (ι.comp v)
      (DiscreteTopology.of_subset hι (Set.range_comp_subset_range v ι)) Zlin
      (fun x => hZ (v x)) (𝒢.hasSupportProperty h₁ h₂ Zlin hZ hs₁ hs₂)

section stabilityCondition

variable (Z : Λ →+ ℂ) (h₁ : 𝒢.Q₁.IsCompatible v Z) (h₂ : 𝒢.Q₂.IsCompatible v Z)
  (ι : Λ →+ V) (hι : DiscreteTopology (Set.range ι)) (Zlin : V →ₗ[ℝ] ℂ)
  (hZ : ∀ x, Zlin (ι x) = Z x) (hs₁ : 𝒢.Q₁.HasSupport v Z ι) (hs₂ : 𝒢.Q₂.HasSupport v Z ι)

@[simp]
theorem stabilityCondition_slicing :
    (𝒢.stabilityCondition Z h₁ h₂ ι hι Zlin hZ hs₁ hs₂).slicing = 𝒢.slicing := rfl

@[simp]
theorem stabilityCondition_Z : (𝒢.stabilityCondition Z h₁ h₂ ι hι Zlin hZ hs₁ hs₂).Z = Z := rfl

/-! ### Mass -/

omit [IsTriangulated C] in
include h₁ h₂ in
/-- The norm of the charge is an additive weight for the glued slices. -/
theorem isAdditiveWeight_charge :
    𝒢.IsAdditiveWeight (fun X => ENNReal.ofReal ‖Z (v (K₀.of C X))‖) where
  iso_eq e := by simp only [K₀.of_iso C e]
  biprod_eq φ A B hA hB := by
    obtain ⟨m₁, hm₁, hZA⟩ := h₁.exists_nonneg hA
    obtain ⟨m₂, hm₂, hZB⟩ := h₂.exists_nonneg hB
    simp only [K₀.of_biprod, map_add]
    rw [hZA, hZB, norm_add_of_sameRay hm₁ hm₂, ENNReal.ofReal_add (norm_nonneg _)
      (norm_nonneg _)]

/-- **Mass of a glued object.** For a decomposition triangle `E₂ ⟶ E ⟶ E₁` and HN filtrations
`F₁`, `F₂` of the pieces, the mass of `E` is the sum of the norms of the charges of the factors
of `F₁` and `F₂`. -/
theorem stabilityMass_eq_sum {E E₁ E₂ : C} {f : E₂ ⟶ E} {g : E ⟶ E₁}
    {h : E₁ ⟶ E₂⟦(1 : ℤ)⟧} (hT : Triangle.mk f g h ∈ distTriang C)
    (F₁ : HNFiltration C 𝒢.Q₁.P E₁) (F₂ : HNFiltration C 𝒢.Q₂.P E₂) :
    stabilityMass (𝒢.stabilityCondition Z h₁ h₂ ι hι Zlin hZ hs₁ hs₂) E =
      ∑ i, ENNReal.ofReal ‖Z (v (K₀.of C (F₁.factor i)))‖ +
        ∑ i, ENNReal.ofReal ‖Z (v (K₀.of C (F₂.factor i)))‖ := by
  obtain ⟨G, hG⟩ := 𝒢.exists_isGluedFiltration hT F₁ F₂
  rw [stabilityMass_eq_mass _ (G.mono fun _ _ hX => by
    simp only [stabilityCondition_slicing, slicing_P]
    exact hX)]
  exact hG.sum_eq _ (𝒢.isAdditiveWeight_charge Z h₁ h₂)

/-- **The mass is additive over the decomposition.** -/
theorem stabilityMass_eq_add {E E₁ E₂ : C} {f : E₂ ⟶ E} {g : E ⟶ E₁}
    {h : E₁ ⟶ E₂⟦(1 : ℤ)⟧} (hT : Triangle.mk f g h ∈ distTriang C) (hE₁ : D₁ E₁)
    (hE₂ : D₂ E₂) :
    stabilityMass (𝒢.stabilityCondition Z h₁ h₂ ι hι Zlin hZ hs₁ hs₂) E =
      stabilityMass (𝒢.stabilityCondition Z h₁ h₂ ι hι Zlin hZ hs₁ hs₂) E₁ +
        stabilityMass (𝒢.stabilityCondition Z h₁ h₂ ι hι Zlin hZ hs₁ hs₂) E₂ := by
  obtain ⟨F₁⟩ := 𝒢.Q₁.hn_exists E₁ hE₁
  obtain ⟨F₂⟩ := 𝒢.Q₂.hn_exists E₂ hE₂
  rw [𝒢.stabilityMass_eq_sum Z h₁ h₂ ι hι Zlin hZ hs₁ hs₂ hT F₁ F₂,
    stabilityMass_eq_mass _ (F₁.mono (fun _ _ hX => by
      simp only [stabilityCondition_slicing, slicing_P]
      exact 𝒢.P_of_Q₁ hX)),
    stabilityMass_eq_mass _ (F₂.mono (fun _ _ hX => by
      simp only [stabilityCondition_slicing, slicing_P]
      exact 𝒢.P_of_Q₂ hX))]
  rfl

end stabilityCondition

/-! ### Phases -/

/-- A nonzero object has a glued HN filtration without zero factors whose phases are those of
HN filtrations without zero factors of its two pieces. -/
theorem exists_hn_phases {E E₁ E₂ : C} {f : E₂ ⟶ E} {g : E ⟶ E₁}
    {h : E₁ ⟶ E₂⟦(1 : ℤ)⟧} (hT : Triangle.mk f g h ∈ distTriang C)
    (F₁ : HNFiltration C 𝒢.Q₁.P E₁) (F₂ : HNFiltration C 𝒢.Q₂.P E₂)
    (hF₁ : ∀ i, ¬IsZero (F₁.factor i)) (hF₂ : ∀ i, ¬IsZero (F₂.factor i)) :
    ∃ G : HNFiltration C 𝒢.slicing.P E, (∀ j, ¬IsZero (G.factor j)) ∧
      ∀ x, (∃ j, G.φ j = x) ↔ (∃ i, F₁.φ i = x) ∨ (∃ i, F₂.φ i = x) := by
  obtain ⟨G, hG⟩ := 𝒢.exists_isGluedFiltration hT F₁ F₂
  exact ⟨G, hG.not_isZero hF₁ hF₂, hG.exists_φ_iff⟩

omit [IsTriangulated C] in
/-- A nonzero object of `D₁` has an HN filtration in `Q₁` without zero factors. -/
theorem exists_hn_first_forall_not_isZero {E : C} (hE : D₁ E) :
    ∃ F : HNFiltration C 𝒢.Q₁.P E, ∀ i, ¬IsZero (F.factor i) := by
  obtain ⟨F⟩ := 𝒢.Q₁.hn_exists E hE
  obtain ⟨G, hG, -⟩ := HNFiltration.exists_forall_not_isZero _ F rfl
  exact ⟨G, hG⟩

omit [IsTriangulated C] in
/-- A nonzero object of `D₂` has an HN filtration in `Q₂` without zero factors. -/
theorem exists_hn_second_forall_not_isZero {E : C} (hE : D₂ E) :
    ∃ F : HNFiltration C 𝒢.Q₂.P E, ∀ i, ¬IsZero (F.factor i) := by
  obtain ⟨F⟩ := 𝒢.Q₂.hn_exists E hE
  obtain ⟨G, hG, -⟩ := HNFiltration.exists_forall_not_isZero _ F rfl
  exact ⟨G, hG⟩

/-- **Highest phase of a glued object.** For a decomposition triangle with both pieces
nonzero, the highest phase is the larger of the highest phases of the pieces. -/
theorem phiPlus_eq_max {E E₁ E₂ : C} {f : E₂ ⟶ E} {g : E ⟶ E₁}
    {h : E₁ ⟶ E₂⟦(1 : ℤ)⟧} (hT : Triangle.mk f g h ∈ distTriang C) (hD₁ : D₁ E₁)
    (hD₂ : D₂ E₂) (hE : ¬IsZero E) (hE₁ : ¬IsZero E₁) (hE₂ : ¬IsZero E₂) :
    𝒢.slicing.phiPlus C E hE =
      max (𝒢.slicing.phiPlus C E₁ hE₁) (𝒢.slicing.phiPlus C E₂ hE₂) := by
  obtain ⟨F₁, hF₁⟩ := 𝒢.exists_hn_first_forall_not_isZero hD₁
  obtain ⟨F₂, hF₂⟩ := 𝒢.exists_hn_second_forall_not_isZero hD₂
  obtain ⟨G, hG, hGφ⟩ := 𝒢.exists_hn_phases hT F₁ F₂ hF₁ hF₂
  let F₁' : HNFiltration C 𝒢.slicing.P E₁ := F₁.mono fun _ _ hX => 𝒢.P_of_Q₁ hX
  let F₂' : HNFiltration C 𝒢.slicing.P E₂ := F₂.mono fun _ _ hX => 𝒢.P_of_Q₂ hX
  have hn₁ := F₁'.n_pos C hE₁
  have hn₂ := F₂'.n_pos C hE₂
  have hn := G.n_pos C hE
  rw [𝒢.slicing.phiPlus_eq_of_forall_not_isZero hE G hG,
    𝒢.slicing.phiPlus_eq_of_forall_not_isZero hE₁ F₁' hF₁,
    𝒢.slicing.phiPlus_eq_of_forall_not_isZero hE₂ F₂' hF₂]
  apply le_antisymm
  · rcases (hGφ _).1 ⟨_, rfl⟩ with ⟨i, hi⟩ | ⟨i, hi⟩
    · rw [← hi]
      exact le_max_of_le_left ((F₁'.phase_mem_range C hn₁ i).2)
    · rw [← hi]
      exact le_max_of_le_right ((F₂'.phase_mem_range C hn₂ i).2)
  · obtain ⟨j₁, hj₁⟩ := (hGφ (F₁.φ ⟨0, hn₁⟩)).2 (Or.inl ⟨_, rfl⟩)
    obtain ⟨j₂, hj₂⟩ := (hGφ (F₂.φ ⟨0, hn₂⟩)).2 (Or.inr ⟨_, rfl⟩)
    refine max_le ?_ ?_
    · change F₁.φ ⟨0, hn₁⟩ ≤ _
      rw [← hj₁]
      exact (G.phase_mem_range C hn j₁).2
    · change F₂.φ ⟨0, hn₂⟩ ≤ _
      rw [← hj₂]
      exact (G.phase_mem_range C hn j₂).2

/-- **Lowest phase of a glued object.** For a decomposition triangle with both pieces
nonzero, the lowest phase is the smaller of the lowest phases of the pieces. -/
theorem phiMinus_eq_min {E E₁ E₂ : C} {f : E₂ ⟶ E} {g : E ⟶ E₁}
    {h : E₁ ⟶ E₂⟦(1 : ℤ)⟧} (hT : Triangle.mk f g h ∈ distTriang C) (hD₁ : D₁ E₁)
    (hD₂ : D₂ E₂) (hE : ¬IsZero E) (hE₁ : ¬IsZero E₁) (hE₂ : ¬IsZero E₂) :
    𝒢.slicing.phiMinus C E hE =
      min (𝒢.slicing.phiMinus C E₁ hE₁) (𝒢.slicing.phiMinus C E₂ hE₂) := by
  obtain ⟨F₁, hF₁⟩ := 𝒢.exists_hn_first_forall_not_isZero hD₁
  obtain ⟨F₂, hF₂⟩ := 𝒢.exists_hn_second_forall_not_isZero hD₂
  obtain ⟨G, hG, hGφ⟩ := 𝒢.exists_hn_phases hT F₁ F₂ hF₁ hF₂
  let F₁' : HNFiltration C 𝒢.slicing.P E₁ := F₁.mono fun _ _ hX => 𝒢.P_of_Q₁ hX
  let F₂' : HNFiltration C 𝒢.slicing.P E₂ := F₂.mono fun _ _ hX => 𝒢.P_of_Q₂ hX
  have hn₁ := F₁'.n_pos C hE₁
  have hn₂ := F₂'.n_pos C hE₂
  have hn := G.n_pos C hE
  have hn₁' : 0 < F₁.n := hn₁
  have hn₂' : 0 < F₂.n := hn₂
  rw [𝒢.slicing.phiMinus_eq_of_forall_not_isZero hE G hG,
    𝒢.slicing.phiMinus_eq_of_forall_not_isZero hE₁ F₁' hF₁,
    𝒢.slicing.phiMinus_eq_of_forall_not_isZero hE₂ F₂' hF₂]
  apply le_antisymm
  · obtain ⟨j₁, hj₁⟩ := (hGφ (F₁.φ ⟨F₁.n - 1, by lia⟩)).2 (Or.inl ⟨_, rfl⟩)
    obtain ⟨j₂, hj₂⟩ := (hGφ (F₂.φ ⟨F₂.n - 1, by lia⟩)).2 (Or.inr ⟨_, rfl⟩)
    refine le_min ?_ ?_
    · change _ ≤ F₁.φ ⟨F₁.n - 1, by lia⟩
      rw [← hj₁]
      exact (G.phase_mem_range C hn j₁).1
    · change _ ≤ F₂.φ ⟨F₂.n - 1, by lia⟩
      rw [← hj₂]
      exact (G.phase_mem_range C hn j₂).1
  · rcases (hGφ _).1 ⟨_, rfl⟩ with ⟨i, hi⟩ | ⟨i, hi⟩
    · rw [← hi]
      exact min_le_of_left_le ((F₁'.phase_mem_range C hn₁ i).1)
    · rw [← hi]
      exact min_le_of_right_le ((F₂'.phase_mem_range C hn₂ i).1)

end SlicingGluingData

end CategoryTheory.Triangulated
