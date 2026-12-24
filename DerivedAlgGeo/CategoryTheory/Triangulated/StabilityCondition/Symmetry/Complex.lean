/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MITNC-1.1 license, as described in the file LICENSE.md.
-/
import DerivedAlgGeo.LinearAlgebra.Matrix.GeneralLinearGroup.UniversalCover.Complex
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Symmetry.GLTilde.Action.JointContinuous
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Metric.Distance.Topology
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Mass.Uniqueness

/-!
# Stability conditions modulo `ℂ`

`ℂ` acts on stability conditions through its lift `GLTilde.ofComplex` to `G̃L⁺(2, ℝ)`:
`z = a + b i` multiplies the central charge by `exp (i π z)` and adds `a` to every phase
(`ofComplex_smul_Z`, `phiPlus_ofComplex_smul`). The action is continuous, so it preserves
connected components (`ofComplex_smul_mem_connectedComponent`).

`ComplexQuotient C v` is the orbit space with the quotient topology, and the quotient map is open
(`ComplexQuotient.isOpenQuotientMap_mk`). For a stability condition `σ₀`, the space
`M = Stab°/ℂ` of its component is `componentQuotient σ₀`, the image of the component; a class lies
in it exactly when its representatives lie in the component (`mk_mem_componentQuotient_iff`).
We give `M` the subspace topology. Since the component is saturated, the quotient topology of the
component maps continuously and bijectively onto it, so a sequence that leaves every compact
subset of `componentQuotient σ₀` also leaves every compact subset of the component's quotient.

The highest phases of objects are continuous (`continuous_phiPlus`), and the difference of the
highest phases of two objects is `ℂ`-invariant, so it is a continuous function on the quotient
(`ComplexQuotient.continuous_phaseGap`).

## Main definitions

* `complexSubgroup` — the image of `ℂ` in `G̃L⁺(2, ℝ)`.
* `ComplexQuotient C v`, `ComplexQuotient.mk`, `ComplexQuotient.lift`.
* `componentQuotient σ₀` — `Stab°/ℂ` for the component of `σ₀`.
* `phaseGap hE hF σ` — `φ⁺_σ(F) - φ⁺_σ(E)`, and its descent `ComplexQuotient.phaseGap`.

## Main results

* `stabilityMass_ofComplex_smul` — `z` multiplies every mass by `exp (-π im z)`.
* `ComplexQuotient.mk_eq_mk_iff` — two classes agree iff the stability conditions differ by `ℂ`.
* `continuousOn_of_stabilityDist_le` — a family that is `1`-Lipschitz for the stability distance
  is continuous.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Triangulated.WeakStabilityCondition.StabilityCondition.GroupAction
open CategoryTheory.Triangulated.WeakStabilityCondition.StabilityCondition.Deformation
open scoped Topology

namespace CategoryTheory.Triangulated.StabilityCondition.WithClassMap

noncomputable section

universe w u u'

variable {C : Type u} [Category.{w} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
variable {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ}

/-- The image of `ℂ` in `G̃L⁺(2, ℝ)`. -/
def complexSubgroup : Subgroup GLTilde := GLTilde.ofComplex.range

/-- `z` multiplies the central charge by `exp (i π z)`. -/
theorem ofComplex_smul_Z (z : ℂ) (σ : StabilityCondition.WithClassMap C v) (a : Λ) :
    (GLTilde.ofComplex (Multiplicative.ofAdd z) • σ).Z a =
      Complex.exp (Real.pi * Complex.I * z) * σ.Z a := by
  rw [smul_stab_Z]
  exact actC_complexMulGLPos _ _

/-- `z` adds `re z` to the highest phase of every object. -/
theorem phiPlus_ofComplex_smul (z : ℂ) (σ : StabilityCondition.WithClassMap C v) (E : C)
    (hE : ¬IsZero E) :
    (GLTilde.ofComplex (Multiplicative.ofAdd z) • σ).slicing.phiPlus C E hE =
      σ.slicing.phiPlus C E hE + z.re := by
  rw [smul_stab_slicing]
  exact Slicing.relabel_phiPlus _ σ.slicing E hE

/-- `z` adds `re z` to the lowest phase of every object. -/
theorem phiMinus_ofComplex_smul (z : ℂ) (σ : StabilityCondition.WithClassMap C v) (E : C)
    (hE : ¬IsZero E) :
    (GLTilde.ofComplex (Multiplicative.ofAdd z) • σ).slicing.phiMinus C E hE =
      σ.slicing.phiMinus C E hE + z.re := by
  rw [smul_stab_slicing]
  exact Slicing.relabel_phiMinus _ σ.slicing E hE

/-- The action of `ℂ` preserves connected components. -/
theorem ofComplex_smul_mem_connectedComponent (z : ℂ)
    (σ : StabilityCondition.WithClassMap C v) :
    GLTilde.ofComplex (Multiplicative.ofAdd z) • σ ∈ connectedComponent σ := by
  have hc : Continuous fun w : ℂ => GLTilde.ofComplex (Multiplicative.ofAdd w) • σ :=
    GLTilde.continuous_ofComplex.smul continuous_const
  refine (isConnected_range hc).isPreconnected.subset_connectedComponent ⟨0, ?_⟩ ⟨z, rfl⟩
  simp

/-- The modulus `exp (-π im z)` of `exp (i π z)`. -/
theorem norm_exp_pi_I_mul (z : ℂ) :
    ‖Complex.exp (Real.pi * Complex.I * z)‖ = Real.exp (-(Real.pi * z.im)) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

/-- An HN filtration at `σ`, with phases raised by `re z`, is an HN filtration at `z • σ`. -/
def _root_.CategoryTheory.Triangulated.HNFiltration.ofComplexStability
    (σ : StabilityCondition.WithClassMap C v) {z : ℂ} {E : C}
    (F : HNFiltration C σ.slicing.P E) :
    HNFiltration C (GLTilde.ofComplex (Multiplicative.ofAdd z) • σ).slicing.P E where
  n := F.n
  chain := F.chain
  triangle := F.triangle
  triangle_dist := F.triangle_dist
  triangle_obj₁ := F.triangle_obj₁
  triangle_obj₂ := F.triangle_obj₂
  base_isZero := F.base_isZero
  top_iso := F.top_iso
  φ := fun i ↦ F.φ i + z.re
  hφ := by intro i j hij; linarith [F.hφ hij]
  semistable := by
    intro i
    change σ.slicing.P ((phaseTranslation z.re)⁻¹.toOrderIso (F.φ i + z.re)) _
    change σ.slicing.P (F.φ i + z.re - z.re) _
    simpa using F.semistable i

/-- The HN mass at `z • σ` is `exp (-π im z)` times the HN mass at `σ`. -/
theorem _root_.CategoryTheory.Triangulated.HNFiltration.mass_ofComplexStability
    (σ : StabilityCondition.WithClassMap C v) {z : ℂ} {E : C}
    (F : HNFiltration C σ.slicing.P E) :
    (F.ofComplexStability σ (z := z)).mass (GLTilde.ofComplex (Multiplicative.ofAdd z) • σ) =
      ENNReal.ofReal (Real.exp (-(Real.pi * z.im))) * F.mass σ := by
  unfold HNFiltration.mass
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change ENNReal.ofReal ‖actC (complexMulGLPos (expIPi (Multiplicative.ofAdd z)))
    (σ.charge (F.factor i))‖ = _
  rw [actC_complexMulGLPos, norm_mul, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 2
  exact norm_exp_pi_I_mul z

/-- **Mass under `ℂ`.** `z` multiplies the mass of every object by `exp (-π im z)`. -/
theorem stabilityMass_ofComplex_smul (z : ℂ) (σ : StabilityCondition.WithClassMap C v) (E : C) :
    stabilityMass (GLTilde.ofComplex (Multiplicative.ofAdd z) • σ) E =
      ENNReal.ofReal (Real.exp (-(Real.pi * z.im))) * stabilityMass σ E := by
  obtain ⟨F⟩ := σ.slicing.hn_exists E
  rw [stabilityMass_eq_mass _ (F.ofComplexStability σ (z := z)), F.mass_ofComplexStability σ,
    ← stabilityMass_eq_mass σ F]

/-- The real mass under `ℂ`. -/
theorem stabilityMass_toReal_ofComplex_smul (z : ℂ) (σ : StabilityCondition.WithClassMap C v)
    (E : C) :
    (stabilityMass (GLTilde.ofComplex (Multiplicative.ofAdd z) • σ) E).toReal =
      Real.exp (-(Real.pi * z.im)) * (stabilityMass σ E).toReal := by
  rw [stabilityMass_ofComplex_smul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]

omit [IsTriangulated C] in
/-- The highest phase of a nonzero object is continuous in the stability condition. -/
theorem continuous_phiPlus (E : C) (hE : ¬IsZero E) :
    Continuous fun σ : StabilityCondition.WithClassMap C v => σ.slicing.phiPlus C E hE := by
  refine continuous_iff_continuousAt.2 fun σ => Metric.tendsto_nhds.2 fun ε hε => ?_
  have hε' : 0 < min ε (1 / 16) := lt_min hε (by norm_num)
  filter_upwards [(nhds_hasBasis_basisNhd σ).mem_of_mem
    (⟨hε', (min_le_right _ _).trans_lt (by norm_num)⟩ : 0 < min ε (1 / 16) ∧ _)] with τ hτ
  rw [Real.dist_eq, abs_sub_comm]
  exact (abs_phiPlus_sub_lt_of_slicingDist C σ.slicing τ.slicing hE hε' hτ.2).trans_le
    (min_le_left _ _)

/-- A family of stability conditions moving at most at unit speed for the stability distance is
continuous. -/
theorem continuousOn_of_stabilityDist_le {s : Set ℝ} {f : ℝ → StabilityCondition.WithClassMap C v}
    (h : ∀ a ∈ s, ∀ b ∈ s, stabilityDist (f a) (f b) ≤ ENNReal.ofReal |a - b|) :
    ContinuousOn f s := by
  intro a ha
  refine ((nhds_hasBasis_basisNhd (f a)).tendsto_right_iff).2 fun ε hε => ?_
  obtain ⟨δ, hδ, hsub⟩ := exists_stabilityDist_ball_subset_basisNhd (f a) hε.1 hε.2
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds a hδ), self_mem_nhdsWithin]
    with b hb hbs
  apply hsub
  show stabilityDist (f a) (f b) < ENNReal.ofReal δ
  refine (h a ha b hbs).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hδ).2 ?_)
  rw [abs_sub_comm, ← Real.dist_eq]
  exact hb

variable (C v) in
/-- Stability conditions modulo the action of `ℂ`. -/
abbrev ComplexQuotient : Type _ :=
  _root_.Quotient (MulAction.orbitRel complexSubgroup (StabilityCondition.WithClassMap C v))

/-- The class of a stability condition modulo `ℂ`. -/
abbrev ComplexQuotient.mk (σ : StabilityCondition.WithClassMap C v) : ComplexQuotient C v :=
  _root_.Quotient.mk _ σ

/-- Two stability conditions have the same class iff they differ by the action of `ℂ`. -/
theorem ComplexQuotient.mk_eq_mk_iff {σ τ : StabilityCondition.WithClassMap C v} :
    ComplexQuotient.mk σ = ComplexQuotient.mk τ ↔
      ∃ z : ℂ, GLTilde.ofComplex (Multiplicative.ofAdd z) • τ = σ := by
  rw [_root_.Quotient.eq, MulAction.orbitRel_apply]
  constructor
  · rintro ⟨⟨_, z, rfl⟩, h⟩
    exact ⟨z.toAdd, h⟩
  · rintro ⟨z, h⟩
    exact ⟨⟨_, Multiplicative.ofAdd z, rfl⟩, h⟩

/-- The quotient map by `ℂ` is open. -/
theorem ComplexQuotient.isOpenQuotientMap_mk :
    IsOpenQuotientMap (ComplexQuotient.mk (C := C) (v := v)) :=
  MulAction.isOpenQuotientMap_quotientMk

/-- The quotient `Stab°/ℂ` of the connected component of `σ₀`, as a subset of the quotient of
all stability conditions. -/
def componentQuotient (σ₀ : StabilityCondition.WithClassMap C v) : Set (ComplexQuotient C v) :=
  ComplexQuotient.mk '' connectedComponent σ₀

/-- A class lies in `Stab°/ℂ` iff its representatives lie in the component. -/
theorem mk_mem_componentQuotient_iff {σ₀ σ : StabilityCondition.WithClassMap C v} :
    ComplexQuotient.mk σ ∈ componentQuotient σ₀ ↔ σ ∈ connectedComponent σ₀ := by
  refine ⟨?_, fun h => ⟨σ, h, rfl⟩⟩
  rintro ⟨τ, hτ, he⟩
  obtain ⟨z, rfl⟩ := ComplexQuotient.mk_eq_mk_iff.1 he
  rw [connectedComponent_eq hτ,
    ← connectedComponent_eq (ofComplex_smul_mem_connectedComponent z σ)]
  exact mem_connectedComponent

/-- A `ℂ`-invariant function on stability conditions, as a function on the quotient. -/
def ComplexQuotient.lift {β : Sort*} (f : StabilityCondition.WithClassMap C v → β)
    (hf : ∀ (z : ℂ) σ, f (GLTilde.ofComplex (Multiplicative.ofAdd z) • σ) = f σ) :
    ComplexQuotient C v → β :=
  _root_.Quotient.lift f fun a b hab => by
    obtain ⟨⟨_, z, rfl⟩, rfl⟩ := hab
    exact hf z.toAdd b

/-- The difference `φ⁺_σ(F) - φ⁺_σ(E)` of the highest phases of two nonzero objects. -/
def phaseGap {E F : C} (hE : ¬IsZero E) (hF : ¬IsZero F)
    (σ : StabilityCondition.WithClassMap C v) : ℝ :=
  σ.slicing.phiPlus C F hF - σ.slicing.phiPlus C E hE

/-- The phase gap is invariant under `ℂ`. -/
theorem phaseGap_ofComplex_smul {E F : C} (hE : ¬IsZero E) (hF : ¬IsZero F) (z : ℂ)
    (σ : StabilityCondition.WithClassMap C v) :
    phaseGap hE hF (GLTilde.ofComplex (Multiplicative.ofAdd z) • σ) = phaseGap hE hF σ := by
  simp only [phaseGap, phiPlus_ofComplex_smul]
  ring

omit [IsTriangulated C] in
/-- The phase gap is continuous. -/
theorem continuous_phaseGap {E F : C} (hE : ¬IsZero E) (hF : ¬IsZero F) :
    Continuous (phaseGap (v := v) hE hF) :=
  (continuous_phiPlus F hF).sub (continuous_phiPlus E hE)

/-- The phase gap as a function on stability conditions modulo `ℂ`. -/
def ComplexQuotient.phaseGap {E F : C} (hE : ¬IsZero E) (hF : ¬IsZero F) :
    ComplexQuotient C v → ℝ :=
  ComplexQuotient.lift (WithClassMap.phaseGap hE hF) (phaseGap_ofComplex_smul hE hF)

/-- The phase gap on the quotient is continuous. -/
theorem ComplexQuotient.continuous_phaseGap {E F : C} (hE : ¬IsZero E) (hF : ¬IsZero F) :
    Continuous (ComplexQuotient.phaseGap (C := C) (v := v) hE hF) :=
  (WithClassMap.continuous_phaseGap hE hF).quotient_lift _

end

end CategoryTheory.Triangulated.StabilityCondition.WithClassMap
