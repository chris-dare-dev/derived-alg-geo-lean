/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MITNC-1.1 license, as described in the file LICENSE.md.
-/
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Foundation.Deformation.LocalHomeomorphism
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Support.LocallyFinite
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Support.Near
import Mathlib.LinearAlgebra.TensorProduct.Lift
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# Full central charge coordinates under the support property

For a finite free class lattice, the support inequality makes every additive charge
have finite Bridgeland seminorm. Bridgeland's local homeomorphism on the component
therefore takes values in the space of all charges. We give this space its usual
finite-dimensional topology by evaluating a charge on an integral basis.

The support bound gives finite length in every phase window of radius `4ε < 1/2`
as in Bridgeland's quantitative deformation theorem. The local deformation
construction then realizes each prescribed charge satisfying the seminorm bound
for `0 < ε < 1/32` in the same connected component.

## References

* T. Bridgeland, *Stability conditions on triangulated categories*, Theorem 1.2.
* T. Bridgeland, *Stability conditions on K3 surfaces*, Theorem 2.4.
* A. Bayer, *A short proof of the deformation property of Bridgeland stability conditions*,
  Theorem 1.2.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Triangulated.WeakStabilityCondition.StabilityCondition.Deformation
open scoped ENNReal TensorProduct

namespace CategoryTheory.Triangulated

universe u u' u'' w w'

variable {C : Type u} [Category.{w} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ}
  {V : Type u''} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [IsTriangulated C] in
/-- Every additive charge has finite Bridgeland seminorm at a condition satisfying the support
property on the real span of its class lattice. -/
theorem StabilityCondition.WithClassMap.stabilitySeminorm_lt_top_of_latticeSupport
    (σ : StabilityCondition.WithClassMap C v) (e : (ℝ ⊗[ℤ] Λ) ≃ₗ[ℝ] V)
    (hs : σ.HasSupportPropertyAlong
      (e.toAddMonoidHom.comp (TensorProduct.mk ℤ ℝ Λ 1).toAddMonoidHom))
    (U : Λ →+ ℂ) : stabilitySeminorm C σ U < ⊤ := by
  obtain ⟨K, hK, hb⟩ := hs
  let T := ((U.toIntLinearMap.liftBaseChange ℝ).comp e.symm.toLinearMap).toContinuousLinearMap
  have he (x : Λ) : T (e ((1 : ℝ) ⊗ₜ[ℤ] x)) = U x := by simp [T]
  refine lt_of_le_of_lt (b := ENNReal.ofReal (‖T‖ * K)) ?_ ENNReal.ofReal_lt_top
  refine iSup_le fun E ↦ iSup_le fun φ ↦ iSup_le fun hP ↦ iSup_le fun hE ↦ ?_
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_iff₀ (charge_norm_pos C σ hP hE), mul_assoc, ← he]
  exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (hb _ (σ.class_mem_semistableClasses hP hE)) (norm_nonneg _))

omit [IsTriangulated C] in
/-- In finite dimension, finiteness of the Bridgeland seminorm of every charge gives
the support inequality along any additive class map to a real normed space. -/
theorem StabilityCondition.WithClassMap.hasSupportPropertyAlong_of_finiteSeminorm
    (σ : StabilityCondition.WithClassMap C v) (ι : Λ →+ V)
    (h : ∀ U : Λ →+ ℂ, stabilitySeminorm C σ U < ⊤) : σ.HasSupportPropertyAlong ι := by
  classical
  let b := Module.finBasis ℝ V
  let U (i : Fin (Module.finrank ℝ V)) : Λ →+ ℂ :=
    Complex.ofRealHom.toAddMonoidHom.comp ((b.coord i).toAddMonoidHom.comp ι)
  let K (i : Fin (Module.finrank ℝ V)) := (stabilitySeminorm C σ (U i)).toReal
  have hK i : 0 ≤ K i := ENNReal.toReal_nonneg
  refine ⟨1 + ∑ i, K i * ‖b i‖, by positivity, ?_⟩
  rintro _ ⟨φ, E, hP, hE, rfl⟩
  let x := classOf C v E
  have hb i : ‖b.repr (ι x) i‖ ≤ K i * ‖σ.Z x‖ := by
    have hh := ratio_le_stabilitySeminorm C σ (U i) hP hE
    rw [← ENNReal.ofReal_toReal (h (U i)).ne] at hh
    have hratio := (ENNReal.ofReal_le_ofReal_iff (hK i)).mp hh
    have hnorm := (div_le_iff₀ (charge_norm_pos C σ hP hE)).mp hratio
    simpa [U, x, Module.Basis.coord_apply] using hnorm
  calc ‖ι x‖ = ‖∑ i, b.repr (ι x) i • b i‖ := congrArg norm (b.sum_repr (ι x)).symm
    _ ≤ ∑ i, ‖b.repr (ι x) i • b i‖ := norm_sum_le _ _
    _ ≤ ∑ i, (K i * ‖b i‖) * ‖σ.Z x‖ := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [norm_smul, mul_right_comm]
      exact mul_le_mul_of_nonneg_right (hb i) (norm_nonneg _)
    _ ≤ (1 + ∑ i, K i * ‖b i‖) * ‖σ.Z x‖ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

/-- The support property on the real span of the class lattice holds everywhere on a
connected component once it holds at one point. -/
theorem StabilityCondition.WithClassMap.hasLatticeSupport_of_connected
    (σ τ : StabilityCondition.WithClassMap C v) (e : (ℝ ⊗[ℤ] Λ) ≃ₗ[ℝ] V)
    (hs : σ.HasSupportPropertyAlong
      (e.toAddMonoidHom.comp (TensorProduct.mk ℤ ℝ Λ 1).toAddMonoidHom))
    (h : ConnectedComponents.mk σ = ConnectedComponents.mk τ) :
    τ.HasSupportPropertyAlong
      (e.toAddMonoidHom.comp (TensorProduct.mk ℤ ℝ Λ 1).toAddMonoidHom) := by
  apply τ.hasSupportPropertyAlong_of_finiteSeminorm
  intro U
  change U ∈ finiteSeminormSubgroup C τ
  rw [← finiteSeminormSubgroup_eq_of_connected C σ τ h]
  exact σ.stabilitySeminorm_lt_top_of_latticeSupport e hs U

/-- In the presence of lattice support, the charge map on the component is a local
homeomorphism to all charges, in coordinates on any finite integral basis. -/
theorem StabilityCondition.WithClassMap.isLocalHomeomorph_chargeCoordinates_of_latticeSupport
    [Fact (Function.Surjective v)] {ι : Type w'} [Fintype ι] (b : Module.Basis ι ℤ Λ)
    (σ : StabilityCondition.WithClassMap C v) (e : (ℝ ⊗[ℤ] Λ) ≃ₗ[ℝ] V)
    (hs : σ.HasSupportPropertyAlong
      (e.toAddMonoidHom.comp (TensorProduct.mk ℤ ℝ Λ 1).toAddMonoidHom)) :
    IsLocalHomeomorph (fun (τ : componentStabilityCondition C (ConnectedComponents.mk σ))
      (i : ι) ↦ τ.val.Z (b i)) := by
  let cc := ConnectedComponents.mk σ
  let S := componentSeminormSubgroup C cc
  have hfull (U : Λ →+ ℂ) : U ∈ S := by
    change U ∈ finiteSeminormSubgroup C (componentRep C cc)
    rw [finiteSeminormSubgroup_eq_of_connected C (componentRep C cc) σ (mk_componentRep C cc)]
    exact σ.stabilitySeminorm_lt_top_of_latticeSupport e hs U
  let coord : S ≃ₗ[ℂ] (ι → ℂ) :=
    { toFun := fun z i ↦ z.val (b i)
      invFun := fun f ↦ ⟨(b.constr ℂ f).toAddMonoidHom, hfull _⟩
      left_inv := by
        intro z
        apply Subtype.ext
        change (b.constr ℂ (fun i ↦ z.val (b i))).toAddMonoidHom = z.val
        exact congrArg LinearMap.toAddMonoidHom ((b.constr ℂ).apply_symm_apply z.val.toIntLinearMap)
      right_inv := by
        intro f
        exact (b.constr ℂ).symm_apply_apply f
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have : FiniteDimensional ℂ S := Module.Finite.equiv coord.symm
  have hchart : IsLocalHomeomorph (componentZMap C cc) :=
    (componentTopologicalLinearLocalModel C cc).isLocalHomeomorph_chargeMap
  exact coord.toContinuousLinearEquiv.toHomeomorph.isLocalHomeomorph.comp hchart

omit [IsTriangulated C] [FiniteDimensional ℝ V] in
/-- The support-property locus for the lattice in its real span is open. -/
theorem StabilityCondition.WithClassMap.isOpen_latticeSupport (e : (ℝ ⊗[ℤ] Λ) ≃ₗ[ℝ] V) :
    IsOpen {σ : StabilityCondition.WithClassMap C v | σ.HasSupportPropertyAlong
      (e.toAddMonoidHom.comp (TensorProduct.mk ℤ ℝ Λ 1).toAddMonoidHom)} := by
  let ι := e.toAddMonoidHom.comp (TensorProduct.mk ℤ ℝ Λ 1).toAddMonoidHom
  rw [isOpen_iff_mem_nhds]
  intro σ hσ
  let ε : ℝ := 1 / 16
  have hε : 0 < ε := by norm_num [ε]
  have hε8 : ε < 1 / 8 := by norm_num [ε]
  filter_upwards [(basisNhd_isOpen_generator C σ hε hε8).mem_nhds
    (basisNhd_self C σ hε hε8)] with τ hτ
  by_cases hG : ∃ G : C, ¬IsZero G
  · obtain ⟨G, hG⟩ := hG
    obtain ⟨F⟩ := σ.slicing.hn_exists G
    obtain ⟨i, hi⟩ := HNFiltration.exists_nonzero_factor C F hG
    have hc : 0 < σ.supportConstant ι := by
      refine σ.supportConstant_pos hσ ⟨_, σ.class_mem_semistableClasses (F.semistable i) hi, ?_⟩
      intro h
      let T := (σ.Z.toIntLinearMap.liftBaseChange ℝ).comp e.symm.toLinearMap
      have hT (x : Λ) : T (ι x) = σ.Z x := by simp [T, ι]
      have hz : σ.charge (F.factor i) = 0 := (hT _).symm.trans (by rw [h, map_zero])
      exact (charge_norm_pos C σ (F.semistable i) hi).ne' (by rw [hz, norm_zero])
    have hsin : 0 ≤ Real.sin (Real.pi * ε) :=
      (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by dsimp [ε]; linarith [Real.pi_pos])).le
    have hcos : Real.sin (Real.pi * ε) < Real.cos (Real.pi * ε) := by
      rw [← Real.sin_pi_div_two_sub]
      apply Real.strictMonoOn_sin <;> dsimp [ε] <;> (try constructor) <;> linarith [Real.pi_pos]
    exact σ.hasSupportPropertyAlong_of_near τ ι hc hε (by linarith) hτ.2 hsin hcos
      (fun A φ hP hA ↦ semistableChargeBound_of_stabilitySeminorm_le C σ τ.Z hsin hτ.1.le φ A hP hA)
  · refine ⟨1, zero_lt_one, ?_⟩
    rintro _ ⟨φ, E, _, hE, rfl⟩
    exact (hG ⟨E, hE⟩).elim

/-- On the space of stability conditions with the support property, evaluation of the central
charge on a finite integral basis is a local homeomorphism to the whole coordinate space. -/
theorem StabilityCondition.WithClassMap.isLocalHomeomorph_chargeCoordinates_on_latticeSupport
    [Fact (Function.Surjective v)] {ι : Type w'} [Fintype ι] (b : Module.Basis ι ℤ Λ)
    (e : (ℝ ⊗[ℤ] Λ) ≃ₗ[ℝ] V) :
    IsLocalHomeomorph (fun (τ : {τ : StabilityCondition.WithClassMap C v //
      τ.HasSupportPropertyAlong (e.toAddMonoidHom.comp (TensorProduct.mk ℤ ℝ Λ 1).toAddMonoidHom)})
      (i : ι) ↦ τ.val.Z (b i)) := by
  let S : Set (StabilityCondition.WithClassMap C v) := {τ | τ.HasSupportPropertyAlong
    (e.toAddMonoidHom.comp (TensorProduct.mk ℤ ℝ Λ 1).toAddMonoidHom)}
  let Z (τ : StabilityCondition.WithClassMap C v) (i : ι) := τ.Z (b i)
  have h : IsLocalHomeomorphOn Z S := by
    apply IsLocalHomeomorphOn.mk
    intro σ hσ
    let cc := ConnectedComponents.mk σ
    let inc : componentStabilityCondition C cc → StabilityCondition.WithClassMap C v := Subtype.val
    have hopen : IsOpen {τ : StabilityCondition.WithClassMap C v | ConnectedComponents.mk τ = cc} :=
      (show {τ : StabilityCondition.WithClassMap C v | ConnectedComponents.mk τ = cc} =
        connectedComponent σ from Set.ext fun _ ↦ ConnectedComponents.coe_eq_coe').symm ▸
        stabilityCondition_isOpen_connectedComponent C σ
    have hemb : Topology.IsOpenEmbedding inc := hopen.isOpenEmbedding_subtypeVal
    obtain ⟨u, hu, heq⟩ :=
      isLocalHomeomorph_chargeCoordinates_of_latticeSupport b σ e hσ ⟨σ, rfl⟩
    refine ⟨u.lift_openEmbedding hemb, ⟨⟨σ, rfl⟩, hu, rfl⟩, ?_⟩
    rintro _ ⟨τ, _, rfl⟩
    refine (congrFun heq τ).trans ?_
    change u τ = Function.extend inc u (fun _ ↦ Classical.arbitrary (ι → ℂ)) (inc τ)
    exact (hemb.injective.extend_apply _ _ _).symm
  have hi :=
    (isOpen_latticeSupport (C := C) (v := v) e).isOpenEmbedding_subtypeVal.isLocalHomeomorph
  intro x
  exact (h.comp hi.isLocalHomeomorphOn (by intro y _; exact y.2)) x (Set.mem_univ x)

namespace StabilityCondition.WithClassMap

/-- For a lattice class map with discrete image in its real span, support gives finite length
in every phase window of radius `4ε < 1/2` (Bridgeland, *Stability conditions on K3 surfaces*,
Theorem 2.4). -/
theorem wideSectorFiniteLength_of_latticeSupport
    (σ : StabilityCondition.WithClassMap C v) {ι : Λ →+ V}
    (hι : DiscreteTopology (Set.range ι)) (Zlin : V →ₗ[ℝ] ℂ)
    (hZ : ∀ x, Zlin (ι x) = σ.Z x) (hs : σ.HasSupportPropertyAlong ι)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε < 1 / 8) : WideSectorFiniteLength C σ ε := by
  have hw : DiscreteTopology (Set.range (ι.comp v)) :=
    DiscreteTopology.of_subset hι (Set.range_comp_subset_range v ι)
  have hs' : WeakStabilityCondition.Support.HasSupportProperty Zlin
      {x | ∃ (φ : ℝ) (E : C), σ.slicing.P φ E ∧ ¬IsZero E ∧ x = (ι.comp v) (K₀.of C E)} := by
    obtain ⟨K, hK, hb⟩ := hs
    refine ⟨K, hK, ?_⟩
    rintro _ ⟨φ, E, hP, hE, rfl⟩
    exact (hb _ (σ.class_mem_semistableClasses hP hE)).trans_eq (by rw [← hZ]; rfl)
  intro t E
  have : Fact (t - 4 * ε < t + 4 * ε) := ⟨by linarith⟩
  have : Fact ((t + 4 * ε) - (t - 4 * ε) ≤ 1) := ⟨by linarith⟩
  apply Slicing.IntervalCat.isFiniteLength_of_isStrictFiniteLength C σ.slicing
  exact σ.isStrictFiniteLength_of_hasSupportProperty_of_radius_lt_half (ι.comp v) hw
    Zlin (fun x ↦ hZ (v x)) hs' t (4 * ε) (by positivity) (by linarith) E

/-- Near any stability condition with lattice support, a prescribed charge satisfying
Bridgeland's seminorm inequality lifts uniquely to the given neighbourhood in the same
connected component. -/
theorem existsUnique_mem_basisNhd_of_latticeSupport
    (σ : WithClassMap C v) {ι : Λ →+ V} (hι : DiscreteTopology (Set.range ι))
    (Zlin : V →ₗ[ℝ] ℂ) (hZ : ∀ x, Zlin (ι x) = σ.Z x) (hs : σ.HasSupportPropertyAlong ι)
    (W : Λ →+ ℂ) {ε : ℝ} (hε : 0 < ε) (hε32 : ε < 1 / 32)
    (hnear : stabilitySeminorm C σ (W - σ.Z) < ENNReal.ofReal (Real.sin (Real.pi * ε))) :
    ∃! τ : WithClassMap C v, τ.Z = W ∧ τ ∈ basisNhd C σ ε ∧
      ConnectedComponents.mk τ = ConnectedComponents.mk σ := by
  let δ := ε + 1 / 32
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ16 : δ < 1 / 16 := by dsimp [δ]; linarith
  have hεδ : ε < δ / 2 := by dsimp [δ]; linarith
  have hwide := σ.wideSectorFiniteLength_of_latticeSupport hι Zlin hZ hs hδ (by linarith)
  obtain ⟨τ, hτ, hb⟩ := σ.exists_eq_Z_and_mem_basisNhd_of_stabilitySeminorm_lt_sin C W
    (hnear.trans_le (ENNReal.ofReal_le_ofReal (Real.sin_le_one _))) δ hδ hδ16 hwide ε hε hεδ hnear
  refine ⟨τ, ⟨hτ, hb, basisNhd_subset_connectedComponent_small C σ hδ hδ16 hwide hε hεδ hb⟩, ?_⟩
  rintro υ ⟨hυ, hυb, _⟩
  exact σ.eq_of_same_Z_of_mem_basisNhd C hε (by linarith) hυb hb (hυ.trans hτ.symm)

end StabilityCondition.WithClassMap

end CategoryTheory.Triangulated
