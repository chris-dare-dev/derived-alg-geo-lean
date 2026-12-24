/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MITNC-1.1 license, as described in the file LICENSE.md.
-/
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Foundation.Deformation.LocalInjectivity
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Foundation.Deformation.PhaseConfinement
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Sharp phase control from a coarse slicing bound

Bridgeland's quantitative deformation theorem uses the seminorm of the charge change to
control the displacement of phases. Within slicing distance one quarter, the semistable
objects of the new condition are skew-semistable for its charge on a thin interval of the
original slicing. The phase confinement estimate then applies.

## References

* T. Bridgeland, *Stability conditions on K3 surfaces*, Theorem 2.4.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Triangulated.WeakStabilityCondition.StabilityCondition.Deformation
open scoped ENNReal Topology

namespace CategoryTheory.Triangulated

universe u u' w
variable (C : Type u) [Category.{w} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ}

omit [IsTriangulated C] in
/-- The phase bounds on the semistable objects of one slicing determine a bound on the
slicing distance (Bridgeland, *Stability conditions on triangulated categories*, §6). -/
theorem slicingDist_le_of_semistable_bounds (s t : Slicing C) {ε : ℝ}
    (h : ∀ (E : C) (ψ : ℝ), t.P ψ E → ∀ hE : ¬IsZero E,
      ψ - ε ≤ s.phiMinus C E hE ∧ s.phiPlus C E hE ≤ ψ + ε) :
    slicingDist C s t ≤ ENNReal.ofReal ε := by
  have bounds (E : C) (hE : ¬IsZero E) :
      |s.phiPlus C E hE - t.phiPlus C E hE| ≤ ε ∧
      |s.phiMinus C E hE - t.phiMinus C E hE| ≤ ε := by
    obtain ⟨F, hn, htop, hbot⟩ := t.exists_hn_nonzero_boundaries C hE
    rw [abs_le, abs_le, t.phiPlus_eq C E hE F hn htop, t.phiMinus_eq C E hE F hn hbot]
    have hs (i : Fin F.n) (hi : ¬IsZero (F.factor i)) := h _ _ (F.semistable i) hi
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · by_contra! hn'
      apply htop
      apply F.firstFactor_isZero_of_hom_eq_zero C t hn
      apply s.zero_of_gtProp_leProp_general C (s.phiPlus C E hE) _
        (s.leProp_of_phiPlus_le C hE le_rfl)
      apply s.gtProp_of_phiMinus_gt C htop
      change -ε > s.phiPlus C E hE - F.φ ⟨0, hn⟩ at hn'
      linarith [(hs _ htop).1]
    · apply sub_le_iff_le_add'.2
      apply s.phiPlus_le_of_leProp C hE
      apply s.leProp_of_postnikovTower C F.toPostnikovTower
      intro i
      by_cases hi : IsZero (F.factor i)
      · exact Or.inl hi
      · apply s.leProp_of_phiPlus_le C hi
        linarith [(hs i hi).2, (F.phase_mem_range C hn i).2]
    · apply le_sub_iff_add_le.2
      apply s.phiMinus_ge_of_geProp C hE
      apply s.geProp_of_postnikovTower C F.toPostnikovTower
      intro i
      by_cases hi : IsZero (F.factor i)
      · exact Or.inl hi
      · apply s.geProp_of_phiMinus_ge C hi
        linarith [(hs i hi).1, (F.phase_mem_range C hn i).1]
    · by_contra! hn'
      apply hbot
      apply F.lastFactor_isZero_of_hom_eq_zero C t hn
      apply s.zero_of_geProp_ltProp_general C (s.phiMinus C E hE)
        (s.geProp_of_phiMinus_ge C hE le_rfl) _
      apply s.ltProp_of_phiPlus_lt C hbot
      change ε < s.phiMinus C E hE - F.φ ⟨F.n - 1, by omega⟩ at hn'
      linarith [(hs _ hbot).2]
  exact slicingDist_le_of_phase_bounds C s t (fun E hE ↦ (bounds E hE).1)
    (fun E hE ↦ (bounds E hE).2)

omit [IsTriangulated C] in
/-- Inside a phase half-plane ending at `ψ`, the charge has nonpositive rotated imaginary part. -/
private theorem rotatedIm_nonpos_of_phase_bounds (τ : StabilityCondition.WithClassMap C v)
    {K : C} (hK : ¬IsZero K) {ψ : ℝ} (hlo : ψ - 1 ≤ τ.slicing.phiMinus C K hK)
    (hhi : τ.slicing.phiPlus C K hK ≤ ψ) : rotatedIm (τ.charge K) ψ ≤ 0 := by
  obtain ⟨G, hn, hfirst, hlast⟩ := τ.slicing.exists_hn_nonzero_boundaries C hK
  change rotatedIm (τ.Z (classOf C v K)) ψ ≤ 0
  rw [rotatedIm_charge_eq_sum C τ.Z G.toPostnikovTower ψ]
  apply Finset.sum_nonpos
  intro i _
  by_cases hi : IsZero (G.factor i)
  · simp [classOf_isZero C v hi, rotatedIm]
  obtain ⟨m, hm, he⟩ := im_divided_of_semistable C τ (φ := ψ) hi (G.semistable i)
  change (τ.charge (G.factor i) * _).im ≤ 0
  rw [he]
  apply mul_nonpos_of_nonneg_of_nonpos hm.le
  rw [τ.slicing.phiMinus_eq C K hK G hn hlast] at hlo
  rw [τ.slicing.phiPlus_eq C K hK G hn hfirst] at hhi
  obtain ⟨hmin, hmax⟩ := G.phase_mem_range C hn i
  apply Real.sin_nonpos_of_nonpos_of_neg_pi_le
  · exact mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le (by linarith)
  · nlinarith [mul_nonneg Real.pi_pos.le (show 0 ≤ G.φ i - ψ + 1 by linarith)]

/-- Below coarse slicing distance one quarter, the sharp perturbation bound holds for both
old extremal phases of every new semistable object. -/
theorem StabilityCondition.WithClassMap.intrinsicPhaseBounds_of_seminorm_of_dist_lt_quarter
    (σ τ : StabilityCondition.WithClassMap C v)
    (hd : slicingDist C σ.slicing τ.slicing < ENNReal.ofReal (1 / 4)) {ε : ℝ}
    (hε : 0 < ε) (hε4 : ε < 1 / 4)
    (hsin : stabilitySeminorm C σ (τ.Z - σ.Z) < ENNReal.ofReal (Real.sin (Real.pi * ε)))
    {E : C} {ψ : ℝ} (hP : τ.slicing.P ψ E) (hE : ¬IsZero E) :
    ψ - ε ≤ σ.slicing.phiMinus C E hE ∧ σ.slicing.phiPlus C E hE ≤ ψ + ε := by
  let r := (stabilitySeminorm C σ (τ.Z - σ.Z)).toReal
  have hfinite := (hsin.trans ENNReal.ofReal_lt_top).ne
  have hr : ENNReal.ofReal r = stabilitySeminorm C σ (τ.Z - σ.Z) := ENNReal.ofReal_toReal hfinite
  have hr0 : 0 ≤ r := ENNReal.toReal_nonneg
  have hr1 : r < 1 := by
    apply (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp
    exact hr.trans_lt (hsin.trans_le (ENNReal.ofReal_le_ofReal (Real.sin_le_one _)))
  let a := ψ - 1 / 4
  let b := ψ + 1 / 4
  have hab : a < b := by dsimp [a, b]; linarith
  have hthin : b - a + 2 * ε < 1 := by dsimp [a, b]; linarith
  let F := skewedStabilityFunctionOfSeminormLtOne C σ τ.Z hr0 hr1 hr.ge hab
  have hα : F.α = ψ := by change (a + b) / 2 = ψ; dsimp [a, b]; ring
  have hI := intervalProp_of_semistable_slicingDist C σ.slicing τ.slicing hE hP (by norm_num) hd
  apply σ.deformedPred_intrinsic_bounds C τ.Z hr0 hr1 hr.ge hε (by linarith) hsin _ hE
  refine Or.inr ⟨a, b, hab, hthin, by dsimp [a]; linarith, by dsimp [b]; linarith, ?_⟩
  refine ⟨hI, hE, (norm_pos_iff.mp (charge_norm_pos C τ hP hE)), ?_, ?_⟩
  · change relativePhase (τ.charge E) F.α = ψ
    rw [hα]
    exact relativePhase_charge_eq C τ hP hE ⟨by linarith, by linarith⟩
  · intro K Q i q δ hT hK hQ hKne
    have hQle : τ.slicing.leProp C (ψ + 1) Q := by
      by_cases hz : IsZero Q
      · exact Or.inl hz
      have hbd := (abs_lt.mp (abs_phiPlus_sub_lt_of_slicingDist C σ.slicing τ.slicing
        hz (by norm_num) hd)).1
      have hhi := σ.slicing.phiPlus_lt_of_intervalProp C hz hQ
      apply τ.slicing.leProp_of_phiPlus_le C hz
      dsimp [b] at hhi
      linarith
    have hshift : τ.slicing.leProp C ψ (Q⟦(-1 : ℤ)⟧) := by
      simpa using τ.slicing.leProp_shift C (ψ + 1) Q (-1) hQle
    have hKle : τ.slicing.leProp C ψ K :=
      τ.slicing.leProp_of_triangle C ψ hshift (τ.slicing.leProp_of_semistable C hP le_rfl)
        (inv_rot_of_distTriang _ hT)
    have hbd := (abs_lt.mp (abs_phiMinus_sub_lt_of_slicingDist C σ.slicing τ.slicing
      hKne (by norm_num) hd)).2
    have hlo := σ.slicing.phiMinus_gt_of_intervalProp C hKne hK
    dsimp [a] at hlo
    have him := rotatedIm_nonpos_of_phase_bounds C τ hKne (by linarith)
      (τ.slicing.phiPlus_le_of_leProp C hKne hKle)
    by_contra! h
    by_cases hz : τ.charge K = 0
    · change ψ < relativePhase (τ.charge K) F.α at h
      simp [hz, relativePhase, hα] at h
    have hph := (σ.skewedPhase_mem_expanded_interval C τ.Z hr0 hr1 hr.ge hab hε
      (by linarith) hthin hsin hK hKne).2
    change F.phase K < b + ε at hph
    exact him.not_gt (rotatedIm_pos_of_relativePhase_gt hz h (by
      change F.phase K < ψ + 1
      dsimp [b] at hph
      linarith))

/-- A strict seminorm bound improves a coarse slicing distance below one quarter to
the corresponding strict phase bound. -/
theorem StabilityCondition.WithClassMap.slicingDist_lt_of_seminorm_of_dist_lt_quarter
    (σ τ : StabilityCondition.WithClassMap C v)
    (hd : slicingDist C σ.slicing τ.slicing < ENNReal.ofReal (1 / 4)) {ε : ℝ}
    (hε : 0 < ε) (hε4 : ε < 1 / 4)
    (hsin : stabilitySeminorm C σ (τ.Z - σ.Z) < ENNReal.ofReal (Real.sin (Real.pi * ε))) :
    slicingDist C σ.slicing τ.slicing < ENNReal.ofReal ε := by
  have hf : Continuous (fun x : ℝ ↦ ENNReal.ofReal (Real.sin (Real.pi * x))) :=
    ENNReal.continuous_ofReal.comp (by fun_prop)
  have hnear : ∀ᶠ x : ℝ in 𝓝[<] ε,
      stabilitySeminorm C σ (τ.Z - σ.Z) < ENNReal.ofReal (Real.sin (Real.pi * x)) :=
    hf.continuousAt.continuousWithinAt.eventually (lt_mem_nhds hsin)
  have hpos : ∀ᶠ x : ℝ in 𝓝[<] ε, 0 < x := (lt_mem_nhds hε).filter_mono nhdsWithin_le_nhds
  have hlt : ∀ᶠ x : ℝ in 𝓝[<] ε, x < ε := self_mem_nhdsWithin
  obtain ⟨δ, hδ, hδε, hsin'⟩ := (hpos.and (hlt.and hnear)).exists
  refine lt_of_le_of_lt (slicingDist_le_of_semistable_bounds C σ.slicing τ.slicing ?_)
    ((ENNReal.ofReal_lt_ofReal_iff hε).2 hδε)
  intro E ψ hP hE
  exact σ.intrinsicPhaseBounds_of_seminorm_of_dist_lt_quarter C τ hd hδ (hδε.trans hε4) hsin' hP hE

end CategoryTheory.Triangulated
