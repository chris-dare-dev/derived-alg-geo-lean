/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MITNC-1.1 license, as described in the file LICENSE.md.
-/
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Support.ChargeChart
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Foundation.Deformation.SharpComparison
import DerivedAlgGeo.LinearAlgebra.Lattice.RealSpan

/-!
# Quantitative deformation for a class lattice

A straight segment of charges lifts by passing through finitely many smaller neighbourhoods.
Seminorm comparison supplies one step size along the segment. The phase bound measured from
the initial slicing holds at each step, so the last point has the prescribed charge and
lies within the initial radius.

## References

* T. Bridgeland, *Stability conditions on K3 surfaces*, Theorem 2.4.
-/

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Triangulated.WeakStabilityCondition.StabilityCondition.Deformation
open scoped ENNReal TensorProduct

namespace CategoryTheory.Triangulated.StabilityCondition.WithClassMap

variable (C : Type*) [Category C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  {Λ : Type*} [AddCommGroup Λ] {v : K₀ C →+ Λ}

omit [IsTriangulated C] in
/-- Subdivide the straight charge segment into uniformly small steps. At each step the
sharp phase estimate restores the bound measured at the initial slicing. -/
private theorem exists_mem_basisNhd_of_subdivision (σ : WithClassMap C v)
    (W : Λ →+ ℂ) {ε : ℝ} (hε : 0 < ε) (hε8 : ε < 1 / 8)
    (hnear : stabilitySeminorm C σ (W - σ.Z) < ENNReal.ofReal (Real.sin (Real.pi * ε)))
    (hsmall : ∀ (τ : WithClassMap C v), ConnectedComponents.mk τ = ConnectedComponents.mk σ →
      ∀ (Y : Λ →+ ℂ), stabilitySeminorm C τ (Y - τ.Z) < ENNReal.ofReal (Real.sin (Real.pi / 64)) →
      ∃ υ : WithClassMap C v, υ.Z = Y ∧ υ ∈ basisNhd C τ (1 / 64) ∧
        ConnectedComponents.mk υ = ConnectedComponents.mk τ)
    (hsharp : ∀ (υ : WithClassMap C v), slicingDist C σ.slicing υ.slicing < ENNReal.ofReal (1 / 4) →
      stabilitySeminorm C σ (υ.Z - σ.Z) < ENNReal.ofReal (Real.sin (Real.pi * ε)) →
      slicingDist C σ.slicing υ.slicing < ENNReal.ofReal ε) :
    ∃ τ : WithClassMap C v, τ.Z = W ∧ τ ∈ basisNhd C σ ε ∧
      ConnectedComponents.mk τ = ConnectedComponents.mk σ := by
  let U := W - σ.Z
  let a := Real.pi * ε
  have hsin : 0 < Real.sin (Real.pi / 64) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hsc : Real.sin a < Real.cos a := by
    rw [← Real.sin_pi_div_two_sub]
    apply Real.strictMonoOn_sin <;> dsimp [a] <;> (try constructor) <;> nlinarith [Real.pi_pos]
  have hfin : stabilitySeminorm C σ U ≠ ⊤ := (hnear.trans ENNReal.ofReal_lt_top).ne
  let M := (stabilitySeminorm C σ U).toReal
  have hM : ENNReal.ofReal M = stabilitySeminorm C σ U := ENNReal.ofReal_toReal hfin
  have hMs : M < Real.sin a := (ENNReal.ofReal_lt_ofReal_iff'.1 (hM.trans_lt hnear)).1
  let K := (Real.cos a - Real.sin a)⁻¹
  have hden : 0 < Real.cos a - Real.sin a := sub_pos.mpr hsc
  have hK : 0 < K := inv_pos.mpr hden
  obtain ⟨N, hN⟩ := exists_nat_gt (K / Real.sin (Real.pi / 64))
  have hN0 : 0 < (N : ℝ) := (div_pos hK hsin).trans hN
  have hstep : (N : ℝ)⁻¹ * K < Real.sin (Real.pi / 64) := by
    rw [inv_mul_eq_div, div_lt_iff₀ hN0]
    linarith [(div_lt_iff₀ hsin).1 hN]
  let Z (k : ℕ) := σ.Z + ((k : ℝ) / N) • U
  have hbase (k : ℕ) (hk : k ≤ N) : stabilitySeminorm C σ (Z k - σ.Z) ≤
      stabilitySeminorm C σ U := by
    simp only [Z, add_sub_cancel_left, stabilitySeminorm_smul]
    have hfrac : |(k : ℝ) / N| ≤ 1 := by
      rw [abs_of_nonneg (by positivity), div_le_one hN0]
      exact_mod_cast hk
    exact mul_le_of_le_one_left' ((ENNReal.ofReal_le_one).mpr hfrac)
  have lift (k : ℕ) (hk : k ≤ N) : ∃ τ : WithClassMap C v, τ.Z = Z k ∧
      slicingDist C σ.slicing τ.slicing < ENNReal.ofReal ε ∧
      ConnectedComponents.mk τ = ConnectedComponents.mk σ := by
    induction k with
    | zero => exact ⟨σ, by simp [Z], by simp [slicingDist_self, hε], rfl⟩
    | succ k ih =>
      obtain ⟨τ, hτ, hd, hc⟩ := ih (by omega)
      have hτbound := hbase k (by omega)
      rw [← hτ] at hτbound
      have hZ := hτbound.trans_lt (hnear.trans_le (ENNReal.ofReal_le_ofReal hsc.le))
      have hR := stabilitySeminorm_le_of_near C σ τ hε (by linarith) hd hZ U hfin
      have hτM := ENNReal.toReal_mono hfin hτbound
      have hden' : 0 < Real.cos a - (stabilitySeminorm C σ (τ.Z - σ.Z)).toReal := by
        change _ ≤ M at hτM
        linarith
      have hR' : stabilitySeminorm C τ U ≤ ENNReal.ofReal K := by
        apply hR.trans (ENNReal.ofReal_le_ofReal ?_)
        change M / _ ≤ (Real.cos a - Real.sin a)⁻¹
        calc
          M / _ ≤ 1 / (Real.cos a - (stabilitySeminorm C σ (τ.Z - σ.Z)).toReal) :=
            div_le_div_of_nonneg_right (hMs.le.trans (Real.sin_le_one _)) hden'.le
          _ ≤ 1 / (Real.cos a - Real.sin a) := by
            apply one_div_le_one_div_of_le hden
            change _ ≤ M at hτM
            linarith
          _ = _ := one_div _
      have hdiff : Z (k + 1) - τ.Z = (N : ℝ)⁻¹ • U := by
        rw [hτ]
        dsimp [Z]
        rw [add_sub_add_left_eq_sub, ← sub_smul]
        congr 1
        push_cast
        ring
      obtain ⟨υ, hυ, hb, hcc⟩ := hsmall τ hc (Z (k + 1)) (by
        rw [hdiff, stabilitySeminorm_smul, abs_of_pos (inv_pos.mpr hN0)]
        refine (mul_le_mul_right hR' _).trans_lt ?_
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hN0.le)]
        exact (ENNReal.ofReal_lt_ofReal_iff hsin).mpr hstep)
      refine ⟨υ, hυ, hsharp υ ?_ ?_, hcc.trans hc⟩
      · apply (slicingDist_triangle C _ _ _).trans_lt
        calc
          _ ≤ ENNReal.ofReal ε + ENNReal.ofReal (1 / 64) := add_le_add hd.le hb.2.le
          _ = _ := (ENNReal.ofReal_add hε.le (by norm_num)).symm
          _ < ENNReal.ofReal (1 / 4) := (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr
            (by linarith)
      · exact hυ ▸ (hbase _ hk).trans_lt hnear
  obtain ⟨τ, hτ, hd, hc⟩ := lift N le_rfl
  have hW : τ.Z = W := by simpa [Z, div_self hN0.ne', U] using hτ
  exact ⟨τ, hW, ⟨by simpa only [hW] using hnear, hd⟩, hc⟩

/-- For a discrete class lattice in its finite-dimensional real span, a charge perturbation
of seminorm less than `sin (πε)` has a unique lift at slicing distance less than `ε`, for
every `0 < ε < 1/8`. The lift has lattice support and lies in the original component. -/
theorem existsUnique_nearby_of_latticeSupport
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (σ : WithClassMap C v) (e : (ℝ ⊗[ℤ] Λ) ≃ₗ[ℝ] V)
    (hι : DiscreteTopology (Set.range
      (e.toAddMonoidHom.comp (TensorProduct.mk ℤ ℝ Λ 1).toAddMonoidHom)))
    (hs : σ.HasSupportPropertyAlong
      (e.toAddMonoidHom.comp (TensorProduct.mk ℤ ℝ Λ 1).toAddMonoidHom))
    (W : Λ →+ ℂ) {ε : ℝ} (hε : 0 < ε) (hε8 : ε < 1 / 8)
    (hnear : stabilitySeminorm C σ (W - σ.Z) < ENNReal.ofReal (Real.sin (Real.pi * ε))) :
    ∃ τ : WithClassMap C v, τ.Z = W ∧ slicingDist C σ.slicing τ.slicing < ENNReal.ofReal ε ∧
      τ.HasSupportPropertyAlong
        (e.toAddMonoidHom.comp (TensorProduct.mk ℤ ℝ Λ 1).toAddMonoidHom) ∧
      ConnectedComponents.mk τ = ConnectedComponents.mk σ ∧
      ∀ υ : WithClassMap C v, υ.Z = W → slicingDist C σ.slicing υ.slicing < ENNReal.ofReal ε →
        υ = τ := by
  have small (τ : WithClassMap C v) (hc : ConnectedComponents.mk τ = ConnectedComponents.mk σ)
      (Y : Λ →+ ℂ)
      (hY : stabilitySeminorm C τ (Y - τ.Z) < ENNReal.ofReal (Real.sin (Real.pi / 64))) :
      ∃ υ : WithClassMap C v, υ.Z = Y ∧ υ ∈ basisNhd C τ (1 / 64) ∧
        ConnectedComponents.mk υ = ConnectedComponents.mk τ := by
    let Z := (τ.Z.toIntLinearMap.liftBaseChange ℝ).comp e.symm.toLinearMap
    apply (τ.existsUnique_mem_basisNhd_of_latticeSupport hι Z (fun x ↦ by simp [Z])
      (σ.hasLatticeSupport_of_connected τ e hs hc.symm) Y (by norm_num) (by norm_num) ?_).exists
    simpa [div_eq_mul_inv] using hY
  obtain ⟨τ, hτ, hb, hc⟩ := σ.exists_mem_basisNhd_of_subdivision C W hε hε8 hnear small
    (fun υ hd ↦ σ.slicingDist_lt_of_seminorm_of_dist_lt_quarter C υ hd hε (by linarith))
  refine ⟨τ, hτ, hb.2, σ.hasLatticeSupport_of_connected τ e hs hc.symm, hc, ?_⟩
  intro υ hυ hd
  exact σ.eq_of_same_Z_of_mem_basisNhd C hε hε8 ⟨hυ ▸ hnear, hd⟩ hb (hυ.trans hτ.symm)

/-- The quantitative deformation theorem for a finite free class lattice. The support
inequality on its real span supplies uniform finite length and the integral lattice has
discrete image in every normed realization of this span. -/
theorem existsUnique_nearby_of_finiteFreeLatticeSupport
    [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (σ : WithClassMap C v) (e : (ℝ ⊗[ℤ] Λ) ≃ₗ[ℝ] V)
    (hs : σ.HasSupportPropertyAlong
      (e.toAddMonoidHom.comp (TensorProduct.mk ℤ ℝ Λ 1).toAddMonoidHom))
    (W : Λ →+ ℂ) {ε : ℝ} (hε : 0 < ε) (hε8 : ε < 1 / 8)
    (hnear : stabilitySeminorm C σ (W - σ.Z) < ENNReal.ofReal (Real.sin (Real.pi * ε))) :
    ∃ τ : WithClassMap C v, τ.Z = W ∧ slicingDist C σ.slicing τ.slicing < ENNReal.ofReal ε ∧
      τ.HasSupportPropertyAlong
        (e.toAddMonoidHom.comp (TensorProduct.mk ℤ ℝ Λ 1).toAddMonoidHom) ∧
      ConnectedComponents.mk τ = ConnectedComponents.mk σ ∧
      ∀ υ : WithClassMap C v, υ.Z = W → slicingDist C σ.slicing υ.slicing < ENNReal.ofReal ε →
        υ = τ :=
  σ.existsUnique_nearby_of_latticeSupport C e
    ((Module.finBasis ℤ Λ).discreteTopology_range_realSpan e) hs W hε hε8 hnear

end CategoryTheory.Triangulated.StabilityCondition.WithClassMap
