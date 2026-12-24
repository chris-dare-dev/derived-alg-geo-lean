/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MITNC-1.1 license, as described in the file LICENSE.md.
-/
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The discrete image of an integral lattice in its real span
-/

open scoped TensorProduct
universe u u' u''
variable {Λ : Type u} [AddCommGroup Λ] {V : Type u'} [NormedAddCommGroup V]
  [NormedSpace ℝ V] {I : Type u''} [Fintype I]

/-- The canonical map from a finite free integral lattice to a normed realization of its real
span has discrete image. -/
theorem Module.Basis.discreteTopology_range_realSpan (b : Module.Basis I ℤ Λ)
    (e : (ℝ ⊗[ℤ] Λ) ≃ₗ[ℝ] V) :
    DiscreteTopology (Set.range
      (e.toAddMonoidHom.comp (TensorProduct.mk ℤ ℝ Λ 1).toAddMonoidHom)) := by
  classical
  let ι := e.toAddMonoidHom.comp (TensorProduct.mk ℤ ℝ Λ 1).toAddMonoidHom
  let B := (b.baseChange ℝ).map e
  have hb (i : I) : ι (b i) = B i := by simp [ι, B]
  apply DiscreteTopology.of_subset (s := (Submodule.span ℤ (Set.range B) : Set V))
    (inferInstanceAs (DiscreteTopology (Submodule.span ℤ (Set.range B))))
  rintro _ ⟨x, rfl⟩
  change ι x ∈ Submodule.span ℤ (Set.range B)
  rw [← b.sum_repr x, map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_zsmul, hb]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
