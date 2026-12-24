/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MITNC-1.1 license, as described in the file LICENSE.md.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Splitting the first summand off a finite biproduct

A biproduct indexed by `Fin (n + 1)` is the binary biproduct of its first summand and the
biproduct of the others (`biproductFinSuccIso`). This lets a statement about binary biproducts
be extended to finite ones by induction on `n`.
-/

namespace CategoryTheory.Limits

variable {C : Type*} [Category C] [Preadditive C] [HasFiniteBiproducts C]
  [HasBinaryBiproducts C]

/-- A biproduct over `Fin (n + 1)` splits off its first summand. -/
@[simps]
noncomputable def biproductFinSuccIso {n : ℕ} (f : Fin (n + 1) → C) :
    ⨁ f ≅ f 0 ⊞ ⨁ (fun j : Fin n => f j.succ) where
  hom := biprod.lift (biproduct.π f 0) (biproduct.lift fun j => biproduct.π f j.succ)
  inv := biprod.desc (biproduct.ι f 0) (biproduct.desc fun j => biproduct.ι f j.succ)
  hom_inv_id := by
    rw [biprod.lift_desc, biproduct.lift_desc, ← biproduct.total, Fin.sum_univ_succ]
  inv_hom_id := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp
    · ext j
      simp [(Fin.succ_ne_zero j).symm]
    · ext j
      simp [Fin.succ_ne_zero j]
    · ext i j
      simp [biproduct.ι_π, Fin.succ_inj]

omit [HasBinaryBiproducts C] in
/-- A biproduct over `Fin 0` is zero. -/
theorem isZero_biproduct_fin_zero (f : Fin 0 → C) : IsZero (⨁ f) := by
  rw [IsZero.iff_id_eq_zero, ← biproduct.total]
  simp

end CategoryTheory.Limits
