/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MITNC-1.1 license, as described in the file LICENSE.md.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The equality case of the triangle inequality for finite sums in `ℂ`

`‖∑ wᵢ‖ = ∑ ‖wᵢ‖` holds exactly when all the `wᵢ` lie on one closed ray from the origin, that
is, when `wᵢ = ‖wᵢ‖ u` for one complex number `u` of modulus one. Two nonzero numbers
`a e^{iπφ}` and `b e^{iπψ}` with `a, b > 0` lie on one ray exactly when `φ - ψ` is an even
integer.

## Main statements

* `Complex.norm_sum_eq_sum_norm_iff`.
* `Complex.exp_pi_mul_I_eq_exp_pi_mul_I_iff`.
-/

namespace Complex

open Finset

/-- **Equality in the triangle inequality.** A finite sum of complex numbers has norm equal to
the sum of the norms exactly when all its terms are nonnegative multiples of one unit vector. -/
theorem norm_sum_eq_sum_norm_iff {ι : Type*} (s : Finset ι) (w : ι → ℂ) :
    ‖∑ i ∈ s, w i‖ = ∑ i ∈ s, ‖w i‖ ↔ ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ i ∈ s, w i = ‖w i‖ * u := by
  constructor
  · intro h
    by_cases hS : ∑ i ∈ s, w i = 0
    · refine ⟨1, by simp, fun i hi => ?_⟩
      have h0 : ∑ i ∈ s, ‖w i‖ = 0 := by rw [← h, hS, norm_zero]
      have hi0 := (sum_eq_zero_iff_of_nonneg (fun j _ => norm_nonneg (w j))).1 h0 i hi
      rw [norm_eq_zero.1 hi0]
      simp
    set S := ∑ i ∈ s, w i with hSdef
    have hSn : (‖S‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hS)
    set u : ℂ := S / ‖S‖ with hu
    have hun : ‖u‖ = 1 := by
      rw [hu, norm_div, norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hS)]
    have hcu : (starRingEnd ℂ) u * u = 1 := by
      rw [mul_comm, mul_conj, normSq_eq_norm_sq, hun]; simp
    -- `re (ū wᵢ) ≤ ‖wᵢ‖`, with equality on the sum.
    have hle : ∀ i ∈ s, ((starRingEnd ℂ) u * w i).re ≤ ‖w i‖ := fun i _ => by
      calc ((starRingEnd ℂ) u * w i).re ≤ ‖(starRingEnd ℂ) u * w i‖ := re_le_norm _
        _ = ‖w i‖ := by rw [norm_mul, norm_conj, hun, one_mul]
    have hsum : ∑ i ∈ s, ((starRingEnd ℂ) u * w i).re = ∑ i ∈ s, ‖w i‖ := by
      rw [← h, ← re_sum, ← mul_sum, ← hSdef, hu, map_div₀, conj_ofReal, div_mul_eq_mul_div,
        mul_comm, mul_conj, normSq_eq_norm_sq]
      have hS' : ‖S‖ ≠ 0 := norm_ne_zero_iff.2 hS
      push_cast
      rw [pow_two, mul_div_assoc, div_self hSn, mul_one, ofReal_re]
    have heq := (sum_eq_sum_iff_of_le hle).1 hsum
    refine ⟨u, hun, fun i hi => ?_⟩
    have hre : ((starRingEnd ℂ) u * w i).re = ‖(starRingEnd ℂ) u * w i‖ := by
      rw [heq i hi, norm_mul, norm_conj, hun, one_mul]
    have hreal : (starRingEnd ℂ) u * w i = ‖w i‖ := by
      have h1 := (nonneg_iff.1 ((re_eq_norm).1 hre)).2
      apply ext
      · rw [ofReal_re]; exact heq i hi
      · rw [ofReal_im]; exact h1.symm
    calc w i = ((starRingEnd ℂ) u * u) * w i := by rw [hcu, one_mul]
      _ = ((starRingEnd ℂ) u * w i) * u := by ring
      _ = ‖w i‖ * u := by rw [hreal]
  · rintro ⟨u, hu, hw⟩
    rw [sum_congr rfl hw, ← sum_mul, norm_mul, hu, mul_one, ← ofReal_sum, norm_real,
      Real.norm_of_nonneg (sum_nonneg fun i _ => norm_nonneg _)]

/-- `e^{iπφ} = e^{iπψ}` for real `φ, ψ` exactly when `φ - ψ` is an even integer. -/
theorem exp_pi_mul_I_eq_exp_pi_mul_I_iff (φ ψ : ℝ) :
    exp ((Real.pi * φ : ℝ) * I) = exp ((Real.pi * ψ : ℝ) * I) ↔ ∃ k : ℤ, φ - ψ = 2 * k := by
  rw [exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hπ : ((Real.pi : ℝ) : ℂ) * I ≠ 0 :=
      mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero
    have : ((φ - ψ : ℝ) : ℂ) = 2 * n := by
      apply mul_left_cancel₀ hπ
      push_cast at hn ⊢
      linear_combination hn
    exact_mod_cast this
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have : (φ : ℂ) = ψ + 2 * k := by exact_mod_cast (by linarith : φ = ψ + 2 * k)
    push_cast
    rw [this]
    ring

end Complex
