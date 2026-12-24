/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MITNC-1.1 license, as described in the file LICENSE.md.
-/
import Mathlib.Analysis.Subadditive
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# The stable norm of a symmetric subadditive function

Let `μ : G → ℝ` be a nonnegative function on an abelian group with `μ (-x) = μ x` and
`μ (x + y) ≤ μ x + μ y`. For each `x` the sequence `n ↦ μ (n • x)` is subadditive, so by
Fekete's lemma `μ (n • x) / n` converges to its infimum. The limit is the *stable norm*

  `‖x‖_st = lim μ (n • x) / n = inf_{n ≥ 1} μ (n • x) / n`.

It is the largest function below `μ` which is homogeneous under multiplication by integers:
it is nonnegative, symmetric, subadditive, satisfies `‖n • x‖_st = |n| ‖x‖_st`, and every
function `f` with `n f(x) ≤ μ (n • x)` for all `n ≥ 1` lies below it. This is the construction
of the stable norm of Federer and Gromov on the integral homology of a Riemannian manifold,
where `μ` is the least volume of a cycle in a class.

## Main definitions and statements

* `StableNorm.IsSymmSubadditive μ`: the three hypotheses on `μ`.
* `StableNorm.stableNorm μ x`: the stable norm, as an infimum.
* `StableNorm.tendsto_stableNorm`: Fekete's lemma, `μ (n • x) / n → ‖x‖_st`.
* `StableNorm.stableNorm_nsmul`, `StableNorm.stableNorm_zsmul`, `StableNorm.stableNorm_add_le`,
  `StableNorm.stableNorm_neg`: homogeneity, subadditivity, symmetry.
* `StableNorm.le_stableNorm_of_nsmul_le`: the stable norm dominates every homogeneous minorant.
-/

open Filter Topology Set

namespace StableNorm

variable {G : Type*} [AddCommGroup G]

/-- The hypotheses on a function `μ` from which a stable norm is built: nonnegative,
symmetric and subadditive. -/
structure IsSymmSubadditive (μ : G → ℝ) : Prop where
  /-- `μ` is nonnegative. -/
  nonneg : ∀ x, 0 ≤ μ x
  /-- `μ` is symmetric. -/
  neg : ∀ x, μ (-x) = μ x
  /-- `μ` is subadditive. -/
  add_le : ∀ x y, μ (x + y) ≤ μ x + μ y

/-- **The stable norm** of `μ` at `x`: the infimum of `μ (n • x) / n` over `n ≥ 1`. By
`tendsto_stableNorm` it is also the limit of this sequence. -/
noncomputable def stableNorm (μ : G → ℝ) (x : G) : ℝ :=
  ⨅ k : ℕ, μ ((k + 1) • x) / ((k : ℝ) + 1)

variable {μ : G → ℝ}

namespace IsSymmSubadditive

variable (h : IsSymmSubadditive μ)
include h

/-- Along the multiples of `x` the function `μ` is a subadditive sequence. -/
theorem subadditive_nsmul (x : G) : Subadditive fun n : ℕ => μ (n • x) := by
  intro m n
  simp only [add_nsmul]
  exact h.add_le _ _

theorem bddBelow_div (x : G) : BddBelow (range fun n : ℕ => μ (n • x) / n) :=
  ⟨0, by rintro _ ⟨n, rfl⟩; exact div_nonneg (h.nonneg _) n.cast_nonneg⟩

theorem bddBelow_succ (x : G) : BddBelow (range fun k : ℕ => μ ((k + 1) • x) / ((k : ℝ) + 1)) :=
  ⟨0, by rintro _ ⟨n, rfl⟩; exact div_nonneg (h.nonneg _) (by positivity)⟩

theorem stableNorm_le_div (x : G) {n : ℕ} (hn : n ≠ 0) :
    stableNorm μ x ≤ μ (n • x) / n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have := ciInf_le (h.bddBelow_succ x) k
  simpa [stableNorm, Nat.cast_succ] using this

/-- **Fekete's lemma for the stable norm.** `μ (n • x) / n` converges to `‖x‖_st`. -/
theorem tendsto_stableNorm (x : G) :
    Tendsto (fun n : ℕ => μ (n • x) / n) atTop (𝓝 (stableNorm μ x)) := by
  have hs := h.subadditive_nsmul x
  have hlim := hs.tendsto_lim (h.bddBelow_div x)
  have heq : hs.lim = stableNorm μ x := by
    apply le_antisymm
    · refine le_ciInf fun k => ?_
      have := hs.lim_le_div (h.bddBelow_div x) (Nat.succ_ne_zero k)
      simpa [Nat.cast_succ] using this
    · refine ge_of_tendsto hlim ?_
      filter_upwards [eventually_ne_atTop 0] with n hn using h.stableNorm_le_div x hn
  rwa [heq] at hlim

theorem stableNorm_nonneg (x : G) : 0 ≤ stableNorm μ x :=
  le_ciInf fun _ => div_nonneg (h.nonneg _) (by positivity)

theorem stableNorm_le (x : G) : stableNorm μ x ≤ μ x := by
  simpa using h.stableNorm_le_div x one_ne_zero

theorem stableNorm_neg (x : G) : stableNorm μ (-x) = stableNorm μ x := by
  simp only [stableNorm, smul_neg, h.neg]

theorem stableNorm_add_le (x y : G) :
    stableNorm μ (x + y) ≤ stableNorm μ x + stableNorm μ y := by
  refine le_of_tendsto_of_tendsto' (h.tendsto_stableNorm (x + y))
    ((h.tendsto_stableNorm x).add (h.tendsto_stableNorm y)) fun n => ?_
  rw [← add_div, smul_add]
  exact div_le_div_of_nonneg_right (h.add_le _ _) n.cast_nonneg

theorem stableNorm_zero : stableNorm μ (0 : G) = 0 := by
  have ht := h.tendsto_stableNorm (0 : G)
  simp only [smul_zero] at ht
  have h0 : Tendsto (fun n : ℕ => μ 0 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (μ 0)
  exact tendsto_nhds_unique ht h0

theorem stableNorm_sub_le (x y : G) :
    stableNorm μ x - stableNorm μ y ≤ stableNorm μ (x - y) := by
  have := h.stableNorm_add_le (x - y) y
  rw [sub_add_cancel] at this
  linarith

theorem abs_stableNorm_sub_le (x y : G) :
    |stableNorm μ x - stableNorm μ y| ≤ stableNorm μ (x - y) := by
  rw [abs_sub_le_iff]
  refine ⟨h.stableNorm_sub_le x y, ?_⟩
  have := h.stableNorm_sub_le y x
  rwa [← neg_sub x y, h.stableNorm_neg] at this

/-- **Homogeneity.** `‖m • x‖_st = m ‖x‖_st` for every natural number `m`. -/
theorem stableNorm_nsmul (m : ℕ) (x : G) : stableNorm μ (m • x) = m * stableNorm μ x := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [h.stableNorm_zero]
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h1 : Tendsto (fun n : ℕ => μ ((n * m) • x) / ((n * m : ℕ) : ℝ)) atTop
      (𝓝 (stableNorm μ x)) :=
    (h.tendsto_stableNorm x).comp (tendsto_id.atTop_mul_const' hm)
  have h2 : Tendsto (fun n : ℕ => μ (n • (m • x)) / n) atTop (𝓝 (m * stableNorm μ x)) := by
    refine (h1.const_mul (m : ℝ)).congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    simp only [smul_smul, Nat.cast_mul]
    field_simp
  exact tendsto_nhds_unique (h.tendsto_stableNorm (m • x)) h2

/-- **Homogeneity under integers.** `‖k • x‖_st = |k| ‖x‖_st`. -/
theorem stableNorm_zsmul (k : ℤ) (x : G) : stableNorm μ (k • x) = |k| * stableNorm μ x := by
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · simp [natCast_zsmul, h.stableNorm_nsmul]
  · rw [neg_smul, h.stableNorm_neg, natCast_zsmul, h.stableNorm_nsmul]
    simp

/-- If `μ (n • x) ≤ n a` for every `n ≥ 1`, then `‖x‖_st ≤ a`. -/
theorem stableNorm_le_of_nsmul_le {x : G} {a : ℝ}
    (ha : ∀ n : ℕ, n ≠ 0 → μ (n • x) ≤ n * a) : stableNorm μ x ≤ a := by
  have := h.stableNorm_le_div x one_ne_zero
  have h1 := ha 1 one_ne_zero
  simp only [one_smul, Nat.cast_one, one_mul, div_one] at this h1
  exact this.trans h1

end IsSymmSubadditive

/-- **The stable norm dominates the homogeneous minorants of `μ`.** If `n f(x) ≤ μ (n • x)`
for every `n ≥ 1`, then `f x ≤ ‖x‖_st`. -/
theorem le_stableNorm_of_nsmul_le {f : G → ℝ} {x : G}
    (hf : ∀ n : ℕ, n ≠ 0 → n * f x ≤ μ (n • x)) : f x ≤ stableNorm μ x := by
  refine le_ciInf fun k => ?_
  rw [le_div_iff₀ (by positivity), mul_comm]
  simpa [Nat.cast_succ] using hf (k + 1) (Nat.succ_ne_zero k)


/-- The stable norm is monotone in `μ`. -/
theorem stableNorm_mono {μ ν : G → ℝ} (hμ : IsSymmSubadditive μ) (hle : ∀ x, μ x ≤ ν x)
    (x : G) : stableNorm μ x ≤ stableNorm ν x :=
  le_ciInf fun k => (ciInf_le (hμ.bddBelow_succ x) k).trans
    (div_le_div_of_nonneg_right (hle _) (by positivity))

/-- Scaling `μ` by `a ≥ 0` scales its stable norm. -/
theorem stableNorm_const_mul {a : ℝ} (ha : 0 ≤ a) (x : G) :
    stableNorm (fun y => a * μ y) x = a * stableNorm μ x := by
  simp only [stableNorm, Real.mul_iInf_of_nonneg ha, mul_div_assoc]

end StableNorm
