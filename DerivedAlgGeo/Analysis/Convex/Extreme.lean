/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Complex.Basic

/-!
# Extreme points and positive decompositions

An extreme point `x` of a convex set `A` is not a convex combination with positive weights of
points of `A` other than `x` itself (`eq_of_mem_extremePoints_of_sum_smul`).

The second half applies this to a real-linear map `Z : V → ℂ`. Suppose that a vector `s` is the
sum of vectors `u_k` whose charges have moduli adding up to `|Z(s)|`, and that the normalized
points `u_k / |Z(u_k)|` lie in a convex set `A` of which `s / |Z(s)|` is an extreme point. Then
every `u_k` is a positive multiple of `s` (`eq_smul_of_mem_extremePoints`). If moreover no
positive multiple `r • s` with `r < 1` lies in a subgroup `L` containing the `u_k`, as happens
when `s` is primitive in a lattice `L`, then there is at most one summand
(`card_le_one_of_mem_extremePoints`).

This is the convex step of the argument that an object whose class is an extreme point of a face
of the unit ball of a norm cannot split into several stable factors.

## Main statements

* `eq_of_mem_extremePoints_of_sum_smul`: all points of a positive convex decomposition of an
  extreme point equal it.
* `eq_smul_of_mem_extremePoints`: each summand is a positive multiple of `s`.
* `card_le_one_of_mem_extremePoints`: with primitivity, there is at most one summand.
-/

open Finset

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **No positive decomposition of an extreme point.** If `x` is an extreme point of a convex
set `A` and `x = ∑ wᵢ pᵢ` with `pᵢ ∈ A`, positive weights `wᵢ` and `∑ wᵢ = 1`, then every `pᵢ`
equals `x`. -/
theorem eq_of_mem_extremePoints_of_sum_smul {A : Set E} (hA : Convex ℝ A) {x : E}
    (hx : x ∈ A.extremePoints ℝ) {ι : Type*} (s : Finset ι) (w : ι → ℝ) (p : ι → E)
    (hw : ∀ i ∈ s, 0 < w i) (hw1 : ∑ i ∈ s, w i = 1) (hp : ∀ i ∈ s, p i ∈ A)
    (hsum : ∑ i ∈ s, w i • p i = x) : ∀ i ∈ s, p i = x := by
  classical
  by_contra hne
  simp only [not_forall] at hne
  obtain ⟨j, hj, hpj⟩ := hne
  -- The indices whose point differs from `x`.
  set t := s.filter fun i => p i ≠ x with ht
  have hjt : j ∈ t := mem_filter.mpr ⟨hj, hpj⟩
  have hts : t ⊆ s := filter_subset _ _
  set W := ∑ i ∈ t, w i with hW
  have hWpos : 0 < W := sum_pos (fun i hi => hw i (hts hi)) ⟨j, hjt⟩
  -- The points of `t` lie in the convex set `A \ {x}`.
  have hconv : Convex ℝ (A \ {x}) := (hA.mem_extremePoints_iff_convex_sdiff.mp hx).2
  have hmem : t.centerMass w p ∈ A \ {x} :=
    hconv.centerMass_mem (fun i hi => (hw i (hts hi)).le) hWpos
      (fun i hi => ⟨hp i (hts hi), (mem_filter.mp hi).2⟩)
  -- On the complement of `t` the points equal `x`.
  have hsplit : ∑ i ∈ s, w i • p i = ∑ i ∈ t, w i • p i + (1 - W) • x := by
    rw [← sum_filter_add_sum_filter_not s (fun i => p i ≠ x)]
    congr 1
    have hrest : ∑ i ∈ s.filter (fun i => ¬p i ≠ x), w i • p i =
        ∑ i ∈ s.filter (fun i => ¬p i ≠ x), w i • x :=
      sum_congr rfl fun i hi => by
        rw [show p i = x from not_not.mp (mem_filter.mp hi).2]
    rw [hrest, ← sum_smul]
    congr 1
    rw [← hw1, ← sum_filter_add_sum_filter_not s (fun i => p i ≠ x)]
    ring
  have hcm : t.centerMass w p = W⁻¹ • ∑ i ∈ t, w i • p i := rfl
  have hkey : ∑ i ∈ t, w i • p i = W • x := by
    have h := hsplit.symm.trans hsum
    rw [sub_smul, one_smul] at h
    rw [eq_sub_of_add_eq h, sub_sub_cancel]
  have : t.centerMass w p = x := by
    rw [hcm, hkey, smul_smul, inv_mul_cancel₀ hWpos.ne', one_smul]
  exact hmem.2 this

section Charge

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **Summands along an extreme ray.** Let `Z : V → ℂ` be real-linear, and `s = ∑ₖ uₖ` with
`Z(s) ≠ 0`, every `Z(uₖ) ≠ 0` and `∑ₖ |Z(uₖ)| = |Z(s)|`. If the points `uₖ / |Z(uₖ)|` lie in a
convex set `A` of which `s / |Z(s)|` is an extreme point, then
`uₖ = (|Z(uₖ)| / |Z(s)|) • s` for every `k`. -/
theorem eq_smul_of_mem_extremePoints {A : Set V} (hA : Convex ℝ A) (Z : V →ₗ[ℝ] ℂ)
    {s : V} (hs : Z s ≠ 0) (hext : (‖Z s‖⁻¹ • s) ∈ A.extremePoints ℝ)
    {ι : Type*} (I : Finset ι) (u : ι → V) (hu : ∀ k ∈ I, Z (u k) ≠ 0)
    (hsum : ∑ k ∈ I, u k = s) (hnorm : ∑ k ∈ I, ‖Z (u k)‖ = ‖Z s‖)
    (hmem : ∀ k ∈ I, (‖Z (u k)‖⁻¹ • u k) ∈ A) :
    ∀ k ∈ I, u k = (‖Z (u k)‖ / ‖Z s‖) • s := by
  have hspos : 0 < ‖Z s‖ := norm_pos_iff.mpr hs
  have hupos : ∀ k ∈ I, 0 < ‖Z (u k)‖ := fun k hk => norm_pos_iff.mpr (hu k hk)
  have key := eq_of_mem_extremePoints_of_sum_smul hA hext I
    (fun k => ‖Z (u k)‖ / ‖Z s‖) (fun k => ‖Z (u k)‖⁻¹ • u k)
    (fun k hk => div_pos (hupos k hk) hspos)
    (by simp_rw [div_eq_mul_inv]; rw [← sum_mul, hnorm, mul_inv_cancel₀ hspos.ne'])
    hmem
    (by
      rw [← hsum, smul_sum]
      refine sum_congr rfl fun k hk => ?_
      rw [smul_smul, div_mul_eq_mul_div, mul_inv_cancel₀ (hupos k hk).ne', one_div])
  intro k hk
  have h := congrArg (fun y => ‖Z (u k)‖ • y) (key k hk)
  simp only [smul_smul, mul_inv_cancel₀ (hupos k hk).ne', one_smul] at h
  rw [div_eq_mul_inv]
  exact h

/-- **At most one summand along a primitive extreme ray.** In the situation of
`eq_smul_of_mem_extremePoints`, suppose that the `uₖ` lie in an additive subgroup `L` and that
`r • s ∈ L` with `r > 0` forces `r ≥ 1` (for a primitive vector `s` of a lattice `L`). Then the
decomposition has at most one summand. -/
theorem card_le_one_of_mem_extremePoints {A : Set V} (hA : Convex ℝ A) (Z : V →ₗ[ℝ] ℂ)
    {s : V} (hs : Z s ≠ 0) (hext : (‖Z s‖⁻¹ • s) ∈ A.extremePoints ℝ)
    (L : AddSubgroup V) (hprim : ∀ r : ℝ, 0 < r → r • s ∈ L → 1 ≤ r)
    {ι : Type*} (I : Finset ι) (u : ι → V) (hu : ∀ k ∈ I, Z (u k) ≠ 0) (huL : ∀ k ∈ I, u k ∈ L)
    (hsum : ∑ k ∈ I, u k = s) (hnorm : ∑ k ∈ I, ‖Z (u k)‖ = ‖Z s‖)
    (hmem : ∀ k ∈ I, (‖Z (u k)‖⁻¹ • u k) ∈ A) :
    I.card ≤ 1 := by
  have hspos : 0 < ‖Z s‖ := norm_pos_iff.mpr hs
  have hray := eq_smul_of_mem_extremePoints hA Z hs hext I u hu hsum hnorm hmem
  have hge : ∀ k ∈ I, 1 ≤ ‖Z (u k)‖ / ‖Z s‖ := fun k hk =>
    hprim _ (div_pos (norm_pos_iff.mpr (hu k hk)) hspos) (hray k hk ▸ huL k hk)
  have hsum1 : ∑ k ∈ I, ‖Z (u k)‖ / ‖Z s‖ = 1 := by
    simp_rw [div_eq_mul_inv]; rw [← sum_mul, hnorm, mul_inv_cancel₀ hspos.ne']
  have : (I.card : ℝ) ≤ 1 := by
    calc (I.card : ℝ) = ∑ _k ∈ I, (1 : ℝ) := by simp
      _ ≤ ∑ k ∈ I, ‖Z (u k)‖ / ‖Z s‖ := sum_le_sum hge
      _ = 1 := hsum1
  exact_mod_cast this

end Charge
