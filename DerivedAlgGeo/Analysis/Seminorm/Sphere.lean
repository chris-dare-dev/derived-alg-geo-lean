/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Analysis.Normed.Module.Seminorm.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Pointwise convergence of seminorms on a finite-dimensional space

On a finite-dimensional real normed space, seminorms which converge pointwise are eventually
uniformly Lipschitz, so they converge uniformly on the unit sphere, and their least values on
the unit sphere converge.

## Main statements

* `Seminorm.exists_le_mul_norm_sum_basis`: `p u ≤ M ‖u‖ ∑ₖ p (bₖ)` for a basis `b`.
* `Seminorm.exists_le_mul_norm_of_finiteDimensional`: a seminorm is bounded by `G ‖·‖`.
* `Seminorm.tendsto_sInf_image_sphere`: pointwise convergence of seminorms gives convergence of
  their infima on the unit sphere.
-/

open Filter Topology Metric

namespace Seminorm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A seminorm on a finite-dimensional space is bounded by its values on a basis: there is `M`,
depending only on the basis, with `p u ≤ M ‖u‖ ∑ₖ p (bₖ)` for every seminorm `p`. -/
theorem exists_le_mul_norm_sum_basis {n : ℕ} (b : Module.Basis (Fin n) ℝ V) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (p : Seminorm ℝ V) (u : V), p u ≤ M * ‖u‖ * ∑ k, p (b k) := by
  let f : Fin n → V →L[ℝ] ℝ := fun k => LinearMap.toContinuousLinearMap (b.coord k)
  refine ⟨∑ k, ‖f k‖, Finset.sum_nonneg fun k _ => norm_nonneg _, fun p u => ?_⟩
  have hcoord : ∀ k, |b.repr u k| ≤ (∑ k, ‖f k‖) * ‖u‖ := fun k => by
    have h1 : |b.repr u k| ≤ ‖f k‖ * ‖u‖ := by
      have := (f k).le_opNorm u
      simpa [f, Real.norm_eq_abs] using this
    exact h1.trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun k _ => norm_nonneg (f k)) (Finset.mem_univ k)) (norm_nonneg _))
  calc p u = p (∑ k, b.repr u k • b k) := by rw [b.sum_repr]
    _ ≤ ∑ k, p (b.repr u k • b k) :=
        Finset.le_sum_of_subadditive p (map_zero p).le (map_add_le_add p) _ _
    _ = ∑ k, |b.repr u k| * p (b k) := by
        simp only [map_smul_eq_mul, Real.norm_eq_abs]
    _ ≤ ∑ k, (∑ k, ‖f k‖) * ‖u‖ * p (b k) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hcoord k) (apply_nonneg _ _)
    _ = (∑ k, ‖f k‖) * ‖u‖ * ∑ k, p (b k) := by rw [Finset.mul_sum]

/-- A seminorm on a finite-dimensional space is bounded by a multiple of the norm. -/
theorem exists_le_mul_norm_of_finiteDimensional (p : Seminorm ℝ V) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ u, p u ≤ G * ‖u‖ := by
  obtain ⟨M, hM, h⟩ := exists_le_mul_norm_sum_basis (Module.finBasis ℝ V)
  refine ⟨M * ∑ k, p (Module.finBasis ℝ V k),
    mul_nonneg hM (Finset.sum_nonneg fun k _ => apply_nonneg _ _), fun u => ?_⟩
  have := h p u
  linarith [mul_right_comm M ‖u‖ (∑ k, p (Module.finBasis ℝ V k))]

omit [FiniteDimensional ℝ V] in
/-- A seminorm bounded by `L ‖·‖` is `L`-Lipschitz. -/
theorem abs_sub_le_of_le_mul_norm (p : Seminorm ℝ V) {L : ℝ} (h : ∀ u, p u ≤ L * ‖u‖)
    (u u' : V) : |p u - p u'| ≤ L * ‖u - u'‖ :=
  (abs_sub_map_le_sub p u u').trans (h _)

/-- **Seminorms converging pointwise converge uniformly on the unit sphere.** -/
theorem tendstoUniformlyOn_sphere {ι : Type*} {l : Filter ι} {p : ι → Seminorm ℝ V}
    {q : Seminorm ℝ V} (h : ∀ u, Tendsto (fun i => p i u) l (𝓝 (q u))) :
    TendstoUniformlyOn (fun i u => p i u) (fun u => q u) l (sphere (0 : V) 1) := by
  obtain ⟨M, hM, hbound⟩ := exists_le_mul_norm_sum_basis (Module.finBasis ℝ V)
  set b := Module.finBasis ℝ V
  set A := ∑ k, q (b k) + 1
  have hsum : Tendsto (fun i => ∑ k, p i (b k)) l (𝓝 (∑ k, q (b k))) :=
    tendsto_finsetSum _ fun k _ => h (b k)
  have hA : ∀ᶠ i in l, ∑ k, p i (b k) ≤ A :=
    hsum.eventually (ge_mem_nhds (by simp [A]))
  set L := M * A
  have hA0 : 0 ≤ A := by
    have : 0 ≤ ∑ k, q (b k) := Finset.sum_nonneg fun k _ => apply_nonneg _ _
    simp only [A]; linarith
  have hLq : ∀ u u', |q u - q u'| ≤ L * ‖u - u'‖ := abs_sub_le_of_le_mul_norm q fun u => by
    refine (hbound q u).trans ?_
    rw [show L * ‖u‖ = M * ‖u‖ * A by simp only [L]; ring]
    exact mul_le_mul_of_nonneg_left (by simp only [A]; linarith)
      (mul_nonneg hM (norm_nonneg _))
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set δ := ε / (3 * (L + 1))
  have hL0 : 0 ≤ L := mul_nonneg hM hA0
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hLδ : L * δ < ε / 3 := by
    rw [show δ = ε / 3 / (L + 1) by simp only [δ]; field_simp, mul_div_assoc']
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  obtain ⟨t, ht, htf, hcover⟩ :=
    (isCompact_sphere (0 : V) 1).finite_cover_balls hδ
  have hnet : ∀ᶠ i in l, ∀ x ∈ t, dist (q x) (p i x) < ε / 3 :=
    (htf.eventually_all).2 fun x _ =>
      (Metric.tendsto_nhds.1 (h x) (ε / 3) (by linarith)).mono fun i hi => by
        rwa [dist_comm]
  filter_upwards [hA, hnet] with i hiA hinet u hu
  obtain ⟨x, hxt, hux⟩ := Set.mem_iUnion₂.1 (hcover hu)
  have hux' : ‖u - x‖ < δ := by rwa [Metric.mem_ball, dist_eq_norm] at hux
  have hLp : ∀ u u', |p i u - p i u'| ≤ L * ‖u - u'‖ :=
    abs_sub_le_of_le_mul_norm (p i) fun u => (hbound (p i) u).trans
      (mul_le_mul_of_nonneg_left hiA (mul_nonneg hM (norm_nonneg _))) |>.trans_eq (by ring)
  have h1 : |q u - q x| ≤ L * ‖u - x‖ := hLq u x
  have h2 : |p i x - p i u| ≤ L * ‖u - x‖ := by
    rw [abs_sub_comm]; exact hLp u x
  have h3 := hinet x hxt
  rw [Real.dist_eq] at h3 ⊢
  have h4 : L * ‖u - x‖ ≤ L * δ := mul_le_mul_of_nonneg_left hux'.le hL0
  calc |q u - p i u| = |(q u - q x) + (q x - p i x) + (p i x - p i u)| := by ring_nf
    _ ≤ |q u - q x| + |q x - p i x| + |p i x - p i u| := abs_add_three _ _ _
    _ < ε := by linarith

/-- **Least values on the unit sphere.** If seminorms `p i` converge pointwise to `q` on a
finite-dimensional space, then `inf_{‖u‖ = 1} p i u → inf_{‖u‖ = 1} q u`. -/
theorem tendsto_sInf_image_sphere {ι : Type*} {l : Filter ι} {p : ι → Seminorm ℝ V}
    {q : Seminorm ℝ V} (h : ∀ u, Tendsto (fun i => p i u) l (𝓝 (q u))) :
    Tendsto (fun i => sInf ((p i : V → ℝ) '' sphere (0 : V) 1)) l
      (𝓝 (sInf ((q : V → ℝ) '' sphere (0 : V) 1))) := by
  rcases (sphere (0 : V) 1).eq_empty_or_nonempty with hS | hS
  · simpa [hS] using tendsto_const_nhds
  have hU := Metric.tendstoUniformlyOn_iff.1 (tendstoUniformlyOn_sphere h)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hbdd : ∀ r : Seminorm ℝ V, BddBelow ((r : V → ℝ) '' sphere (0 : V) 1) :=
    fun r => ⟨0, by rintro _ ⟨u, -, rfl⟩; exact apply_nonneg _ _⟩
  filter_upwards [hU (ε / 2) (by linarith)] with i hi
  have hle : ∀ u ∈ sphere (0 : V) 1, |q u - p i u| < ε / 2 := fun u hu => by
    have := hi u hu
    rwa [Real.dist_eq] at this
  rw [Real.dist_eq, abs_lt]
  constructor
  · -- `inf q - ε/2 ≤ inf p i`
    have : sInf ((q : V → ℝ) '' sphere (0 : V) 1) - ε / 2 ≤
        sInf ((p i : V → ℝ) '' sphere (0 : V) 1) := by
      refine le_csInf (hS.image _) ?_
      rintro _ ⟨u, hu, rfl⟩
      have h1 := csInf_le (hbdd q) ⟨u, hu, rfl⟩
      have h2 := (abs_lt.1 (hle u hu)).2
      linarith
    linarith
  · have : sInf ((p i : V → ℝ) '' sphere (0 : V) 1) - ε / 2 ≤
        sInf ((q : V → ℝ) '' sphere (0 : V) 1) := by
      refine le_csInf (hS.image _) ?_
      rintro _ ⟨u, hu, rfl⟩
      have h1 := csInf_le (hbdd (p i)) ⟨u, hu, rfl⟩
      have h2 := (abs_lt.1 (hle u hu)).1
      linarith
    linarith

end Seminorm
