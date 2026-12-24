/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MITNC-1.1 license, as described in the file LICENSE.md.
-/
import DerivedAlgGeo.Analysis.StableNorm.Basic
import Mathlib.Analysis.Normed.Module.Seminorm.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Basic.Real.Pointwise

/-!
# Extending a stable norm from a lattice to a real vector space

Let `μ : Λ → ℝ` be nonnegative, symmetric, subadditive and homogeneous under multiplication by
natural numbers (for instance a stable norm, `StableNorm.stableNorm`), let `ι : Λ →+ V` map `Λ`
into a real normed space, and suppose `μ x ≤ C ‖ι x‖` for all `x`. The function

  `extend μ ι C u = inf { (μ x + C ‖n • u - ι x‖) / n : n ≥ 1, x ∈ Λ }`

is a seminorm on `V` (`extendSeminorm`) which agrees with `μ` on `ι Λ` (`extend_apply`), is
bounded by `C ‖·‖`, and is `C`-Lipschitz. Every seminorm `g` with `g (ι x) ≤ μ x` and
`g ≤ C ‖·‖` lies below it (`le_extend_of_le`). If moreover `ι Λ` is cobounded in `V` (every point
lies within a fixed distance of `ι Λ`), every such `g` lies below it whatever its bound
(`le_extend_of_cobounded`), and the extension does not depend on `C` (`extend_eq_extend`): it is
the unique continuous extension, and the largest seminorm below `μ` on `ι Λ`.

For a lattice `Λ ⊂ Λ ⊗ ℝ = V` this is the extension of the stable norm from integral classes to
real classes.
-/

open Filter Topology Set

open scoped Pointwise

namespace StableNorm

variable {Λ V : Type*} [AddCommGroup Λ] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The hypotheses under which `extend μ ι C` extends `μ`: `μ` is symmetric, subadditive and
homogeneous under natural numbers, and bounded by `C ‖ι ·‖`. -/
structure IsExtendable (μ : Λ → ℝ) (ι : Λ →+ V) (C : ℝ) : Prop where
  /-- `μ` is nonnegative, symmetric and subadditive. -/
  symm : IsSymmSubadditive μ
  /-- `μ` is homogeneous under natural numbers. -/
  nsmul : ∀ (n : ℕ) (x : Λ), μ (n • x) = n * μ x
  /-- The bound by the norm. -/
  le_norm : ∀ x, μ x ≤ C * ‖ι x‖
  /-- The constant is nonnegative. -/
  nonneg : 0 ≤ C

/-- `ι Λ` is cobounded in `V`: every point lies within distance `D` of `ι Λ`. -/
def IsCobounded (ι : Λ →+ V) : Prop :=
  ∃ D : ℝ, ∀ u : V, ∃ x : Λ, ‖u - ι x‖ ≤ D

/-- The term of the infimum defining `extend` at `n + 1` and `x`. -/
noncomputable def extendTerm (μ : Λ → ℝ) (ι : Λ →+ V) (C : ℝ) (u : V) (n : ℕ) (x : Λ) : ℝ :=
  (μ x + C * ‖n • u - ι x‖) / n

/-- **The extension of `μ` to `V`**: `inf { (μ x + C ‖n • u - ι x‖) / n : n ≥ 1, x ∈ Λ }`. -/
noncomputable def extend (μ : Λ → ℝ) (ι : Λ →+ V) (C : ℝ) (u : V) : ℝ :=
  ⨅ p : ℕ × Λ, extendTerm μ ι C u (p.1 + 1) p.2

/-- A real number bounded by `b + K / n` for every `n ≥ 1` is at most `b`. -/
theorem le_of_forall_le_add_div {a b K : ℝ} (h : ∀ n : ℕ, 0 < n → a ≤ b + K / n) : a ≤ b := by
  by_contra hab
  push Not at hab
  have hab' : 0 < a - b := sub_pos.mpr hab
  obtain ⟨n, hn⟩ := exists_nat_gt (max K 0 / (a - b))
  have hnpos : (0 : ℝ) < n := lt_of_le_of_lt (div_nonneg (le_max_right _ _) hab'.le) hn
  have h1 := h n (by exact_mod_cast hnpos)
  have h2 : K / n < a - b := by
    rw [div_lt_iff₀ hnpos]
    rw [div_lt_iff₀ hab'] at hn
    nlinarith [le_max_left K 0]
  linarith

omit [AddCommGroup Λ] in
theorem norm_nsmul_eq (n : ℕ) (w : V) : ‖n • w‖ = n * ‖w‖ := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast]

variable {μ : Λ → ℝ} {ι : Λ →+ V} {C : ℝ}

namespace IsExtendable

variable (h : IsExtendable μ ι C)
include h

omit [NormedSpace ℝ V] in
theorem map_zero : μ 0 = 0 := by
  simpa using h.nsmul 0 0

omit [NormedSpace ℝ V] in
theorem extendTerm_nonneg (u : V) {n : ℕ} (x : Λ) : 0 ≤ extendTerm μ ι C u n x :=
  div_nonneg (add_nonneg (h.symm.nonneg x) (mul_nonneg h.nonneg (norm_nonneg _))) n.cast_nonneg

omit [NormedSpace ℝ V] in
theorem bddBelow (u : V) : BddBelow (range fun p : ℕ × Λ => extendTerm μ ι C u (p.1 + 1) p.2) :=
  ⟨0, by rintro _ ⟨p, rfl⟩; exact h.extendTerm_nonneg u p.2⟩

omit [NormedSpace ℝ V] in
theorem extend_le (u : V) {n : ℕ} (hn : 0 < n) (x : Λ) :
    extend μ ι C u ≤ extendTerm μ ι C u n x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact ciInf_le (h.bddBelow u) (k, x)

omit [NormedSpace ℝ V] h in
theorem le_extend {u : V} {a : ℝ} (ha : ∀ n : ℕ, 0 < n → ∀ x, a ≤ extendTerm μ ι C u n x) :
    a ≤ extend μ ι C u :=
  le_ciInf fun _ => ha _ (Nat.succ_pos _) _

omit [NormedSpace ℝ V] in
theorem extend_nonneg (u : V) : 0 ≤ extend μ ι C u :=
  le_extend fun _ _ x => h.extendTerm_nonneg u x

omit [NormedSpace ℝ V] in
/-- `extend μ ι C u ≤ C ‖u‖`. -/
theorem extend_le_norm (u : V) : extend μ ι C u ≤ C * ‖u‖ := by
  have := h.extend_le u one_pos 0
  simpa [extendTerm, h.map_zero] using this

omit [NormedSpace ℝ V] in
/-- **The extension agrees with `μ` on `ι Λ`.** -/
theorem extend_apply (y : Λ) : extend μ ι C (ι y) = μ y := by
  apply le_antisymm
  · have := h.extend_le (ι y) one_pos y
    simpa [extendTerm] using this
  · refine le_extend fun n hn x => ?_
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    rw [extendTerm, le_div_iff₀ hnR, mul_comm, ← h.nsmul]
    calc μ (n • y) = μ (x + (n • y - x)) := by rw [add_sub_cancel]
      _ ≤ μ x + μ (n • y - x) := h.symm.add_le _ _
      _ ≤ μ x + C * ‖ι (n • y - x)‖ := by linarith [h.le_norm (n • y - x)]
      _ = μ x + C * ‖n • ι y - ι x‖ := by rw [map_sub, map_nsmul]

omit [NormedSpace ℝ V] in
theorem extend_neg (u : V) : extend μ ι C (-u) = extend μ ι C u := by
  have key : ∀ w : V, extend μ ι C (-w) ≤ extend μ ι C w := by
    intro w
    refine le_ciInf fun p => (ciInf_le (h.bddBelow (-w)) (p.1, -p.2)).trans (le_of_eq ?_)
    simp only [extendTerm, h.symm.neg, map_neg, smul_neg, sub_neg_eq_add]
    rw [← norm_neg (-((p.1 + 1) • w) + ι p.2)]
    congr 3
    abel_nf
  exact le_antisymm (key u) (by simpa using key (-u))

/-- **Subadditivity.** -/
theorem extend_add_le (u u' : V) :
    extend μ ι C (u + u') ≤ extend μ ι C u + extend μ ι C u' := by
  have key : ∀ (n : ℕ), 0 < n → ∀ (x : Λ) (m : ℕ), 0 < m → ∀ x' : Λ,
      extend μ ι C (u + u') ≤ extendTerm μ ι C u n x + extendTerm μ ι C u' m x' := by
    intro n hn x m hm x'
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    refine (h.extend_le (u + u') (Nat.mul_pos hn hm) (m • x + n • x')).trans ?_
    have heq : (n * m) • (u + u') - ι (m • x + n • x') =
        m • (n • u - ι x) + n • (m • u' - ι x') := by
      simp only [map_add, map_nsmul, smul_sub, smul_add, smul_smul, mul_comm m n]
      abel
    have hnorm : ‖(n * m) • (u + u') - ι (m • x + n • x')‖ ≤
        m * ‖n • u - ι x‖ + n * ‖m • u' - ι x'‖ := by
      rw [heq, ← norm_nsmul_eq m, ← norm_nsmul_eq n]
      exact norm_add_le _ _
    have hμ : μ (m • x + n • x') ≤ m * μ x + n * μ x' := by
      rw [← h.nsmul, ← h.nsmul]
      exact h.symm.add_le _ _
    unfold extendTerm
    calc (μ (m • x + n • x') + C * ‖(n * m) • (u + u') - ι (m • x + n • x')‖) / ((n * m : ℕ) : ℝ)
        ≤ (m * μ x + n * μ x' + C * (m * ‖n • u - ι x‖ + n * ‖m • u' - ι x'‖)) /
            ((n * m : ℕ) : ℝ) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          nlinarith [mul_le_mul_of_nonneg_left hnorm h.nonneg]
      _ = (μ x + C * ‖n • u - ι x‖) / n + (μ x' + C * ‖m • u' - ι x'‖) / m := by
          push_cast
          field_simp
          ring
  have h1 : ∀ m : ℕ, 0 < m → ∀ x' : Λ,
      extend μ ι C (u + u') - extendTerm μ ι C u' m x' ≤ extend μ ι C u := by
    intro m hm x'
    exact le_extend fun n hn x => by linarith [key n hn x m hm x']
  have h2 : extend μ ι C (u + u') - extend μ ι C u ≤ extend μ ι C u' :=
    le_extend fun m hm x' => by linarith [h1 m hm x']
  linarith

omit [NormedSpace ℝ V] in
theorem extend_zero : extend μ ι C (0 : V) = 0 :=
  le_antisymm (by simpa using h.extend_le_norm 0) (h.extend_nonneg 0)

/-- **Homogeneity under natural numbers.** -/
theorem extend_nsmul (k : ℕ) (u : V) : extend μ ι C (k • u) = k * extend μ ι C u := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [h.extend_zero]
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  apply le_antisymm
  · have : extend μ ι C (k • u) / k ≤ extend μ ι C u := by
      refine le_extend fun n hn x => ?_
      rw [div_le_iff₀ hkR]
      refine (h.extend_le (k • u) hn (k • x)).trans (le_of_eq ?_)
      have heq : n • k • u - ι (k • x) = k • (n • u - ι x) := by
        simp only [map_nsmul, smul_sub, smul_smul, mul_comm n k]
      unfold extendTerm
      rw [heq, norm_nsmul_eq, h.nsmul]
      ring
    rwa [div_le_iff₀ hkR, mul_comm] at this
  · refine le_extend fun n hn x => ?_
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 := h.extend_le u (Nat.mul_pos hn hk) x
    refine (mul_le_mul_of_nonneg_left h1 hkR.le).trans (le_of_eq ?_)
    unfold extendTerm
    rw [smul_smul]
    push_cast
    field_simp

/-- **Lipschitz bound.** `extend u ≤ extend u' + C ‖u - u'‖`. -/
theorem extend_le_extend_add (u u' : V) :
    extend μ ι C u ≤ extend μ ι C u' + C * ‖u - u'‖ := by
  have : extend μ ι C u - C * ‖u - u'‖ ≤ extend μ ι C u' := by
    refine le_extend fun n hn x => ?_
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 := h.extend_le u hn x
    have h2 : ‖n • u - ι x‖ ≤ ‖n • u' - ι x‖ + n * ‖u - u'‖ := by
      rw [← norm_nsmul_eq]
      calc ‖n • u - ι x‖ = ‖(n • u' - ι x) + n • (u - u')‖ := by
            congr 1
            simp only [smul_sub]
            abel
        _ ≤ _ := norm_add_le _ _
    have h3 : extendTerm μ ι C u n x ≤ extendTerm μ ι C u' n x + C * ‖u - u'‖ := by
      unfold extendTerm
      rw [div_add' _ _ _ hnR.ne', div_le_div_iff_of_pos_right hnR]
      nlinarith [mul_le_mul_of_nonneg_left h2 h.nonneg]
    linarith
  linarith

theorem abs_extend_sub_le (u u' : V) :
    |extend μ ι C u - extend μ ι C u'| ≤ C * ‖u - u'‖ := by
  rw [abs_sub_le_iff]
  refine ⟨by linarith [h.extend_le_extend_add u u'], ?_⟩
  have := h.extend_le_extend_add u' u
  rw [norm_sub_rev] at this
  linarith

theorem continuous_extend : Continuous (extend μ ι C) := by
  refine (LipschitzWith.of_le_add_mul (Real.toNNReal C) fun u u' => ?_).continuous
  rw [Real.coe_toNNReal _ h.nonneg, dist_eq_norm]
  exact h.extend_le_extend_add u u'

theorem extend_smul_le_of_nonneg {r : ℝ} (hr : 0 ≤ r) (u : V) :
    extend μ ι C (r • u) ≤ r * extend μ ι C u := by
  refine le_of_forall_le_add_div (K := extend μ ι C u + C * ‖u‖) fun n hn => ?_
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set k : ℕ := ⌈n * r⌉₊
  set w : V := (n : ℝ)⁻¹ • u
  have hw : n • w = u := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hnR.ne', one_smul]
  have hew : extend μ ι C w = extend μ ι C u / n := by
    rw [← hw, h.extend_nsmul, mul_div_cancel_left₀ _ hnR.ne']
  have hk1 : n * r ≤ k := Nat.le_ceil _
  have hk2 : (k : ℝ) < n * r + 1 := Nat.ceil_lt_add_one (by positivity)
  have e1 : r ≤ k / n := by
    rw [le_div_iff₀ hnR]
    linarith
  have e2 : (k : ℝ) / n ≤ r + 1 / n := by
    rw [div_le_iff₀ hnR, add_mul, one_div, inv_mul_cancel₀ hnR.ne']
    linarith
  have hdist : ‖r • u - k • w‖ ≤ ‖u‖ / n := by
    have : r • u - k • w = (r - k / n) • u := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, sub_smul, div_eq_mul_inv]
    rw [this, norm_smul, Real.norm_eq_abs]
    have habs : |r - k / n| ≤ 1 / n := by
      rw [abs_le]
      constructor <;> linarith
    calc |r - k / n| * ‖u‖ ≤ 1 / n * ‖u‖ := mul_le_mul_of_nonneg_right habs (norm_nonneg _)
      _ = ‖u‖ / n := by ring
  have hext := h.extend_le_extend_add (r • u) (k • w)
  rw [h.extend_nsmul, hew] at hext
  have hek : (k : ℝ) * (extend μ ι C u / n) ≤ (r + 1 / n) * extend μ ι C u := by
    calc (k : ℝ) * (extend μ ι C u / n) = (k / n) * extend μ ι C u := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right e2 (h.extend_nonneg u)
  have hCd : C * ‖r • u - k • w‖ ≤ C * (‖u‖ / n) := mul_le_mul_of_nonneg_left hdist h.nonneg
  calc extend μ ι C (r • u) ≤ (r + 1 / n) * extend μ ι C u + C * (‖u‖ / n) := by linarith
    _ = r * extend μ ι C u + (extend μ ι C u + C * ‖u‖) / n := by ring

theorem extend_smul_le (r : ℝ) (u : V) :
    extend μ ι C (r • u) ≤ ‖r‖ * extend μ ι C u := by
  rcases le_or_gt 0 r with hr | hr
  · rw [Real.norm_of_nonneg hr]
    exact h.extend_smul_le_of_nonneg hr u
  · rw [Real.norm_of_nonpos hr.le, ← h.extend_neg, ← neg_smul]
    exact h.extend_smul_le_of_nonneg (by linarith) u

/-- **The extension as a seminorm on `V`.** -/
noncomputable def extendSeminorm : Seminorm ℝ V :=
  Seminorm.ofSMulLE (extend μ ι C) h.extend_zero h.extend_add_le h.extend_smul_le

@[simp]
theorem extendSeminorm_apply (u : V) : h.extendSeminorm u = extend μ ι C u :=
  rfl

theorem extend_smul (r : ℝ) (u : V) : extend μ ι C (r • u) = |r| * extend μ ι C u := by
  rw [← h.extendSeminorm_apply, map_smul_eq_mul, Real.norm_eq_abs, h.extendSeminorm_apply]

omit h in
/-- **Every seminorm below `μ` on `ι Λ` and below `C ‖·‖` lies below the extension.** -/
theorem le_extend_of_le (g : Seminorm ℝ V) (hgμ : ∀ x, g (ι x) ≤ μ x)
    (hgC : ∀ u, g u ≤ C * ‖u‖) (u : V) : g u ≤ extend μ ι C u := by
  refine le_extend fun n hn x => ?_
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  unfold extendTerm
  rw [le_div_iff₀ hnR]
  have h1 : g (n • u) = n * g u := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, map_smul_eq_mul, Real.norm_natCast]
  calc g u * n = g (n • u) := by rw [h1, mul_comm]
    _ = g (ι x + (n • u - ι x)) := by rw [add_sub_cancel]
    _ ≤ g (ι x) + g (n • u - ι x) := map_add_le_add g _ _
    _ ≤ μ x + C * ‖n • u - ι x‖ := add_le_add (hgμ x) (hgC _)

/-- **With a cobounded lattice, every seminorm below `μ` on `ι Λ` lies below the
extension**, whatever its bound by the norm. -/
theorem le_extend_of_cobounded (hcob : IsCobounded ι) (g : Seminorm ℝ V)
    (hgμ : ∀ x, g (ι x) ≤ μ x) {G : ℝ} (hG : 0 ≤ G) (hgG : ∀ u, g u ≤ G * ‖u‖) (u : V) :
    g u ≤ extend μ ι C u := by
  obtain ⟨D, hD⟩ := hcob
  refine le_of_forall_le_add_div (K := (C + G) * D) fun n hn => ?_
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨x, hx⟩ := hD (n • u)
  have h1 : g (n • u) = n * g u := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, map_smul_eq_mul, Real.norm_natCast]
  have hμx : μ x ≤ n * extend μ ι C u + C * D := by
    rw [← h.extend_apply x]
    have := h.extend_add_le (n • u) (ι x - n • u)
    rw [add_sub_cancel, h.extend_nsmul] at this
    have h2 := h.extend_le_norm (ι x - n • u)
    rw [norm_sub_rev] at h2
    nlinarith [mul_le_mul_of_nonneg_left hx h.nonneg]
  have hgu : n * g u ≤ μ x + G * D := by
    rw [← h1]
    calc g (n • u) = g (ι x + (n • u - ι x)) := by rw [add_sub_cancel]
      _ ≤ g (ι x) + g (n • u - ι x) := map_add_le_add g _ _
      _ ≤ μ x + G * ‖n • u - ι x‖ := add_le_add (hgμ x) (hgG _)
      _ ≤ μ x + G * D := by nlinarith [mul_le_mul_of_nonneg_left hx hG]
  have hmain : g u * n ≤ n * extend μ ι C u + (C + G) * D := by nlinarith [hμx, hgu]
  calc g u = (g u * n) / n := by field_simp
    _ ≤ (n * extend μ ι C u + (C + G) * D) / n := div_le_div_of_nonneg_right hmain hnR.le
    _ = extend μ ι C u + (C + G) * D / n := by field_simp

/-- **The extension does not depend on the constant** when `ι Λ` is cobounded. -/
theorem extend_eq_extend (hcob : IsCobounded ι) {C' : ℝ} (h' : IsExtendable μ ι C') :
    extend μ ι C = extend μ ι C' := by
  funext u
  apply le_antisymm
  · have := h'.le_extend_of_cobounded hcob h.extendSeminorm (fun x => by simp [h.extend_apply])
      (G := C) h.nonneg (fun w => by simpa using h.extend_le_norm w) u
    simpa using this
  · have := h.le_extend_of_cobounded hcob h'.extendSeminorm (fun x => by simp [h'.extend_apply])
      (G := C') h'.nonneg (fun w => by simpa using h'.extend_le_norm w) u
    simpa using this

end IsExtendable

/-- `Λ` is generated by a finite family whose coefficients are bounded by the norm in `V`: every
`x` is `∑ i, n i • b i` with `∑ i, |n i| ≤ K ‖ι x‖`. A basis of a lattice which is a basis of `V`
has this property. -/
def HasBoundedCoordinates (ι : Λ →+ V) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (b : I → Λ) (K : ℝ), ∀ x : Λ,
    ∃ n : I → ℤ, x = ∑ i, n i • b i ∧ ∑ i, (|n i| : ℝ) ≤ K * ‖ι x‖

omit [NormedSpace ℝ V] in
/-- A symmetric subadditive function homogeneous under natural numbers is bounded by
`max K 0 * ∑ i, μ (b i)` times the norm, for a family `b` with coordinates bounded by `K`. -/
theorem le_mul_norm_of_coordinates (hμ : IsSymmSubadditive μ)
    (hn : ∀ (n : ℕ) (x : Λ), μ (n • x) = n * μ x) {I : Type} [Fintype I] (b : I → Λ) {K : ℝ}
    (hK : ∀ x : Λ, ∃ n : I → ℤ, x = ∑ i, n i • b i ∧ ∑ i, (|n i| : ℝ) ≤ K * ‖ι x‖) (x : Λ) :
    μ x ≤ max K 0 * (∑ i, μ (b i)) * ‖ι x‖ := by
  set M : ℝ := ∑ i, μ (b i)
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ => hμ.nonneg _
  have hzero : μ 0 = 0 := by simpa using hn 0 0
  have hz : ∀ (k : ℤ) (y : Λ), μ (k • y) = |k| * μ y := by
    intro k y
    rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
    · simp [natCast_zsmul, hn]
    · rw [neg_smul, hμ.neg, natCast_zsmul, hn]
      simp
  obtain ⟨n, rfl, hnK⟩ := hK x
  calc μ (∑ i, n i • b i) ≤ ∑ i, μ (n i • b i) :=
        Finset.le_sum_of_subadditive μ hzero.le hμ.add_le _ _
    _ = ∑ i, (|n i| : ℝ) * μ (b i) := by simp only [hz, Int.cast_abs]
    _ ≤ ∑ i, (|n i| : ℝ) * M := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => hμ.nonneg (b j))
          (Finset.mem_univ i)) (by positivity)
    _ = (∑ i, (|n i| : ℝ)) * M := by rw [Finset.sum_mul]
    _ ≤ (max K 0 * ‖ι (∑ i, n i • b i)‖) * M := by
        refine mul_le_mul_of_nonneg_right (hnK.trans ?_) hM
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    _ = max K 0 * M * ‖ι (∑ i, n i • b i)‖ := by ring

omit [NormedSpace ℝ V] in
/-- A symmetric subadditive function homogeneous under natural numbers is bounded by a multiple
of the norm on a lattice with bounded coordinates. -/
theorem exists_le_mul_norm (hμ : IsSymmSubadditive μ) (hn : ∀ (n : ℕ) (x : Λ), μ (n • x) = n * μ x)
    (hι : HasBoundedCoordinates ι) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, μ x ≤ C * ‖ι x‖ := by
  obtain ⟨I, _, b, K, hK⟩ := hι
  exact ⟨max K 0 * ∑ i, μ (b i),
    mul_nonneg (le_max_right _ _) (Finset.sum_nonneg fun i _ => hμ.nonneg _),
    le_mul_norm_of_coordinates hμ hn b hK⟩

omit [NormedSpace ℝ V] in
/-- A lattice with bounded coordinates is countable. -/
theorem HasBoundedCoordinates.countable (hι : HasBoundedCoordinates ι) : Countable Λ := by
  obtain ⟨I, _, b, K, hK⟩ := hι
  refine Function.Surjective.countable (f := fun n : I → ℤ => ∑ i, n i • b i) fun x => ?_
  obtain ⟨n, hn, -⟩ := hK x
  exact ⟨n, hn.symm⟩

/-- The least constant `C ≥ 0` with `μ x ≤ C ‖ι x‖` for all `x`. -/
noncomputable def extendConst (μ : Λ → ℝ) (ι : Λ →+ V) : ℝ :=
  sInf {C : ℝ | 0 ≤ C ∧ ∀ x, μ x ≤ C * ‖ι x‖}

omit [NormedSpace ℝ V] in
theorem extendConst_spec (hex : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, μ x ≤ C * ‖ι x‖) :
    0 ≤ extendConst μ ι ∧ ∀ x, μ x ≤ extendConst μ ι * ‖ι x‖ := by
  have hne : {C : ℝ | 0 ≤ C ∧ ∀ x, μ x ≤ C * ‖ι x‖}.Nonempty := hex
  refine ⟨le_csInf hne fun C hC => hC.1, fun x => ?_⟩
  by_cases hx : ‖ι x‖ = 0
  · obtain ⟨C, -, hC⟩ := hex
    simpa [hx] using hC x
  · have hpos : 0 < ‖ι x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)
    rw [← div_le_iff₀ hpos]
    exact le_csInf hne fun C hC => (div_le_iff₀ hpos).mpr (hC.2 x)

/-- The extension with the least constant. -/
noncomputable def stableExtend (μ : Λ → ℝ) (ι : Λ →+ V) : V → ℝ :=
  extend μ ι (extendConst μ ι)

omit [NormedSpace ℝ V] in
theorem isExtendable_extendConst (hμ : IsSymmSubadditive μ)
    (hn : ∀ (n : ℕ) (x : Λ), μ (n • x) = n * μ x) (hι : HasBoundedCoordinates ι) :
    IsExtendable μ ι (extendConst μ ι) :=
  have h := extendConst_spec (exists_le_mul_norm hμ hn hι)
  ⟨hμ, hn, h.2, h.1⟩

omit [NormedSpace ℝ V] in
/-- Scaling `μ` by `a ≥ 0` and the constant by `a` scales the extension. -/
theorem extend_const_mul {a : ℝ} (ha : 0 ≤ a) (C : ℝ) (u : V) :
    extend (fun y => a * μ y) ι (a * C) u = a * extend μ ι C u := by
  simp only [extend, extendTerm, Real.mul_iInf_of_nonneg ha]
  congr 1
  funext p
  ring

omit [NormedSpace ℝ V] in
/-- Scaling `μ` by `a > 0` scales the least constant. -/
theorem extendConst_const_mul {a : ℝ} (ha : 0 < a) :
    extendConst (fun y => a * μ y) ι = a * extendConst μ ι := by
  have hset : {C : ℝ | 0 ≤ C ∧ ∀ x, a * μ x ≤ C * ‖ι x‖} =
      a • {C : ℝ | 0 ≤ C ∧ ∀ x, μ x ≤ C * ‖ι x‖} := by
    ext C
    simp only [Set.mem_smul_set, Set.mem_ofPred_eq, smul_eq_mul]
    constructor
    · rintro ⟨hC, h⟩
      refine ⟨C / a, ⟨div_nonneg hC ha.le, fun x => ?_⟩, mul_div_cancel₀ C ha.ne'⟩
      rw [div_mul_eq_mul_div, le_div_iff₀ ha, mul_comm]
      exact h x
    · rintro ⟨D, ⟨hD, h⟩, rfl⟩
      refine ⟨mul_nonneg ha.le hD, fun x => ?_⟩
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (h x) ha.le
  rw [extendConst, hset, Real.sInf_smul_of_nonneg ha.le, smul_eq_mul, extendConst]

omit [NormedSpace ℝ V] in
/-- Scaling `μ` by `a > 0` scales its extension with the least constant. -/
theorem stableExtend_const_mul {a : ℝ} (ha : 0 < a) (u : V) :
    stableExtend (fun y => a * μ y) ι u = a * stableExtend μ ι u := by
  rw [stableExtend, extendConst_const_mul ha, extend_const_mul ha.le, stableExtend]

end StableNorm
