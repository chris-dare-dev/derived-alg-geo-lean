/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.MassHom.JordanHolder
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.MassHom.Stable
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Mass.Equality
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Metric.Distance.Separation
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Weak.Foundation.Slicing.IntrinsicPhaseBounds

/-!
# Stable factors

Every object `E` of a category with a stability condition `σ` has stable factors: the
Jordan–Hölder factors of its Harder–Narasimhan factors. Their classes add up to the class of `E`
and the norms of their charges add up to the mass `m_σ(E)`. If `E` is nonzero and not stable,
there are at least two of them.

## Main statements

* `Slicing.semistable_of_forall_factor_mem`: an object whose HN factors all lie in `P(φ)` lies
  in `P(φ)`.
* `exists_list_of_extensionClosure`: an iterated extension of stable objects of phase `φ` has a
  list of them as factors.
* `exists_stableFactors`: the stable factors of any object.
* `exists_stableFactors_of_not_isStableAt`: a nonzero object which is not stable has at least two
  stable factors.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Triangulated

namespace CategoryTheory.Triangulated

noncomputable section

universe w u u'

variable {C : Type u} [Category.{w} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
variable {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ}

/-- An object all of whose HN factors lie in `P(φ)` lies in `P(φ)`. Zero factors may have any
recorded phase. -/
theorem Slicing.semistable_of_forall_factor_mem (s : Slicing C) {E : C} {φ : ℝ}
    (F : HNFiltration C s.P E) (hall : ∀ i : Fin F.n, s.P φ (F.factor i)) : s.P φ E := by
  have hchain : ∀ k (hk : k ≤ F.n), s.P φ (F.chain.obj' k (by omega)) := by
    intro k hk
    induction k with
    | zero => exact s.zero_mem_of_isZero C φ _ F.base_isZero
    | succ k ih =>
        have hkn : k < F.n := by omega
        let T := F.triangle ⟨k, hkn⟩
        have h₁ : s.P φ T.obj₁ :=
          (s.P φ).prop_of_iso
            (Classical.choice (F.triangle_obj₁ ⟨k, hkn⟩)).symm (ih (by omega))
        have h₃ : s.P φ T.obj₃ := hall ⟨k, hkn⟩
        have h₂ : s.P φ T.obj₂ :=
          s.semistable_of_triangle C φ h₁ h₃ (F.triangle_dist ⟨k, hkn⟩)
        exact (s.P φ).prop_of_iso
          (Classical.choice (F.triangle_obj₂ ⟨k, hkn⟩)) h₂
  exact (s.P φ).prop_of_iso (Classical.choice F.top_iso) (hchain F.n le_rfl)

namespace StabilityCondition.WithClassMap

variable [IsTriangulated C]

omit [IsTriangulated C] in
/-- An iterated extension of stable objects of phase `φ` has a finite list of them as factors:
their classes add up to its class. -/
theorem exists_list_of_extensionClosure (σ : StabilityCondition.WithClassMap C v) {φ : ℝ}
    {X : C} (h : ExtensionClosure (σ.slicing.IsStableAt φ) X) :
    ∃ l : List C, (∀ T ∈ l, σ.slicing.IsStableAt φ T) ∧
      (l.map (classOf C v)).sum = classOf C v X := by
  induction h with
  | zero hE => exact ⟨[], by simp, by simp [classOf_isZero C v hE]⟩
  | mem hP => exact ⟨[_], by simpa using hP, by simp⟩
  | ext hT _ _ ihX ihY =>
    obtain ⟨lX, hlX, hX⟩ := ihX
    obtain ⟨lY, hlY, hY⟩ := ihY
    refine ⟨lX ++ lY, fun T hT' => ?_, ?_⟩
    · rcases List.mem_append.1 hT' with h | h
      · exact hlX T h
      · exact hlY T h
    · rw [List.map_append, List.sum_append, hX, hY]
      exact (classOf_triangle C v _ hT).symm

omit [IsTriangulated C] in
/-- Charges of objects of phase `φ` lie on one ray, so the norm of the sum of their classes is
the sum of the norms of their charges. -/
theorem norm_Z_sum_eq_sum_norm (σ : StabilityCondition.WithClassMap C v) {φ : ℝ} (l : List C)
    (hl : ∀ T ∈ l, σ.slicing.IsStableAt φ T) :
    ‖σ.Z (l.map (classOf C v)).sum‖ = (l.map fun T => ‖σ.charge T‖).sum := by
  have hray : σ.Z (l.map (classOf C v)).sum =
      ((l.map fun T => ‖σ.charge T‖).sum : ℂ) *
        Complex.exp ((Real.pi * φ : ℝ) * Complex.I) := by
    induction l with
    | nil => simp
    | cons T l ih =>
      have hT := hl T (List.mem_cons_self ..)
      simp only [List.map_cons, List.sum_cons, map_add, Complex.ofReal_add, add_mul]
      rw [ih fun T' h => hl T' (List.mem_cons_of_mem _ h)]
      congr 1
      exact charge_eq_norm_mul_exp σ hT.1 hT.2.1
  rw [hray, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (List.sum_nonneg fun x hx => by
      obtain ⟨T, -, rfl⟩ := List.mem_map.1 hx; exact norm_nonneg _)]

/-- **Jordan–Hölder factors of a semistable object.** A semistable object `X` of phase `φ` has a
list of stable factors of phase `φ`: their classes add up to that of `X` and the norms of their
charges to `‖Z(X)‖`. If `X` is nonzero the list is nonempty. -/
theorem exists_stableFactors_of_mem_P (σ : StabilityCondition.WithClassMap C v) {φ : ℝ} {X : C}
    (hX : σ.slicing.P φ X) :
    ∃ l : List C, (∀ T ∈ l, σ.slicing.IsStableAt φ T) ∧
      (l.map (classOf C v)).sum = classOf C v X ∧
      (l.map fun T => ‖σ.charge T‖).sum = ‖σ.charge X‖ ∧ (¬IsZero X → l ≠ []) := by
  have hJH := Slicing.IsLocallyFinite.hasJordanHolderFiltrations C σ.locallyFinite
  obtain ⟨l, hl, hsum⟩ := σ.exists_list_of_extensionClosure (hJH φ X hX)
  refine ⟨l, hl, hsum, ?_, fun hX0 hnil => ?_⟩
  · rw [← norm_Z_sum_eq_sum_norm σ l hl, hsum]
  · subst hnil
    have hpos := WeakStabilityCondition.StabilityCondition.Deformation.charge_norm_pos C σ hX hX0
    simp only [List.map_nil, List.sum_nil] at hsum
    rw [PreStabilityCondition.WithClassMap.charge_def, ← hsum, map_zero, norm_zero] at hpos
    exact lt_irrefl _ hpos

/-- **The stable factors of an object.** Every object `E` has a list of stable objects, each with
its phase, whose classes add up to the class of `E` and whose charges have norms adding up to
the mass `m_σ(E)`. Moreover, if `E` is nonzero and not semistable, or semistable and not stable,
the list has at least two entries. -/
theorem exists_stableFactors_of_not_isStableAt (σ : StabilityCondition.WithClassMap C v) {E : C}
    (hE : ¬IsZero E) (hns : ∀ ψ, ¬σ.slicing.IsStableAt ψ E) :
    ∃ l : List (ℝ × C), 2 ≤ l.length ∧ (∀ p ∈ l, σ.slicing.IsStableAt p.1 p.2) ∧
      (l.map fun p => classOf C v p.2).sum = classOf C v E ∧
      (l.map fun p => ‖σ.charge p.2‖).sum = (stabilityMass σ E).toReal := by
  by_cases hss : ∃ φ, σ.slicing.P φ E
  · -- Semistable and not stable: a nontrivial extension inside `P(φ)`.
    obtain ⟨φ, hφ⟩ := hss
    have h := hns φ
    simp only [Slicing.IsStableAt, not_and, not_forall] at h
    obtain ⟨X, Y, hX, hY, f, g, k, hT, hXY⟩ := h hφ hE
    push Not at hXY
    obtain ⟨hX0, hY0⟩ := hXY
    obtain ⟨lX, hlX, hsX, hnX, hneX⟩ := σ.exists_stableFactors_of_mem_P hX
    obtain ⟨lY, hlY, hsY, hnY, hneY⟩ := σ.exists_stableFactors_of_mem_P hY
    refine ⟨(lX ++ lY).map fun T => (φ, T), ?_, ?_, ?_, ?_⟩
    · rw [List.length_map, List.length_append]
      have := List.length_pos_iff.2 (hneX hX0)
      have := List.length_pos_iff.2 (hneY hY0)
      omega
    · intro p hp
      obtain ⟨T, hT', rfl⟩ := List.mem_map.1 hp
      rcases List.mem_append.1 hT' with h | h
      · exact hlX T h
      · exact hlY T h
    · rw [List.map_map, List.map_append, List.sum_append]
      change (lX.map (classOf C v)).sum + (lY.map (classOf C v)).sum = _
      rw [hsX, hsY]
      exact (classOf_triangle C v _ hT).symm
    · have hl : ∀ T ∈ lX ++ lY, σ.slicing.IsStableAt φ T := fun T hT' => by
        rcases List.mem_append.1 hT' with h | h
        · exact hlX T h
        · exact hlY T h
      rw [List.map_map, stabilityMass_toReal_eq_norm_charge σ hφ]
      change ((lX ++ lY).map fun T => ‖σ.charge T‖).sum = _
      rw [← norm_Z_sum_eq_sum_norm σ (lX ++ lY) hl, List.map_append, List.sum_append, hsX, hsY]
      have := (classOf_triangle C v _ hT).symm
      simp only [Triangle.mk_obj₁, Triangle.mk_obj₂, Triangle.mk_obj₃] at this
      rw [this]
  · -- Not semistable: the HN factors, each split into its stable factors.
    push Not at hss
    obtain ⟨F⟩ := σ.slicing.hn_exists E
    choose lf hlf hsf hnf hnef using fun j : Fin F.n =>
      σ.exists_stableFactors_of_mem_P (F.semistable j)
    let l : List (ℝ × C) := (List.ofFn fun j => (lf j).map fun T => (F.φ j, T)).flatten
    have hlen : l.length = ∑ j, (lf j).length := by
      simp [l, List.length_flatten, List.sum_ofFn]
    refine ⟨l, ?_, ?_, ?_, ?_⟩
    · by_contra hlt
      push Not at hlt
      -- At most one factor is nonzero; then `E` would be semistable.
      have hone : ∀ i j, ¬IsZero (F.factor i) → ¬IsZero (F.factor j) → i = j := by
        intro i j hi hj
        by_contra hij
        have h1 := List.length_pos_iff.2 (hnef i hi)
        have h2 := List.length_pos_iff.2 (hnef j hj)
        have : (lf i).length + (lf j).length ≤ ∑ k, (lf k).length := by
          rw [← Finset.sum_pair (f := fun k => (lf k).length) hij]
          exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        omega
      by_cases hex : ∃ j, ¬IsZero (F.factor j)
      · obtain ⟨j, hj⟩ := hex
        refine hss (F.φ j) (σ.slicing.semistable_of_forall_factor_mem F fun i => ?_)
        by_cases hi : IsZero (F.factor i)
        · exact σ.slicing.zero_mem_of_isZero C _ _ hi
        · rw [hone i j hi hj]; exact F.semistable j
      · push Not at hex
        exact hss 0 (σ.slicing.semistable_of_forall_factor_mem F fun i =>
          σ.slicing.zero_mem_of_isZero C _ _ (hex i))
    · intro p hp
      obtain ⟨_, hl', hp'⟩ := List.mem_flatten.1 hp
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hl'
      obtain ⟨T, hT, rfl⟩ := List.mem_map.1 hp'
      exact hlf j T hT
    · simp only [l, List.map_flatten, List.sum_flatten, List.map_ofFn, List.sum_ofFn,
        Function.comp_def, List.map_map]
      rw [classOf_postnikovTower_eq_sum C v F.toPostnikovTower]
      exact Finset.sum_congr rfl fun j _ => hsf j
    · simp only [l, List.map_flatten, List.sum_flatten, List.map_ofFn, List.sum_ofFn,
        Function.comp_def, List.map_map]
      rw [stabilityMass_toReal_eq_sum σ F]
      exact Finset.sum_congr rfl fun j _ => hnf j

/-- **The stable factors of an object.** Every object `E` has a list of stable objects, each with
its phase, whose classes add up to the class of `E` and whose charges have norms adding up to the
mass `m_σ(E)`. -/
theorem exists_stableFactors (σ : StabilityCondition.WithClassMap C v) (E : C) :
    ∃ l : List (ℝ × C), (∀ p ∈ l, σ.slicing.IsStableAt p.1 p.2) ∧
      (l.map fun p => classOf C v p.2).sum = classOf C v E ∧
      (l.map fun p => ‖σ.charge p.2‖).sum = (stabilityMass σ E).toReal := by
  by_cases hE : IsZero E
  · refine ⟨[], by simp, ?_, ?_⟩
    · simp [classOf_isZero C v hE]
    · simp [(stabilityMass_eq_zero_iff σ E).2 hE]
  by_cases hst : ∃ ψ, σ.slicing.IsStableAt ψ E
  · obtain ⟨ψ, hψ⟩ := hst
    refine ⟨[(ψ, E)], by simpa using hψ, by simp, ?_⟩
    simp [stabilityMass_toReal_eq_norm_charge σ hψ.1]
  · push Not at hst
    obtain ⟨l, -, hl⟩ := σ.exists_stableFactors_of_not_isStableAt hE hst
    exact ⟨l, hl⟩

end StabilityCondition.WithClassMap

end

end CategoryTheory.Triangulated
