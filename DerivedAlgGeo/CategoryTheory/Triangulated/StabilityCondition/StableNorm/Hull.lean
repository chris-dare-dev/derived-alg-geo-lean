/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import DerivedAlgGeo.Analysis.Seminorm.Sphere
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Compactification.StableFactors
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.StableNorm.Norm
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# The unit ball of the stable norm

Let `σ` be a stability condition with a surjective class map `v : K₀ C →+ Λ`, `ι : Λ →+ V` a
map into a real normed space with bounded co-ordinates and cobounded image, and `A ⊆ Λ` a set of
classes which contains the class of every stable object and on which `μ̄_σ(w) = ‖Z w‖` (for
instance the classes of the nonzero semistable objects). Write `p_w = ι w / ‖Z w‖`.

* Every object has stable factors whose classes add up to its class and whose charges have norms
  adding up to its mass. Hence a seminorm `q` on `V` with `q (ι w) ≤ ‖Z w‖` on the classes of
  stable objects lies below the stable norm `ν` of `σ` (`le_stableNorm_of_forall_isStableAt`):
  `ν` is the largest seminorm bounded by `‖Z‖` on `A` (`isGreatest_stableNorm`).
* The closed unit ball of `ν` is the closed convex hull of the points `p_w`, `w ∈ A`
  (`setOf_stableNorm_le_one_eq_closedConvexHull`); for the semistable classes this is
  `setOf_stableNorm_le_one_eq_closedConvexHull_semistableClasses`.
* On a finite-dimensional `V`, `ν(u)` is the infimum of `∑ aᵢ ‖Z wᵢ‖` over the expressions
  `u = ∑ aᵢ ι wᵢ` with `aᵢ ≥ 0` and `wᵢ ∈ A` (`stableNorm_eq_sInf_costs`).
* The stability seminorm `‖U‖_σ` of a charge `U` is the operator norm of its real-linear
  extension for `ν` (`stabilitySeminorm_eq_iSup_stableNorm_le_one`).
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Set
open scoped ENNReal

namespace CategoryTheory.Triangulated.StabilityCondition.WithClassMap

noncomputable section

universe w u u' u''

variable {C : Type u} [Category.{w} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
variable {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ}
variable {V : Type u''} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ### Bounds from the stable factors -/

/-- A subadditive function bounded by `c ‖Z‖` on the classes of stable objects is bounded by
`c` times the mass. -/
theorem le_mul_mass_of_forall_isStableAt (σ : StabilityCondition.WithClassMap C v) {g : Λ → ℝ}
    {c : ℝ} (h0 : g 0 ≤ 0) (hadd : ∀ x y, g (x + y) ≤ g x + g y)
    (hst : ∀ ψ T, σ.slicing.IsStableAt ψ T → g (classOf C v T) ≤ c * ‖σ.charge T‖) (E : C) :
    g (classOf C v E) ≤ c * (stabilityMass σ E).toReal := by
  obtain ⟨l, hl, hcl, hm⟩ := σ.exists_stableFactors E
  rw [← hcl, ← hm]
  clear hcl hm
  induction l with
  | nil => simpa using h0
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons, mul_add]
    exact (hadd _ _).trans (add_le_add (hst p.1 p.2 (hl p List.mem_cons_self))
      (ih fun q hq => hl q (List.mem_cons_of_mem _ hq)))

/-- A subadditive function, homogeneous under natural numbers and bounded by `‖Z‖` on the
classes of stable objects, is bounded by the stable norm `μ̄_σ` on `Λ`. -/
theorem le_stableNormLattice_of_forall_isStableAt (σ : StabilityCondition.WithClassMap C v)
    (hv : Function.Surjective v) {g : Λ → ℝ} (h0 : g 0 ≤ 0)
    (hadd : ∀ x y, g (x + y) ≤ g x + g y) (hn : ∀ (n : ℕ) x, g (n • x) = n * g x)
    (hst : ∀ ψ T, σ.slicing.IsStableAt ψ T → g (classOf C v T) ≤ ‖σ.charge T‖) (x : Λ) :
    g x ≤ σ.stableNormLattice x := by
  show g x ≤ StableNorm.stableNorm σ.classMass x
  refine StableNorm.le_stableNorm_of_nsmul_le fun n _ => ?_
  rw [← hn]
  refine le_classMass σ hv fun E hE => ?_
  rw [← hE]
  simpa using σ.le_mul_mass_of_forall_isStableAt (c := 1) h0 hadd (by simpa using hst) E

/-- **The stable norm is the largest seminorm below `μ̄_σ` on `ι Λ`.** -/
theorem le_stableNorm_of_le_stableNormLattice (σ : StabilityCondition.WithClassMap C v)
    (hv : Function.Surjective v) {ι : Λ →+ V} (hι : StableNorm.HasBoundedCoordinates ι)
    (hcob : StableNorm.IsCobounded ι) (q : Seminorm ℝ V)
    (hq : ∀ x, q (ι x) ≤ σ.stableNormLattice x) {G : ℝ} (hG : 0 ≤ G)
    (hqG : ∀ u, q u ≤ G * ‖u‖) (u : V) : q u ≤ σ.stableNorm ι u := by
  have := (σ.isExtendable_stableNormLattice hv hι).le_extend_of_cobounded hcob q hq hG hqG u
  simpa [stableNorm, StableNorm.stableExtend] using this

/-- **A seminorm bounded by the charge on stable classes lies below the stable norm.** -/
theorem le_stableNorm_of_forall_isStableAt (σ : StabilityCondition.WithClassMap C v)
    (hv : Function.Surjective v) {ι : Λ →+ V} (hι : StableNorm.HasBoundedCoordinates ι)
    (hcob : StableNorm.IsCobounded ι) (q : Seminorm ℝ V)
    (hq : ∀ ψ T, σ.slicing.IsStableAt ψ T → q (ι (classOf C v T)) ≤ ‖σ.charge T‖) {G : ℝ}
    (hG : 0 ≤ G) (hqG : ∀ u, q u ≤ G * ‖u‖) (u : V) : q u ≤ σ.stableNorm ι u := by
  refine σ.le_stableNorm_of_le_stableNormLattice hv hι hcob q (fun x => ?_) hG hqG u
  refine σ.le_stableNormLattice_of_forall_isStableAt hv (g := fun x => q (ι x)) (by simp)
    (fun x y => by simpa using map_add_le_add q (ι x) (ι y)) (fun n x => ?_) hq x
  simp only [map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, map_smul_eq_mul, Real.norm_natCast]

/-! ### The unit ball -/

/-- The points `ι w / ‖Z w‖` of a set `A` of classes. -/
def unitClasses (σ : StabilityCondition.WithClassMap C v) (ι : Λ →+ V) (A : Set Λ) : Set V :=
  (fun w => ‖σ.Z w‖⁻¹ • ι w) '' A

theorem setOf_stableNorm_le_one_eq_closedBall (σ : StabilityCondition.WithClassMap C v)
    (hv : Function.Surjective v) {ι : Λ →+ V} (hι : StableNorm.HasBoundedCoordinates ι) :
    {u | σ.stableNorm ι u ≤ 1} = (σ.stableNormSeminorm hv hι).closedBall 0 1 := by
  ext u
  simp [Seminorm.mem_closedBall]

theorem convex_setOf_stableNorm_le_one (σ : StabilityCondition.WithClassMap C v)
    (hv : Function.Surjective v) {ι : Λ →+ V} (hι : StableNorm.HasBoundedCoordinates ι) :
    Convex ℝ {u | σ.stableNorm ι u ≤ 1} := by
  rw [σ.setOf_stableNorm_le_one_eq_closedBall hv hι]
  exact Seminorm.convex_closedBall _ _ _

theorem isClosed_setOf_stableNorm_le_one (σ : StabilityCondition.WithClassMap C v)
    (hv : Function.Surjective v) {ι : Λ →+ V} (hι : StableNorm.HasBoundedCoordinates ι) :
    IsClosed {u | σ.stableNorm ι u ≤ 1} :=
  isClosed_le (σ.continuous_stableNorm hv hι) continuous_const

theorem unitClasses_subset (σ : StabilityCondition.WithClassMap C v)
    (hv : Function.Surjective v) {ι : Λ →+ V} (hι : StableNorm.HasBoundedCoordinates ι)
    {A : Set Λ} (heq : ∀ w ∈ A, σ.stableNormLattice w = ‖σ.Z w‖) :
    σ.unitClasses ι A ⊆ {u | σ.stableNorm ι u ≤ 1} := by
  rintro _ ⟨w, hw, rfl⟩
  show σ.stableNorm ι (‖σ.Z w‖⁻¹ • ι w) ≤ 1
  rw [← σ.stableNormSeminorm_apply hv hι, map_smul_eq_mul, σ.stableNormSeminorm_apply,
    σ.stableNorm_apply hv hι, heq w hw, norm_inv, norm_norm]
  exact inv_mul_le_one_of_le₀ le_rfl (norm_nonneg _)

/-- **The unit ball of the stable norm is the closed convex hull of the points `ι w / ‖Z w‖`**,
for any set `A` of classes containing the class of every stable object, on which
`μ̄_σ(w) = ‖Z w‖`, provided some object is stable. -/
theorem setOf_stableNorm_le_one_eq_closedConvexHull (σ : StabilityCondition.WithClassMap C v)
    (hv : Function.Surjective v) {ι : Λ →+ V} (hι : StableNorm.HasBoundedCoordinates ι)
    (hcob : StableNorm.IsCobounded ι) {A : Set Λ}
    (hA : ∀ ψ T, σ.slicing.IsStableAt ψ T → classOf C v T ∈ A)
    (heq : ∀ w ∈ A, σ.stableNormLattice w = ‖σ.Z w‖)
    (hne : ∃ ψ T, σ.slicing.IsStableAt ψ T) :
    {u | σ.stableNorm ι u ≤ 1} = closedConvexHull ℝ (σ.unitClasses ι A) := by
  refine le_antisymm (fun u hu => ?_) (closedConvexHull_min (σ.unitClasses_subset hv hι heq)
    (σ.convex_setOf_stableNorm_le_one hv hι) (σ.isClosed_setOf_stableNorm_le_one hv hι))
  by_contra hnot
  obtain ⟨f, s, hfs, hsu⟩ :=
    geometric_hahn_banach_closed_point convex_closedConvexHull isClosed_closedConvexHull hnot
  have hstab : ∀ ψ T, σ.slicing.IsStableAt ψ T →
      f (ι (classOf C v T)) ≤ s * ‖σ.charge T‖ := by
    intro ψ T hT
    have hZ : 0 < ‖σ.charge T‖ :=
      WeakStabilityCondition.StabilityCondition.Deformation.charge_norm_pos C σ hT.1 hT.2.1
    have := hfs _ (subset_closedConvexHull ⟨_, hA ψ T hT, rfl⟩)
    rw [map_smul, smul_eq_mul, ← PreStabilityCondition.WithClassMap.charge_def,
      inv_mul_lt_iff₀ hZ, mul_comm] at this
    exact this.le
  have hfl : ∀ E : C, f (ι (classOf C v E)) ≤ s * (stabilityMass σ E).toReal :=
    σ.le_mul_mass_of_forall_isStableAt (g := fun x => f (ι x)) (by simp)
      (fun x y => by simp) hstab
  -- `s` is positive: test the bound on a stable object and on its shift.
  have hs : 0 < s := by
    obtain ⟨ψ, T, hT⟩ := hne
    by_contra hs
    push Not at hs
    have hZ : 0 < ‖σ.charge T‖ :=
      WeakStabilityCondition.StabilityCondition.Deformation.charge_norm_pos C σ hT.1 hT.2.1
    have h1 := hfl T
    have h2 := hfl (T⟦(1 : ℤ)⟧)
    rw [classOf_shift_one, map_neg, map_neg] at h2
    have hm1 : 0 ≤ (stabilityMass σ T).toReal := ENNReal.toReal_nonneg
    have hm2 : 0 ≤ (stabilityMass σ (T⟦(1 : ℤ)⟧)).toReal := ENNReal.toReal_nonneg
    have := hfs _ (subset_closedConvexHull ⟨_, hA ψ T hT, rfl⟩)
    rw [map_smul, smul_eq_mul, ← PreStabilityCondition.WithClassMap.charge_def,
      inv_mul_lt_iff₀ hZ] at this
    nlinarith
  -- `x ↦ s⁻¹ f (ι x)` lies below `μ̄_σ`.
  have hg : ∀ x, s⁻¹ * f (ι x) ≤ σ.stableNormLattice x :=
    σ.le_stableNormLattice_of_forall_isStableAt hv (g := fun x => s⁻¹ * f (ι x)) (by simp)
      (fun x y => by simp [mul_add]) (fun n x => by
        simp only [map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, map_smul, smul_eq_mul]; ring)
      (fun ψ T hT => by
        rw [inv_mul_le_iff₀ hs]; exact hstab ψ T hT)
  let q : Seminorm ℝ V := s⁻¹.toNNReal • (normSeminorm ℝ ℝ).comp f.toLinearMap
  have hq : ∀ w, q w = s⁻¹ * |f w| := fun w => by
    simp [q, NNReal.smul_def, Real.coe_toNNReal _ (inv_nonneg.2 hs.le), Real.norm_eq_abs]
  have hqΛ : ∀ x, q (ι x) ≤ σ.stableNormLattice x := fun x => by
    rw [hq, abs_eq_max_neg, mul_max_of_nonneg _ _ (inv_nonneg.2 hs.le)]
    refine max_le (hg x) ?_
    have := hg (-x)
    rw [map_neg, map_neg, σ.stableNormLattice_neg hv] at this
    linarith
  have hle := σ.le_stableNorm_of_le_stableNormLattice hv hι hcob q hqΛ
    (mul_nonneg (inv_nonneg.2 hs.le) (norm_nonneg f)) (fun w => by
      rw [hq, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using f.le_opNorm w)
        (inv_nonneg.2 hs.le)) u
  rw [hq] at hle
  have : |f u| ≤ s := by
    have := mul_le_mul_of_nonneg_left (hle.trans hu) hs.le
    rwa [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul, mul_one] at this
  linarith [le_abs_self (f u)]

/-- **The unit ball of the stable norm is the closed convex hull of the points `ι w / ‖Z w‖` over
the classes `w` of the nonzero semistable objects**, provided some object is stable. -/
theorem setOf_stableNorm_le_one_eq_closedConvexHull_semistableClasses
    (σ : StabilityCondition.WithClassMap C v) (hv : Function.Surjective v) {ι : Λ →+ V}
    (hι : StableNorm.HasBoundedCoordinates ι) (hcob : StableNorm.IsCobounded ι)
    (hne : ∃ ψ T, σ.slicing.IsStableAt ψ T) :
    {u | σ.stableNorm ι u ≤ 1} = closedConvexHull ℝ (σ.unitClasses ι σ.semistableClasses) :=
  σ.setOf_stableNorm_le_one_eq_closedConvexHull hv hι hcob
    (fun _ _ hT => class_mem_semistableClasses σ hT.1 hT.2.1)
    (fun _ hw => σ.stableNormLattice_eq_norm_Z_of_mem_semistableClasses hv hw) hne

/-! ### The stable norm as a largest seminorm and as an infimum -/

/-- **The stable norm is the largest seminorm bounded by the charge on a set of classes** which
contains the class of every stable object and on which `μ̄_σ(w) = ‖Z w‖`. -/
theorem isGreatest_stableNorm [FiniteDimensional ℝ V] (σ : StabilityCondition.WithClassMap C v)
    (hv : Function.Surjective v) {ι : Λ →+ V} (hι : StableNorm.HasBoundedCoordinates ι)
    (hcob : StableNorm.IsCobounded ι) {A : Set Λ}
    (hA : ∀ ψ T, σ.slicing.IsStableAt ψ T → classOf C v T ∈ A)
    (heq : ∀ w ∈ A, σ.stableNormLattice w = ‖σ.Z w‖) :
    IsGreatest {q : Seminorm ℝ V | ∀ w ∈ A, q (ι w) ≤ ‖σ.Z w‖} (σ.stableNormSeminorm hv hι) := by
  refine ⟨fun w hw => ?_, fun q hq u => ?_⟩
  · rw [σ.stableNormSeminorm_apply, σ.stableNorm_apply hv hι, heq w hw]
  · obtain ⟨G, hG, hqG⟩ := q.exists_le_mul_norm_of_finiteDimensional
    exact σ.le_stableNorm_of_forall_isStableAt hv hι hcob q
      (fun ψ T hT => hq _ (hA ψ T hT)) hG hqG u

/-- The costs `∑ aᵢ ‖Z wᵢ‖` of the expressions `u = ∑ aᵢ ι wᵢ` with `aᵢ ≥ 0` and `wᵢ ∈ A`. -/
def costs (σ : StabilityCondition.WithClassMap C v) (ι : Λ →+ V) (A : Set Λ) (u : V) :
    Set ℝ :=
  {r | ∃ (κ : Type) (_ : Fintype κ) (a : κ → ℝ) (w : κ → Λ), (∀ i, 0 ≤ a i) ∧
    (∀ i, w i ∈ A) ∧ ∑ i, a i • ι (w i) = u ∧ ∑ i, a i * ‖σ.Z (w i)‖ = r}

theorem stableNorm_le_of_mem_costs (σ : StabilityCondition.WithClassMap C v)
    (hv : Function.Surjective v) {ι : Λ →+ V} (hι : StableNorm.HasBoundedCoordinates ι)
    {A : Set Λ} (heq : ∀ w ∈ A, σ.stableNormLattice w = ‖σ.Z w‖) {u : V} {r : ℝ}
    (hr : r ∈ σ.costs ι A u) : σ.stableNorm ι u ≤ r := by
  obtain ⟨κ, _, a, w, ha, hw, rfl, rfl⟩ := hr
  rw [← σ.stableNormSeminorm_apply hv hι]
  refine (Finset.le_sum_of_subadditive _ (map_zero _).le (map_add_le_add _) _ _).trans
    (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
  rw [map_smul_eq_mul, σ.stableNormSeminorm_apply, σ.stableNorm_apply hv hι, heq _ (hw i),
    Real.norm_of_nonneg (ha i)]

/-- **The stable norm is an infimum of costs.** On a finite-dimensional space, for a set `A` of
classes containing the class of every stable object and on which `μ̄_σ(w) = ‖Z w‖`, `ν(u)` is
the infimum of `∑ aᵢ ‖Z wᵢ‖` over the expressions `u = ∑ aᵢ ι wᵢ` with `aᵢ ≥ 0` and
`wᵢ ∈ A`, provided some object is stable. -/
theorem stableNorm_eq_sInf_costs [FiniteDimensional ℝ V]
    (σ : StabilityCondition.WithClassMap C v) (hv : Function.Surjective v) {ι : Λ →+ V}
    (hι : StableNorm.HasBoundedCoordinates ι) (hcob : StableNorm.IsCobounded ι) {A : Set Λ}
    (hA : ∀ ψ T, σ.slicing.IsStableAt ψ T → classOf C v T ∈ A)
    (heq : ∀ w ∈ A, σ.stableNormLattice w = ‖σ.Z w‖)
    (hne : ∃ ψ T, σ.slicing.IsStableAt ψ T) (u : V) :
    σ.stableNorm ι u = sInf (σ.costs ι A u) := by
  set K := convexHull ℝ (σ.unitClasses ι A)
  have hball := σ.setOf_stableNorm_le_one_eq_closedConvexHull hv hι hcob hA heq hne
  rw [closedConvexHull_eq_closure_convexHull] at hball
  set O := {u : V | σ.stableNorm ι u < 1}
  have hO : IsOpen O := isOpen_lt (σ.continuous_stableNorm hv hι) continuous_const
  have h0O : (0 : V) ∈ O := by
    show σ.stableNorm ι 0 < 1
    rw [← σ.stableNormSeminorm_apply hv hι, map_zero]; exact one_pos
  have hOcl : O ⊆ closure K := fun x hx => by
    rw [← hball]; exact (show σ.stableNorm ι x < 1 from hx).le
  -- `K` has nonempty interior: its affine span contains the open set `O`.
  have hspan : affineSpan ℝ (σ.unitClasses ι A) = ⊤ := by
    have hO' : affineSpan ℝ O = ⊤ := by
      rw [← interior_convexHull_nonempty_iff_affineSpan_eq_top]
      exact ⟨0, interior_mono (subset_convexHull ℝ O)
        (mem_interior_iff_mem_nhds.2 (hO.mem_nhds h0O))⟩
    refine eq_top_iff.2 (hO' ▸ affineSpan_le.2 (hOcl.trans (closure_minimal ?_
      (AffineSubspace.closed_of_finiteDimensional _))))
    exact convexHull_min (subset_affineSpan ℝ _) (AffineSubspace.convex _)
  have hint : (interior K).Nonempty :=
    (interior_convexHull_nonempty_iff_affineSpan_eq_top).2 hspan
  have hOK : O ⊆ K := fun x hx => interior_subset <|
    (convex_convexHull ℝ _).interior_closure_eq_interior_of_nonempty_interior hint ▸
      interior_maximal hOcl hO hx
  -- For every `ε > 0` there is a cost at most `ν(u) + ε`.
  have hcost : ∀ ε > 0, ∃ r ∈ σ.costs ι A u, r ≤ σ.stableNorm ι u + ε := by
    intro ε hε
    have hν : 0 ≤ σ.stableNorm ι u := by
      rw [← σ.stableNormSeminorm_apply hv hι]; exact apply_nonneg _ _
    set t := σ.stableNorm ι u + ε
    have ht : 0 < t := by positivity
    have hmem : t⁻¹ • u ∈ K := hOK <| by
      show σ.stableNorm ι (t⁻¹ • u) < 1
      rw [← σ.stableNormSeminorm_apply hv hι, map_smul_eq_mul, σ.stableNormSeminorm_apply,
        Real.norm_of_nonneg (inv_nonneg.2 ht.le), inv_mul_lt_one₀ ht]
      linarith
    obtain ⟨κ, _, l, z, hl, hl1, hz, hsum⟩ := mem_convexHull_iff_exists_fintype.1 hmem
    choose w hw hwz using hz
    refine ⟨∑ i, (t * l i * ‖σ.Z (w i)‖⁻¹) * ‖σ.Z (w i)‖,
      ⟨κ, inferInstance, fun i => t * l i * ‖σ.Z (w i)‖⁻¹, w,
        fun i => by have := hl i; positivity, hw, ?_, rfl⟩, ?_⟩
    · have : u = t • t⁻¹ • u := by rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
      rw [this, ← hsum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hwz i, smul_smul, smul_smul]
    · calc ∑ i, (t * l i * ‖σ.Z (w i)‖⁻¹) * ‖σ.Z (w i)‖ ≤ ∑ i, t * l i :=
            Finset.sum_le_sum fun i _ => by
              rw [mul_assoc]
              exact mul_le_of_le_one_right (mul_nonneg ht.le (hl i))
                (inv_mul_le_one_of_le₀ le_rfl (norm_nonneg _))
        _ = t := by rw [← Finset.mul_sum, hl1, mul_one]
  have hlb : ∀ r ∈ σ.costs ι A u, σ.stableNorm ι u ≤ r := fun r hr =>
    σ.stableNorm_le_of_mem_costs hv hι heq hr
  obtain ⟨r₀, hr₀, -⟩ := hcost 1 one_pos
  refine le_antisymm (le_csInf ⟨r₀, hr₀⟩ hlb) ?_
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨r, hr, hrle⟩ := hcost (ε / 2) (half_pos hε)
  exact (csInf_le ⟨_, hlb⟩ hr).trans_lt (by linarith)

/-! ### The stability seminorm as an operator norm -/

/-- **The stability seminorm is an operator norm.** For a charge `U` with a continuous
real-linear extension `Uℝ` to `V`, `‖U‖_σ = sup { ‖Uℝ u‖ : ν(u) ≤ 1 }`, provided some object is
stable. -/
theorem stabilitySeminorm_eq_iSup_stableNorm_le_one (σ : StabilityCondition.WithClassMap C v)
    (hv : Function.Surjective v) {ι : Λ →+ V} (hι : StableNorm.HasBoundedCoordinates ι)
    (hcob : StableNorm.IsCobounded ι) (hne : ∃ ψ T, σ.slicing.IsStableAt ψ T) (U : Λ →+ ℂ)
    (Uℝ : V →L[ℝ] ℂ) (hU : ∀ x, Uℝ (ι x) = U x) :
    WeakStabilityCondition.StabilityCondition.Deformation.stabilitySeminorm C σ U =
      ⨆ (u : V) (_ : σ.stableNorm ι u ≤ 1), ENNReal.ofReal ‖Uℝ u‖ := by
  apply le_antisymm
  · refine iSup₂_le fun E φ => iSup₂_le fun hP hE => ?_
    have hZ := WeakStabilityCondition.StabilityCondition.Deformation.charge_norm_pos C σ hP hE
    have hmem : ‖σ.charge E‖⁻¹ • ι (classOf C v E) ∈ {u | σ.stableNorm ι u ≤ 1} :=
      σ.unitClasses_subset hv hι
        (fun _ hw => σ.stableNormLattice_eq_norm_Z_of_mem_semistableClasses hv hw)
        ⟨_, class_mem_semistableClasses σ hP hE, rfl⟩
    refine le_trans (le_of_eq ?_) (le_iSup₂ (f := fun (u : V) (_ : σ.stableNorm ι u ≤ 1) =>
      ENNReal.ofReal ‖Uℝ u‖) _ hmem)
    rw [map_smul, hU, norm_smul, norm_inv, norm_norm, inv_mul_eq_div]
  · refine iSup₂_le fun u hu => ?_
    set c := WeakStabilityCondition.StabilityCondition.Deformation.stabilitySeminorm C σ U
    rcases eq_or_ne c ⊤ with hc | hc
    · rw [hc]; exact le_top
    have hsub : σ.unitClasses ι σ.semistableClasses ⊆ {x | ‖Uℝ x‖ ≤ c.toReal} := by
      rintro _ ⟨w, ⟨φ, E, hP, hE, rfl⟩, rfl⟩
      show ‖Uℝ (‖σ.Z (classOf C v E)‖⁻¹ • ι (classOf C v E))‖ ≤ c.toReal
      have hle : ENNReal.ofReal (‖U (classOf C v E)‖ / ‖σ.charge E‖) ≤ c :=
        le_iSup₂_of_le E φ (le_iSup₂_of_le (f := fun (_ : σ.slicing.P φ E) (_ : ¬IsZero E) =>
          ENNReal.ofReal (‖U (classOf C v E)‖ / ‖σ.charge E‖)) hP hE le_rfl)
      rw [map_smul, hU, norm_smul, norm_inv, norm_norm, inv_mul_eq_div,
        ← PreStabilityCondition.WithClassMap.charge_def]
      exact (ENNReal.ofReal_le_iff_le_toReal hc).1 hle
    have hconv : Convex ℝ {x | ‖Uℝ x‖ ≤ c.toReal} := by
      have := (convex_closedBall (0 : ℂ) c.toReal).linear_preimage Uℝ.toLinearMap
      simpa [Set.preimage, Metric.mem_closedBall, dist_zero_right] using this
    have hcl : IsClosed {x | ‖Uℝ x‖ ≤ c.toReal} :=
      isClosed_le (continuous_norm.comp Uℝ.continuous) continuous_const
    have hu' : u ∈ closedConvexHull ℝ (σ.unitClasses ι σ.semistableClasses) := by
      rw [← σ.setOf_stableNorm_le_one_eq_closedConvexHull_semistableClasses hv hι hcob hne]
      exact hu
    have := closedConvexHull_min hsub hconv hcl hu'
    exact (ENNReal.ofReal_le_iff_le_toReal hc).2 this

end

end CategoryTheory.Triangulated.StabilityCondition.WithClassMap
