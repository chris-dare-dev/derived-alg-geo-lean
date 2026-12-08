/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import DerivedAlgGeo.Analysis.StableNorm.Basic
import DerivedAlgGeo.CategoryTheory.Triangulated.GrothendieckGroup.Biproduct
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Support.Lattice
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Mass.Subadditivity.Triangle.Consequences

/-!
# The least mass of a class, and the stable norm of a stability condition

For a stability condition `σ` with a surjective class map `v : K₀ C →+ Λ`, every `x : Λ` is
the class of an object, and

  `μ_σ(x) = inf { m_σ(E) : v(E) = x }`

is the least mass of an object of class `x` (`classMass`). Since the mass is invariant under
shifts and subadditive on direct sums, `μ_σ` is symmetric and subadditive, and its stable norm
(`StableNorm.stableNorm`)

  `μ̄_σ(x) = lim μ_σ(n x) / n`

is the *stable norm* of `σ` on `Λ` (`stableNormLattice`). It satisfies

* `‖Z(x)‖ ≤ μ̄_σ(x)`, with equality on the classes of semistable objects;
* `c_σ ‖ι x‖ ≤ μ̄_σ(x)` for the support constant along any `ι : Λ →+ V`, and the infimum of
  `μ̄_σ(x) / ‖ι x‖` is `c_σ`;
* `μ̄_τ ≤ e^ε μ̄_σ` whenever the distance from `σ` to `τ` is less than `ε`.

Equal masses on every object give equal least masses and stable norms (`classMass_congr`), which
is why the stable norm cannot separate two stability conditions with the same masses.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped ENNReal ZeroObject

namespace CategoryTheory.Triangulated

universe w u u' u''

variable {C : Type u} [Category.{w} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Every element of the Grothendieck group is the class of an object: `-[E] = [E⟦1⟧]` and
`[E] + [F] = [E ⊞ F]`. -/
theorem K₀.exists_of_eq (k : K₀ C) : ∃ E : C, K₀.of C E = k := by
  induction k using GrothendieckPresentation.induction_on with
  | of X => exact ⟨X, rfl⟩
  | zero => exact ⟨0, K₀.of_zero C⟩
  | neg a ih =>
    obtain ⟨E, rfl⟩ := ih
    exact ⟨E⟦(1 : ℤ)⟧, K₀.of_shift_one C E⟩
  | add a b iha ihb =>
    obtain ⟨E, rfl⟩ := iha
    obtain ⟨F, rfl⟩ := ihb
    exact ⟨E ⊞ F, K₀.of_biprod C E F⟩

/-- For a surjective class map every class is the class of an object. -/
theorem exists_classOf_eq {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ}
    (hv : Function.Surjective v) (x : Λ) : ∃ E : C, classOf C v E = x := by
  obtain ⟨k, rfl⟩ := hv x
  obtain ⟨E, rfl⟩ := K₀.exists_of_eq k
  exact ⟨E, rfl⟩

namespace StabilityCondition.WithClassMap

noncomputable section

variable {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ}

/-- The masses of the objects of class `x`. -/
def classMasses (σ : StabilityCondition.WithClassMap C v) (x : Λ) : Set ℝ :=
  (fun E => (stabilityMass σ E).toReal) '' {E | classOf C v E = x}

/-- **The least mass of a class**, `μ_σ(x) = inf { m_σ(E) : v(E) = x }`. -/
def classMass (σ : StabilityCondition.WithClassMap C v) (x : Λ) : ℝ :=
  sInf (σ.classMasses x)

theorem bddBelow_classMasses (σ : StabilityCondition.WithClassMap C v) (x : Λ) :
    BddBelow (σ.classMasses x) :=
  ⟨0, by rintro _ ⟨E, -, rfl⟩; exact ENNReal.toReal_nonneg⟩

theorem classMass_nonneg (σ : StabilityCondition.WithClassMap C v) (x : Λ) :
    0 ≤ σ.classMass x :=
  Real.sInf_nonneg (by rintro _ ⟨E, -, rfl⟩; exact ENNReal.toReal_nonneg)

/-- `μ_σ(v E) ≤ m_σ(E)`. -/
theorem classMass_le_mass (σ : StabilityCondition.WithClassMap C v) (E : C) :
    σ.classMass (classOf C v E) ≤ (stabilityMass σ E).toReal :=
  csInf_le (σ.bddBelow_classMasses _) ⟨E, rfl, rfl⟩

theorem le_classMass (σ : StabilityCondition.WithClassMap C v) (hv : Function.Surjective v)
    {x : Λ} {a : ℝ} (h : ∀ E : C, classOf C v E = x → a ≤ (stabilityMass σ E).toReal) :
    a ≤ σ.classMass x := by
  obtain ⟨E, hE⟩ := exists_classOf_eq hv x
  exact le_csInf ⟨_, E, hE, rfl⟩ (by rintro _ ⟨F, hF, rfl⟩; exact h F hF)

/-- The least mass depends only on the masses of the objects. -/
theorem classMass_congr {σ τ : StabilityCondition.WithClassMap C v}
    (h : ∀ E : C, stabilityMass σ E = stabilityMass τ E) : σ.classMass = τ.classMass := by
  funext x
  simp only [classMass, classMasses, h]

variable [IsTriangulated C] in
theorem classMasses_neg (σ : StabilityCondition.WithClassMap C v) (x : Λ) :
    σ.classMasses (-x) = σ.classMasses x := by
  ext a
  constructor
  · rintro ⟨E, hE, rfl⟩
    refine ⟨E⟦(1 : ℤ)⟧, ?_, congrArg ENNReal.toReal (stabilityMass_shift_one σ E)⟩
    change classOf C v (E⟦(1 : ℤ)⟧) = x
    rw [classOf_shift_one, show classOf C v E = -x from hE, neg_neg]
  · rintro ⟨E, hE, rfl⟩
    refine ⟨E⟦(1 : ℤ)⟧, ?_, congrArg ENNReal.toReal (stabilityMass_shift_one σ E)⟩
    change classOf C v (E⟦(1 : ℤ)⟧) = -x
    rw [classOf_shift_one, show classOf C v E = x from hE]

variable [IsTriangulated C] in
theorem classMass_neg (σ : StabilityCondition.WithClassMap C v) (x : Λ) :
    σ.classMass (-x) = σ.classMass x := by
  simp only [classMass, classMasses_neg]

variable [IsTriangulated C]

/-- The mass of a direct sum is at most the sum of the masses. -/
theorem stabilityMass_toReal_biprod_le (σ : StabilityCondition.WithClassMap C v) (E F : C) :
    (stabilityMass σ (E ⊞ F)).toReal ≤
      (stabilityMass σ E).toReal + (stabilityMass σ F).toReal :=
  stabilityMassTriangleInequality σ _ (binaryBiproductTriangle_distinguished E F)

theorem classMass_add_le (σ : StabilityCondition.WithClassMap C v)
    (hv : Function.Surjective v) (x y : Λ) :
    σ.classMass (x + y) ≤ σ.classMass x + σ.classMass y := by
  have key : ∀ E F : C, classOf C v E = x → classOf C v F = y →
      σ.classMass (x + y) ≤ (stabilityMass σ E).toReal + (stabilityMass σ F).toReal := by
    intro E F hE hF
    have hEF : classOf C v (E ⊞ F) = x + y := by
      simp [classOf, K₀.of_biprod, ← hE, ← hF]
    exact (hEF ▸ σ.classMass_le_mass (E ⊞ F)).trans (σ.stabilityMass_toReal_biprod_le E F)
  have h1 : ∀ F : C, classOf C v F = y →
      σ.classMass (x + y) - (stabilityMass σ F).toReal ≤ σ.classMass x := by
    intro F hF
    exact le_classMass σ hv fun E hE => by linarith [key E F hE hF]
  have h2 : σ.classMass (x + y) - σ.classMass x ≤ σ.classMass y :=
    le_classMass σ hv fun F hF => by linarith [h1 F hF]
  linarith

/-- `μ_σ` is nonnegative, symmetric and subadditive. -/
theorem isSymmSubadditive_classMass (σ : StabilityCondition.WithClassMap C v)
    (hv : Function.Surjective v) : StableNorm.IsSymmSubadditive σ.classMass :=
  ⟨σ.classMass_nonneg, σ.classMass_neg, σ.classMass_add_le hv⟩

/-- **The stable norm of a stability condition** on the lattice `Λ`:
`μ̄_σ(x) = lim μ_σ(n x) / n`. -/
def stableNormLattice (σ : StabilityCondition.WithClassMap C v) (x : Λ) : ℝ :=
  StableNorm.stableNorm σ.classMass x

omit [IsTriangulated C] in
/-- Equal masses give equal stable norms. -/
theorem stableNormLattice_congr {σ τ : StabilityCondition.WithClassMap C v}
    (h : ∀ E : C, stabilityMass σ E = stabilityMass τ E) :
    σ.stableNormLattice = τ.stableNormLattice := by
  funext x
  simp only [stableNormLattice, classMass_congr h]

theorem stableNormLattice_le_classMass (σ : StabilityCondition.WithClassMap C v)
    (hv : Function.Surjective v) (x : Λ) : σ.stableNormLattice x ≤ σ.classMass x :=
  (σ.isSymmSubadditive_classMass hv).stableNorm_le x

/-- `μ̄_σ(v E) ≤ m_σ(E)`. -/
theorem stableNormLattice_le_mass (σ : StabilityCondition.WithClassMap C v)
    (hv : Function.Surjective v) (E : C) :
    σ.stableNormLattice (classOf C v E) ≤ (stabilityMass σ E).toReal :=
  (σ.stableNormLattice_le_classMass hv _).trans (σ.classMass_le_mass E)

theorem stableNormLattice_nonneg (σ : StabilityCondition.WithClassMap C v)
    (hv : Function.Surjective v) (x : Λ) : 0 ≤ σ.stableNormLattice x :=
  (σ.isSymmSubadditive_classMass hv).stableNorm_nonneg x

theorem stableNormLattice_neg (σ : StabilityCondition.WithClassMap C v)
    (hv : Function.Surjective v) (x : Λ) : σ.stableNormLattice (-x) = σ.stableNormLattice x :=
  (σ.isSymmSubadditive_classMass hv).stableNorm_neg x

theorem stableNormLattice_add_le (σ : StabilityCondition.WithClassMap C v)
    (hv : Function.Surjective v) (x y : Λ) :
    σ.stableNormLattice (x + y) ≤ σ.stableNormLattice x + σ.stableNormLattice y :=
  (σ.isSymmSubadditive_classMass hv).stableNorm_add_le x y

theorem stableNormLattice_zsmul (σ : StabilityCondition.WithClassMap C v)
    (hv : Function.Surjective v) (k : ℤ) (x : Λ) :
    σ.stableNormLattice (k • x) = |k| * σ.stableNormLattice x :=
  (σ.isSymmSubadditive_classMass hv).stableNorm_zsmul k x

theorem stableNormLattice_nsmul (σ : StabilityCondition.WithClassMap C v)
    (hv : Function.Surjective v) (n : ℕ) (x : Λ) :
    σ.stableNormLattice (n • x) = n * σ.stableNormLattice x :=
  (σ.isSymmSubadditive_classMass hv).stableNorm_nsmul n x

/-- Fekete's lemma: `μ_σ(n x) / n → μ̄_σ(x)`. -/
theorem tendsto_classMass_div (σ : StabilityCondition.WithClassMap C v)
    (hv : Function.Surjective v) (x : Λ) :
    Filter.Tendsto (fun n : ℕ => σ.classMass (n • x) / n) Filter.atTop
      (nhds (σ.stableNormLattice x)) :=
  (σ.isSymmSubadditive_classMass hv).tendsto_stableNorm x

/-- `‖Z x‖ ≤ μ_σ(x)`. -/
theorem norm_Z_le_classMass (σ : StabilityCondition.WithClassMap C v)
    (hv : Function.Surjective v) (x : Λ) : ‖σ.Z x‖ ≤ σ.classMass x :=
  le_classMass σ hv fun E hE => hE ▸ norm_charge_le_stabilityMass_toReal σ E

/-- **The charge is bounded by the stable norm**: `‖Z x‖ ≤ μ̄_σ(x)`. -/
theorem norm_Z_le_stableNormLattice (σ : StabilityCondition.WithClassMap C v)
    (hv : Function.Surjective v) (x : Λ) : ‖σ.Z x‖ ≤ σ.stableNormLattice x :=
  StableNorm.le_stableNorm_of_nsmul_le (f := fun y => ‖σ.Z y‖) fun n _ => by
    have := σ.norm_Z_le_classMass hv (n • x)
    rwa [map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast] at this

/-- **The stable norm on semistable classes**: `μ̄_σ(w) = ‖Z w‖` if `w` is the class of a
nonzero semistable object. -/
theorem stableNormLattice_eq_norm_Z_of_mem_semistableClasses
    (σ : StabilityCondition.WithClassMap C v) (hv : Function.Surjective v) {w : Λ}
    (hw : w ∈ σ.semistableClasses) : σ.stableNormLattice w = ‖σ.Z w‖ := by
  refine le_antisymm ?_ (σ.norm_Z_le_stableNormLattice hv w)
  obtain ⟨φ, E, hP, -, rfl⟩ := hw
  refine (σ.stableNormLattice_le_mass hv E).trans (le_of_eq ?_)
  rw [stabilityMass_eq_ofReal_norm_charge σ hP, ENNReal.toReal_ofReal (norm_nonneg _)]

section Support

variable {V : Type u''} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [NormedSpace ℝ V] in
/-- `c_σ ‖ι x‖ ≤ μ_σ(x)`. -/
theorem supportConstant_mul_norm_le_classMass (σ : StabilityCondition.WithClassMap C v)
    (hv : Function.Surjective v) (ι : Λ →+ V) (x : Λ) :
    σ.supportConstant ι * ‖ι x‖ ≤ σ.classMass x :=
  le_classMass σ hv fun E hE => hE ▸ σ.supportConstant_mul_norm_le_mass ι E

/-- **The support constant bounds the stable norm below**: `c_σ ‖ι x‖ ≤ μ̄_σ(x)`. -/
theorem supportConstant_mul_norm_le_stableNormLattice (σ : StabilityCondition.WithClassMap C v)
    (hv : Function.Surjective v) (ι : Λ →+ V) (x : Λ) :
    σ.supportConstant ι * ‖ι x‖ ≤ σ.stableNormLattice x :=
  StableNorm.le_stableNorm_of_nsmul_le (f := fun y => σ.supportConstant ι * ‖ι y‖)
    fun n _ => by
      have := σ.supportConstant_mul_norm_le_classMass hv ι (n • x)
      rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast] at this
      linarith [this]

/-- **The support constant is the least value of the stable norm on the unit sphere**, in its
lattice form: `c_σ` is the infimum of `μ̄_σ(x) / ‖ι x‖` over the classes with `ι x ≠ 0`,
provided some semistable class has `ι w ≠ 0`. -/
theorem supportConstant_eq_sInf_stableNormLattice (σ : StabilityCondition.WithClassMap C v)
    (hv : Function.Surjective v) (ι : Λ →+ V)
    (hne : ∃ w ∈ σ.semistableClasses, ι w ≠ 0) :
    σ.supportConstant ι =
      sInf ((fun x => σ.stableNormLattice x / ‖ι x‖) '' {x | ι x ≠ 0}) := by
  obtain ⟨w₀, hw₀, hι₀⟩ := hne
  apply le_antisymm
  · refine le_csInf ⟨_, w₀, hι₀, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [le_div_iff₀ (norm_pos_iff.mpr hx)]
    exact σ.supportConstant_mul_norm_le_stableNormLattice hv ι x
  · refine le_csInf ⟨_, w₀, ⟨hw₀, hι₀⟩, rfl⟩ ?_
    rintro _ ⟨w, ⟨hw, hιw⟩, rfl⟩
    refine (csInf_le (s := (fun x => σ.stableNormLattice x / ‖ι x‖) '' {x | ι x ≠ 0})
      ⟨0, ?_⟩ ⟨w, hιw, rfl⟩).trans (le_of_eq ?_)
    · rintro _ ⟨x, -, rfl⟩
      exact div_nonneg (σ.stableNormLattice_nonneg hv x) (norm_nonneg _)
    · simp only [σ.stableNormLattice_eq_norm_Z_of_mem_semistableClasses hv hw]

end Support

section Distance

/-- **Stable norms of nearby stability conditions.** If `d(σ, τ) < ε` then
`μ̄_τ(x) ≤ e^ε μ̄_σ(x)`. -/
theorem stableNormLattice_le_exp_mul (σ τ : StabilityCondition.WithClassMap C v)
    (hv : Function.Surjective v) {ε : ℝ} (hε : 0 < ε)
    (hd : stabilityDist σ τ < ENNReal.ofReal ε) (x : Λ) :
    τ.stableNormLattice x ≤ Real.exp ε * σ.stableNormLattice x := by
  have hmass : ∀ E : C, (stabilityMass τ E).toReal ≤ Real.exp ε * (stabilityMass σ E).toReal := by
    intro E
    by_cases hE : IsZero E
    · rw [(stabilityMass_eq_zero_iff τ E).mpr hE, (stabilityMass_eq_zero_iff σ E).mpr hE]
      simp
    · exact (stabilityMass_toReal_lt_exp_mul_of_stabilityDist σ τ hE hε hd).le
  have hclass : ∀ y : Λ, τ.classMass y ≤ Real.exp ε * σ.classMass y := by
    intro y
    have h : ∀ E : C, classOf C v E = y →
        Real.exp (-ε) * τ.classMass y ≤ (stabilityMass σ E).toReal := by
      intro E hE
      have := hmass E
      have h2 := hE ▸ τ.classMass_le_mass E
      have hpos := Real.exp_pos ε
      calc Real.exp (-ε) * τ.classMass y ≤ Real.exp (-ε) * (stabilityMass τ E).toReal :=
            mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
        _ ≤ Real.exp (-ε) * (Real.exp ε * (stabilityMass σ E).toReal) :=
            mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
        _ = (stabilityMass σ E).toReal := by
            rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    have := le_classMass σ hv h
    calc τ.classMass y = Real.exp ε * (Real.exp (-ε) * τ.classMass y) := by
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp ε * σ.classMass y := mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
  have hscaled : StableNorm.stableNorm τ.classMass x ≤
      StableNorm.stableNorm (fun y => Real.exp ε * σ.classMass y) x :=
    StableNorm.stableNorm_mono (τ.isSymmSubadditive_classMass hv) hclass x
  refine hscaled.trans (le_of_eq ?_)
  have hσ := σ.isSymmSubadditive_classMass hv
  have ht := (hσ.tendsto_stableNorm x).const_mul (Real.exp ε)
  have hs : StableNorm.IsSymmSubadditive fun y => Real.exp ε * σ.classMass y :=
    { nonneg := fun y => mul_nonneg (Real.exp_pos _).le (hσ.nonneg y)
      neg := fun y => by simp only [hσ.neg]
      add_le := fun y z => by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (hσ.add_le y z) (Real.exp_pos _).le }
  refine tendsto_nhds_unique (hs.tendsto_stableNorm x) (ht.congr fun n => ?_)
  simp only [mul_div_assoc]

end Distance

end

end StabilityCondition.WithClassMap

end CategoryTheory.Triangulated
