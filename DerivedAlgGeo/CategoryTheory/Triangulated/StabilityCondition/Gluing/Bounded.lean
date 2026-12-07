/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Gluing.Subcategory
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Gluing.Winding

/-!
# Gluing after a large rotation

Let `Q₁`, `Q₂` be slicings of the two pieces of a semiorthogonal decomposition, and suppose
that there is an integer `m` with `Hom(A₁, A₂[k]) = 0` for all `k ≤ m` and all objects `A₁`,
`A₂` of `Q₁(φ₁)`, `Q₂(φ₂)` with `φ₁, φ₂ ∈ (0, 1]` (`RelativeSlicing.HomVanishesBelow`). This holds
when the morphisms from the heart of `Q₁` to the shifts by `k ≤ m` of the heart of `Q₂` vanish,
which is what boundedness of the morphisms between the pieces gives for a smooth and proper
dg-category. Then the gluing condition holds for `Q₁` and the rotation `Q₂(· - t)` for every
`t ≥ 1 - m` (`RelativeSlicing.gluing_rotate_of_homVanishesBelow`): an object of `Q₁(φ)` is the
shift by `⌈φ⌉ - 1` of an object of phase in `(0, 1]`, and similarly in `Q₂`, and the two shifts
differ by at most `m` when `ψ ≤ φ + 1`.

`DecompositionStabilityData` collects stability conditions on the two pieces, as full
subcategories with class maps to `Λ₁` and `Λ₂`, a class map of `C` to `Λ₁ × Λ₂` matching them,
the support property of each piece, and the integer `m`. Rotating the second piece once by
`1 - m` gives a `WindingGluingData` (`DecompositionStabilityData.toWindingGluingData`), and hence
a phase winding family for any nonzero objects of the two pieces
(`DecompositionStabilityData.phaseWindingFamily`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped ZeroObject

universe u v

namespace CategoryTheory.Triangulated

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

namespace RelativeSlicing

variable {D : ObjectProperty C} (Q : RelativeSlicing C D)

/-- Shifting by a natural number adds it to the phase. -/
theorem shift_nat (φ : ℝ) (X : C) (n : ℕ) : Q.P φ X → Q.P (φ + n) (X⟦(n : ℤ)⟧) := by
  induction n with
  | zero =>
      intro h
      simp only [Nat.cast_zero, add_zero]
      exact (Q.P φ).prop_of_iso ((shiftFunctorZero C ℤ).app X).symm h
  | succ n ih =>
      intro h
      have h' := (Q.shift_iff (φ + n) ((shiftFunctor C (n : ℤ)).obj X)).mp (ih h)
      rw [show φ + (n : ℝ) + 1 = φ + ((n + 1 : ℕ) : ℝ) by push_cast; ring] at h'
      exact (Q.P _).prop_of_iso
        ((shiftFunctorAdd' C (n : ℤ) 1 ((n : ℤ) + 1) (by omega)).app X).symm h'

/-- Inverse form of `shift_nat`. -/
theorem unshift_nat (φ : ℝ) (X : C) (n : ℕ) : Q.P (φ + n) (X⟦(n : ℤ)⟧) → Q.P φ X := by
  induction n with
  | zero =>
      intro h
      simp only [Nat.cast_zero, add_zero] at h
      exact (Q.P φ).prop_of_iso ((shiftFunctorZero C ℤ).app X) h
  | succ n ih =>
      intro h
      apply ih
      rw [show ((n + 1 : ℕ) : ℝ) = n + 1 by push_cast; ring] at h
      have h' := (Q.P _).prop_of_iso
        ((shiftFunctorAdd' C (n : ℤ) 1 ((n : ℤ) + 1) (by omega)).app X) h
      rw [← add_assoc] at h'
      exact (Q.shift_iff (φ + n) ((shiftFunctor C (n : ℤ)).obj X)).mpr h'

/-- Shifting by an integer adds it to the phase. -/
theorem shift_int (φ : ℝ) (X : C) (n : ℤ) : Q.P φ X ↔ Q.P (φ + n) (X⟦n⟧) := by
  cases n with
  | ofNat m => exact ⟨Q.shift_nat φ X m, Q.unshift_nat φ X m⟩
  | negSucc m =>
      let addIso := (shiftFunctorAdd' C (Int.negSucc m) ((m + 1 : ℕ) : ℤ) 0 (by omega)).app X
      let zeroIso := (shiftFunctorZero C ℤ).app X
      constructor
      · intro h
        have h₁ := (Q.P φ).prop_of_iso addIso ((Q.P φ).prop_of_iso zeroIso.symm h)
        rw [show φ = φ + ↑(Int.negSucc m) + ((m + 1 : ℕ) : ℝ) by simp [Int.negSucc_eq]; ring]
          at h₁
        exact Q.unshift_nat _ _ (m + 1) h₁
      · intro h
        have h₁ := Q.shift_nat _ _ (m + 1) h
        rw [show φ + ↑(Int.negSucc m) + ((m + 1 : ℕ) : ℝ) = φ by simp [Int.negSucc_eq]; ring]
          at h₁
        exact (Q.P φ).prop_of_iso zeroIso ((Q.P φ).prop_of_iso addIso.symm h₁)

/-- An object of phase `φ` shifted by `1 - ⌈φ⌉` has phase in `(0, 1]`. -/
theorem shift_ceil {φ : ℝ} {X : C} (hX : Q.P φ X) :
    Q.P (φ - (⌈φ⌉ - 1 : ℤ)) (X⟦-(⌈φ⌉ - 1 : ℤ)⟧) ∧ φ - (⌈φ⌉ - 1 : ℤ) ∈ Set.Ioc (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · have := (Q.shift_int φ X (-(⌈φ⌉ - 1 : ℤ))).1 hX
    rwa [Int.cast_neg, ← sub_eq_add_neg] at this
  · have h1 := Int.ceil_lt_add_one φ
    have h2 := Int.le_ceil φ
    push_cast
    constructor <;> linarith

variable {D₁ D₂ : ObjectProperty C}

/-- **Morphisms vanish below degree `m`:** `Hom(A₁, A₂[k]) = 0` for `k ≤ m` and all `A₁ ∈ Q₁(φ₁)`,
`A₂ ∈ Q₂(φ₂)` with `φ₁, φ₂ ∈ (0, 1]`. -/
def HomVanishesBelow (Q₁ : RelativeSlicing C D₁) (Q₂ : RelativeSlicing C D₂) (m : ℤ) : Prop :=
  ∀ k : ℤ, k ≤ m → ∀ φ₁ φ₂ : ℝ, φ₁ ∈ Set.Ioc (0 : ℝ) 1 → φ₂ ∈ Set.Ioc (0 : ℝ) 1 →
    ∀ A B : C, Q₁.P φ₁ A → Q₂.P φ₂ B → ∀ f : A ⟶ B⟦k⟧, f = 0

/-- **The gluing condition after a large rotation.** If morphisms vanish below degree `m`, the
gluing condition holds for `Q₁` and `Q₂(· - t)` for every `t ≥ 1 - m`. -/
theorem gluing_rotate_of_homVanishesBelow {Q₁ : RelativeSlicing C D₁}
    {Q₂ : RelativeSlicing C D₂} {m : ℤ} (h : HomVanishesBelow Q₁ Q₂ m) {t : ℝ}
    (ht : 1 - (m : ℝ) ≤ t) :
    ∀ φ ψ A B, ψ ≤ φ + 1 → Q₁.P φ A → (Q₂.rotate t).P ψ B → ∀ f : A ⟶ B, f = 0 := by
  intro φ ψ A B hψ hA hB f
  set a : ℤ := ⌈φ⌉ - 1
  set b : ℤ := ⌈ψ - t⌉ - 1
  obtain ⟨hA', hφ⟩ := Q₁.shift_ceil hA
  obtain ⟨hB', hψ'⟩ := Q₂.shift_ceil (show Q₂.P (ψ - t) B from hB)
  have hk : b - a ≤ m := by
    have h2 : ⌈ψ - t⌉ ≤ ⌈φ + (m : ℝ)⌉ := Int.ceil_mono (by linarith)
    rw [Int.ceil_add_intCast] at h2
    omega
  let e : B⟦-a⟧ ≅ (B⟦-b⟧)⟦b - a⟧ := (shiftFunctorAdd' C (-b) (b - a) (-a) (by ring)).app B
  have h0 := h (b - a) hk _ _ hφ hψ' _ _ hA' hB' ((shiftFunctor C (-a)).map f ≫ e.hom)
  have hf : (shiftFunctor C (-a)).map f = 0 := by
    rw [← cancel_mono e.hom, h0, zero_comp]
  exact (shiftFunctor C (-a)).map_injective (by rw [hf, Functor.map_zero])

/-! ### Rotating a compatible charge -/

variable {Λ : Type*} [AddCommGroup Λ] {v : K₀ C →+ Λ} {Z : Λ →+ ℂ}

/-- Rotating the slicing by `t` and the charge by `exp (i π t)` preserves compatibility. -/
theorem IsCompatible.rotate {Q : RelativeSlicing C D₁} (hQ : Q.IsCompatible v Z) (t : ℝ) :
    (Q.rotate t).IsCompatible v ((AddMonoidHom.mulLeft (WindingGluingData.rot t)).comp Z) := by
  intro φ X hX hz
  obtain ⟨m, hm, hZ⟩ := hQ (φ - t) X hX hz
  refine ⟨m, hm, ?_⟩
  rw [AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft, hZ, WindingGluingData.rot,
    mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Rotating the slicing by `t` and the charge by `exp (i π t)` preserves the support
property. -/
theorem HasSupport.rotate {Q : RelativeSlicing C D₁} {V : Type*} [NormedAddCommGroup V]
    {ι : Λ →+ V} (hQ : Q.HasSupport v Z ι) (t : ℝ) :
    (Q.rotate t).HasSupport v ((AddMonoidHom.mulLeft (WindingGluingData.rot t)).comp Z) ι := by
  obtain ⟨K, hK, hb⟩ := hQ
  refine ⟨K, hK, fun φ X hX hz => ?_⟩
  rw [AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft, norm_mul, WindingGluingData.norm_rot,
    one_mul]
  exact hb _ X hX hz

end RelativeSlicing

/-! ### Stability conditions on the two pieces -/

variable (C) in
/-- **Stability conditions on the two pieces of a semiorthogonal decomposition.** The pieces are
triangulated, isomorphism-closed object properties `D₁`, `D₂`, with stability conditions `σ₁`,
`σ₂` on their full subcategories for class maps to `Λ₁` and `Λ₂`; the class map of `C` to
`Λ₁ × Λ₂` restricts to them; each has the support property along `ι`; and morphisms from the
slices of `σ₁` of phase in `(0, 1]` to the shifts by `k ≤ m` of those of `σ₂` vanish. -/
structure DecompositionStabilityData {Λ₁ Λ₂ : Type*} [AddCommGroup Λ₁] [AddCommGroup Λ₂]
    (v : K₀ C →+ Λ₁ × Λ₂) (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] where
  /-- The first piece. -/
  D₁ : ObjectProperty C
  /-- The second piece. -/
  D₂ : ObjectProperty C
  [triangulated₁ : D₁.IsTriangulated]
  [triangulated₂ : D₂.IsTriangulated]
  [isoClosed₁ : D₁.IsClosedUnderIsomorphisms]
  [isoClosed₂ : D₂.IsClosedUnderIsomorphisms]
  /-- The decomposition. -/
  sod : SemiorthogonalPair C D₁ D₂
  /-- The class map of the first piece. -/
  v₁ : K₀ D₁.FullSubcategory →+ Λ₁
  /-- The class map of the second piece. -/
  v₂ : K₀ D₂.FullSubcategory →+ Λ₂
  v_obj₁ : ∀ Y : D₁.FullSubcategory, v (K₀.of C Y.obj) = (v₁ (K₀.of _ Y), 0)
  v_obj₂ : ∀ Y : D₂.FullSubcategory, v (K₀.of C Y.obj) = (0, v₂ (K₀.of _ Y))
  /-- The stability condition of the first piece. -/
  σ₁ : StabilityCondition.WithClassMap D₁.FullSubcategory v₁
  /-- The stability condition of the second piece. -/
  σ₂ : StabilityCondition.WithClassMap D₂.FullSubcategory v₂
  /-- The lattice map. -/
  ι : Λ₁ × Λ₂ →+ V
  discrete : DiscreteTopology (Set.range ι)
  /-- The first charge, real-linearly on `V`. -/
  Zlin₁ : V →ₗ[ℝ] ℂ
  /-- The second charge, real-linearly on `V`. -/
  Zlin₂ : V →ₗ[ℝ] ℂ
  Zlin₁_apply : ∀ x, Zlin₁ (ι x) = σ₁.Z x.1
  Zlin₂_apply : ∀ x, Zlin₂ (ι x) = σ₂.Z x.2
  support₁ : σ₁.HasSupportPropertyAlong (ι.comp (AddMonoidHom.inl Λ₁ Λ₂))
  support₂ : σ₂.HasSupportPropertyAlong (ι.comp (AddMonoidHom.inr Λ₁ Λ₂))
  /-- The degree below which morphisms between the pieces vanish. -/
  m : ℤ
  homVanishing : ∀ k : ℤ, k ≤ m → ∀ φ₁ φ₂ : ℝ, φ₁ ∈ Set.Ioc (0 : ℝ) 1 →
    φ₂ ∈ Set.Ioc (0 : ℝ) 1 → ∀ (Y₁ : D₁.FullSubcategory) (Y₂ : D₂.FullSubcategory),
      σ₁.slicing.P φ₁ Y₁ → σ₂.slicing.P φ₂ Y₂ → ∀ f : Y₁.obj ⟶ Y₂.obj⟦k⟧, f = 0

namespace DecompositionStabilityData

variable {Λ₁ Λ₂ : Type*} [AddCommGroup Λ₁] [AddCommGroup Λ₂] {v : K₀ C →+ Λ₁ × Λ₂}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (S : DecompositionStabilityData C v V)

attribute [instance] triangulated₁ triangulated₂ isoClosed₁ isoClosed₂

/-- The relative slicing of the first piece. -/
def Q₁ : RelativeSlicing C S.D₁ := RelativeSlicing.ofSlicing S.D₁ S.σ₁.slicing

/-- The relative slicing of the second piece. -/
def Q₂ : RelativeSlicing C S.D₂ := RelativeSlicing.ofSlicing S.D₂ S.σ₂.slicing

/-- The charge of the first piece on `Λ₁ × Λ₂`. -/
def Z₁ : Λ₁ × Λ₂ →+ ℂ := S.σ₁.Z.comp (AddMonoidHom.fst Λ₁ Λ₂)

/-- The charge of the second piece on `Λ₁ × Λ₂`. -/
def Z₂ : Λ₁ × Λ₂ →+ ℂ := S.σ₂.Z.comp (AddMonoidHom.snd Λ₁ Λ₂)

theorem homVanishesBelow : RelativeSlicing.HomVanishesBelow S.Q₁ S.Q₂ S.m := by
  rintro k hk φ₁ φ₂ h₁ h₂ A B ⟨Y₁, hY₁, ⟨e₁⟩⟩ ⟨Y₂, hY₂, ⟨e₂⟩⟩ f
  have h0 := S.homVanishing k hk φ₁ φ₂ h₁ h₂ Y₁ Y₂ hY₁ hY₂
    (e₁.inv ≫ f ≫ (shiftFunctor C k).map e₂.hom)
  have := congrArg (fun g => e₁.hom ≫ g ≫ (shiftFunctor C k).map e₂.inv) h0
  simpa [← Functor.map_comp] using this

theorem isCompatible₁ : S.Q₁.IsCompatible v S.Z₁ :=
  RelativeSlicing.ofSlicing_isCompatible (j := AddMonoidHom.inl Λ₁ Λ₂) S.σ₁ S.v_obj₁
    (fun _ => rfl)

theorem isCompatible₂ : S.Q₂.IsCompatible v S.Z₂ :=
  RelativeSlicing.ofSlicing_isCompatible (j := AddMonoidHom.inr Λ₁ Λ₂) S.σ₂ S.v_obj₂
    (fun _ => rfl)

theorem Z₂_eq_zero : ∀ φ X, S.Q₁.P φ X → S.Z₂ (v (K₀.of C X)) = 0 := by
  rintro φ X ⟨Y, -, ⟨e⟩⟩
  rw [K₀.of_iso C e, S.v_obj₁]
  simp [Z₂]

theorem Z₁_eq_zero : ∀ φ X, S.Q₂.P φ X → S.Z₁ (v (K₀.of C X)) = 0 := by
  rintro φ X ⟨Y, -, ⟨e⟩⟩
  rw [K₀.of_iso C e, S.v_obj₂]
  simp [Z₁]

variable [IsTriangulated C]

theorem hasSupport₁ : S.Q₁.HasSupport v S.Z₁ S.ι :=
  RelativeSlicing.ofSlicing_hasSupport (j := AddMonoidHom.inl Λ₁ Λ₂) S.σ₁ S.v_obj₁
    (fun _ => rfl) S.support₁

theorem hasSupport₂ : S.Q₂.HasSupport v S.Z₂ S.ι :=
  RelativeSlicing.ofSlicing_hasSupport (j := AddMonoidHom.inr Λ₁ Λ₂) S.σ₂ S.v_obj₂
    (fun _ => rfl) S.support₂

/-- The rotation applied once to the second piece. -/
def t₀ : ℝ := 1 - S.m

/-- **The winding gluing data of the two pieces**, with the second piece rotated once by
`1 - m`. -/
def toWindingGluingData : WindingGluingData C v V where
  D₁ := S.D₁
  D₂ := S.D₂
  sod := S.sod
  Q₁ := S.Q₁
  Q₂ := S.Q₂.rotate S.t₀
  gluing t ht φ ψ A B hψ hA hB f :=
    RelativeSlicing.gluing_rotate_of_homVanishesBelow S.homVanishesBelow
      (t := t + S.t₀) (by simp only [t₀]; linarith) φ ψ A B hψ hA
      (show S.Q₂.P (ψ - (t + S.t₀)) B by rw [← sub_sub]; exact hB) f
  Z₁ := S.Z₁
  Z₂ := (AddMonoidHom.mulLeft (WindingGluingData.rot S.t₀)).comp S.Z₂
  compatible₁ := S.isCompatible₁
  compatible₂ := S.isCompatible₂.rotate S.t₀
  Z₂_eq_zero φ X hX := by
    rw [AddMonoidHom.comp_apply, S.Z₂_eq_zero φ X hX, map_zero]
  Z₁_eq_zero φ X hX := S.Z₁_eq_zero _ X hX
  ι := S.ι
  discrete := S.discrete
  Zlin₁ := S.Zlin₁
  Zlin₂ := (LinearMap.mulLeft ℝ (WindingGluingData.rot S.t₀)).comp S.Zlin₂
  Zlin₁_apply x := S.Zlin₁_apply x
  Zlin₂_apply x := by
    simp [S.Zlin₂_apply, Z₂]
  support₁ := S.hasSupport₁
  support₂ := S.hasSupport₂.rotate S.t₀

/-- **The glued stability conditions form a phase winding family** as soon as both pieces have
a nonzero object. -/
theorem nonempty_phaseWindingFamily {E₁ E₂ : C} (hE₁ : S.D₁ E₁) (hE₂ : S.D₂ E₂)
    (h₁ : ¬IsZero E₁) (h₂ : ¬IsZero E₂) :
    Nonempty (StabilityCondition.WithClassMap.PhaseWindingFamily C v) := by
  obtain ⟨φ₁, S₁, hS₁, hz₁⟩ := RelativeSlicing.exists_ofSlicing_semistable S.σ₁ hE₁ h₁
  obtain ⟨φ₂, S₂, hS₂, hz₂⟩ := RelativeSlicing.exists_ofSlicing_semistable S.σ₂ hE₂ h₂
  exact ⟨S.toWindingGluingData.phaseWindingFamily (φ₂ := φ₂ + S.t₀) hS₁
    (show S.Q₂.P (φ₂ + S.t₀ - S.t₀) S₂ by rwa [add_sub_cancel_right]) hz₁ hz₂⟩

open Filter in
/-- **Proposition (failure of injectivity).** If both pieces have a nonzero object, there are a
stability condition `σ₀` and points `x_k`, `k ≥ 0`, of `Stab°/ℂ` for the component of `σ₀`
which are pairwise distinct, leave every compact subset, and have the same co-ordinates for
every choice of the generator and of the marked objects. -/
theorem exists_points {E₁ E₂ : C} (hE₁ : S.D₁ E₁) (hE₂ : S.D₂ E₂) (h₁ : ¬IsZero E₁)
    (h₂ : ¬IsZero E₂) :
    ∃ (σ₀ : StabilityCondition.WithClassMap C v)
      (x : ℕ → StabilityCondition.WithClassMap.componentQuotient σ₀),
      Function.Injective x ∧ Tendsto x atTop (cocompact _) ∧
      ∀ {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V'] {T : Type*}
        (ι' : Λ₁ × Λ₂ →+ V') (G : C) (obj : T → C) (k : ℕ),
        StabilityCondition.WithClassMap.ComplexQuotient.coordinates ι' G obj (x k).1 =
          StabilityCondition.WithClassMap.ComplexQuotient.coordinates ι' G obj (x 0).1 := by
  obtain ⟨F⟩ := S.nonempty_phaseWindingFamily hE₁ hE₂ h₁ h₂
  refine ⟨F.σ 0, fun k => ⟨F.point k, F.point_mem_componentQuotient k⟩, fun k l h => ?_,
    F.tendsto_point_cocompact_componentQuotient, fun ι' G obj k => F.coordinates_point k ι' G obj⟩
  exact F.point_injective (congrArg Subtype.val h)

end DecompositionStabilityData

end CategoryTheory.Triangulated
