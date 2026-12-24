/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MITNC-1.1 license, as described in the file LICENSE.md.
-/
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Gluing.RelativeSlicing
import DerivedAlgGeo.CategoryTheory.Triangulated.SemiorthogonalDecomposition.Basic

/-!
# Gluing slicings along a semiorthogonal decomposition

Let `⟨D₁, D₂⟩` be a semiorthogonal decomposition of a triangulated category `C`: morphisms
from `D₂` to `D₁` vanish, and every object `E` sits in a distinguished triangle
`E₂ ⟶ E ⟶ E₁ ⟶ E₂⟦1⟧` with `Eᵢ` in `Dᵢ` (`SemiorthogonalPair`). Let `Q₁` and `Q₂` be
slicings of `D₁` and `D₂` (`RelativeSlicing`) such that

  `Hom(A, B) = 0` whenever `A ∈ Q₁(φ)`, `B ∈ Q₂(ψ)` and `ψ ≤ φ + 1`.

Then the slices `P(φ) = { A ⊞ B | A ∈ Q₁(φ), B ∈ Q₂(φ) }` form a slicing of `C`
(`SlicingGluingData.slicing`).

The HN filtration of `E` is built by induction on the total number of factors of HN
filtrations `F₁` of `E₁` and `F₂` of `E₂`, removing a factor of lowest phase at each step:

* a factor `A` of `F₁` is removed by composing `E ⟶ E₁ ⟶ A`; the octahedral axiom puts the
  fibre in a decomposition triangle with the shorter filtration of `E₁`;
* a factor `B` of `F₂` of phase `b` is removed by extending `E₂ ⟶ B` to `E ⟶ B`. The
  obstruction lies in `Hom(E₁, B⟦1⟧)`, which vanishes by the gluing condition since every
  phase of `F₁` is at least `b`;
* when both lowest phases agree, both factors are removed and the octahedral axiom gives a
  triangle `B ⟶ Z ⟶ A ⟶ B⟦1⟧` whose connecting morphism vanishes by the gluing condition, so
  the combined factor `Z` is `A ⊞ B`.

The induction records what the glued filtration is made of (`IsGluedFiltration`): its phases
are those of `F₁` and `F₂`, it has no zero factor when `F₁` and `F₂` have none, and any weight
additive on the glued slices sums over its factors to the sums over the factors of `F₁` and
`F₂`.

## Main definitions

* `CategoryTheory.Triangulated.SemiorthogonalPair`: a two-term semiorthogonal decomposition.
* `CategoryTheory.Triangulated.SlicingGluingData`: slicings of the two pieces satisfying the
  gluing condition.
* `CategoryTheory.Triangulated.SlicingGluingData.slicing`: the glued slicing.

## Main results

* `SlicingGluingData.exists_isGluedFiltration`: every pair of HN filtrations of the pieces of
  a decomposition triangle glues to an HN filtration of the middle object.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped ZeroObject ENNReal

universe u v

namespace CategoryTheory.Triangulated

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

variable (C) in
/-- A semiorthogonal decomposition `⟨D₁, D₂⟩` with two pieces: morphisms from `D₂` to `D₁`
vanish, and every object is an extension of an object of `D₁` by an object of `D₂`. -/
structure SemiorthogonalPair (D₁ D₂ : ObjectProperty C) : Prop where
  /-- Morphisms from the second piece to the first vanish. -/
  hom_eq_zero : ∀ ⦃X Y : C⦄, D₂ X → D₁ Y → ∀ f : X ⟶ Y, f = 0
  /-- Every object is an extension of an object of `D₁` by an object of `D₂`. -/
  exists_triangle : ∀ E : C, ∃ (E₁ E₂ : C) (f : E₂ ⟶ E) (g : E ⟶ E₁)
    (h : E₁ ⟶ E₂⟦(1 : ℤ)⟧), Triangle.mk f g h ∈ distTriang C ∧ D₁ E₁ ∧ D₂ E₂

/-- The two pieces as a semiorthogonal sequence indexed by `Fin 2`, the second piece first. -/
def SemiorthogonalPair.toSemiorthogonalSequence {D₁ D₂ : ObjectProperty C}
    (h : SemiorthogonalPair C D₁ D₂) : SemiorthogonalSequence C (Fin 2) where
  component i := if i = 0 then D₂ else D₁
  semiorthogonal := by
    intro i j hij Y hY X f hX
    have hi : i = 0 := by omega
    have hj : j = 1 := by omega
    subst hi hj
    exact h.hom_eq_zero (by simpa using hX) (by simpa using hY) f

variable (C) in
/-- Slicings of the two pieces of a semiorthogonal decomposition satisfying the gluing
condition: no morphisms from `Q₁(φ)` to `Q₂(ψ)` when `ψ ≤ φ + 1`. -/
structure SlicingGluingData (D₁ D₂ : ObjectProperty C) where
  /-- The decomposition. -/
  sod : SemiorthogonalPair C D₁ D₂
  /-- The slicing of the first piece. -/
  Q₁ : RelativeSlicing C D₁
  /-- The slicing of the second piece. -/
  Q₂ : RelativeSlicing C D₂
  /-- The gluing condition. -/
  gluing : ∀ φ ψ A B, ψ ≤ φ + 1 → Q₁.P φ A → Q₂.P ψ B → ∀ f : A ⟶ B, f = 0

namespace SlicingGluingData

variable {D₁ D₂ : ObjectProperty C} (𝒢 : SlicingGluingData C D₁ D₂)

/-- The glued slice of phase `φ`: objects isomorphic to `A ⊞ B` with `A ∈ Q₁(φ)` and
`B ∈ Q₂(φ)`. -/
def P (φ : ℝ) : ObjectProperty C := fun X =>
  ∃ A B, 𝒢.Q₁.P φ A ∧ 𝒢.Q₂.P φ B ∧ Nonempty (X ≅ A ⊞ B)

instance (φ : ℝ) : (𝒢.P φ).IsClosedUnderIsomorphisms where
  of_iso e := fun ⟨A, B, hA, hB, ⟨e'⟩⟩ => ⟨A, B, hA, hB, ⟨e.symm.trans e'⟩⟩

theorem P_of_Q₁ {φ : ℝ} {A : C} (hA : 𝒢.Q₁.P φ A) : 𝒢.P φ A :=
  ⟨A, 0, hA, 𝒢.Q₂.zero_mem φ, ⟨isoBiprodZero (isZero_zero C)⟩⟩

theorem P_of_Q₂ {φ : ℝ} {B : C} (hB : 𝒢.Q₂.P φ B) : 𝒢.P φ B :=
  ⟨0, B, 𝒢.Q₁.zero_mem φ, hB, ⟨isoZeroBiprod (isZero_zero C)⟩⟩

theorem zero_mem (φ : ℝ) : 𝒢.P φ (0 : C) := 𝒢.P_of_Q₁ (𝒢.Q₁.zero_mem φ)

theorem shift_iff (φ : ℝ) (X : C) : 𝒢.P φ X ↔ 𝒢.P (φ + 1) (X⟦(1 : ℤ)⟧) := by
  haveI := preservesBinaryBiproducts_of_preservesBiproducts (shiftFunctor C (1 : ℤ))
  haveI := preservesBinaryBiproducts_of_preservesBiproducts (shiftFunctor C (-1 : ℤ))
  constructor
  · rintro ⟨A, B, hA, hB, ⟨e⟩⟩
    exact ⟨_, _, (𝒢.Q₁.shift_iff φ A).1 hA, (𝒢.Q₂.shift_iff φ B).1 hB,
      ⟨(shiftFunctor C (1 : ℤ)).mapIso e ≪≫ (shiftFunctor C (1 : ℤ)).mapBiprod A B⟩⟩
  · rintro ⟨A, B, hA, hB, ⟨e⟩⟩
    refine ⟨_, _, 𝒢.Q₁.shift_neg_one φ hA, 𝒢.Q₂.shift_neg_one φ hB, ⟨?_⟩⟩
    exact ((shiftFunctorCompIsoId C (1 : ℤ) (-1) (by lia)).app X).symm ≪≫
      (shiftFunctor C (-1 : ℤ)).mapIso e ≪≫ (shiftFunctor C (-1 : ℤ)).mapBiprod A B

theorem hom_vanishing (φ₁ φ₂ : ℝ) (X Y : C) (hlt : φ₂ < φ₁) (hX : 𝒢.P φ₁ X)
    (hY : 𝒢.P φ₂ Y) (f : X ⟶ Y) : f = 0 := by
  obtain ⟨A, B, hA, hB, ⟨e⟩⟩ := hX
  obtain ⟨A', B', hA', hB', ⟨e'⟩⟩ := hY
  suffices h : e.inv ≫ f ≫ e'.hom = 0 by
    simpa using e.hom ≫= h =≫ e'.inv
  apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp only [comp_zero, zero_comp]
  · exact 𝒢.Q₁.hom_vanishing φ₁ φ₂ A A' hlt hA hA' _
  · exact 𝒢.gluing φ₁ φ₂ A B' (by linarith) hA hB' _
  · exact 𝒢.sod.hom_eq_zero (𝒢.Q₂.le φ₁ B hB) (𝒢.Q₁.le φ₂ A' hA') _
  · exact 𝒢.Q₂.hom_vanishing φ₁ φ₂ B B' hlt hB hB' _

/-! ### The three reduction steps -/

/-- An object of `D₁` filtered with all phases at least `b` admits no morphism to
`B⟦1⟧` for `B ∈ Q₂(b)`. -/
theorem hom_shift_eq_zero {b : ℝ} {B E₁ : C} (hB : 𝒢.Q₂.P b B)
    (F₁ : HNFiltration C 𝒢.Q₁.P E₁) (hF : ∀ i, b ≤ F₁.φ i) (u : E₁ ⟶ B⟦(1 : ℤ)⟧) :
    u = 0 :=
  F₁.toPostnikovTower.hom_eq_zero_of_factor
    (fun i f => 𝒢.gluing (F₁.φ i) (b + 1) _ _ (by linarith [hF i]) (F₁.semistable i)
      ((𝒢.Q₂.shift_iff b B).1 hB) f) u

/-- Replace the third object of a distinguished triangle by an isomorphic one. -/
theorem distinguished_of_iso₃ {X Y W W' : C} {f : X ⟶ Y} {g : Y ⟶ W}
    {h : W ⟶ X⟦(1 : ℤ)⟧} (hT : Triangle.mk f g h ∈ distTriang C) (e : W ≅ W') :
    Triangle.mk f (g ≫ e.hom) (e.inv ≫ h) ∈ distTriang C :=
  isomorphic_distinguished _ hT _
    (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) e.symm (by simp) (by simp) (by simp))

variable [IsTriangulated C]

/-- **Removing a factor of the first piece.** If `E₁' ⟶ E₁ ⟶ A` is distinguished, the fibre
`E'` of `E ⟶ E₁ ⟶ A` is an extension of `E₁'` by `E₂`. -/
theorem exists_peel_first {E E₁ E₂ E₁' A : C} {f : E₂ ⟶ E} {g : E ⟶ E₁}
    {h : E₁ ⟶ E₂⟦(1 : ℤ)⟧} (hT : Triangle.mk f g h ∈ distTriang C)
    {f₁ : E₁' ⟶ E₁} {p : E₁ ⟶ A} {h₁ : A ⟶ E₁'⟦(1 : ℤ)⟧}
    (hT₁ : Triangle.mk f₁ p h₁ ∈ distTriang C) :
    ∃ (E' : C) (i : E' ⟶ E) (δ : A ⟶ E'⟦(1 : ℤ)⟧) (f' : E₂ ⟶ E') (g' : E' ⟶ E₁')
      (h' : E₁' ⟶ E₂⟦(1 : ℤ)⟧),
      Triangle.mk i (g ≫ p) δ ∈ distTriang C ∧ Triangle.mk f' g' h' ∈ distTriang C := by
  obtain ⟨E', i, δ, hT'⟩ := distinguished_cocone_triangle₁ (g ≫ p)
  let oct := Triangulated.someOctahedron' (show g ≫ p = g ≫ p from rfl) hT hT₁ hT'
  exact ⟨E', i, δ, _, _, _, hT', oct.mem⟩

/-- **Removing a factor of the second piece.** If `E₂' ⟶ E₂ ⟶ B` is distinguished and
`Hom(E₁, B⟦1⟧) = 0`, then `E₂ ⟶ B` extends to `E ⟶ B`, whose fibre `E'` is an extension of
`E₁` by `E₂'`. -/
theorem exists_peel_second {E E₁ E₂ E₂' B : C} {f : E₂ ⟶ E} {g : E ⟶ E₁}
    {h : E₁ ⟶ E₂⟦(1 : ℤ)⟧} (hT : Triangle.mk f g h ∈ distTriang C)
    {f₂ : E₂' ⟶ E₂} {q : E₂ ⟶ B} {h₂ : B ⟶ E₂'⟦(1 : ℤ)⟧}
    (hT₂ : Triangle.mk f₂ q h₂ ∈ distTriang C)
    (hvan : ∀ u : E₁ ⟶ B⟦(1 : ℤ)⟧, u = 0) :
    ∃ (E' : C) (i : E' ⟶ E) (β : E ⟶ B) (δ : B ⟶ E'⟦(1 : ℤ)⟧) (f' : E₂' ⟶ E')
      (g' : E' ⟶ E₁) (h' : E₁ ⟶ E₂'⟦(1 : ℤ)⟧),
      Triangle.mk i β δ ∈ distTriang C ∧ Triangle.mk f' g' h' ∈ distTriang C := by
  have hT' : Triangle.mk (Triangle.mk f g h).invRotate.mor₁ f
      (Triangle.mk f g h).invRotate.mor₃ ∈ distTriang C := inv_rot_of_distTriang _ hT
  have hvan' : ∀ u : E₁⟦(-1 : ℤ)⟧ ⟶ B, u = 0 := by
    intro u
    have h0 : (shiftFunctorCompIsoId C (-1 : ℤ) 1 (by lia)).inv.app E₁ ≫ u⟦(1 : ℤ)⟧' = 0 :=
      hvan _
    have h1 : u⟦(1 : ℤ)⟧' = 0 := by
      rw [← cancel_epi ((shiftFunctorCompIsoId C (-1 : ℤ) 1 (by lia)).inv.app E₁), h0,
        comp_zero]
    exact (shiftFunctor C (1 : ℤ)).map_injective (by rw [h1, Functor.map_zero])
  obtain ⟨β, hβ⟩ := Triangle.yoneda_exact₂ _ hT' q (hvan' _)
  obtain ⟨E', i, δ, hTβ⟩ := distinguished_cocone_triangle₁ β
  let oct := Triangulated.someOctahedron' (u₁₂ := f) (u₂₃ := β) (u₁₃ := q) hβ.symm hT' hTβ hT₂
  have hrot := rot_of_distTriang _ oct.mem
  exact ⟨E', i, β, δ, _, _, _, hTβ,
    distinguished_of_iso₃ hrot ((shiftFunctorCompIsoId C (-1 : ℤ) 1 (by lia)).app E₁)⟩

/-- **Removing two factors of equal phase.** Given `E'' ⟶ E' ⟶ B` and `E' ⟶ E ⟶ A` with
`Hom(A, B⟦1⟧) = 0`, the cone of `E'' ⟶ E` is `B ⊞ A`. -/
theorem exists_peel_both {E E' E'' A B : C} {i₁ : E'' ⟶ E'} {π₁ : E' ⟶ B}
    {δ₁ : B ⟶ E''⟦(1 : ℤ)⟧} (hT₁ : Triangle.mk i₁ π₁ δ₁ ∈ distTriang C)
    {i₂ : E' ⟶ E} {π₂ : E ⟶ A} {δ₂ : A ⟶ E'⟦(1 : ℤ)⟧}
    (hT₂ : Triangle.mk i₂ π₂ δ₂ ∈ distTriang C)
    (hvan : ∀ u : A ⟶ B⟦(1 : ℤ)⟧, u = 0) :
    ∃ (Z : C) (π : E ⟶ Z) (δ : Z ⟶ E''⟦(1 : ℤ)⟧),
      Triangle.mk (i₁ ≫ i₂) π δ ∈ distTriang C ∧ Nonempty (Z ≅ B ⊞ A) := by
  obtain ⟨Z, π, δ, hT₃⟩ := distinguished_cocone_triangle (i₁ ≫ i₂)
  let oct := Triangulated.someOctahedron rfl hT₁ hT₂ hT₃
  obtain ⟨e, -⟩ := exists_iso_binaryBiproduct_of_distTriang _ oct.mem (hvan _)
  exact ⟨Z, π, δ, hT₃, ⟨e⟩⟩

omit [IsTriangulated C] in
theorem not_isZero_biprod_right {A B : C} (hA : ¬IsZero A) : ¬IsZero (B ⊞ A) := by
  intro hZ
  apply hA
  rw [IsZero.iff_id_eq_zero]
  rw [← biprod.inr_snd (X := B) (Y := A), hZ.eq_of_src biprod.snd 0, comp_zero]

/-! ### The induction -/

/-- A weight on objects additive on the glued slices: invariant under isomorphism and with
`w (A ⊞ B) = w A + w B` for `A ∈ Q₁(φ)`, `B ∈ Q₂(φ)`. -/
structure IsAdditiveWeight (w : C → ℝ≥0∞) : Prop where
  /-- Invariance under isomorphism. -/
  iso_eq : ∀ {X Y : C}, (X ≅ Y) → w X = w Y
  /-- Additivity on the glued slices. -/
  biprod_eq : ∀ φ A B, 𝒢.Q₁.P φ A → 𝒢.Q₂.P φ B → w (A ⊞ B) = w A + w B

/-- What a glued HN filtration `G` is made of, in terms of HN filtrations `F₁`, `F₂` of the
two pieces. -/
structure IsGluedFiltration {E E₁ E₂ : C} (F₁ : HNFiltration C 𝒢.Q₁.P E₁)
    (F₂ : HNFiltration C 𝒢.Q₂.P E₂) (G : HNFiltration C 𝒢.P E) : Prop where
  /-- The phases of `G` are those of `F₁` and `F₂`. -/
  exists_φ_iff : ∀ x, (∃ j, G.φ j = x) ↔ (∃ i, F₁.φ i = x) ∨ (∃ i, F₂.φ i = x)
  /-- `G` has no zero factor when `F₁` and `F₂` have none. -/
  not_isZero : (∀ i, ¬IsZero (F₁.factor i)) → (∀ i, ¬IsZero (F₂.factor i)) →
    ∀ j, ¬IsZero (G.factor j)
  /-- Additive weights add up. -/
  sum_eq : ∀ w, 𝒢.IsAdditiveWeight w →
    ∑ j, w (G.factor j) = ∑ i, w (F₁.factor i) + ∑ i, w (F₂.factor i)

omit [IsTriangulated C] in
theorem not_isZero_appendFactor {P : ℝ → ObjectProperty C} {Y Z : C}
    (G : HNFiltration C P Y) (T : Triangle C) (hT : T ∈ distTriang C)
    (e₁ : T.obj₁ ≅ Y) (e₂ : T.obj₂ ≅ Z) (ψ : ℝ) (hψ : P ψ T.obj₃)
    (hψ_lt : ∀ i : Fin G.n, ψ < G.φ i) (hG : ∀ j, ¬IsZero (G.factor j))
    (hT₃ : ¬IsZero T.obj₃) :
    ∀ j, ¬IsZero ((G.appendFactor C T hT e₁ e₂ ψ hψ hψ_lt).factor j) := by
  intro j
  obtain ⟨i, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last (n := G.n) j
  · rw [HNFiltration.appendFactor_factor_castSucc]
    exact hG i
  · rw [HNFiltration.appendFactor_factor_last]
    exact hT₃

omit [IsTriangulated C] in
theorem exists_isGluedFiltration_of_n_eq_zero {E E₁ E₂ : C} {f : E₂ ⟶ E} {g : E ⟶ E₁}
    {h : E₁ ⟶ E₂⟦(1 : ℤ)⟧} (hT : Triangle.mk f g h ∈ distTriang C)
    (F₁ : HNFiltration C 𝒢.Q₁.P E₁) (F₂ : HNFiltration C 𝒢.Q₂.P E₂)
    (h₁ : F₁.n = 0) (h₂ : F₂.n = 0) :
    ∃ G : HNFiltration C 𝒢.P E, 𝒢.IsGluedFiltration F₁ F₂ G := by
  have hE : IsZero E := Triangle.isZero₂_of_isZero₁₃ _ hT
    (F₂.isZero_of_length_zero h₂) (F₁.isZero_of_length_zero h₁)
  have hz : ∀ (n : ℕ) (_ : n = 0) (u : Fin n → ℝ≥0∞), ∑ i, u i = 0 := by
    rintro n rfl u
    simp
  refine ⟨HNFiltration.zero C E hE, ⟨fun x => ?_, fun _ _ j => j.elim0, fun w _ => ?_⟩⟩
  · constructor
    · rintro ⟨j, -⟩
      exact j.elim0
    · rintro (⟨i, -⟩ | ⟨i, -⟩)
      · exact Fin.elim0 (i.cast h₁)
      · exact Fin.elim0 (i.cast h₂)
  · rw [hz F₁.n h₁, hz F₂.n h₂]
    change ∑ j : Fin 0, _ = _
    simp

/-- Removing a factor of `F₁` of lowest phase, strictly below every phase of `F₂`. -/
theorem exists_isGluedFiltration_step_first {E E₁ E₂ : C} {f : E₂ ⟶ E} {g : E ⟶ E₁}
    {h : E₁ ⟶ E₂⟦(1 : ℤ)⟧} (hT : Triangle.mk f g h ∈ distTriang C)
    (F₁ : HNFiltration C 𝒢.Q₁.P E₁) (F₂ : HNFiltration C 𝒢.Q₂.P E₂) (hn : 0 < F₁.n)
    (hlt : ∀ i, F₁.φ ⟨F₁.n - 1, by lia⟩ < F₂.φ i)
    (ih : ∀ {E' : C} {f' : E₂ ⟶ E'} {g' : E' ⟶ F₁.chain.obj ⟨F₁.n - 1, by lia⟩}
      {h' : F₁.chain.obj ⟨F₁.n - 1, by lia⟩ ⟶ E₂⟦(1 : ℤ)⟧},
      Triangle.mk f' g' h' ∈ distTriang C →
      ∃ G' : HNFiltration C 𝒢.P E',
        𝒢.IsGluedFiltration (F₁.prefix C (F₁.n - 1) (by lia)) F₂ G') :
    ∃ G : HNFiltration C 𝒢.P E, 𝒢.IsGluedFiltration F₁ F₂ G := by
  obtain ⟨f₁, p, h₁, hT₁⟩ := F₁.exists_last_triangle hn
  obtain ⟨E', i, δ, f', g', h', hTi, hT'⟩ := exists_peel_first hT hT₁
  obtain ⟨G', hG'⟩ := ih hT'
  have hA : 𝒢.P (F₁.φ ⟨F₁.n - 1, by lia⟩) (Triangle.mk i (g ≫ p) δ).obj₃ :=
    𝒢.P_of_Q₁ (F₁.semistable _)
  have hlt' : ∀ j : Fin G'.n, F₁.φ ⟨F₁.n - 1, by lia⟩ < G'.φ j := by
    intro j
    rcases (hG'.exists_φ_iff (G'.φ j)).1 ⟨j, rfl⟩ with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [← hk]
      exact F₁.hφ (Fin.mk_lt_mk.mpr k.is_lt)
    · rw [← hk]
      exact hlt k
  refine ⟨G'.appendFactor C _ hTi (Iso.refl _) (Iso.refl _) _ hA hlt',
    ⟨fun x => ?_, fun h1 h2 => ?_, fun w hw => ?_⟩⟩
  · rw [HNFiltration.appendFactor_exists_φ_iff, hG'.exists_φ_iff, F₁.exists_φ_iff_prefix hn]
    tauto
  · exact not_isZero_appendFactor _ _ _ _ _ _ _ _
      (hG'.not_isZero (fun k => h1 _) h2) (h1 _)
  · rw [HNFiltration.appendFactor_sum, hG'.sum_eq w hw, F₁.sum_factor_eq_prefix_add hn]
    simp only [Triangle.mk_obj₃]
    ring

/-- Removing a factor of `F₂` of lowest phase, strictly below every phase of `F₁`. -/
theorem exists_isGluedFiltration_step_second {E E₁ E₂ : C} {f : E₂ ⟶ E} {g : E ⟶ E₁}
    {h : E₁ ⟶ E₂⟦(1 : ℤ)⟧} (hT : Triangle.mk f g h ∈ distTriang C)
    (F₁ : HNFiltration C 𝒢.Q₁.P E₁) (F₂ : HNFiltration C 𝒢.Q₂.P E₂) (hn : 0 < F₂.n)
    (hlt : ∀ i, F₂.φ ⟨F₂.n - 1, by lia⟩ < F₁.φ i)
    (ih : ∀ {E' : C} {f' : F₂.chain.obj ⟨F₂.n - 1, by lia⟩ ⟶ E'} {g' : E' ⟶ E₁}
      {h' : E₁ ⟶ (F₂.chain.obj ⟨F₂.n - 1, by lia⟩)⟦(1 : ℤ)⟧},
      Triangle.mk f' g' h' ∈ distTriang C →
      ∃ G' : HNFiltration C 𝒢.P E',
        𝒢.IsGluedFiltration F₁ (F₂.prefix C (F₂.n - 1) (by lia)) G') :
    ∃ G : HNFiltration C 𝒢.P E, 𝒢.IsGluedFiltration F₁ F₂ G := by
  obtain ⟨f₂, q, h₂, hT₂⟩ := F₂.exists_last_triangle hn
  obtain ⟨E', i, β, δ, f', g', h', hTi, hT'⟩ := exists_peel_second hT hT₂
    (𝒢.hom_shift_eq_zero (F₂.semistable _) F₁ (fun i => (hlt i).le))
  obtain ⟨G', hG'⟩ := ih hT'
  have hB : 𝒢.P (F₂.φ ⟨F₂.n - 1, by lia⟩) (Triangle.mk i β δ).obj₃ :=
    𝒢.P_of_Q₂ (F₂.semistable _)
  have hlt' : ∀ j : Fin G'.n, F₂.φ ⟨F₂.n - 1, by lia⟩ < G'.φ j := by
    intro j
    rcases (hG'.exists_φ_iff (G'.φ j)).1 ⟨j, rfl⟩ with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [← hk]
      exact hlt k
    · rw [← hk]
      exact F₂.hφ (Fin.mk_lt_mk.mpr k.is_lt)
  refine ⟨G'.appendFactor C _ hTi (Iso.refl _) (Iso.refl _) _ hB hlt',
    ⟨fun x => ?_, fun h1 h2 => ?_, fun w hw => ?_⟩⟩
  · rw [HNFiltration.appendFactor_exists_φ_iff, hG'.exists_φ_iff, F₂.exists_φ_iff_prefix hn]
    tauto
  · exact not_isZero_appendFactor _ _ _ _ _ _ _ _
      (hG'.not_isZero h1 (fun k => h2 _)) (h2 _)
  · rw [HNFiltration.appendFactor_sum, hG'.sum_eq w hw, F₂.sum_factor_eq_prefix_add hn]
    simp only [Triangle.mk_obj₃]
    ring

/-- Removing the factors of `F₁` and `F₂` of lowest phase when the two phases agree. -/
theorem exists_isGluedFiltration_step_both {E E₁ E₂ : C} {f : E₂ ⟶ E} {g : E ⟶ E₁}
    {h : E₁ ⟶ E₂⟦(1 : ℤ)⟧} (hT : Triangle.mk f g h ∈ distTriang C)
    (F₁ : HNFiltration C 𝒢.Q₁.P E₁) (F₂ : HNFiltration C 𝒢.Q₂.P E₂) (hn₁ : 0 < F₁.n)
    (hn₂ : 0 < F₂.n) (heq : F₁.φ ⟨F₁.n - 1, by lia⟩ = F₂.φ ⟨F₂.n - 1, by lia⟩)
    (ih : ∀ {E' : C} {f' : F₂.chain.obj ⟨F₂.n - 1, by lia⟩ ⟶ E'}
      {g' : E' ⟶ F₁.chain.obj ⟨F₁.n - 1, by lia⟩}
      {h' : F₁.chain.obj ⟨F₁.n - 1, by lia⟩ ⟶ (F₂.chain.obj ⟨F₂.n - 1, by lia⟩)⟦(1 : ℤ)⟧},
      Triangle.mk f' g' h' ∈ distTriang C →
      ∃ G' : HNFiltration C 𝒢.P E', 𝒢.IsGluedFiltration (F₁.prefix C (F₁.n - 1) (by lia))
        (F₂.prefix C (F₂.n - 1) (by lia)) G') :
    ∃ G : HNFiltration C 𝒢.P E, 𝒢.IsGluedFiltration F₁ F₂ G := by
  obtain ⟨f₁, p, h₁, hT₁⟩ := F₁.exists_last_triangle hn₁
  obtain ⟨f₂, q, h₂, hT₂⟩ := F₂.exists_last_triangle hn₂
  obtain ⟨E', i, δ, f', g', h', hTi, hT'⟩ := exists_peel_first hT hT₁
  have hpre : ∀ k : Fin (F₁.n - 1), F₁.φ ⟨F₁.n - 1, by lia⟩ < F₁.φ ⟨k, by lia⟩ :=
    fun k => F₁.hφ (Fin.mk_lt_mk.mpr k.is_lt)
  obtain ⟨E'', i₂, β, δ₂, f'', g'', h'', hTi₂, hT''⟩ := exists_peel_second hT' hT₂
    (𝒢.hom_shift_eq_zero (F₂.semistable _) (F₁.prefix C (F₁.n - 1) (by lia))
      (fun k => by rw [← heq]; exact (hpre k).le))
  obtain ⟨G', hG'⟩ := ih hT''
  obtain ⟨Z, π, δ₃, hT₃, ⟨e⟩⟩ := exists_peel_both hTi₂ hTi
    (fun u => 𝒢.gluing _ (F₂.φ ⟨F₂.n - 1, by lia⟩ + 1) _ _ (by rw [heq])
      (F₁.semistable _) ((𝒢.Q₂.shift_iff _ _).1 (F₂.semistable _)) u)
  have hZ : 𝒢.P (F₁.φ ⟨F₁.n - 1, by lia⟩) (Triangle.mk (i₂ ≫ i) π δ₃).obj₃ :=
    ⟨_, _, F₁.semistable _, by rw [heq]; exact F₂.semistable _,
      ⟨e ≪≫ biprod.braiding _ _⟩⟩
  have hlt' : ∀ j : Fin G'.n, F₁.φ ⟨F₁.n - 1, by lia⟩ < G'.φ j := by
    intro j
    rcases (hG'.exists_φ_iff (G'.φ j)).1 ⟨j, rfl⟩ with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [← hk]
      exact hpre k
    · rw [← hk, heq]
      exact F₂.hφ (Fin.mk_lt_mk.mpr k.is_lt)
  refine ⟨G'.appendFactor C _ hT₃ (Iso.refl _) (Iso.refl _) _ hZ hlt',
    ⟨fun x => ?_, fun h1 h2 => ?_, fun w hw => ?_⟩⟩
  · rw [HNFiltration.appendFactor_exists_φ_iff, hG'.exists_φ_iff, F₁.exists_φ_iff_prefix hn₁,
      F₂.exists_φ_iff_prefix hn₂, ← heq]
    tauto
  · exact not_isZero_appendFactor _ _ _ _ _ _ _ _
      (hG'.not_isZero (fun k => h1 _) (fun k => h2 _))
      (fun hz => not_isZero_biprod_right (h1 _) (hz.of_iso e.symm))
  · rw [HNFiltration.appendFactor_sum, hG'.sum_eq w hw, F₁.sum_factor_eq_prefix_add hn₁,
      F₂.sum_factor_eq_prefix_add hn₂]
    simp only [Triangle.mk_obj₃]
    rw [hw.iso_eq (e ≪≫ biprod.braiding _ _),
      hw.biprod_eq (F₁.φ ⟨F₁.n - 1, by lia⟩) _ _ (F₁.semistable _)
        (by rw [heq]; exact F₂.semistable _)]
    ring

theorem exists_isGluedFiltration_aux (N : ℕ) :
    ∀ {E E₁ E₂ : C} {f : E₂ ⟶ E} {g : E ⟶ E₁} {h : E₁ ⟶ E₂⟦(1 : ℤ)⟧},
      Triangle.mk f g h ∈ distTriang C →
      ∀ (F₁ : HNFiltration C 𝒢.Q₁.P E₁) (F₂ : HNFiltration C 𝒢.Q₂.P E₂),
      F₁.n + F₂.n ≤ N → ∃ G : HNFiltration C 𝒢.P E, 𝒢.IsGluedFiltration F₁ F₂ G := by
  induction N with
  | zero =>
    intro E E₁ E₂ f g h hT F₁ F₂ hN
    exact 𝒢.exists_isGluedFiltration_of_n_eq_zero hT F₁ F₂ (by lia) (by lia)
  | succ N ih =>
    intro E E₁ E₂ f g h hT F₁ F₂ hN
    by_cases hn₁ : F₁.n = 0
    · by_cases hn₂ : F₂.n = 0
      · exact 𝒢.exists_isGluedFiltration_of_n_eq_zero hT F₁ F₂ hn₁ hn₂
      · exact 𝒢.exists_isGluedFiltration_step_second hT F₁ F₂ (by lia)
          (fun i => (Fin.elim0 (i.cast hn₁)))
          (fun hT' => ih hT' _ _ (by change F₁.n + (F₂.n - 1) ≤ N; lia))
    · by_cases hn₂ : F₂.n = 0
      · exact 𝒢.exists_isGluedFiltration_step_first hT F₁ F₂ (by lia)
          (fun i => (Fin.elim0 (i.cast hn₂)))
          (fun hT' => ih hT' _ _ (by change F₁.n - 1 + F₂.n ≤ N; lia))
      · have h₁ : 0 < F₁.n := by lia
        have h₂ : 0 < F₂.n := by lia
        rcases lt_trichotomy (F₁.φ ⟨F₁.n - 1, by lia⟩) (F₂.φ ⟨F₂.n - 1, by lia⟩) with
          hab | hab | hab
        · exact 𝒢.exists_isGluedFiltration_step_first hT F₁ F₂ h₁
            (fun i => hab.trans_le (F₂.phase_mem_range C h₂ i).1)
            (fun hT' => ih hT' _ _ (by change F₁.n - 1 + F₂.n ≤ N; lia))
        · exact 𝒢.exists_isGluedFiltration_step_both hT F₁ F₂ h₁ h₂ hab
            (fun hT' => ih hT' _ _ (by change F₁.n - 1 + (F₂.n - 1) ≤ N; lia))
        · exact 𝒢.exists_isGluedFiltration_step_second hT F₁ F₂ h₂
            (fun i => hab.trans_le (F₁.phase_mem_range C h₁ i).1)
            (fun hT' => ih hT' _ _ (by change F₁.n + (F₂.n - 1) ≤ N; lia))

/-- **Gluing HN filtrations.** HN filtrations of the two pieces of a decomposition triangle
glue to an HN filtration of the middle object for the glued slices. -/
theorem exists_isGluedFiltration {E E₁ E₂ : C} {f : E₂ ⟶ E} {g : E ⟶ E₁}
    {h : E₁ ⟶ E₂⟦(1 : ℤ)⟧} (hT : Triangle.mk f g h ∈ distTriang C)
    (F₁ : HNFiltration C 𝒢.Q₁.P E₁) (F₂ : HNFiltration C 𝒢.Q₂.P E₂) :
    ∃ G : HNFiltration C 𝒢.P E, 𝒢.IsGluedFiltration F₁ F₂ G :=
  𝒢.exists_isGluedFiltration_aux _ hT F₁ F₂ le_rfl

/-- The glued slicing. -/
def slicing : Slicing C where
  P := 𝒢.P
  closedUnderIso := inferInstance
  zero_mem := 𝒢.zero_mem
  shift_iff := 𝒢.shift_iff
  hom_vanishing := 𝒢.hom_vanishing
  hn_exists E := by
    obtain ⟨E₁, E₂, f, g, h, hT, h₁, h₂⟩ := 𝒢.sod.exists_triangle E
    obtain ⟨F₁⟩ := 𝒢.Q₁.hn_exists E₁ h₁
    obtain ⟨F₂⟩ := 𝒢.Q₂.hn_exists E₂ h₂
    obtain ⟨G, -⟩ := 𝒢.exists_isGluedFiltration hT F₁ F₂
    exact ⟨G⟩

@[simp]
theorem slicing_P : 𝒢.slicing.P = 𝒢.P := rfl

end SlicingGluingData

end CategoryTheory.Triangulated
