/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Symmetry.Combined.Effective
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.MassHom.Stable
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Separation.Hausdorff

/-!
# Isolation in a fibre of the central charge map

Let `S` be a set of stability conditions (a connected component) and `Ψ` a map from
stability conditions to a Hausdorff space which is constant on the orbits of the even shifts
`deck k`. The **fibre** of `τ` is the set of `η ∈ S` with `Z_η = Z_τ`. The stability
condition `τ` is **isolated in its fibre** for `Ψ` if every sequence in its fibre along which
`Ψ` converges to `Ψ τ` consists, from some index on, of even shifts of `τ`.

The two criteria for isolation:

* **Finitely many sheets** (`isIsolatedInFibre_of_finite_sheets`). Suppose that a sequence in
  the fibre along which `Ψ` converges to `Ψ τ` has convergent generator masses `m(G)` and support
  constants `c`, that `Ψ` separates `τ` from the points of its fibre which are not even shifts of
  `τ`, and that for every bound `B` the points of the fibre with `m(G) ≤ B` and `c ≥ 1/B` lie in
  finitely many orbits of the even shifts. Then `τ` is isolated in its fibre.
* **Determining stable objects** (`isIsolatedInFibre_of_determines`). A finite set `T` of
  objects *determines* `τ` if every point of the fibre at which each object of `T` is stable is
  an even shift of `τ`. If moreover each object of `T` stays stable, eventually, along every
  sequence of the fibre along which `Ψ` converges to `Ψ τ`, then `τ` is isolated in its fibre.

The map `Ψ` is a parameter. In the application it is the map recording the normalized masses of
the marked objects, the central charge up to rotation and the stable norm; for that map the
hypotheses on the masses and support constants are consequences of its definition, and the
stability of an object whose class is an extreme point of a face of the unit ball of the
stable norm is the convex statement `card_le_one_of_mem_extremePoints`.

## Main definitions

* `IsEvenShiftOf η τ`: `η = deck k • τ` for some integer `k`.
* `IsIsolatedInFibre S Ψ τ`: isolation of `τ` in its fibre.
* `Determines S T τ`: the objects of `T` determine `τ` in its fibre.

## Main statements

* `isIsolatedInFibre_of_finite_sheets`: finitely many sheets of bounded mass give isolation.
* `isIsolatedInFibre_of_determines`: determining objects which stay stable give isolation.
-/

open Filter Topology
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Triangulated

namespace CategoryTheory.Triangulated.WeakStabilityCondition.StabilityCondition.GroupAction

noncomputable section

universe w u u'

variable {C : Type u} [Category.{w} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [IsTriangulated C]
variable {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ}

/-- An even shift does not change the central charge. -/
@[simp]
theorem deck_smul_Z (k : ℤ) (σ : StabilityCondition.WithClassMap C v) :
    (deck k • σ).Z = σ.Z := by
  ext a
  rw [smul_stab_Z, deck_mat]
  exact actC_one _

/-- `η` is an **even shift** of `τ`: `η = deck k • τ` for an integer `k`. The deck
transformation `deck k` moves every phase by `2k`. -/
def IsEvenShiftOf (η τ : StabilityCondition.WithClassMap C v) : Prop :=
  ∃ k : ℤ, η = deck k • τ

namespace IsEvenShiftOf

theorem refl (τ : StabilityCondition.WithClassMap C v) : IsEvenShiftOf τ τ :=
  ⟨0, by rw [deck_zero, one_smul]⟩

theorem symm {η τ : StabilityCondition.WithClassMap C v} (h : IsEvenShiftOf η τ) :
    IsEvenShiftOf τ η := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨-k, by rw [← mul_smul, deck_mul_deck, neg_add_cancel, deck_zero, one_smul]⟩

theorem trans {η ρ τ : StabilityCondition.WithClassMap C v} (h₁ : IsEvenShiftOf η ρ)
    (h₂ : IsEvenShiftOf ρ τ) : IsEvenShiftOf η τ := by
  obtain ⟨k, rfl⟩ := h₁
  obtain ⟨l, rfl⟩ := h₂
  exact ⟨k + l, by rw [← mul_smul, deck_mul_deck]⟩

theorem Z_eq {η τ : StabilityCondition.WithClassMap C v} (h : IsEvenShiftOf η τ) :
    η.Z = τ.Z := by
  obtain ⟨k, rfl⟩ := h
  exact deck_smul_Z k τ

end IsEvenShiftOf

variable {Y : Type*} [TopologicalSpace Y]

/-- **Isolation in the fibre.** `τ` is isolated in its fibre, for the set `S` and the map `Ψ`,
if every sequence `η` of points of `S` with the central charge of `τ` and `Ψ (η i) → Ψ τ`
consists of even shifts of `τ` from some index on. -/
def IsIsolatedInFibre (S : Set (StabilityCondition.WithClassMap C v))
    (Ψ : StabilityCondition.WithClassMap C v → Y) (τ : StabilityCondition.WithClassMap C v) :
    Prop :=
  ∀ η : ℕ → StabilityCondition.WithClassMap C v, (∀ i, η i ∈ S) → (∀ i, (η i).Z = τ.Z) →
    Tendsto (Ψ ∘ η) atTop (𝓝 (Ψ τ)) → ∀ᶠ i in atTop, IsEvenShiftOf (η i) τ

/-- **Finitely many sheets give isolation.** Let `S` be preserved by the even shifts and `Ψ`
constant on their orbits, with values in a Hausdorff space. Suppose that

* along every sequence of the fibre of `τ` with `Ψ (η i) → Ψ τ`, the generator masses `mG` and
  the support constants `c` converge to their values at `τ`, and `c τ > 0`;
* a point of the fibre with `Ψ η = Ψ τ` is an even shift of `τ`;
* for every `B > 0` the points of the fibre with `mG η ≤ B` and `1/B ≤ c η` are even shifts of
  the points of a finite set.

Then `τ` is isolated in its fibre. -/
theorem isIsolatedInFibre_of_finite_sheets [T2Space Y]
    {S : Set (StabilityCondition.WithClassMap C v)} {Ψ : StabilityCondition.WithClassMap C v → Y}
    {τ : StabilityCondition.WithClassMap C v}
    (hS : ∀ (k : ℤ) σ, σ ∈ S → deck k • σ ∈ S) (hΨ : ∀ (k : ℤ) σ, Ψ (deck k • σ) = Ψ σ)
    (mG c : StabilityCondition.WithClassMap C v → ℝ) (hc : 0 < c τ)
    (hlim : ∀ η : ℕ → StabilityCondition.WithClassMap C v, (∀ i, η i ∈ S) →
      (∀ i, (η i).Z = τ.Z) → Tendsto (Ψ ∘ η) atTop (𝓝 (Ψ τ)) →
        Tendsto (mG ∘ η) atTop (𝓝 (mG τ)) ∧ Tendsto (c ∘ η) atTop (𝓝 (c τ)))
    (hinj : ∀ η ∈ S, η.Z = τ.Z → Ψ η = Ψ τ → IsEvenShiftOf η τ)
    (hfin : ∀ B : ℝ, 0 < B → ∃ F : Finset (StabilityCondition.WithClassMap C v),
      ∀ η ∈ S, η.Z = τ.Z → mG η ≤ B → 1 / B ≤ c η → ∃ η₀ ∈ F, IsEvenShiftOf η η₀) :
    IsIsolatedInFibre S Ψ τ := by
  intro η hηS hηZ hΨη
  obtain ⟨hm, hcl⟩ := hlim η hηS hηZ hΨη
  -- A bound `B` which the sequence eventually satisfies.
  set B : ℝ := max (|mG τ| + 1) (2 / c τ) with hB
  have hBpos : 0 < B := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hev_m : ∀ᶠ i in atTop, mG (η i) ≤ B :=
    (hm.eventually (gt_mem_nhds (show mG τ < |mG τ| + 1 by
      linarith [le_abs_self (mG τ)]))).mono fun i hi => le_trans hi.le (le_max_left _ _)
  have hev_c : ∀ᶠ i in atTop, 1 / B ≤ c (η i) := by
    have hlt : c τ / 2 < c τ := half_lt_self hc
    refine (hcl.eventually (lt_mem_nhds hlt)).mono fun i hi => ?_
    have h1 : 1 / B ≤ c τ / 2 := by
      rw [div_le_iff₀ hBpos]
      have : 2 / c τ ≤ B := le_max_right _ _
      have h2 : 2 / c τ * (c τ / 2) = 1 := by field_simp
      nlinarith [h2]
    exact h1.trans hi.le
  obtain ⟨F, hF⟩ := hfin B hBpos
  have hsheet : ∀ᶠ i in atTop, ∃ η₀ ∈ F, IsEvenShiftOf (η i) η₀ :=
    (hev_m.and hev_c).mono fun i hi => hF (η i) (hηS i) (hηZ i) hi.1 hi.2
  -- Each sheet other than that of `τ` is visited only finitely often.
  have hsheet_τ : ∀ η₀ ∈ F, ∀ᶠ i in atTop, IsEvenShiftOf (η i) η₀ → IsEvenShiftOf (η i) τ := by
    intro η₀ _
    by_contra hfreq
    rw [not_eventually] at hfreq
    simp only [not_imp] at hfreq
    -- `Ψ` is constant on the sheet, so `Ψ η₀ = Ψ τ`.
    have hval : Ψ η₀ = Ψ τ := by
      refine (tendsto_nhds_unique_of_frequently_eq (tendsto_const_nhds (x := Ψ η₀)) hΨη
        (hfreq.mono fun i hi => ?_))
      obtain ⟨k, hk⟩ := hi.1
      simp only [Function.comp_apply, hk, hΨ]
    obtain ⟨i, hi, hni⟩ := hfreq.exists
    have hη₀S : η₀ ∈ S := by
      obtain ⟨k, hk⟩ := hi.symm
      rw [hk]; exact hS k _ (hηS i)
    have hη₀Z : η₀.Z = τ.Z := hi.symm.Z_eq.trans (hηZ i)
    exact hni (hi.trans (hinj η₀ hη₀S hη₀Z hval))
  have hall := (Filter.eventually_all_finset F).mpr hsheet_τ
  filter_upwards [hsheet, hall] with i hi hall_i
  obtain ⟨η₀, hη₀F, hη₀⟩ := hi
  exact hall_i η₀ hη₀F hη₀

/-- **Determining objects.** A finite set `T` of objects **determines** `τ` in `S` if every
point of `S` with the central charge of `τ` at which each object of `T` is stable (of some
phase) is an even shift of `τ`. -/
def Determines (S : Set (StabilityCondition.WithClassMap C v)) (T : Finset C)
    (τ : StabilityCondition.WithClassMap C v) : Prop :=
  ∀ η ∈ S, η.Z = τ.Z → (∀ E ∈ T, ∃ φ : ℝ, η.slicing.IsStableAt φ E) → IsEvenShiftOf η τ

/-- **Determining objects which stay stable give isolation.** If `T` determines `τ`, and each
object of `T` is stable at `η i` for all large `i` along every sequence of the fibre of `τ` with
`Ψ (η i) → Ψ τ`, then `τ` is isolated in its fibre. -/
theorem isIsolatedInFibre_of_determines {S : Set (StabilityCondition.WithClassMap C v)}
    {Ψ : StabilityCondition.WithClassMap C v → Y} {τ : StabilityCondition.WithClassMap C v}
    {T : Finset C} (hT : Determines S T τ)
    (hstable : ∀ E ∈ T, ∀ η : ℕ → StabilityCondition.WithClassMap C v, (∀ i, η i ∈ S) →
      (∀ i, (η i).Z = τ.Z) → Tendsto (Ψ ∘ η) atTop (𝓝 (Ψ τ)) →
        ∀ᶠ i in atTop, ∃ φ : ℝ, (η i).slicing.IsStableAt φ E) :
    IsIsolatedInFibre S Ψ τ := by
  intro η hηS hηZ hΨη
  have hall := (Filter.eventually_all_finset T).mpr fun E hE => hstable E hE η hηS hηZ hΨη
  exact hall.mono fun i hi => hT (η i) (hηS i) (hηZ i) hi

end

end CategoryTheory.Triangulated.WeakStabilityCondition.StabilityCondition.GroupAction
