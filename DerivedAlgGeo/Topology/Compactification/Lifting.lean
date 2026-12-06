/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.DenseEmbedding

/-!
# Lifting an open embedding through a projection

Let `π : Y' → Y` be continuous, `Y'` Hausdorff, and let `J' : X → Y'` be continuous with dense
range. If `π ∘ J'` is an open embedding, then so is `J'`, the fibre of `π` over each point of
the range of `π ∘ J'` is a single point, and `π` maps the complement of the range of `J'`
onto the complement of the range of `π ∘ J'` when it is surjective. If moreover a continuous
section `s` of `π` recovers `J'` from `π ∘ J'`, then `π` is a homeomorphism.

This is the situation of a compactification `Y'` which records more invariants than a
coarser one `Y`: an embedding into the coarser one lifts, and the finer one adds nothing when
the extra invariants are a continuous function of the others.
-/

open Set Filter Topology

namespace Topology

variable {X Y Y' : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Y']
  [T2Space Y'] {π : Y' → Y} {J' : X → Y'}

/-- If `π ∘ J'` is an open embedding and `J'` has dense range, the fibre of `π` over a point
`π (J' x)` is the single point `J' x`. -/
theorem eq_of_isOpenEmbedding_comp (hπ : Continuous π) (hJ' : Continuous J')
    (hdense : DenseRange J') (hemb : IsOpenEmbedding (π ∘ J')) {γ : Y'} {x : X}
    (hγ : π γ = π (J' x)) : γ = J' x := by
  have : NeBot (comap J' (𝓝 γ)) := comap_neBot fun t ht => by
    rcases mem_closure_iff_nhds.1 (hdense γ) t ht with ⟨_, ⟨ha, a, rfl⟩⟩
    exact ⟨a, ha⟩
  have h1 : Tendsto (π ∘ J') (comap J' (𝓝 γ)) (𝓝 ((π ∘ J') x)) := by
    have := (hπ.tendsto γ).comp (tendsto_comap (f := J') (x := 𝓝 γ))
    rwa [hγ] at this
  have h2 : Tendsto id (comap J' (𝓝 γ)) (𝓝 x) :=
    hemb.isInducing.tendsto_nhds_iff.mpr h1
  have h3 : Tendsto J' (comap J' (𝓝 γ)) (𝓝 (J' x)) := (hJ'.tendsto x).comp h2
  exact tendsto_nhds_unique tendsto_comap h3

/-- The range of `J'` is the inverse image under `π` of the range of `π ∘ J'`. -/
theorem preimage_range_comp_eq_range (hπ : Continuous π) (hJ' : Continuous J')
    (hdense : DenseRange J') (hemb : IsOpenEmbedding (π ∘ J')) :
    π ⁻¹' range (π ∘ J') = range J' := by
  ext γ
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, (eq_of_isOpenEmbedding_comp hπ hJ' hdense hemb hx.symm).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x, rfl⟩

/-- **Lifting an open embedding.** If `π ∘ J'` is an open embedding and `J'` is continuous with
dense range in a Hausdorff space, then `J'` is an open embedding. -/
theorem isOpenEmbedding_of_isOpenEmbedding_comp (hπ : Continuous π) (hJ' : Continuous J')
    (hdense : DenseRange J') (hemb : IsOpenEmbedding (π ∘ J')) : IsOpenEmbedding J' := by
  have hind : IsInducing J' := IsInducing.of_comp hJ' hπ hemb.isInducing
  have hinj : Function.Injective J' := hemb.injective.of_comp
  refine ⟨⟨hind, hinj⟩, ?_⟩
  rw [← preimage_range_comp_eq_range hπ hJ' hdense hemb]
  exact hemb.isOpen_range.preimage hπ

/-- A surjective `π` maps the complement of the range of `J'` onto the complement of the range
of `π ∘ J'`: the boundary of the finer compactification lies exactly over the boundary of the
coarser one. -/
theorem image_compl_range_eq (hπ : Continuous π) (hJ' : Continuous J')
    (hdense : DenseRange J') (hemb : IsOpenEmbedding (π ∘ J'))
    (hsurj : Function.Surjective π) :
    π '' (range J')ᶜ = (range (π ∘ J'))ᶜ := by
  rw [← preimage_range_comp_eq_range hπ hJ' hdense hemb, ← preimage_compl,
    image_preimage_eq _ hsurj]

/-- **The finer compactification adds nothing.** If `s : Y → Y'` is continuous and
`s ∘ π ∘ J' = J'`, `J'` has dense range, `π` is continuous and surjective and `Y` is
Hausdorff, then `π` is a homeomorphism with inverse `s`. -/
def homeomorphOfSection [T2Space Y] (hπ : Continuous π)
    (hdense : DenseRange J') (hsurj : Function.Surjective π) {s : Y → Y'} (hs : Continuous s)
    (hsJ : s ∘ π ∘ J' = J') : Y' ≃ₜ Y where
  toFun := π
  invFun := s
  left_inv := by
    have : s ∘ π = id := hdense.equalizer (hs.comp hπ) continuous_id hsJ
    exact congrFun this
  right_inv := by
    have hd : DenseRange (π ∘ J') := hsurj.denseRange.comp hdense hπ
    have : π ∘ s = id := hd.equalizer (hπ.comp hs) continuous_id
      (by rw [Function.comp_assoc, hsJ]; rfl)
    exact congrFun this
  continuous_toFun := hπ
  continuous_invFun := hs

omit [TopologicalSpace X] in
@[simp]
theorem homeomorphOfSection_apply [T2Space Y] (hπ : Continuous π)
    (hdense : DenseRange J') (hsurj : Function.Surjective π) {s : Y → Y'} (hs : Continuous s)
    (hsJ : s ∘ π ∘ J' = J') (γ : Y') :
    homeomorphOfSection hπ hdense hsurj hs hsJ γ = π γ :=
  rfl

end Topology
