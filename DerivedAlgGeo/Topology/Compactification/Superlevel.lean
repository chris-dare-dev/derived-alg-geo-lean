/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Maps.OpenQuotient
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Compactifications cut out by a positive function

Let `J : X → Y` be a continuous injective map with dense range into a compact Hausdorff
space, and let `c : Y → ℝ` be a continuous function which is positive on the range of `J`.
If every superlevel set `{x | ε ≤ c (J x)}` with `ε > 0` is compact, then `J` is an open
embedding whose range is exactly `{y | 0 < c y}`; this open set is dense, so `Y` is a
compactification of `X` with boundary `{c = 0}`. The converse holds as well.

This is the point-set core of compactification theorems in which a space is embedded in a
compact space of invariants and `c` measures the distance to the boundary.

## Main statements

* `Topology.range_eq_pos_of_isCompact_superlevel`: the range of `J` is `{c > 0}`.
* `Topology.isOpenEmbedding_of_isCompact_superlevel`: `J` is an open embedding.
* `Topology.isOpenEmbedding_and_range_eq_iff`: the two hypotheses are also necessary.
-/

open Set Filter Topology

namespace Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

section

variable [T2Space Y] {J : X → Y} {c : Y → ℝ}

/-- Under the hypotheses of the compactification theorem, every point at which `c` exceeds
`ε` lies in the image of the superlevel set `{x | ε ≤ c (J x)}`. -/
theorem superlevel_subset_image (hJ : Continuous J) (hdense : DenseRange J)
    (hc : Continuous c) {ε : ℝ} (hK : IsCompact {x | ε ≤ c (J x)}) :
    {y | ε < c y} ⊆ J '' {x | ε ≤ c (J x)} := by
  intro y hy
  have hclosed : IsClosed (J '' {x | ε ≤ c (J x)}) := (hK.image hJ).isClosed
  have hopen : IsOpen {y : Y | ε < c y} := isOpen_lt continuous_const hc
  have hsub : {y : Y | ε < c y} ∩ range J ⊆ J '' {x | ε ≤ c (J x)} := by
    rintro _ ⟨hlt, x, rfl⟩
    exact ⟨x, show ε ≤ c (J x) from le_of_lt hlt, rfl⟩
  have hy' : y ∈ closure ({y : Y | ε < c y} ∩ range J) :=
    hopen.inter_closure ⟨hy, hdense.closure_eq ▸ mem_univ y⟩
  exact hclosed.closure_subset_iff.mpr hsub hy'

/-- **Compactification by a positive function, range.** If `J` is continuous with dense range
in a Hausdorff space, `c` is continuous and positive on the range of `J`, and every superlevel
set `{x | ε ≤ c (J x)}` with `ε > 0` is compact, then the range of `J` is `{y | 0 < c y}`. -/
theorem range_eq_pos_of_isCompact_superlevel (hJ : Continuous J) (hdense : DenseRange J)
    (hc : Continuous c) (hpos : ∀ x, 0 < c (J x))
    (hK : ∀ ε > 0, IsCompact {x | ε ≤ c (J x)}) :
    range J = {y | 0 < c y} := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact hpos x
  · intro hy
    have hε : (0 : ℝ) < c y / 2 := half_pos hy
    obtain ⟨x, -, rfl⟩ :=
      superlevel_subset_image hJ hdense hc (hK _ hε) (show c y / 2 < c y from half_lt_self hy)
    exact ⟨x, rfl⟩

/-- **Compactification by a positive function, embedding.** Under the hypotheses of
`range_eq_pos_of_isCompact_superlevel`, an injective `J` is an open embedding. -/
theorem isOpenEmbedding_of_isCompact_superlevel (hJ : Continuous J) (hinj : Function.Injective J)
    (hdense : DenseRange J) (hc : Continuous c) (hpos : ∀ x, 0 < c (J x))
    (hK : ∀ ε > 0, IsCompact {x | ε ≤ c (J x)}) :
    IsOpenEmbedding J := by
  refine .of_continuous_injective_isOpenMap hJ hinj fun V hV => ?_
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hxV, rfl⟩
  set ε := c (J x) / 2 with hε_def
  have hε : 0 < ε := half_pos (hpos x)
  have hKε := hK ε hε
  -- The image of the part of the superlevel set outside `V` is closed and misses `J x`.
  have hbad : IsClosed (J '' ({x' | ε ≤ c (J x')} \ V)) :=
    ((hKε.diff hV).image hJ).isClosed
  have hx_notin : J x ∉ J '' ({x' | ε ≤ c (J x')} \ V) := by
    rintro ⟨x', ⟨-, hx'V⟩, hx'⟩
    exact hx'V (hinj hx' ▸ hxV)
  have hnhds : {y : Y | ε < c y} ∩ (J '' ({x' | ε ≤ c (J x')} \ V))ᶜ ∈ 𝓝 (J x) :=
    Filter.inter_mem ((isOpen_lt continuous_const hc).mem_nhds (half_lt_self (hpos x)))
      (hbad.isOpen_compl.mem_nhds hx_notin)
  refine Filter.mem_of_superset hnhds ?_
  rintro y ⟨hy, hyc⟩
  obtain ⟨x', hx'K, rfl⟩ := superlevel_subset_image hJ hdense hc hKε hy
  by_cases hx'V : x' ∈ V
  · exact ⟨x', hx'V, rfl⟩
  · exact absurd ⟨x', ⟨hx'K, hx'V⟩, rfl⟩ hyc

/-- The set `{y | 0 < c y}` of the compactification theorem is dense: it contains the dense
range of `J`. -/
theorem dense_pos_of_isCompact_superlevel (hJ : Continuous J) (hdense : DenseRange J)
    (hc : Continuous c) (hpos : ∀ x, 0 < c (J x))
    (hK : ∀ ε > 0, IsCompact {x | ε ≤ c (J x)}) :
    Dense {y | 0 < c y} := by
  rw [← range_eq_pos_of_isCompact_superlevel hJ hdense hc hpos hK]
  exact hdense

end

/-- **Compactification by a positive function, both directions.** Let `J : X → Y` be continuous,
injective and with dense range in a compact Hausdorff space, and let `c` be continuous and
positive on the range of `J`. Then `J` is an open embedding with range `{y | 0 < c y}` if and
only if every superlevel set `{x | ε ≤ c (J x)}` with `ε > 0` is compact. -/
theorem isOpenEmbedding_and_range_eq_iff [CompactSpace Y] [T2Space Y] {J : X → Y} {c : Y → ℝ}
    (hJ : Continuous J) (hinj : Function.Injective J) (hdense : DenseRange J)
    (hc : Continuous c) (hpos : ∀ x, 0 < c (J x)) :
    (IsOpenEmbedding J ∧ range J = {y | 0 < c y}) ↔ ∀ ε > 0, IsCompact {x | ε ≤ c (J x)} := by
  constructor
  · rintro ⟨hemb, hrange⟩ ε hε
    have hclosed : IsClosed {y : Y | ε ≤ c y} := isClosed_le continuous_const hc
    have hsub : {y : Y | ε ≤ c y} ⊆ range J := by
      rw [hrange]
      intro y hy
      exact lt_of_lt_of_le hε hy
    have : {x | ε ≤ c (J x)} = J ⁻¹' {y : Y | ε ≤ c y} := rfl
    rw [this, hemb.isInducing.isCompact_preimage_iff hsub]
    exact hclosed.isCompact
  · intro hK
    exact ⟨isOpenEmbedding_of_isCompact_superlevel hJ hinj hdense hc hpos hK,
      range_eq_pos_of_isCompact_superlevel hJ hdense hc hpos hK⟩

end Topology
