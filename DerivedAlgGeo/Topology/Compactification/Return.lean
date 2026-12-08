/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Sequences
import Mathlib.Topology.Maps.OpenQuotient

/-!
# Returns of a map, and open embeddings into a compactification

A *return* of a map `f : X → Y` at a point `τ` is a sequence in `X` which leaves every
compact subset of `X` while its image under `f` converges to `f τ`. A continuous injective
map with dense range from a locally compact space into a Hausdorff space, both first
countable, is an open embedding exactly when it has no return. Returns of a map which
factors through a compactification can be followed into that compactification.

## Main definitions and statements

* `Topology.IsReturn f τ x`: the sequence `x` is a return of `f` at `τ`.
* `Topology.isOpenEmbedding_iff_forall_not_isReturn`: no returns iff open embedding.
* `Topology.IsReturn.apply_eq_of_mapClusterPt`, `Topology.IsReturn.exists_subseq_isReturn`:
  following a return through a factorization `f = f̄ ∘ j`.
* `Topology.isOpen_of_denseRange_of_isCompact_image`: a dense image which is locally the
  image of compact sets is open.
-/

open Set Filter Topology

namespace Topology

variable {X Y T : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace T]

/-- A *return* of `f` at `τ` is a sequence which leaves every compact subset of `X` (it tends
to the cocompact filter) while its image under `f` converges to `f τ`. -/
def IsReturn (f : X → Y) (τ : X) (x : ℕ → X) : Prop :=
  Tendsto x atTop (cocompact X) ∧ Tendsto (f ∘ x) atTop (𝓝 (f τ))

/-- A subsequence of a return is a return. -/
theorem IsReturn.comp_strictMono {f : X → Y} {τ : X} {x : ℕ → X} (h : IsReturn f τ x)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : IsReturn f τ (x ∘ φ) :=
  ⟨h.1.comp hφ.tendsto_atTop, h.2.comp hφ.tendsto_atTop⟩

/-- An open embedding of a weakly locally compact space has no return. -/
theorem IsOpenEmbedding.not_isReturn [WeaklyLocallyCompactSpace X] {f : X → Y}
    (hf : IsOpenEmbedding f) (τ : X) (x : ℕ → X) : ¬ IsReturn f τ x := by
  rintro ⟨hco, hlim⟩
  have hx : Tendsto x atTop (𝓝 τ) := hf.isInducing.tendsto_nhds_iff.mpr hlim
  obtain ⟨K, hKc, hKn⟩ := exists_compact_mem_nhds τ
  have h1 : ∀ᶠ n in atTop, x n ∈ K := hx hKn
  have h2 : ∀ᶠ n in atTop, x n ∈ Kᶜ := hco (hKc.compl_mem_cocompact)
  obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
  exact hn2 hn1

/-- A dense image which near each of its points is contained in the image of a compact set is
open: if `O ∩ range f ⊆ f '' K` with `O` a neighbourhood of `f τ` and `K` compact, then a
neighbourhood of `f τ` lies in `f '' K`. -/
theorem interior_subset_image_of_denseRange [T2Space Y] {f : X → Y} (hf : Continuous f)
    (hdense : DenseRange f) {O : Set Y} {K : Set X} (hK : IsCompact K)
    (hO : O ∩ range f ⊆ f '' K) : interior O ⊆ f '' K := by
  intro y hy
  have hclosed : IsClosed (f '' K) := (hK.image hf).isClosed
  have h1 : y ∈ closure (interior O ∩ range f) :=
    isOpen_interior.inter_closure ⟨hy, hdense.closure_eq ▸ mem_univ y⟩
  refine hclosed.closure_subset_iff.mpr ?_ h1
  exact fun z hz => hO ⟨interior_subset hz.1, hz.2⟩

/-- **No returns gives an open embedding.** Let `f : X → Y` be continuous, injective and with
dense range, where `X` is weakly locally compact and first countable and `Y` is Hausdorff and
first countable. If `f` has no return then `f` is an open embedding. -/
theorem isOpenEmbedding_of_forall_not_isReturn [WeaklyLocallyCompactSpace X]
    [FirstCountableTopology X] [T2Space Y] [FirstCountableTopology Y] {f : X → Y}
    (hf : Continuous f) (hinj : Function.Injective f) (hdense : DenseRange f)
    (hret : ∀ τ x, ¬ IsReturn f τ x) : IsOpenEmbedding f := by
  refine .of_continuous_injective_isOpenMap hf hinj fun V hV => ?_
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨τ, hτV, rfl⟩
  obtain ⟨K, hKc, hKn⟩ := exists_compact_mem_nhds τ
  set U := V ∩ interior K
  have hUo : IsOpen U := hV.inter isOpen_interior
  have hτU : τ ∈ U := ⟨hτV, mem_interior_iff_mem_nhds.mpr hKn⟩
  -- Some neighbourhood of `f τ` meets the range of `f` only inside `f '' U`.
  have key : ∃ O ∈ 𝓝 (f τ), O ∩ range f ⊆ f '' U := by
    by_contra hcon
    push Not at hcon
    obtain ⟨B, hB, hBanti⟩ := (𝓝 (f τ)).exists_antitone_basis
    have hchoice : ∀ n, ∃ x : X, f x ∈ B n ∧ x ∉ U := by
      intro n
      obtain ⟨y, ⟨hyB, x, rfl⟩, hyU⟩ := not_subset.mp (hcon (B n) (hB.mem_of_mem trivial))
      exact ⟨x, hyB, fun hxU => hyU ⟨x, hxU, rfl⟩⟩
    choose x hxB hxU using hchoice
    have hlim : Tendsto (f ∘ x) atTop (𝓝 (f τ)) := by
      rw [hB.tendsto_right_iff]
      intro n _
      filter_upwards [eventually_ge_atTop n] with k hk using hBanti hk (hxB k)
    by_cases hco : Tendsto x atTop (cocompact X)
    · exact hret τ x ⟨hco, hlim⟩
    · obtain ⟨s, hs, hfreq⟩ := not_tendsto_iff_exists_frequently_notMem.mp hco
      obtain ⟨L, hLc, hLs⟩ := mem_cocompact.mp hs
      have hfreqL : ∃ᶠ n in atTop, x n ∈ L :=
        hfreq.mono fun n hn => by
          by_contra hnL
          exact hn (hLs hnL)
      obtain ⟨φ, hφ, hφL⟩ := extraction_of_frequently_atTop hfreqL
      obtain ⟨a, -, ψ, hψ, ha⟩ := hLc.tendsto_subseq hφL
      have hfa : f a = f τ :=
        tendsto_nhds_unique ((hf.tendsto a).comp ha)
          (hlim.comp ((hφ.comp hψ).tendsto_atTop))
      have haτ : a = τ := hinj hfa
      subst haτ
      obtain ⟨n, hn⟩ := (ha.eventually_mem (hUo.mem_nhds hτU)).exists
      exact hxU _ hn
  obtain ⟨O, hO, hOU⟩ := key
  have hOK : O ∩ range f ⊆ f '' K := hOU.trans (image_mono inter_subset_right |>.trans
    (image_mono interior_subset))
  have hint := interior_subset_image_of_denseRange hf hdense hKc hOK
  refine mem_of_superset (inter_mem (interior_mem_nhds.mpr hO) (interior_mem_nhds.mpr hO)) ?_
  rintro y ⟨hy, -⟩
  obtain ⟨x, -, rfl⟩ := hint hy
  obtain ⟨x', hx'U, hx'⟩ := hOU ⟨interior_subset hy, x, rfl⟩
  exact ⟨x', hx'U.1, hx'⟩

/-- **Open embeddings and returns.** A continuous injective map with dense range from a weakly
locally compact first-countable space to a first-countable Hausdorff space is an open
embedding if and only if it has no return. -/
theorem isOpenEmbedding_iff_forall_not_isReturn [WeaklyLocallyCompactSpace X]
    [FirstCountableTopology X] [T2Space Y] [FirstCountableTopology Y] {f : X → Y}
    (hf : Continuous f) (hinj : Function.Injective f) (hdense : DenseRange f) :
    IsOpenEmbedding f ↔ ∀ τ x, ¬ IsReturn f τ x :=
  ⟨fun h => h.not_isReturn, isOpenEmbedding_of_forall_not_isReturn hf hinj hdense⟩

/-- **Following a return.** If `f = f̄ ∘ j` with `f̄` continuous into a Hausdorff space and `x`
is a return of `f` at `τ`, then `f̄` takes the value `f τ` at every cluster point of `j ∘ x`. -/
theorem IsReturn.apply_eq_of_mapClusterPt [T2Space T] {f : X → T} {j : X → Y} {fbar : Y → T}
    (hfbar : Continuous fbar) (hfac : f = fbar ∘ j) {τ : X} {x : ℕ → X}
    (hx : IsReturn f τ x) {y : Y} (hy : MapClusterPt y atTop (j ∘ x)) :
    fbar y = f τ := by
  have h1 : MapClusterPt (fbar y) atTop (fbar ∘ (j ∘ x)) :=
    hy.continuousAt_comp hfbar.continuousAt
  have h2 : Tendsto (fbar ∘ (j ∘ x)) atTop (𝓝 (f τ)) := by
    subst hfac
    exact hx.2
  exact eq_of_nhds_neBot (ClusterPt.mono h1 h2)

/-- **Following a return into the compactification.** If moreover the cluster point is
`j τ'`, then `f τ' = f τ` and a subsequence of the return is a return of `j` at `τ'`. -/
theorem IsReturn.exists_subseq_isReturn [T2Space T] [FirstCountableTopology Y]
    {f : X → T} {j : X → Y} {fbar : Y → T} (hfbar : Continuous fbar) (hfac : f = fbar ∘ j)
    {τ : X} {x : ℕ → X} (hx : IsReturn f τ x) {τ' : X}
    (hy : MapClusterPt (j τ') atTop (j ∘ x)) :
    f τ' = f τ ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsReturn j τ' (x ∘ φ) := by
  refine ⟨?_, ?_⟩
  · have := hx.apply_eq_of_mapClusterPt hfbar hfac hy
    simpa [hfac] using this
  · obtain ⟨φ, hφ, hlim⟩ := hy.tendsto_subseq
    exact ⟨φ, hφ, hx.1.comp hφ.tendsto_atTop, hlim⟩

end Topology
