/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.StableNorm.Closure
import DerivedAlgGeo.Topology.Compactification.Superlevel
import Mathlib.Topology.Order.Compact

/-!
# The period graph, the stable-norm graph and the compactification theorem

Let `M = Stab°/ℂ` be the classes modulo `ℂ` of a connected component of stability conditions
(`componentQuotient σ₀`), `G` a nonzero object and `obj : S → C` a family of marked objects.

* `ComplexQuotient.periods G obj x = (p_x, W_x)` records the masses of the marked objects and the
  central charge modulo rotation, both in units of `m_σ(G)`, and
  `ComplexQuotient.normalizedStableNorm ι G x` is the stable norm `ν_x = ν_σ / m_σ(G)`.
* `massClosure`, `periodGraph` and `stableNormGraph` are the closures of the images of `p`,
  of `(p, W)` and of `(p, W, ν)`; for a mass-bounding `G` they are compact, and the normalized
  masses of the marked objects are bounded (`IsMassBounding.exists_normalizedMasses_le`).
* `unitSphereInf γ` is the least value of the norm co-ordinate of `γ` on the unit sphere.

**The compactification theorem** (`isOpenEmbedding_graphMap_and_range_eq_iff`): if the
co-ordinates are injective on `M` and every stability condition of the component has a positive
support constant, then the co-ordinates are an open embedding of `M` onto the subset
`{c > 0}` of the stable-norm graph if and only if every set `{x ∈ M : c(Ψ(x)) ≥ ε}` with `ε > 0`
is compact; then `{c > 0}` is dense (`isOpenEmbedding_graphMap_of_isCompact`). A point of the
stable-norm graph lies outside `{c > 0}` exactly when its seminorm vanishes at a nonzero vector
(`unitSphereInf_eq_zero_iff`). The graph is compact, and metrizable when `S` is countable
(`metrizableSpace_closure_image_coordinates`).
-/

open Set Filter Topology Metric
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Triangulated.WeakStabilityCondition.StabilityCondition.GroupAction

namespace CategoryTheory.Triangulated.StabilityCondition.WithClassMap

noncomputable section

universe w u u' u'' u'''

variable {C : Type u} [Category.{w} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
variable {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ}
variable {V : Type u''} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {S : Type u'''}

/-! ### The masses, the period and the stable norm on `Stab/ℂ` -/

/-- The masses of the marked objects and the central charge modulo rotation, in units of the
mass of `G`, on stability conditions modulo `ℂ`. -/
def ComplexQuotient.periods (G : C) (obj : S → C) :
    ComplexQuotient C v → (S → ℝ) × ChargeModRotation Λ :=
  ComplexQuotient.lift
    (fun σ => (σ.normalizedMasses G obj, _root_.Quotient.mk _ (σ.normalizedCharge G)))
    fun z σ => by
      simp only [normalizedMasses_ofComplex_smul, normalizedCharge_ofComplex_smul]
      congr 1
      exact _root_.Quotient.sound ⟨_, rfl⟩

/-- The stable norm `ν_x = ν_σ / m_σ(G)` of a class `x = [σ]` modulo `ℂ`. -/
def ComplexQuotient.normalizedStableNorm (ι : Λ →+ V) (G : C) : ComplexQuotient C v → V → ℝ :=
  ComplexQuotient.lift (fun σ => σ.normalizedStableNorm ι G)
    fun z σ => normalizedStableNorm_ofComplex_smul z σ ι G

omit [NormedSpace ℝ V] in
theorem ComplexQuotient.coordinates_eq (ι : Λ →+ V) (G : C) (obj : S → C)
    (x : ComplexQuotient C v) :
    ComplexQuotient.coordinates ι G obj x = ((ComplexQuotient.periods G obj x).1,
      (ComplexQuotient.periods G obj x).2, ComplexQuotient.normalizedStableNorm ι G x) := by
  induction x using _root_.Quotient.inductionOn with | h σ => rfl

/-- **The mass closure**: the closure of the normalized masses of the marked objects. -/
def massClosure (G : C) (obj : S → C) (A : Set (ComplexQuotient C v)) : Set (S → ℝ) :=
  closure ((fun x => (ComplexQuotient.periods G obj x).1) '' A)

/-- **The period graph**: the closure of the image of the masses and the period. -/
def periodGraph (G : C) (obj : S → C) (A : Set (ComplexQuotient C v)) :
    Set ((S → ℝ) × ChargeModRotation Λ) :=
  closure (ComplexQuotient.periods G obj '' A)

/-- **The stable-norm graph**: the closure of the image of the three co-ordinates. -/
def stableNormGraph (ι : Λ →+ V) (G : C) (obj : S → C) (A : Set (ComplexQuotient C v)) :
    Set ((S → ℝ) × ChargeModRotation Λ × (V → ℝ)) :=
  closure (ComplexQuotient.coordinates ι G obj '' A)

/-- The normalized masses of the marked objects are bounded, for a mass-bounding `G`. -/
theorem IsMassBounding.exists_normalizedMasses_le {G : C} (hB : IsMassBounding v G)
    (hG : ¬IsZero G) (obj : S → C) :
    ∃ K : S → ℝ, ∀ (σ : StabilityCondition.WithClassMap C v) (s : S),
      σ.normalizedMasses G obj s ∈ Icc 0 (K s) := by
  choose K _ hK using fun s => hB (obj s)
  refine ⟨K, fun σ s => ⟨div_nonneg ENNReal.toReal_nonneg (stabilityMass_toReal_pos σ hG).le,
    (div_le_iff₀ (stabilityMass_toReal_pos σ hG)).2 (hK s σ)⟩⟩

theorem isCompact_periodGraph [FiniteDimensional ℝ V] {G : C} (hB : IsMassBounding v G)
    (hG : ¬IsZero G) (hv : Function.Surjective v) {ι : Λ →+ V}
    (hι : StableNorm.HasBoundedCoordinates ι) (hcob : StableNorm.IsCobounded ι) (obj : S → C)
    (A : Set (ComplexQuotient C v)) : IsCompact (periodGraph G obj A) := by
  have h := image_closure_image_coordinates_forget_stableNorm hB hG hv hι hcob obj A
  have he : (fun x : ComplexQuotient C v => ((ComplexQuotient.coordinates ι G obj x).1,
      (ComplexQuotient.coordinates ι G obj x).2.1)) = ComplexQuotient.periods G obj := by
    funext x
    rw [ComplexQuotient.coordinates_eq]
  rw [he] at h
  rw [periodGraph, ← h]
  exact (isCompact_closure_image_coordinates hB hG hv hι hcob obj A).image
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd))

theorem isCompact_massClosure [FiniteDimensional ℝ V] {G : C} (hB : IsMassBounding v G)
    (hG : ¬IsZero G) (hv : Function.Surjective v) {ι : Λ →+ V}
    (hι : StableNorm.HasBoundedCoordinates ι) (hcob : StableNorm.IsCobounded ι) (obj : S → C)
    (A : Set (ComplexQuotient C v)) : IsCompact (massClosure G obj A) := by
  have hc : IsCompact (closure (ComplexQuotient.periods G obj '' A)) :=
    isCompact_periodGraph hB hG hv hι hcob obj A
  have h : (fun x => (ComplexQuotient.periods G obj x).1) '' A =
      _root_.Prod.fst '' (ComplexQuotient.periods G obj '' A) := (image_image _ _ _).symm
  rw [massClosure, h, ← image_closure_of_isCompact hc continuous_fst.continuousOn]
  exact hc.image continuous_fst

/-! ### The least value on the unit sphere -/

/-- The least value of the norm co-ordinate of `γ` on the unit sphere. -/
def unitSphereInf (γ : (S → ℝ) × ChargeModRotation Λ × (V → ℝ)) : ℝ :=
  sInf (γ.2.2 '' sphere (0 : V) 1)

omit [NormedSpace ℝ V] in
/-- Evaluation is jointly continuous on the `c`-Lipschitz functions. -/
theorem continuous_eval_lipschitzBall (c : ℝ) :
    Continuous fun p : lipschitzBall V c × V => (p.1 : V → ℝ) p.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨f₀, u₀⟩ => ?_
  have h1 : Tendsto (fun p : lipschitzBall V c × V => (p.1 : V → ℝ) u₀) (𝓝 (f₀, u₀))
      (𝓝 ((f₀ : V → ℝ) u₀)) :=
    ((continuous_apply u₀).comp (continuous_subtype_val.comp continuous_fst)).tendsto _
  have h2 : Tendsto (fun p : lipschitzBall V c × V => (p.1 : V → ℝ) p.2 - (p.1 : V → ℝ) u₀)
      (𝓝 (f₀, u₀)) (𝓝 0) := by
    refine squeeze_zero_norm (a := fun p => c * ‖p.2 - u₀‖) (fun p => ?_) ?_
    · rw [Real.norm_eq_abs]; exact p.1.2.2 _ _
    · have : Tendsto (fun p : lipschitzBall V c × V => p.2 - u₀) (𝓝 (f₀, u₀)) (𝓝 0) := by
        exact tendsto_sub_nhds_zero_iff.2 (continuous_snd.tendsto _)
      simpa using this.norm.const_mul c
  have := h2.add h1
  simp only [sub_add_cancel, zero_add] at this
  exact this

/-- `unitSphereInf` is continuous on each co-ordinate box. -/
theorem continuousOn_unitSphereInf [FiniteDimensional ℝ V] (K : S → ℝ) (ι : Λ →+ V) (c : ℝ) :
    ContinuousOn (unitSphereInf (S := S) (Λ := Λ) (V := V)) (coordinateBox K ι c) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let e : coordinateBox K ι c → lipschitzBall V c := fun γ => ⟨γ.1.2.2, γ.2.2.2⟩
  have he : Continuous e :=
    (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _
  have := (isCompact_sphere (0 : V) 1).continuous_sInf
    (f := fun γ : coordinateBox K ι c => fun u => (e γ : V → ℝ) u)
    ((continuous_eval_lipschitzBall c).comp (he.prodMap continuous_id))
  exact this

/-- The points of the stable-norm graph carry seminorm-like functions: nonnegative and
absolutely homogeneous. -/
def IsSeminormLike (γ : (S → ℝ) × ChargeModRotation Λ × (V → ℝ)) : Prop :=
  (∀ u, 0 ≤ γ.2.2 u) ∧ ∀ (r : ℝ) (u : V), γ.2.2 (r • u) = |r| * γ.2.2 u

omit [AddCommGroup Λ] in
theorem isClosed_setOf_isSeminormLike :
    IsClosed {γ : (S → ℝ) × ChargeModRotation Λ × (V → ℝ) | IsSeminormLike γ} := by
  have hev : ∀ u : V, Continuous fun γ : (S → ℝ) × ChargeModRotation Λ × (V → ℝ) => γ.2.2 u :=
    fun u => (continuous_apply u).comp (continuous_snd.comp continuous_snd)
  have : {γ : (S → ℝ) × ChargeModRotation Λ × (V → ℝ) | IsSeminormLike γ} =
      (⋂ u, {γ | 0 ≤ γ.2.2 u}) ∩ ⋂ r : ℝ, ⋂ u : V, {γ | γ.2.2 (r • u) = |r| * γ.2.2 u} := by
    ext; simp [IsSeminormLike]
  rw [this]
  refine IsClosed.inter (isClosed_iInter fun u => isClosed_le continuous_const (hev u))
    (isClosed_iInter fun r => isClosed_iInter fun u => isClosed_eq (hev _)
      (continuous_const.mul (hev u)))

theorem stableNormGraph_subset_isSeminormLike (hv : Function.Surjective v) {ι : Λ →+ V}
    (hι : StableNorm.HasBoundedCoordinates ι) (G : C) (obj : S → C)
    (A : Set (ComplexQuotient C v)) :
    stableNormGraph ι G obj A ⊆ {γ | IsSeminormLike γ} := by
  refine closure_minimal ?_ isClosed_setOf_isSeminormLike
  rintro _ ⟨x, -, rfl⟩
  induction x using _root_.Quotient.inductionOn with | h σ =>
  refine ⟨fun u => div_nonneg (stableNorm_nonneg σ hv hι u) ENNReal.toReal_nonneg,
    fun r u => ?_⟩
  show σ.stableNorm ι (r • u) / _ = |r| * (σ.stableNorm ι u / _)
  rw [← σ.stableNormSeminorm_apply hv hι, map_smul_eq_mul, σ.stableNormSeminorm_apply,
    Real.norm_eq_abs, mul_div_assoc]

/-- **The boundary of the stable-norm graph.** On a nontrivial finite-dimensional space, a point
of the graph has `unitSphereInf γ = 0` exactly when its seminorm vanishes at a nonzero vector. -/
theorem unitSphereInf_eq_zero_iff [FiniteDimensional ℝ V] [Nontrivial V] {G : C}
    (hB : IsMassBounding v G) (hG : ¬IsZero G) (hv : Function.Surjective v) {ι : Λ →+ V}
    (hι : StableNorm.HasBoundedCoordinates ι) (hcob : StableNorm.IsCobounded ι) (obj : S → C)
    (A : Set (ComplexQuotient C v)) {γ : (S → ℝ) × ChargeModRotation Λ × (V → ℝ)}
    (hγ : γ ∈ stableNormGraph ι G obj A) :
    unitSphereInf γ = 0 ↔ ∃ u : V, u ≠ 0 ∧ γ.2.2 u = 0 := by
  obtain ⟨K, c, hsub⟩ := hB.exists_closure_image_coordinates_subset hG hv hι hcob obj
  have hbox := hsub A hγ
  obtain ⟨hnn, hhom⟩ := stableNormGraph_subset_isSeminormLike hv hι G obj A hγ
  have hcont : Continuous γ.2.2 := by
    refine (LipschitzWith.of_dist_le_mul (K := c.toNNReal) fun u u' => ?_).continuous
    rw [Real.dist_eq, dist_eq_norm]
    exact (hbox.2.2.2 u u').trans
      (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal c) (norm_nonneg _))
  have hne : (sphere (0 : V) 1).Nonempty := NormedSpace.sphere_nonempty.2 zero_le_one
  have hbdd : BddBelow (γ.2.2 '' sphere (0 : V) 1) := ⟨0, by rintro _ ⟨u, -, rfl⟩; exact hnn u⟩
  constructor
  · intro h0
    obtain ⟨u₀, hu₀, hmin⟩ := (isCompact_sphere (0 : V) 1).exists_isMinOn hne hcont.continuousOn
    have hleast : IsLeast (γ.2.2 '' sphere (0 : V) 1) (γ.2.2 u₀) :=
      ⟨mem_image_of_mem _ hu₀, by rintro _ ⟨u, hu, rfl⟩; exact hmin hu⟩
    refine ⟨u₀, ne_zero_of_mem_unit_sphere ⟨u₀, hu₀⟩, ?_⟩
    rw [← hleast.csInf_eq]
    exact h0
  · rintro ⟨u, hu, hu0⟩
    have hmem : ‖u‖⁻¹ • u ∈ sphere (0 : V) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hu)]
    refine le_antisymm ?_ (le_csInf (hne.image _) (by rintro _ ⟨w, -, rfl⟩; exact hnn w))
    refine (csInf_le hbdd (mem_image_of_mem _ hmem)).trans (le_of_eq ?_)
    rw [hhom, hu0, mul_zero]

/-! ### The compactification theorem -/

/-- The co-ordinates of `M`, as a map into the stable-norm graph. -/
def graphMap (σ₀ : StabilityCondition.WithClassMap C v) (ι : Λ →+ V) (G : C) (obj : S → C) :
    componentQuotient σ₀ → stableNormGraph ι G obj (componentQuotient σ₀) :=
  fun x => ⟨ComplexQuotient.coordinates ι G obj x, subset_closure (mem_image_of_mem _ x.2)⟩

theorem continuous_graphMap (σ₀ : StabilityCondition.WithClassMap C v)
    (hv : Function.Surjective v) {ι : Λ →+ V} (hι : StableNorm.HasBoundedCoordinates ι)
    (hcob : StableNorm.IsCobounded ι) {G : C} (hG : ¬IsZero G) (obj : S → C) :
    Continuous (graphMap σ₀ ι G obj) :=
  ((ComplexQuotient.continuous_coordinates hv hι hcob hG obj).comp
    continuous_subtype_val).subtype_mk _

omit [NormedSpace ℝ V] in
theorem denseRange_graphMap (σ₀ : StabilityCondition.WithClassMap C v) (ι : Λ →+ V) (G : C)
    (obj : S → C) : DenseRange (graphMap σ₀ ι G obj) := by
  refine Subtype.dense_iff.2 ?_
  have : ((↑) : stableNormGraph ι G obj (componentQuotient σ₀) → _) '' range (graphMap σ₀ ι G obj) =
      ComplexQuotient.coordinates ι G obj '' componentQuotient σ₀ := by
    ext γ
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨x, x.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨_, ⟨⟨x, hx⟩, rfl⟩, rfl⟩
  rw [this]
  exact subset_rfl

/-- The function `c` on the stable-norm graph is continuous. -/
theorem continuous_unitSphereInf_graph [FiniteDimensional ℝ V] {G : C} (hB : IsMassBounding v G)
    (hG : ¬IsZero G) (hv : Function.Surjective v) {ι : Λ →+ V}
    (hι : StableNorm.HasBoundedCoordinates ι) (hcob : StableNorm.IsCobounded ι) (obj : S → C)
    (A : Set (ComplexQuotient C v)) :
    Continuous fun γ : stableNormGraph ι G obj A => unitSphereInf γ.1 := by
  obtain ⟨K, c, hsub⟩ := hB.exists_closure_image_coordinates_subset hG hv hι hcob obj
  exact ((continuousOn_unitSphereInf K ι c).mono (hsub A)).domRestrict

/-- At every point of the component with a positive support constant, `c` is positive. -/
theorem unitSphereInf_coordinates_pos [Nontrivial V] (hv : Function.Surjective v) {ι : Λ →+ V}
    (hι : StableNorm.HasBoundedCoordinates ι) (hcob : StableNorm.IsCobounded ι) {G : C}
    (hG : ¬IsZero G) (obj : S → C) (σ : StabilityCondition.WithClassMap C v)
    (hc : 0 < σ.supportConstant ι) :
    0 < unitSphereInf (ComplexQuotient.coordinates ι G obj (ComplexQuotient.mk σ)) := by
  have hm := stabilityMass_toReal_pos σ hG
  have hne : (sphere (0 : V) 1).Nonempty := NormedSpace.sphere_nonempty.2 zero_le_one
  refine lt_of_lt_of_le (div_pos hc hm) (le_csInf (hne.image _) ?_)
  rintro _ ⟨u, hu, rfl⟩
  show σ.supportConstant ι / _ ≤ σ.stableNorm ι u / _
  refine div_le_div_of_nonneg_right ?_ hm.le
  have := σ.supportConstant_mul_norm_le_stableNorm hv hι hcob u
  rwa [mem_sphere_zero_iff_norm.1 hu, mul_one] at this

/-- **The compactification theorem.** Let the co-ordinates be injective on `M = Stab°/ℂ`, and let
every stability condition of the component have a positive support constant. Then the
co-ordinates are an open embedding of `M` into the stable-norm graph with image `{c > 0}` if and
only if every set `{x ∈ M : c(Ψ(x)) ≥ ε}` with `ε > 0` is compact. -/
theorem isOpenEmbedding_graphMap_and_range_eq_iff [FiniteDimensional ℝ V] [Nontrivial V]
    (σ₀ : StabilityCondition.WithClassMap C v) {G : C} (hB : IsMassBounding v G)
    (hG : ¬IsZero G) (hv : Function.Surjective v) {ι : Λ →+ V}
    (hι : StableNorm.HasBoundedCoordinates ι) (hcob : StableNorm.IsCobounded ι) (obj : S → C)
    (hsupp : ∀ σ ∈ connectedComponent σ₀, 0 < σ.supportConstant ι)
    (hinj : InjOn (ComplexQuotient.coordinates ι G obj) (componentQuotient σ₀)) :
    (IsOpenEmbedding (graphMap σ₀ ι G obj) ∧
        range (graphMap σ₀ ι G obj) = {γ | 0 < unitSphereInf γ.1}) ↔
      ∀ ε > 0, IsCompact {x : componentQuotient σ₀ |
        ε ≤ unitSphereInf (ComplexQuotient.coordinates ι G obj x.1)} := by
  haveI : CompactSpace (stableNormGraph ι G obj (componentQuotient σ₀)) :=
    isCompact_iff_compactSpace.1
      (isCompact_closure_image_coordinates hB hG hv hι hcob obj (componentQuotient σ₀))
  refine Topology.isOpenEmbedding_and_range_eq_iff
    (c := fun γ : stableNormGraph ι G obj (componentQuotient σ₀) => unitSphereInf γ.1)
    (continuous_graphMap σ₀ hv hι hcob hG obj)
    (fun x y h => Subtype.ext (hinj x.2 y.2 (congrArg Subtype.val h)))
    (denseRange_graphMap σ₀ ι G obj)
    (continuous_unitSphereInf_graph hB hG hv hι hcob obj _) fun ⟨x, hx⟩ => ?_
  obtain ⟨σ, hσ, rfl⟩ := hx
  exact unitSphereInf_coordinates_pos hv hι hcob hG obj σ (hsupp σ hσ)

/-- **The compactification theorem**, forward direction: under the hypotheses of
`isOpenEmbedding_graphMap_and_range_eq_iff`, if every set `{x ∈ M : c(Ψ(x)) ≥ ε}` is compact
then `Ψ` is an open embedding of `M` onto the open dense subset `{c > 0}` of the stable-norm
graph. -/
theorem isOpenEmbedding_graphMap_of_isCompact [FiniteDimensional ℝ V] [Nontrivial V]
    (σ₀ : StabilityCondition.WithClassMap C v) {G : C} (hB : IsMassBounding v G)
    (hG : ¬IsZero G) (hv : Function.Surjective v) {ι : Λ →+ V}
    (hι : StableNorm.HasBoundedCoordinates ι) (hcob : StableNorm.IsCobounded ι) (obj : S → C)
    (hsupp : ∀ σ ∈ connectedComponent σ₀, 0 < σ.supportConstant ι)
    (hinj : InjOn (ComplexQuotient.coordinates ι G obj) (componentQuotient σ₀))
    (hK : ∀ ε > 0, IsCompact {x : componentQuotient σ₀ |
      ε ≤ unitSphereInf (ComplexQuotient.coordinates ι G obj x.1)}) :
    IsOpenEmbedding (graphMap σ₀ ι G obj) ∧
      range (graphMap σ₀ ι G obj) = {γ | 0 < unitSphereInf γ.1} ∧
      Dense {γ : stableNormGraph ι G obj (componentQuotient σ₀) | 0 < unitSphereInf γ.1} := by
  obtain ⟨h1, h2⟩ := (isOpenEmbedding_graphMap_and_range_eq_iff σ₀ hB hG hv hι hcob obj hsupp
    hinj).2 hK
  exact ⟨h1, h2, h2 ▸ denseRange_graphMap σ₀ ι G obj⟩

end

end CategoryTheory.Triangulated.StabilityCondition.WithClassMap
