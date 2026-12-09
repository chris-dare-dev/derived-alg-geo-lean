/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.StableNorm.Quotient
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Mass.Generator
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Chambers.Topology
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# The closure of the image of the co-ordinates

The co-ordinates `Ψ = (p, W, ν)` of a stability condition (normalized masses of the marked
objects, normalized charge modulo rotations and normalized stable norm) are continuous on the
space of stability conditions and on its quotient by `ℂ` (`ComplexQuotient.continuous_coordinates`).

Suppose that the mass of every object is bounded by a fixed multiple of the mass of `G`, uniformly
over all stability conditions (`IsMassBounding G`); this holds when `G` generates the category
(`isMassBounding_of_generates`). Then all three co-ordinates are bounded uniformly: the masses by
the constants of the marked objects, and the stable norm and the charge by `C₀ ‖·‖` for a single
constant `C₀`. The stable norms lie in the set of `C₀`-Lipschitz functions vanishing at `0`, which
is compact for the topology of pointwise convergence. So the closure of the image of any set of
classes is compact (`isCompact_closure_image_coordinates`), and metrizable when the set of marked
objects is countable and `V` is finite-dimensional (`metrizableSpace_closure_image_coordinates`).
Forgetting the stable norm, and then the charge, maps these closures onto one another
(`image_closure_image_coordinates_forget`).

On the set of `C₀`-Lipschitz functions the topology of pointwise convergence is that of uniform
convergence on compact sets, so the third factor carries the topology of uniform convergence on
the unit sphere.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Triangulated.WeakStabilityCondition.StabilityCondition.GroupAction
open Filter Set Topology
open scoped ENNReal

namespace CategoryTheory.Triangulated.StabilityCondition.WithClassMap

noncomputable section

universe w u u' u'' u'''

variable {C : Type u} [Category.{w} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
variable {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ}
variable {V : Type u''} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {S : Type u'''}

/-! ### Continuity -/

/-- Every full-distance ball around `σ` is a neighbourhood of `σ`. -/
theorem eventually_stabilityDist_lt (σ : StabilityCondition.WithClassMap C v) {a : ℝ}
    (ha : 0 < a) : ∀ᶠ τ in 𝓝 σ, stabilityDist σ τ < ENNReal.ofReal a := by
  letI : PseudoEMetricSpace (StabilityCondition.WithClassMap C v) :=
    stabilityPseudoEMetricSpace stabilityDistanceTopologyCompatible
  filter_upwards [Metric.eball_mem_nhds σ (ENNReal.ofReal_pos.2 ha)] with τ hτ
  change stabilityDist τ σ < _ at hτ
  rwa [stabilityDist_comm] at hτ

/-- The mass of an object is continuous in the stability condition. -/
theorem continuous_stabilityMass_toReal (E : C) :
    Continuous fun σ : StabilityCondition.WithClassMap C v => (stabilityMass σ E).toReal := by
  by_cases hE : IsZero E
  · simp only [(stabilityMass_eq_zero_iff _ E).2 hE, ENNReal.toReal_zero]
    exact continuous_const
  have hlog : Continuous fun σ : StabilityCondition.WithClassMap C v =>
      Real.log (stabilityMass σ E).toReal := by
    refine continuous_iff_continuousAt.2 fun σ => Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [eventually_stabilityDist_lt σ hε] with τ hτ
    have h := abs_log_mass_ratio_lt_of_stabilityDist σ τ hE hε hτ
    rwa [Real.log_div (stabilityMass_toReal_pos τ hE).ne'
      (stabilityMass_toReal_pos σ hE).ne'] at h
  refine (Real.continuous_exp.comp hlog).congr fun σ => ?_
  exact Real.exp_log (stabilityMass_toReal_pos σ hE)

omit [NormedSpace ℝ V] in
theorem stableNorm_nonneg (σ : StabilityCondition.WithClassMap C v)
    (hv : Function.Surjective v) {ι : Λ →+ V} (hι : StableNorm.HasBoundedCoordinates ι)
    [NormedSpace ℝ V] (u : V) : 0 ≤ σ.stableNorm ι u := by
  rw [← stableNormSeminorm_apply σ hv hι]
  exact apply_nonneg _ _

/-- The stable norm at a vector is continuous in the stability condition. -/
theorem continuous_stableNorm_apply (hv : Function.Surjective v) {ι : Λ →+ V}
    (hι : StableNorm.HasBoundedCoordinates ι) (hcob : StableNorm.IsCobounded ι) (u : V) :
    Continuous fun σ : StabilityCondition.WithClassMap C v => σ.stableNorm ι u := by
  refine continuous_iff_continuousAt.2 fun σ => Metric.tendsto_nhds.2 fun ε hε => ?_
  set N := σ.stableNorm ι u
  have hN : 0 ≤ N := σ.stableNorm_nonneg hv hι u
  set δ := ε / (N + 1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  have hδN : δ * N < ε := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    nlinarith
  have ha : 0 < Real.log (1 + δ) := Real.log_pos (by linarith)
  have hexp : Real.exp (Real.log (1 + δ)) = 1 + δ := Real.exp_log (by linarith)
  filter_upwards [eventually_stabilityDist_lt σ ha] with τ hτ
  have h1 := stableNorm_le_exp_mul σ τ hv hι hcob ha hτ u
  have h2 := stableNorm_le_exp_mul τ σ hv hι hcob ha (by rwa [stabilityDist_comm]) u
  rw [hexp] at h1 h2
  rw [Real.dist_eq, abs_lt]
  constructor
  · by_contra hcon
    push Not at hcon
    have h3 := mul_le_mul_of_nonneg_left (show τ.stableNorm ι u ≤ N - ε by linarith)
      (show (0 : ℝ) ≤ 1 + δ by linarith)
    nlinarith
  · nlinarith

/-- The normalized charge at a class is continuous. -/
theorem continuous_normalizedCharge_apply (hv : Function.Surjective v) {G : C} (hG : ¬IsZero G)
    (x : Λ) :
    Continuous fun σ : StabilityCondition.WithClassMap C v => σ.normalizedCharge G x :=
  (WeakStabilityCondition.StabilityCondition.ChargeZero.continuous_chargeAt hv x).div
    (Complex.continuous_ofReal.comp (continuous_stabilityMass_toReal G))
    fun σ => Complex.ofReal_ne_zero.2 (stabilityMass_toReal_pos σ hG).ne'

/-- **The co-ordinates are continuous** on the space of stability conditions. -/
theorem continuous_periodCoordinates (hv : Function.Surjective v) {ι : Λ →+ V}
    (hι : StableNorm.HasBoundedCoordinates ι) (hcob : StableNorm.IsCobounded ι) {G : C}
    (hG : ¬IsZero G) (obj : S → C) :
    Continuous fun σ : StabilityCondition.WithClassMap C v => σ.periodCoordinates ι G obj := by
  have hm : Continuous fun σ : StabilityCondition.WithClassMap C v =>
      (stabilityMass σ G).toReal := continuous_stabilityMass_toReal G
  have hm0 : ∀ σ : StabilityCondition.WithClassMap C v, (stabilityMass σ G).toReal ≠ 0 :=
    fun σ => (stabilityMass_toReal_pos σ hG).ne'
  refine Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)
  · exact continuous_pi fun s => (continuous_stabilityMass_toReal (obj s)).div hm hm0
  · exact continuous_quotient_mk'.comp
      (continuous_pi fun x => continuous_normalizedCharge_apply hv hG x)
  · exact continuous_pi fun u => (continuous_stableNorm_apply hv hι hcob u).div hm hm0

/-- **The co-ordinates are continuous on `Stab/ℂ`.** -/
theorem ComplexQuotient.continuous_coordinates (hv : Function.Surjective v) {ι : Λ →+ V}
    (hι : StableNorm.HasBoundedCoordinates ι) (hcob : StableNorm.IsCobounded ι) {G : C}
    (hG : ¬IsZero G) (obj : S → C) :
    Continuous (ComplexQuotient.coordinates (C := C) (v := v) ι G obj) :=
  (continuous_periodCoordinates hv hι hcob hG obj).quotient_lift _

/-! ### Charges modulo rotation -/

/-- The products `W(x) · conj W(y)`, which determine a map `Λ → ℂ` up to rotation. -/
def chargePairing : ChargeModRotation Λ → (Λ × Λ → ℂ) :=
  _root_.Quotient.lift (fun W p => W p.1 * (starRingEnd ℂ) (W p.2)) fun _ W' h => by
    obtain ⟨c, rfl⟩ := h
    funext p
    simp only [Pi.smul_apply, Circle.smul_def, smul_eq_mul, map_mul]
    rw [show (c : ℂ) * W' p.1 * ((starRingEnd ℂ) (c : ℂ) * (starRingEnd ℂ) (W' p.2)) =
      ((c : ℂ) * (starRingEnd ℂ) (c : ℂ)) * (W' p.1 * (starRingEnd ℂ) (W' p.2)) by ring,
      Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one, one_mul]

omit [AddCommGroup Λ] in
theorem continuous_chargePairing : Continuous (chargePairing (Λ := Λ)) :=
  (continuous_pi fun p => ((continuous_apply p.1).mul
    (Complex.continuous_conj.comp (continuous_apply p.2)))).quotient_lift _

omit [AddCommGroup Λ] in
/-- **A map `Λ → ℂ` is determined up to rotation by the products `W(x) · conj W(y)`.** -/
theorem chargePairing_injective : Function.Injective (chargePairing (Λ := Λ)) := by
  intro a b hab
  induction a using _root_.Quotient.inductionOn with | h W => ?_
  induction b using _root_.Quotient.inductionOn with | h W' => ?_
  have h : ∀ x y, W x * (starRingEnd ℂ) (W y) = W' x * (starRingEnd ℂ) (W' y) :=
    fun x y => congrFun hab (x, y)
  have hsq : ∀ x, Complex.normSq (W x) = Complex.normSq (W' x) := by
    intro x
    have := h x x
    rw [Complex.mul_conj, Complex.mul_conj] at this
    exact_mod_cast this
  apply _root_.Quotient.sound
  by_cases hW : ∀ y, W y = 0
  · refine ⟨1, funext fun x => ?_⟩
    have h0 : W' x = 0 := by
      have := hsq x
      rw [hW x, map_zero, eq_comm, Complex.normSq_eq_zero] at this
      exact this
    simp [hW x, h0]
  push Not at hW
  obtain ⟨y, hy⟩ := hW
  have hy' : W' y ≠ 0 := by
    intro h0
    have := hsq y
    rw [h0, map_zero, Complex.normSq_eq_zero] at this
    exact hy this
  have hnorm : ‖W y / W' y‖ = 1 := by
    rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 hy'), ← sq_eq_sq₀ (norm_nonneg _)
      (norm_nonneg _), ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, hsq]
  refine ⟨⟨W y / W' y, by simpa [Submonoid.unitSphere, mem_sphere_zero_iff_norm] using hnorm⟩,
    funext fun x => ?_⟩
  change W y / W' y * W' x = W x
  have hx := h x y
  have hyy := h y y
  have hc : (starRingEnd ℂ) (W' y) ≠ 0 := (map_ne_zero _).2 hy'
  have key : W x * W' y = W y * W' x := by
    apply mul_right_cancel₀ hc
    linear_combination (-W x) * hyy + (W y) * hx
  rw [div_mul_eq_mul_div, div_eq_iff hy']
  linear_combination -key

instance : T2Space (ChargeModRotation Λ) :=
  T2Space.of_injective_continuous chargePairing_injective continuous_chargePairing

/-! ### Uniform bounds -/

variable (v) in
/-- The mass of every object is bounded by a fixed multiple of the mass of `G`, uniformly over the
stability conditions with class map `v`. -/
def IsMassBounding (G : C) : Prop :=
  ∀ E : C, ∃ K : ℝ, 0 ≤ K ∧ ∀ σ : StabilityCondition.WithClassMap C v,
    (stabilityMass σ E).toReal ≤ K * (stabilityMass σ G).toReal

/-- An object which generates the category (every triangulated subcategory closed under
isomorphisms and containing it is everything) bounds all masses. -/
theorem isMassBounding_of_generates {G : C}
    (hG : ∀ E : C, ∀ P : ObjectProperty C, P.IsTriangulated → P.IsClosedUnderIsomorphisms →
      P G → P E) : IsMassBounding v G :=
  fun E => exists_stabilityMass_le_mul_of_le (hG E)

/-- A split generator (an object which generates the category up to direct summands) bounds all
masses. -/
theorem isMassBounding_of_splitGenerates {G : C}
    (hG : ∀ E : C, ∀ P : ObjectProperty C, P.IsTriangulated → P.IsClosedUnderIsomorphisms →
      P.IsStableUnderRetracts → P G → P E) : IsMassBounding v G :=
  fun E => exists_stabilityMass_le_mul_of_le_of_retracts (hG E)

omit [NormedSpace ℝ V] in
/-- **The stable norms are bounded uniformly in units of the mass of `G`:** there is `C₀` with
`μ̄_σ(x) ≤ C₀ m_σ(G) ‖ι x‖` for all `σ` and `x`. -/
theorem IsMassBounding.exists_stableNormLattice_le {G : C} (hB : IsMassBounding v G)
    (hv : Function.Surjective v) {ι : Λ →+ V} (hι : StableNorm.HasBoundedCoordinates ι) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (σ : StabilityCondition.WithClassMap C v) (x : Λ),
      σ.stableNormLattice x ≤ C₀ * (stabilityMass σ G).toReal * ‖ι x‖ := by
  obtain ⟨I, _, b, K, hK⟩ := hι
  choose E hE using fun i => exists_classOf_eq hv (b i)
  choose Kb hKb0 hKb using fun i => hB (E i)
  refine ⟨max K 0 * ∑ i, Kb i, mul_nonneg (le_max_right _ _)
    (Finset.sum_nonneg fun i _ => hKb0 i), fun σ x => ?_⟩
  have hext := σ.isExtendable_stableNormLattice hv ⟨I, inferInstance, b, K, hK⟩
  refine (StableNorm.le_mul_norm_of_coordinates hext.symm hext.nsmul b hK x).trans ?_
  have hsum : ∑ i, σ.stableNormLattice (b i) ≤ (∑ i, Kb i) * (stabilityMass σ G).toReal := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← hE i]
    exact (σ.stableNormLattice_le_mass hv (E i)).trans (hKb i σ)
  have := mul_le_mul_of_nonneg_left hsum (le_max_right K 0)
  have hn := norm_nonneg (ι x)
  nlinarith [mul_le_mul_of_nonneg_right this hn]

/-- A bound of the stable norm on `Λ` by `c ‖ι ·‖` passes to `V`. -/
theorem stableNorm_le_of_stableNormLattice_le (σ : StabilityCondition.WithClassMap C v)
    (hv : Function.Surjective v) {ι : Λ →+ V} (hι : StableNorm.HasBoundedCoordinates ι)
    (hcob : StableNorm.IsCobounded ι) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, σ.stableNormLattice x ≤ c * ‖ι x‖) (u : V) : σ.stableNorm ι u ≤ c * ‖u‖ := by
  have hext := σ.isExtendable_stableNormLattice hv hι
  have h' : StableNorm.IsExtendable σ.stableNormLattice ι c := ⟨hext.symm, hext.nsmul, h, hc⟩
  change StableNorm.extend _ ι _ u ≤ _
  rw [hext.extend_eq_extend hcob h']
  exact h'.extend_le_norm u

/-! ### The compact box -/

variable (V) in
/-- The `c`-Lipschitz functions on `V` vanishing at `0`. -/
def lipschitzBall (c : ℝ) : Set (V → ℝ) :=
  {f | f 0 = 0 ∧ ∀ u u', |f u - f u'| ≤ c * ‖u - u'‖}

omit [NormedSpace ℝ V] in
theorem isClosed_lipschitzBall (c : ℝ) : IsClosed (lipschitzBall V c) := by
  change IsClosed ({f : V → ℝ | f 0 = 0} ∩ {f : V → ℝ | ∀ u u', |f u - f u'| ≤ c * ‖u - u'‖})
  refine (isClosed_eq (continuous_apply 0) continuous_const).inter ?_
  have : {f : V → ℝ | ∀ u u', |f u - f u'| ≤ c * ‖u - u'‖} =
      ⋂ u, ⋂ u', {f | |f u - f u'| ≤ c * ‖u - u'‖} := by
    ext
    simp
  rw [this]
  exact isClosed_iInter fun u => isClosed_iInter fun u' =>
    isClosed_le (((continuous_apply u).sub (continuous_apply u')).abs) continuous_const

omit [NormedSpace ℝ V] in
/-- **The `c`-Lipschitz functions vanishing at `0` form a compact set** for the topology of
pointwise convergence. -/
theorem isCompact_lipschitzBall (c : ℝ) : IsCompact (lipschitzBall V c) := by
  refine (isCompact_univ_pi fun u => isCompact_closedBall (0 : ℝ) (c * ‖u‖)).of_isClosed_subset
    (isClosed_lipschitzBall c) fun f hf => ?_
  intro u _
  have := hf.2 u 0
  rw [hf.1, sub_zero, sub_zero] at this
  simpa [Metric.mem_closedBall, Real.dist_eq] using this

omit [NormedSpace ℝ V] in
/-- **On `c`-Lipschitz functions, pointwise convergence is uniform convergence on compact sets.**
So the topology of pointwise convergence on `lipschitzBall V c` is that of uniform convergence on
compact subsets of `V`, and for seminorms that of uniform convergence on the unit sphere. -/
theorem isInducing_uniformOnFun_lipschitzBall (c : ℝ) :
    IsInducing (UniformOnFun.ofFun {K : Set V | IsCompact K} ∘
      ((↑) : lipschitzBall V c → V → ℝ)) := by
  have heq : Equicontinuous ((↑) : lipschitzBall V c → V → ℝ) := by
    refine (LipschitzWith.uniformEquicontinuous _ c.toNNReal fun f => ?_).equicontinuous
    refine LipschitzWith.of_dist_le_mul fun u u' => ?_
    rw [Real.dist_eq, dist_eq_norm]
    exact (f.2.2 u u').trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal c) (norm_nonneg _))
  refine (EquicontinuousOn.isInducing_uniformOnFun_iff_pi ?_ (fun K hK => hK)
    fun K _ => heq.equicontinuousOn K).2 IsInducing.subtypeVal
  exact eq_univ_of_forall fun u => ⟨{u}, isCompact_singleton, rfl⟩

/-- The box containing all co-ordinates: masses in `∏ [0, K s]`, charges with
`‖W x‖ ≤ c ‖ι x‖` modulo rotation, and `c`-Lipschitz stable norms. -/
def coordinateBox (K : S → ℝ) (ι : Λ →+ V) (c : ℝ) :
    Set ((S → ℝ) × ChargeModRotation Λ × (V → ℝ)) :=
  Set.pi univ (fun s => Icc 0 (K s)) ×ˢ
    ((_root_.Quotient.mk _) '' Set.pi univ (fun x => Metric.closedBall (0 : ℂ) (c * ‖ι x‖))) ×ˢ
      lipschitzBall V c

omit [NormedSpace ℝ V] in
/-- The box is compact. -/
theorem isCompact_coordinateBox (K : S → ℝ) (ι : Λ →+ V) (c : ℝ) :
    IsCompact (coordinateBox K ι c) :=
  (isCompact_univ_pi fun _ => isCompact_Icc).prod
    (((isCompact_univ_pi fun _ => isCompact_closedBall _ _).image continuous_quotient_mk').prod
      (isCompact_lipschitzBall c))

/-- **The co-ordinates of every stability condition lie in one compact box.** -/
theorem IsMassBounding.exists_periodCoordinates_mem {G : C} (hB : IsMassBounding v G)
    (hG : ¬IsZero G) (hv : Function.Surjective v) {ι : Λ →+ V}
    (hι : StableNorm.HasBoundedCoordinates ι) (hcob : StableNorm.IsCobounded ι) (obj : S → C) :
    ∃ (K : S → ℝ) (c : ℝ), ∀ σ : StabilityCondition.WithClassMap C v,
      σ.periodCoordinates ι G obj ∈ coordinateBox K ι c := by
  obtain ⟨c, hc, hμ⟩ := hB.exists_stableNormLattice_le hv hι
  choose K _ hK using fun s => hB (obj s)
  refine ⟨K, c, fun σ => ?_⟩
  have hm := stabilityMass_toReal_pos σ hG
  have hνV : ∀ u, σ.stableNorm ι u ≤ c * (stabilityMass σ G).toReal * ‖u‖ :=
    σ.stableNorm_le_of_stableNormLattice_le hv hι hcob (mul_nonneg hc hm.le) (hμ σ)
  refine ⟨fun s _ => ⟨div_nonneg ENNReal.toReal_nonneg hm.le, ?_⟩, ⟨σ.normalizedCharge G,
    fun x _ => ?_, rfl⟩, ?_, fun u u' => ?_⟩
  · exact (div_le_iff₀ hm).2 (hK s σ)
  · rw [Metric.mem_closedBall, dist_zero_right, normalizedCharge, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hm.le, div_le_iff₀ hm]
    have := (σ.norm_Z_le_stableNormLattice hv x).trans (hμ σ x)
    linarith
  · show σ.stableNorm ι 0 / (stabilityMass σ G).toReal = 0
    rw [← stableNormSeminorm_apply σ hv hι, map_zero, zero_div]
  · show |σ.stableNorm ι u / (stabilityMass σ G).toReal -
      σ.stableNorm ι u' / (stabilityMass σ G).toReal| ≤ c * ‖u - u'‖
    rw [← sub_div, abs_div, abs_of_pos hm, div_le_iff₀ hm,
      ← stableNormSeminorm_apply σ hv hι, ← stableNormSeminorm_apply σ hv hι]
    refine (abs_sub_map_le_sub _ u u').trans ?_
    rw [stableNormSeminorm_apply]
    have := hνV (u - u')
    linarith

/-! ### Compactness of the closure -/

/-- The closure of the image of any set of classes lies in one compact box. -/
theorem IsMassBounding.exists_closure_image_coordinates_subset {G : C} (hB : IsMassBounding v G)
    (hG : ¬IsZero G) (hv : Function.Surjective v) {ι : Λ →+ V}
    (hι : StableNorm.HasBoundedCoordinates ι) (hcob : StableNorm.IsCobounded ι) (obj : S → C) :
    ∃ (K : S → ℝ) (c : ℝ), ∀ A : Set (ComplexQuotient C v),
      closure (ComplexQuotient.coordinates ι G obj '' A) ⊆ coordinateBox K ι c := by
  obtain ⟨K, c, h⟩ := hB.exists_periodCoordinates_mem hG hv hι hcob obj
  refine ⟨K, c, fun A => closure_minimal ?_ (isCompact_coordinateBox K ι c).isClosed⟩
  rintro _ ⟨x, -, rfl⟩
  induction x using _root_.Quotient.inductionOn with | h σ => exact h σ

/-- **The closure of the image of any set of classes under the co-ordinates is compact.** In
particular the closure of the image of `Stab°/ℂ` is compact. -/
theorem isCompact_closure_image_coordinates {G : C} (hB : IsMassBounding v G) (hG : ¬IsZero G)
    (hv : Function.Surjective v) {ι : Λ →+ V} (hι : StableNorm.HasBoundedCoordinates ι)
    (hcob : StableNorm.IsCobounded ι) (obj : S → C) (A : Set (ComplexQuotient C v)) :
    IsCompact (closure (ComplexQuotient.coordinates ι G obj '' A)) := by
  obtain ⟨K, c, h⟩ := hB.exists_closure_image_coordinates_subset hG hv hι hcob obj
  exact (isCompact_coordinateBox K ι c).of_isClosed_subset isClosed_closure (h A)

/-- **The closure of the image of the co-ordinates is metrizable** when the marked objects are
countably many and `V` is finite-dimensional. -/
theorem metrizableSpace_closure_image_coordinates [Countable S] [FiniteDimensional ℝ V] {G : C}
    (hB : IsMassBounding v G) (hG : ¬IsZero G) (hv : Function.Surjective v) {ι : Λ →+ V}
    (hι : StableNorm.HasBoundedCoordinates ι) (hcob : StableNorm.IsCobounded ι) (obj : S → C)
    (A : Set (ComplexQuotient C v)) :
    TopologicalSpace.MetrizableSpace (closure (ComplexQuotient.coordinates ι G obj '' A)) := by
  haveI := hι.countable
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense V
  haveI := hDc.to_subtype
  obtain ⟨K, c, hsub⟩ := hB.exists_closure_image_coordinates_subset hG hv hι hcob obj
  set Γ := closure (ComplexQuotient.coordinates ι G obj '' A)
  haveI : CompactSpace Γ := isCompact_iff_compactSpace.1
    (isCompact_closure_image_coordinates hB hG hv hι hcob obj A)
  let e : Γ → (S → ℝ) × (Λ × Λ → ℂ) × (D → ℝ) := fun γ =>
    (γ.val.1, chargePairing γ.val.2.1, fun d => γ.val.2.2 d)
  have he : Continuous e := by
    refine Continuous.prodMk (continuous_fst.comp continuous_subtype_val)
      (Continuous.prodMk ?_ ?_)
    · exact continuous_chargePairing.comp
        (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))
    · exact continuous_pi fun d => (continuous_apply (d : V)).comp
        (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
  have hlip : ∀ γ : Γ, Continuous γ.val.2.2 := fun γ => by
    have hγ := (hsub A γ.2).2.2.2
    refine (LipschitzWith.of_dist_le_mul (K := c.toNNReal) fun u u' => ?_).continuous
    rw [Real.dist_eq, dist_eq_norm]
    exact (hγ u u').trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal c) (norm_nonneg _))
  have hinj : Function.Injective e := by
    intro γ γ' h
    simp only [e, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    apply Subtype.ext
    refine Prod.ext h1 (Prod.ext (chargePairing_injective h2) ?_)
    exact Continuous.ext_on hDd (hlip γ) (hlip γ') fun d hd => congrFun h3 ⟨d, hd⟩
  exact (he.isClosedEmbedding hinj).isEmbedding.metrizableSpace

/-! ### Forgetting co-ordinates -/

/-- **Forgetting co-ordinates maps the closures onto one another.** For a continuous map `f`
to a Hausdorff space, `f` maps the closure of the image of the co-ordinates onto the closure of
the image of `f` composed with the co-ordinates. Applied to the projections forgetting the stable
norm, and then the charge, this gives the surjections between the three closures. -/
theorem image_closure_image_coordinates {G : C} (hB : IsMassBounding v G) (hG : ¬IsZero G)
    (hv : Function.Surjective v) {ι : Λ →+ V} (hι : StableNorm.HasBoundedCoordinates ι)
    (hcob : StableNorm.IsCobounded ι) (obj : S → C) (A : Set (ComplexQuotient C v))
    {β : Type*} [TopologicalSpace β] [T2Space β]
    {f : (S → ℝ) × ChargeModRotation Λ × (V → ℝ) → β} (hf : Continuous f) :
    f '' closure (ComplexQuotient.coordinates ι G obj '' A) =
      closure ((f ∘ ComplexQuotient.coordinates ι G obj) '' A) := by
  rw [image_comp]
  exact image_closure_of_isCompact (isCompact_closure_image_coordinates hB hG hv hι hcob obj A)
    hf.continuousOn

/-- Forgetting the stable norm maps the closure of the image of the three co-ordinates onto the
closure of the image of the masses and the charge. -/
theorem image_closure_image_coordinates_forget_stableNorm {G : C} (hB : IsMassBounding v G)
    (hG : ¬IsZero G) (hv : Function.Surjective v) {ι : Λ →+ V}
    (hι : StableNorm.HasBoundedCoordinates ι) (hcob : StableNorm.IsCobounded ι) (obj : S → C)
    (A : Set (ComplexQuotient C v)) :
    (fun γ : (S → ℝ) × ChargeModRotation Λ × (V → ℝ) => (γ.1, γ.2.1)) ''
        closure (ComplexQuotient.coordinates ι G obj '' A) =
      closure ((fun x => ((ComplexQuotient.coordinates ι G obj x).1,
        (ComplexQuotient.coordinates ι G obj x).2.1)) '' A) :=
  image_closure_image_coordinates hB hG hv hι hcob obj A
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd))

/-- Forgetting the charge maps the closure of the image of the masses and the charge onto the
mass closure. -/
theorem image_closure_image_coordinates_forget_charge {G : C} (hB : IsMassBounding v G)
    (hG : ¬IsZero G) (hv : Function.Surjective v) {ι : Λ →+ V}
    (hι : StableNorm.HasBoundedCoordinates ι) (hcob : StableNorm.IsCobounded ι) (obj : S → C)
    (A : Set (ComplexQuotient C v)) :
    _root_.Prod.fst '' closure ((fun x => ((ComplexQuotient.coordinates ι G obj x).1,
        (ComplexQuotient.coordinates ι G obj x).2.1)) '' A) =
      closure ((fun x => (ComplexQuotient.coordinates ι G obj x).1) '' A) := by
  have hc : IsCompact (closure ((fun x => ((ComplexQuotient.coordinates ι G obj x).1,
      (ComplexQuotient.coordinates ι G obj x).2.1)) '' A)) := by
    rw [← image_closure_image_coordinates_forget_stableNorm hB hG hv hι hcob obj A]
    exact (isCompact_closure_image_coordinates hB hG hv hι hcob obj A).image
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  rw [image_closure_of_isCompact hc continuous_fst.continuousOn, ← image_comp]
  rfl

end

end CategoryTheory.Triangulated.StabilityCondition.WithClassMap
