/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Compactification.Sheets
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Compactification.StableFactors
import DerivedAlgGeo.Analysis.Convex.Extreme
import Mathlib.Data.Set.Finite.List

/-!
# Marked objects whose classes are extreme points stay stable

For a stability condition `τ` and a phase `φ`, the set
`F_τ(φ) = {u ∈ V : ν_τ(u) ≤ 1, Z_τ(u) = e^{iπφ}}` is a face of the unit ball of the stable norm
`ν_τ`. Let `S` be a marked object which is stable at `τ` of phase `φ`, whose class `s` is
primitive, and such that `s / |Z_τ(s)|` is an extreme point of `F_τ(φ)`. Then along every
sequence `η i` with the central charge of `τ` whose co-ordinates converge to those of `τ`, the
object `S` is stable at `η i` for all large `i`.

The proof: otherwise `S` has at least two stable factors at `η i` for infinitely many `i`. Their
classes lie in a finite subset of the lattice (their charges are bounded by `m_{η i}(S)`, which
converges, and the support constants are bounded below), so one list of classes occurs
infinitely often. In the limit the norms of the charges of these classes add up to
`m_τ(S) = |Z_τ(s)|` and the stable norm equals `|Z_τ|` on each of them, so the points
`u / |Z_τ(u)|` lie in `F_τ(φ)` and `s / |Z_τ(s)|` is a proper convex combination of them; the
extreme point and the primitivity of `s` leave room for one summand only.

## Main definitions

* `unitBallFace σ ι Zlin φ`: the set `F_σ(φ)`.

## Main statements

* `convex_unitBallFace`.
* `eventually_isStableAt_of_mem_extremePoints`.
* `isIsolatedInFibre_periodCoordinates_of_determines`: with determining marked objects, isolation
  in the fibre.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Triangulated.WeakStabilityCondition.StabilityCondition.GroupAction
open Filter Topology

namespace CategoryTheory.Triangulated.StabilityCondition.WithClassMap

noncomputable section

universe w u u' u'' u'''

variable {C : Type u} [Category.{w} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
variable {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ}
variable {V : Type u''} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {S : Type u'''}

/-- The face `F_σ(φ) = {u : ν_σ(u) ≤ 1, Z(u) = e^{iπφ}}` of the unit ball of the stable norm, for
a real-linear map `Zlin` extending the central charge. -/
def unitBallFace (σ : StabilityCondition.WithClassMap C v) (ι : Λ →+ V) (Zlin : V →ₗ[ℝ] ℂ)
    (φ : ℝ) : Set V :=
  {u | σ.stableNorm ι u ≤ 1 ∧ Zlin u = Complex.exp ((Real.pi * φ : ℝ) * Complex.I)}

/-- `F_σ(φ)` is convex. -/
theorem convex_unitBallFace (σ : StabilityCondition.WithClassMap C v)
    (hv : Function.Surjective v) {ι : Λ →+ V} (hι : StableNorm.HasBoundedCoordinates ι)
    (Zlin : V →ₗ[ℝ] ℂ) (φ : ℝ) : Convex ℝ (σ.unitBallFace ι Zlin φ) := by
  intro x hx y hy a b ha hb hab
  have hp : ∀ u, σ.stableNorm ι u = σ.stableNormSeminorm hv hι u := fun u =>
    (σ.stableNormSeminorm_apply hv hι u).symm
  refine ⟨?_, ?_⟩
  · rw [hp]
    calc σ.stableNormSeminorm hv hι (a • x + b • y)
        ≤ σ.stableNormSeminorm hv hι (a • x) + σ.stableNormSeminorm hv hι (b • y) :=
          map_add_le_add _ _ _
      _ = a * σ.stableNorm ι x + b * σ.stableNorm ι y := by
          rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg ha,
            Real.norm_of_nonneg hb, ← hp, ← hp]
      _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx.1 ha)
          (mul_le_mul_of_nonneg_left hy.1 hb)
      _ = 1 := by rw [mul_one, mul_one, hab]
  · rw [map_add, map_smul, map_smul, hx.2, hy.2, ← add_smul, hab, one_smul]

/-- **Marked objects at extreme points stay stable.** Let `τ` have the support property, and let
the marked object `S = obj s₀` be stable at `τ` of phase `φ`, with class `s` primitive
(`r • ι s ∈ ι Λ` with `r > 0` forces `r ≥ 1`) and `s / |Z_τ(s)|` an extreme point of `F_τ(φ)`.
Assume the lattice is discrete in `V` (finitely many classes in each ball). If `η i` have the
central charge of `τ` and their co-ordinates converge to those of `τ`, then `S` is stable at
`η i` for all large `i`. -/
theorem eventually_isStableAt_of_mem_extremePoints [FiniteDimensional ℝ V]
    (hv : Function.Surjective v) {ι : Λ →+ V} (hι : StableNorm.HasBoundedCoordinates ι)
    (hcob : StableNorm.IsCobounded ι) (hne : ∃ x, ι x ≠ 0)
    (hfin : ∀ R : ℝ, {x : Λ | ‖ι x‖ ≤ R}.Finite) {G : C} (hG : ¬IsZero G) (obj : S → C)
    (s₀ : S) {τ : StabilityCondition.WithClassMap C v} (hsupp : τ.HasSupportPropertyAlong ι)
    {φ : ℝ} (hS : τ.slicing.IsStableAt φ (obj s₀)) {Zlin : V →ₗ[ℝ] ℂ}
    (hZlin : ∀ x, Zlin (ι x) = τ.Z x)
    (hprim : ∀ r : ℝ, 0 < r → r • ι (classOf C v (obj s₀)) ∈ ι.range → 1 ≤ r)
    (hext : ‖τ.Z (classOf C v (obj s₀))‖⁻¹ • ι (classOf C v (obj s₀)) ∈
      (τ.unitBallFace ι Zlin φ).extremePoints ℝ)
    {α : Type*} {l : Filter α} {η : α → StabilityCondition.WithClassMap C v}
    (hZ : ∀ i, (η i).Z = τ.Z)
    (h : Tendsto (fun i => (η i).periodCoordinates ι G obj) l
      (𝓝 (τ.periodCoordinates ι G obj))) :
    ∀ᶠ i in l, ∃ ψ, (η i).slicing.IsStableAt ψ (obj s₀) := by
  set E := obj s₀ with hEdef
  set s := classOf C v E with hsdef
  have hE0 : ¬IsZero E := hS.2.1
  have hZs : τ.Z s ≠ 0 := by
    have := WeakStabilityCondition.StabilityCondition.Deformation.charge_norm_pos C τ hS.1 hE0
    exact norm_pos_iff.1 this
  have hZsn : 0 < ‖τ.Z s‖ := norm_pos_iff.2 hZs
  -- Limits along the sequence.
  have hmG := tendsto_stabilityMass_of_tendsto_periodCoordinates hG hZ h
  have hmS : Tendsto (fun i => (stabilityMass (η i) E).toReal) l
      (𝓝 (stabilityMass τ E).toReal) := by
    have hn : Tendsto (fun i => (η i).normalizedMasses G obj s₀) l
        (𝓝 (τ.normalizedMasses G obj s₀)) :=
      ((continuous_apply s₀).comp continuous_fst).continuousAt.tendsto.comp h
    have key := hn.mul hmG
    have hval : ∀ σ : StabilityCondition.WithClassMap C v,
        σ.normalizedMasses G obj s₀ * (stabilityMass σ G).toReal = (stabilityMass σ E).toReal :=
      fun σ => div_mul_cancel₀ _ (stabilityMass_toReal_pos σ hG).ne'
    rw [hval] at key
    exact key.congr fun i => hval (η i)
  have hc := tendsto_supportConstant_of_tendsto_periodCoordinates hv hι hcob hne hG hZ h
  have hν := tendsto_stableNorm_of_tendsto_periodCoordinates hG hZ h
  have hcτ : 0 < τ.supportConstant ι :=
    τ.supportConstant_pos hsupp (exists_mem_semistableClasses_ne_zero hv hne τ)
  have hmτ : (stabilityMass τ E).toReal = ‖τ.Z s‖ := stabilityMass_toReal_eq_norm_charge τ hS.1
  set M := ‖τ.Z s‖ + 1 with hM
  set c₀ := τ.supportConstant ι / 2 with hc₀
  have hc₀pos : 0 < c₀ := by positivity
  have hevc : ∀ᶠ i in l, c₀ ≤ (η i).supportConstant ι :=
    (hc.eventually (Ioi_mem_nhds (by linarith : c₀ < τ.supportConstant ι))).mono
      fun i hi => le_of_lt hi
  have hevm : ∀ᶠ i in l, (stabilityMass (η i) E).toReal ≤ M :=
    (hmS.eventually (Iio_mem_nhds (by rw [hmτ]; linarith : _ < M))).mono fun i hi => le_of_lt hi
  -- The finite set of classes and the lower bound of the charges on it.
  set K := {x : Λ | ‖ι x‖ ≤ M / c₀} with hKdef
  have hK : K.Finite := hfin _
  obtain ⟨m₀, hm₀, hm₀le⟩ : ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ x ∈ K, τ.Z x ≠ 0 → m₀ ≤ ‖τ.Z x‖ := by
    set T := {x ∈ K | τ.Z x ≠ 0}
    rcases T.eq_empty_or_nonempty with hT | hT
    · refine ⟨1, one_pos, fun x hx hx0 => ?_⟩
      have : x ∈ T := ⟨hx, hx0⟩
      rw [hT] at this
      exact this.elim
    · obtain ⟨x₀, hx₀, hmin⟩ :=
        Set.exists_min_image T (fun x => ‖τ.Z x‖) (hK.subset fun x hx => hx.1) hT
      exact ⟨‖τ.Z x₀‖, norm_pos_iff.2 hx₀.2, fun x hx hx0 => hmin x ⟨hx, hx0⟩⟩
  set N := ⌊M / m₀⌋₊
  set 𝓛 : Set (List Λ) := List.map Subtype.val '' {L : List K | L.length ≤ N}
  have h𝓛 : 𝓛.Finite := by
    have := hK.to_subtype
    exact (List.finite_length_le K N).image _
  -- The lists of classes of stable factors.
  let Q : α → List Λ → Prop := fun i L =>
    (∀ x ∈ L, x ∈ (η i).semistableClasses) ∧ 2 ≤ L.length ∧ L.sum = s ∧
      (L.map fun x => ‖τ.Z x‖).sum = (stabilityMass (η i) E).toReal
  by_contra hcon
  rw [not_eventually] at hcon
  have hfreq : ∃ᶠ i in l, ∃ L ∈ 𝓛, Q i L := by
    refine (hcon.and_eventually (hevc.and hevm)).mono fun i hi => ?_
    obtain ⟨hns, hci, hmi⟩ := hi
    push Not at hns
    obtain ⟨lp, hlen, hst, hsum, hnorm⟩ :=
      (η i).exists_stableFactors_of_not_isStableAt hE0 hns
    set L := lp.map fun p => classOf C v p.2 with hLdef
    have hsemi : ∀ x ∈ L, x ∈ (η i).semistableClasses := by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      exact (η i).class_mem_semistableClasses (hst p hp).1 (hst p hp).2.1
    have hnormL : (L.map fun x => ‖τ.Z x‖).sum = (stabilityMass (η i) E).toReal := by
      rw [← hnorm, hLdef, List.map_map]
      congr 1
      refine List.map_congr_left fun p _ => ?_
      simp only [Function.comp_apply, PreStabilityCondition.WithClassMap.charge_def, hZ i]
    have hle : ∀ x ∈ L, ‖τ.Z x‖ ≤ (stabilityMass (η i) E).toReal := by
      intro x hx
      rw [← hnormL]
      exact List.single_le_sum (fun y hy => by
        obtain ⟨z, -, rfl⟩ := List.mem_map.1 hy; exact norm_nonneg _) _
        (List.mem_map_of_mem hx)
    have hinK : ∀ x ∈ L, x ∈ K := by
      intro x hx
      have h1 := (η i).supportConstant_mul_norm_le ι (hsemi x hx)
      rw [hZ i] at h1
      have h2 : c₀ * ‖ι x‖ ≤ M :=
        (mul_le_mul_of_nonneg_right hci (norm_nonneg _)).trans (h1.trans ((hle x hx).trans hmi))
      change ‖ι x‖ ≤ M / c₀
      rw [le_div_iff₀ hc₀pos, mul_comm]
      exact h2
    have hZne : ∀ x ∈ L, τ.Z x ≠ 0 := fun x hx => by
      have := (η i).norm_Z_pos_of_mem_semistableClasses (hsemi x hx)
      rw [hZ i] at this
      exact norm_pos_iff.1 this
    have hlenN : L.length ≤ N := by
      apply Nat.le_floor
      rw [le_div_iff₀ hm₀]
      have hsum_le : (L.map fun _ => m₀).sum ≤ (L.map fun x => ‖τ.Z x‖).sum :=
        List.sum_le_sum fun x hx => hm₀le x (hinK x hx) (hZne x hx)
      rw [List.map_const', List.sum_replicate, nsmul_eq_mul] at hsum_le
      rw [hnormL] at hsum_le
      linarith
    refine ⟨L, ⟨L.attach.map fun x => ⟨x.1, hinK x.1 x.2⟩, ?_, ?_⟩,
      hsemi, by rw [hLdef, List.length_map]; exact hlen, hsum, hnormL⟩
    · simpa using hlenN
    · rw [List.map_map]
      exact List.attach_map_subtype_val L
  -- One list of classes occurs infinitely often.
  obtain ⟨L, -, hL⟩ : ∃ L ∈ 𝓛, ∃ᶠ i in l, Q i L := by
    by_contra hno
    push Not at hno
    have hall : ∀ᶠ i in l, ∀ L ∈ 𝓛, ¬Q i L := (h𝓛.eventually_all).2 hno
    obtain ⟨i, ⟨L, hL𝓛, hQ⟩, hi⟩ := (hfreq.and_eventually hall).exists
    exact hi L hL𝓛 hQ
  obtain ⟨i₀, hi₀⟩ := hL.exists
  have hlenL : 2 ≤ L.length := hi₀.2.1
  have hsumL : L.sum = s := hi₀.2.2.1
  have hZneL : ∀ x ∈ L, τ.Z x ≠ 0 := fun x hx => by
    have := (η i₀).norm_Z_pos_of_mem_semistableClasses (hi₀.1 x hx)
    rw [hZ i₀] at this
    exact norm_pos_iff.1 this
  have hnormL : (L.map fun x => ‖τ.Z x‖).sum = ‖τ.Z s‖ := by
    rw [← hmτ]
    exact tendsto_nhds_unique_of_frequently_eq tendsto_const_nhds hmS
      (hL.mono fun i hi => hi.2.2.2)
  have hμL : ∀ x ∈ L, τ.stableNorm ι (ι x) = ‖τ.Z x‖ := by
    intro x hx
    refine tendsto_nhds_unique_of_frequently_eq (hν (ι x)) tendsto_const_nhds
      (hL.mono fun i hi => ?_)
    rw [(η i).stableNorm_apply hv hι, (η i).stableNormLattice_eq_norm_Z_of_mem_semistableClasses
      hv (hi.1 x hx), hZ i]
  -- The charges of the classes lie on the ray of phase `φ`.
  set n := L.length
  set u : Fin n → Λ := fun k => L[k.1]
  have hmemu : ∀ k, u k ∈ L := fun k => List.getElem_mem _
  have hsumu : ∑ k, u k = s := by rw [← hsumL]; exact Fin.sum_univ_getElem L
  have hnormu : ∑ k, ‖τ.Z (u k)‖ = ‖τ.Z s‖ := by
    rw [← hnormL]; exact Fin.sum_univ_fun_getElem L fun x => ‖τ.Z x‖
  have hZsum : ∑ k, τ.Z (u k) = τ.Z s := by rw [← map_sum, hsumu]
  obtain ⟨w, -, hw⟩ := (Complex.norm_sum_eq_sum_norm_iff Finset.univ fun k => τ.Z (u k)).1
    (by rw [hZsum, hnormu])
  have hwφ : w = Complex.exp ((Real.pi * φ : ℝ) * Complex.I) := by
    have h1 : τ.Z s = ‖τ.Z s‖ * w := by
      calc τ.Z s = ∑ k, τ.Z (u k) := hZsum.symm
        _ = ∑ k, (‖τ.Z (u k)‖ : ℂ) * w := Finset.sum_congr rfl hw
        _ = ((∑ k, ‖τ.Z (u k)‖ : ℝ) : ℂ) * w := by rw [Complex.ofReal_sum, Finset.sum_mul]
        _ = ‖τ.Z s‖ * w := by rw [hnormu]
    have h2 : τ.Z s = ‖τ.Z s‖ * Complex.exp ((Real.pi * φ : ℝ) * Complex.I) :=
      charge_eq_norm_mul_exp τ hS.1 hE0
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hZsn.ne') (h1.symm.trans h2)
  -- The extreme point leaves room for one summand only.
  have hcard := card_le_one_of_mem_extremePoints (τ.convex_unitBallFace hv hι Zlin φ) Zlin
    (s := ι s) (by rw [hZlin]; exact hZs) (by rwa [hZlin]) ι.range hprim Finset.univ
    (fun k => ι (u k)) (fun k _ => by rw [hZlin]; exact hZneL _ (hmemu k))
    (fun k _ => ⟨u k, rfl⟩) (by rw [← map_sum, hsumu])
    (by simp only [hZlin]; exact hnormu) (fun k _ => ?_)
  · rw [Finset.card_univ, Fintype.card_fin] at hcard
    omega
  · have hpos : 0 < ‖τ.Z (u k)‖ := norm_pos_iff.2 (hZneL _ (hmemu k))
    refine ⟨?_, ?_⟩
    · rw [hZlin, ← τ.stableNormSeminorm_apply hv hι, map_smul_eq_mul,
        τ.stableNormSeminorm_apply, hμL _ (hmemu k), norm_inv, norm_norm,
        inv_mul_cancel₀ hpos.ne']
    · rw [map_smul, hZlin, congrArg (fun z => (‖τ.Z (u k)‖⁻¹ : ℝ) • z) (hw k (Finset.mem_univ _)),
        Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
        inv_mul_cancel₀ hpos.ne', Complex.ofReal_one, one_mul, hwφ]

/-- **Determining marked objects at extreme points give isolation.** Let `τ` in the component of
`σ₀` have the support property, and let `T` be a finite set of marked objects, each stable at
`τ` of phase `φ t`, with primitive class `s_t` such that `s_t / |Z_τ(s_t)|` is an extreme point of
`F_τ(φ t)`. If these objects determine `τ` in its fibre, then `τ` is isolated in its fibre for
the co-ordinates. -/
theorem isIsolatedInFibre_periodCoordinates_of_determines [FiniteDimensional ℝ V] [DecidableEq C]
    (hv : Function.Surjective v) {ι : Λ →+ V} (hι : StableNorm.HasBoundedCoordinates ι)
    (hcob : StableNorm.IsCobounded ι) (hne : ∃ x, ι x ≠ 0)
    (hfin : ∀ R : ℝ, {x : Λ | ‖ι x‖ ≤ R}.Finite) {G : C} (hG : ¬IsZero G) (obj : S → C)
    {σ₀ τ : StabilityCondition.WithClassMap C v} (hsupp : τ.HasSupportPropertyAlong ι)
    {Zlin : V →ₗ[ℝ] ℂ} (hZlin : ∀ x, Zlin (ι x) = τ.Z x) (T : Finset S) (φ : S → ℝ)
    (hT : Determines (connectedComponent σ₀) (T.image obj) τ)
    (hS : ∀ t ∈ T, τ.slicing.IsStableAt (φ t) (obj t))
    (hprim : ∀ t ∈ T, ∀ r : ℝ, 0 < r → r • ι (classOf C v (obj t)) ∈ ι.range → 1 ≤ r)
    (hext : ∀ t ∈ T, ‖τ.Z (classOf C v (obj t))‖⁻¹ • ι (classOf C v (obj t)) ∈
      (τ.unitBallFace ι Zlin (φ t)).extremePoints ℝ) :
    IsIsolatedInFibre (connectedComponent σ₀) (fun σ => σ.periodCoordinates ι G obj) τ := by
  refine isIsolatedInFibre_of_determines hT fun E hE η _ hηZ hΨ => ?_
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hE
  exact eventually_isStableAt_of_mem_extremePoints hv hι hcob hne hfin hG obj t hsupp
    (hS t ht) hZlin (hprim t ht) (hext t ht) hηZ hΨ

end

end CategoryTheory.Triangulated.StabilityCondition.WithClassMap
