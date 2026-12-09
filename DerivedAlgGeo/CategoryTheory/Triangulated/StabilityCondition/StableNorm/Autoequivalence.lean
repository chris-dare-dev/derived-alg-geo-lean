/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.StableNorm.Closure
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Mass.DirectSum

/-!
# Autoequivalences act on the closures of the co-ordinates

Let `a` be an autoequivalence `Φ` with its automorphism `λ` of the class lattice, acting on
stability conditions by `(a • σ)(E) = σ(Φ⁻¹ E)` and `Z_{a • σ} = Z_σ ∘ λ`. Then:

* the least mass and the stable norm are transported: `μ_{a • σ}(x) = μ_σ(λ x)`
  (`classMass_act`), and `ν_{a • σ} = ν_σ ∘ L` for a continuous linear automorphism `L` of `V`
  extending `λ` (`stableNorm_act`).

Suppose that `Φ⁻¹` permutes the marked objects up to isomorphism, by `π`, and that `G` is the
direct sum of the marked objects `G_j`. For a point `γ = (p, W, ν)` put
`q(γ) = ∑ⱼ p(π(gⱼ))`, and let `a` act by

`a • (p, W, ν) = (p ∘ π, W ∘ λ, ν ∘ L) / q(γ)` (`coordinateAction`).

Mass is additive on direct sums, so `q(Ψ(σ)) = m_σ(Φ⁻¹ G) / m_σ(G)`, and the formula sends the
co-ordinates of `σ` to those of `a • σ` (`periodCoordinates_act`). When `Φ⁻¹ G` also bounds all
masses, `q` is bounded below by a positive constant on the closure of the image, and the action
is a homeomorphism of each of the three closures onto itself whenever `a` preserves the set of
classes (`exists_homeomorph_closure_coordinates`, `exists_homeomorph_closure_periods`,
`exists_homeomorph_closure_masses`). The formulae commute with forgetting co-ordinates
(`coordinateAction_forget_stableNorm`, `periodAction_forget_charge`).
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

/-! ### Transport of the least mass and the stable norm -/

omit [IsTriangulated C] in
/-- The class of `Φ⁻¹ E` is `λ` of the class of `E`. -/
theorem classOf_inverse_obj (a : AutPair v) (E : C) :
    classOf C v (a.Φ.e.inverse.obj E) = a.lam (classOf C v E) := by
  have h : a.lam (classOf C v E) = classOf C v (a.Φ.e.inverse.obj E) := by
    rw [classOf, ← a.compat, K₀.map_of]
  exact h.symm

/-- **The least mass is transported:** `μ_{a • σ}(x) = μ_σ(λ x)`. -/
theorem classMass_act (a : AutPair v) (σ : StabilityCondition.WithClassMap C v) (x : Λ) :
    (a.act σ).classMass x = σ.classMass (a.lam x) := by
  unfold classMass classMasses
  congr 1
  ext r
  constructor
  · rintro ⟨E, hE, rfl⟩
    refine ⟨a.Φ.e.inverse.obj E, ?_, by dsimp only; rw [a.act_stabilityMass]⟩
    change classOf C v _ = _
    rw [classOf_inverse_obj, show classOf C v E = x from hE]
  · rintro ⟨E', hE', rfl⟩
    refine ⟨a.Φ.e.functor.obj E', a.lam.injective ?_,
      by dsimp only; rw [a.act_stabilityMass_functor_obj]⟩
    have hu := classOf_iso C v (a.Φ.e.unitIso.app E')
    change classOf C v E' = classOf C v (a.Φ.e.inverse.obj (a.Φ.e.functor.obj E')) at hu
    rw [← classOf_inverse_obj, ← hu]
    exact hE'

/-- **The stable norm on the lattice is transported:** `μ̄_{a • σ}(x) = μ̄_σ(λ x)`. -/
theorem stableNormLattice_act (a : AutPair v) (σ : StabilityCondition.WithClassMap C v)
    (x : Λ) : (a.act σ).stableNormLattice x = σ.stableNormLattice (a.lam x) := by
  simp only [stableNormLattice, StableNorm.stableNorm, classMass_act, map_nsmul]

/-- **The stable norm is transported:** `ν_{a • σ} = ν_σ ∘ L` for a continuous linear
automorphism `L` of `V` with `L ∘ ι = ι ∘ λ`. -/
theorem stableNorm_act (hv : Function.Surjective v) {ι : Λ →+ V}
    (hι : StableNorm.HasBoundedCoordinates ι) (hcob : StableNorm.IsCobounded ι) (a : AutPair v)
    (σ : StabilityCondition.WithClassMap C v) {L : V ≃L[ℝ] V}
    (hL : ∀ x, L (ι x) = ι (a.lam x)) (u : V) :
    (a.act σ).stableNorm ι u = σ.stableNorm ι (L u) := by
  have hLs : ∀ y, L.symm (ι y) = ι (a.lam.symm y) := fun y => by
    rw [ContinuousLinearEquiv.symm_apply_eq, hL, AddEquiv.apply_symm_apply]
  have hCσ := (σ.isExtendable_stableNormLattice hv hι).nonneg
  have hCa := ((a.act σ).isExtendable_stableNormLattice hv hι).nonneg
  apply le_antisymm
  · let g : Seminorm ℝ V :=
      ((a.act σ).stableNormSeminorm hv hι).comp (L.symm : V →L[ℝ] V).toLinearMap
    have hg : ∀ w, g w = (a.act σ).stableNorm ι (L.symm w) := fun _ => rfl
    have := (σ.isExtendable_stableNormLattice hv hι).le_extend_of_cobounded hcob g
      (fun y => by
        rw [hg, hLs, stableNorm_apply _ hv hι, stableNormLattice_act, AddEquiv.apply_symm_apply])
      (G := StableNorm.extendConst (a.act σ).stableNormLattice ι * ‖(L.symm : V →L[ℝ] V)‖)
      (mul_nonneg hCa (norm_nonneg _))
      (fun w => by
        rw [hg, mul_assoc]
        exact ((a.act σ).stableNorm_le_mul_norm hv hι _).trans
          (mul_le_mul_of_nonneg_left ((L.symm : V →L[ℝ] V).le_opNorm w) hCa))
      (L u)
    rw [hg, ContinuousLinearEquiv.symm_apply_apply] at this
    simpa [stableNorm, StableNorm.stableExtend] using this
  · let g : Seminorm ℝ V := (σ.stableNormSeminorm hv hι).comp (L : V →L[ℝ] V).toLinearMap
    have hg : ∀ w, g w = σ.stableNorm ι (L w) := fun _ => rfl
    have := ((a.act σ).isExtendable_stableNormLattice hv hι).le_extend_of_cobounded hcob g
      (fun y => by rw [hg, hL, stableNorm_apply _ hv hι, stableNormLattice_act])
      (G := StableNorm.extendConst σ.stableNormLattice ι * ‖(L : V →L[ℝ] V)‖)
      (mul_nonneg hCσ (norm_nonneg _))
      (fun w => by
        rw [hg, mul_assoc]
        exact (σ.stableNorm_le_mul_norm hv hι _).trans
          (mul_le_mul_of_nonneg_left ((L : V →L[ℝ] V).le_opNorm w) hCσ))
      u
    rw [hg] at this
    simpa [stableNorm, StableNorm.stableExtend] using this

/-! ### The action on co-ordinates -/

section Formulae

variable {J : Type} [Fintype J]

/-- The normalizing sum `q = ∑ⱼ p(π(gⱼ))`. -/
def actionDenom (π : S → S) (gen : J → S) (p : S → ℝ) : ℝ :=
  ∑ j, p (π (gen j))

/-- The action on normalized masses: `p ↦ (p ∘ π) / q`. -/
def massAction (π : S → S) (gen : J → S) (p : S → ℝ) : S → ℝ :=
  fun s => p (π s) * (actionDenom π gen p)⁻¹

omit [AddCommGroup Λ] in
/-- The orbits of `W ↦ (x ↦ W (λ x) * t)` are those of rotations. -/
theorem chargeScale_orbitRel (lam : Λ → Λ) (t : ℝ) {W W' : Λ → ℂ}
    (h : MulAction.orbitRel Circle (Λ → ℂ) W W') :
    MulAction.orbitRel Circle (Λ → ℂ) (fun x => W (lam x) * t) (fun x => W' (lam x) * t) := by
  obtain ⟨c, rfl⟩ := h
  exact ⟨c, by funext x; simp [Circle.smul_def, mul_assoc]⟩

/-- The action on charges modulo rotation, scaled by `t`: `[W] ↦ [x ↦ W (λ x) * t]`. -/
def chargeAction (lam : Λ →+ Λ) (tW : ℝ × ChargeModRotation Λ) : ChargeModRotation Λ :=
  _root_.Quotient.lift (fun W => _root_.Quotient.mk _ fun x => W (lam x) * (tW.1 : ℂ))
    (fun _ _ h => by
      apply _root_.Quotient.sound
      exact chargeScale_orbitRel lam tW.1 h) tW.2

@[simp]
theorem chargeAction_mk (lam : Λ →+ Λ) (t : ℝ) (W : Λ → ℂ) :
    chargeAction lam (t, _root_.Quotient.mk _ W) =
      _root_.Quotient.mk _ fun x => W (lam x) * (t : ℂ) :=
  rfl

theorem continuous_chargeAction (lam : Λ →+ Λ) : Continuous (chargeAction lam) := by
  have hq : IsOpenQuotientMap (Prod.map (id : ℝ → ℝ)
      (_root_.Quotient.mk (MulAction.orbitRel Circle (Λ → ℂ)))) :=
    IsOpenQuotientMap.id.prodMap MulAction.isOpenQuotientMap_quotientMk
  rw [hq.isQuotientMap.continuous_iff]
  exact continuous_quot_mk.comp (continuous_pi fun x =>
    ((continuous_apply (lam x)).comp continuous_snd).mul
      (Complex.continuous_ofReal.comp continuous_fst))

/-- The action on the masses and the charge: `(p, W) ↦ (p ∘ π, W ∘ λ) / q`. -/
def periodAction (π : S → S) (lam : Λ →+ Λ) (gen : J → S)
    (β : (S → ℝ) × ChargeModRotation Λ) : (S → ℝ) × ChargeModRotation Λ :=
  (massAction π gen β.1, chargeAction lam ((actionDenom π gen β.1)⁻¹, β.2))

/-- **The action on the three co-ordinates:** `(p, W, ν) ↦ (p ∘ π, W ∘ λ, ν ∘ L) / q`. -/
def coordinateAction (π : S → S) (lam : Λ →+ Λ) (L : V → V) (gen : J → S)
    (γ : (S → ℝ) × ChargeModRotation Λ × (V → ℝ)) :
    (S → ℝ) × ChargeModRotation Λ × (V → ℝ) :=
  (massAction π gen γ.1, chargeAction lam ((actionDenom π gen γ.1)⁻¹, γ.2.1),
    fun u => γ.2.2 (L u) * (actionDenom π gen γ.1)⁻¹)

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- The action commutes with forgetting the stable norm. -/
theorem coordinateAction_forget_stableNorm (π : S → S) (lam : Λ →+ Λ) (L : V → V)
    (gen : J → S) (γ : (S → ℝ) × ChargeModRotation Λ × (V → ℝ)) :
    ((coordinateAction π lam L gen γ).1, (coordinateAction π lam L gen γ).2.1) =
      periodAction π lam gen (γ.1, γ.2.1) :=
  rfl

/-- The action commutes with forgetting the charge. -/
theorem periodAction_forget_charge (π : S → S) (lam : Λ →+ Λ) (gen : J → S)
    (β : (S → ℝ) × ChargeModRotation Λ) :
    (periodAction π lam gen β).1 = massAction π gen β.1 :=
  rfl

theorem continuous_actionDenom (π : S → S) (gen : J → S) :
    Continuous (actionDenom π gen) :=
  continuous_finsetSum _ fun _ _ => continuous_apply _

/-- The mass action is continuous where `q ≠ 0`. -/
theorem continuousOn_massAction (π : S → S) (gen : J → S) {T : Set (S → ℝ)}
    (hT : ∀ p ∈ T, actionDenom π gen p ≠ 0) : ContinuousOn (massAction π gen) T :=
  continuousOn_pi.2 fun s => ((continuous_apply (π s)).continuousOn).mul
    ((continuous_actionDenom π gen).continuousOn.inv₀ hT)

/-- The period action is continuous where `q ≠ 0`. -/
theorem continuousOn_periodAction (π : S → S) (lam : Λ →+ Λ) (gen : J → S)
    {T : Set ((S → ℝ) × ChargeModRotation Λ)} (hT : ∀ β ∈ T, actionDenom π gen β.1 ≠ 0) :
    ContinuousOn (periodAction π lam gen) T := by
  have ht : ContinuousOn (fun β : (S → ℝ) × ChargeModRotation Λ =>
      (actionDenom π gen β.1)⁻¹) T :=
    ((continuous_actionDenom π gen).comp continuous_fst).continuousOn.inv₀ hT
  refine ContinuousOn.prodMk ?_ ?_
  · exact (continuousOn_massAction π gen (T := _root_.Prod.fst '' T)
      (by rintro _ ⟨β, hβ, rfl⟩; exact hT β hβ)).comp continuous_fst.continuousOn
      (mapsTo_image _ _)
  · exact (continuous_chargeAction lam).comp_continuousOn (ht.prodMk continuous_snd.continuousOn)

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- The coordinate action is continuous where `q ≠ 0`. -/
theorem continuousOn_coordinateAction (π : S → S) (lam : Λ →+ Λ) (L : V → V) (gen : J → S)
    {T : Set ((S → ℝ) × ChargeModRotation Λ × (V → ℝ))}
    (hT : ∀ γ ∈ T, actionDenom π gen γ.1 ≠ 0) :
    ContinuousOn (coordinateAction π lam L gen) T := by
  have ht : ContinuousOn (fun γ : (S → ℝ) × ChargeModRotation Λ × (V → ℝ) =>
      (actionDenom π gen γ.1)⁻¹) T :=
    ((continuous_actionDenom π gen).comp continuous_fst).continuousOn.inv₀ hT
  have h2 := (continuousOn_periodAction π lam gen
    (T := (fun γ : (S → ℝ) × ChargeModRotation Λ × (V → ℝ) => (γ.1, γ.2.1)) '' T)
    (by rintro _ ⟨γ, hγ, rfl⟩; exact hT γ hγ)).comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
      (mapsTo_image _ _)
  refine ContinuousOn.prodMk (continuous_fst.comp_continuousOn h2)
    (ContinuousOn.prodMk (continuous_snd.comp_continuousOn h2) ?_)
  exact continuousOn_pi.2 fun u =>
    (((continuous_apply (L u)).comp (continuous_snd.comp continuous_snd)).continuousOn).mul ht

/-! ### Injectivity of the formulae -/

/-- Under the normalization `∑ⱼ p(gⱼ) = 1`, the mass action is injective. -/
theorem eq_of_massAction_eq {π : S → S} (hπ : Function.Surjective π) {gen : J → S}
    {p p' : S → ℝ} (h1 : ∑ j, p (gen j) = 1) (h1' : ∑ j, p' (gen j) = 1)
    (hq' : actionDenom π gen p' ≠ 0) (h : massAction π gen p = massAction π gen p') : p = p' := by
  have hs : ∀ s, p s * (actionDenom π gen p)⁻¹ = p' s * (actionDenom π gen p')⁻¹ := by
    intro s
    obtain ⟨s', rfl⟩ := hπ s
    exact congrFun h s'
  have ht : (actionDenom π gen p)⁻¹ = (actionDenom π gen p')⁻¹ := by
    have := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => hs (gen j)
    rwa [← Finset.sum_mul, ← Finset.sum_mul, h1, h1', one_mul, one_mul] at this
  funext s
  have := hs s
  rw [ht] at this
  exact mul_right_cancel₀ (inv_ne_zero hq') this

/-- For `t ≠ 0` and `λ` surjective, the charge action is injective. -/
theorem eq_of_chargeAction_eq {lam : Λ →+ Λ} (hlam : Function.Surjective lam) {t : ℝ}
    (ht : t ≠ 0) {W W' : ChargeModRotation Λ}
    (h : chargeAction lam (t, W) = chargeAction lam (t, W')) : W = W' := by
  induction W using _root_.Quotient.inductionOn with | h W => ?_
  induction W' using _root_.Quotient.inductionOn with | h W' => ?_
  obtain ⟨c, hc⟩ := _root_.Quotient.exact h
  refine _root_.Quotient.sound ⟨c, funext fun y => ?_⟩
  obtain ⟨x, rfl⟩ := hlam y
  have := congrFun hc x
  simp only [Pi.smul_apply, Circle.smul_def, smul_eq_mul] at this ⊢
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht
  exact mul_right_cancel₀ ht' (by rw [← this, mul_assoc])

end Formulae

/-! ### Equivariance -/

/-- **The symmetry data of an autoequivalence on the co-ordinates.** `Φ⁻¹` permutes the marked
objects up to isomorphism by the surjection `perm`; `G` is the direct sum of the marked objects
`gen j`; `L` is a continuous linear automorphism of `V` extending `λ`; and `Φ⁻¹ G` bounds all
masses (as it does when it generates the category). -/
structure CoordinateSymmetry (a : AutPair v) (ι : Λ →+ V) (G : C) (obj : S → C) (J : Type)
    [Fintype J] where
  /-- The permutation of the marked objects induced by `Φ⁻¹`. -/
  perm : S → S
  perm_surjective : Function.Surjective perm
  perm_obj : ∀ s, Nonempty (a.Φ.e.inverse.obj (obj s) ≅ obj (perm s))
  /-- The summands of `G`. -/
  gen : J → S
  generator : Nonempty (G ≅ ⨁ fun j => obj (gen j))
  /-- The automorphism of `V` extending `λ`. -/
  L : V ≃L[ℝ] V
  L_apply : ∀ x, L (ι x) = ι (a.lam x)
  bounding : IsMassBounding v (a.Φ.e.inverse.obj G)

namespace CoordinateSymmetry

variable {a : AutPair v} {ι : Λ →+ V} {G : C} {obj : S → C} {J : Type} [Fintype J]
  (D : CoordinateSymmetry a ι G obj J)

/-- The action of the symmetry on the three co-ordinates. -/
def action : (S → ℝ) × ChargeModRotation Λ × (V → ℝ) → (S → ℝ) × ChargeModRotation Λ × (V → ℝ) :=
  coordinateAction D.perm a.lam.toAddMonoidHom D.L D.gen

/-- The action of the symmetry on the masses and the charge. -/
def periodAction' : (S → ℝ) × ChargeModRotation Λ → (S → ℝ) × ChargeModRotation Λ :=
  periodAction D.perm a.lam.toAddMonoidHom D.gen

/-- The action of the symmetry on the masses. -/
def massAction' : (S → ℝ) → (S → ℝ) :=
  massAction D.perm D.gen

theorem stabilityMass_act_obj (σ : StabilityCondition.WithClassMap C v) (s : S) :
    (stabilityMass (a.act σ) (obj s)).toReal = (stabilityMass σ (obj (D.perm s))).toReal := by
  rw [a.act_stabilityMass, stabilityMass_congr σ (D.perm_obj s).some]

/-- Mass additivity: `m_{a • σ}(G) = ∑ⱼ m_σ(π(gⱼ))`. -/
theorem stabilityMass_act_eq_sum (σ : StabilityCondition.WithClassMap C v) :
    (stabilityMass (a.act σ) G).toReal =
      ∑ j, (stabilityMass σ (obj (D.perm (D.gen j)))).toReal := by
  rw [stabilityMass_congr _ D.generator.some, stabilityMass_toReal_biproduct]
  exact Finset.sum_congr rfl fun j _ => D.stabilityMass_act_obj σ (D.gen j)

/-- Mass additivity: the normalized masses of the summands of `G` sum to `1`. -/
theorem sum_normalizedMasses_gen (hG : ¬IsZero G) (σ : StabilityCondition.WithClassMap C v) :
    ∑ j, σ.normalizedMasses G obj (D.gen j) = 1 := by
  have hm := stabilityMass_toReal_pos σ hG
  simp only [normalizedMasses, ← Finset.sum_div]
  rw [← stabilityMass_toReal_biproduct, ← stabilityMass_congr σ D.generator.some,
    div_self hm.ne']

/-- `q(Ψ(σ)) = m_{a • σ}(G) / m_σ(G)`. -/
theorem actionDenom_normalizedMasses (σ : StabilityCondition.WithClassMap C v) :
    actionDenom D.perm D.gen (σ.normalizedMasses G obj) =
      (stabilityMass (a.act σ) G).toReal / (stabilityMass σ G).toReal := by
  simp only [actionDenom, normalizedMasses, ← Finset.sum_div, D.stabilityMass_act_eq_sum]

/-- **`q` is bounded below on the co-ordinates:** there is `c > 0` with `c ≤ q(Ψ(σ))` for
all `σ`. -/
theorem exists_le_actionDenom (hG : ¬IsZero G) :
    ∃ c > 0, ∀ σ : StabilityCondition.WithClassMap C v,
      c ≤ actionDenom D.perm D.gen (σ.normalizedMasses G obj) := by
  obtain ⟨K, hK, hb⟩ := D.bounding G
  refine ⟨(K + 1)⁻¹, by positivity, fun σ => ?_⟩
  have hm := stabilityMass_toReal_pos σ hG
  rw [D.actionDenom_normalizedMasses, a.act_stabilityMass, le_div_iff₀ hm, inv_mul_le_iff₀
    (by positivity)]
  have hpos := ENNReal.toReal_nonneg (a := stabilityMass σ (a.Φ.e.inverse.obj G))
  nlinarith [hb σ]

/-- **Equivariance.** The action sends the co-ordinates of `σ` to those of `a • σ`. -/
theorem periodCoordinates_act (hv : Function.Surjective v)
    (hι : StableNorm.HasBoundedCoordinates ι) (hcob : StableNorm.IsCobounded ι)
    (hG : ¬IsZero G) (σ : StabilityCondition.WithClassMap C v) :
    (a.act σ).periodCoordinates ι G obj = D.action (σ.periodCoordinates ι G obj) := by
  have hm := stabilityMass_toReal_pos σ hG
  have hma := stabilityMass_toReal_pos (a.act σ) hG
  have hden := D.actionDenom_normalizedMasses σ
  have hinv : (actionDenom D.perm D.gen (σ.normalizedMasses G obj))⁻¹ =
      (stabilityMass σ G).toReal / (stabilityMass (a.act σ) G).toReal := by
    rw [hden, inv_div]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext s
    change (stabilityMass (a.act σ) (obj s)).toReal / (stabilityMass (a.act σ) G).toReal =
      (stabilityMass σ (obj (D.perm s))).toReal / (stabilityMass σ G).toReal *
        (actionDenom D.perm D.gen (σ.normalizedMasses G obj))⁻¹
    rw [hinv, D.stabilityMass_act_obj]
    field_simp
  · change _root_.Quotient.mk _ ((a.act σ).normalizedCharge G) = _root_.Quotient.mk _ _
    congr 1
    funext x
    change (a.act σ).Z x / ((stabilityMass (a.act σ) G).toReal : ℂ) =
      σ.Z (a.lam x) / ((stabilityMass σ G).toReal : ℂ) *
        (((actionDenom D.perm D.gen (σ.normalizedMasses G obj))⁻¹ : ℝ) : ℂ)
    rw [hinv, AutPair.act_Z]
    have h1 : ((stabilityMass σ G).toReal : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hm.ne'
    have h2 : ((stabilityMass (a.act σ) G).toReal : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hma.ne'
    push_cast
    field_simp
  · funext u
    change (a.act σ).stableNorm ι u / (stabilityMass (a.act σ) G).toReal =
      σ.stableNorm ι (D.L u) / (stabilityMass σ G).toReal *
        (actionDenom D.perm D.gen (σ.normalizedMasses G obj))⁻¹
    rw [hinv, stableNorm_act hv hι hcob a σ D.L_apply]
    field_simp

/-- Equivariance on `Stab/ℂ`: the action sends `Ψ([σ])` to `Ψ([a • σ])`. -/
theorem coordinates_mk_act (hv : Function.Surjective v)
    (hι : StableNorm.HasBoundedCoordinates ι) (hcob : StableNorm.IsCobounded ι)
    (hG : ¬IsZero G) (σ : StabilityCondition.WithClassMap C v) :
    ComplexQuotient.coordinates ι G obj (ComplexQuotient.mk (a.act σ)) =
      D.action (ComplexQuotient.coordinates ι G obj (ComplexQuotient.mk σ)) :=
  D.periodCoordinates_act hv hι hcob hG σ

end CoordinateSymmetry

/-! ### Homeomorphisms of the closures -/

/-- A continuous map of a compact Hausdorff closure which maps the dense set onto itself and is
injective on the closure is a homeomorphism of the closure. -/
theorem exists_homeomorph_closure_of_image_eq {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {D : Set Y} (hD : IsCompact (closure D)) {f : Y → Y} (hf : ContinuousOn f (closure D))
    (hfD : f '' D = D) (hinj : InjOn f (closure D)) :
    ∃ h : closure D ≃ₜ closure D, ∀ γ, (h γ : Y) = f γ := by
  have hmaps : MapsTo f (closure D) (closure D) := fun γ hγ => by
    have := hf.image_closure (mem_image_of_mem f hγ)
    rwa [hfD] at this
  have hsurj : SurjOn f (closure D) (closure D) := by
    have hc : IsClosed (f '' closure D) := (hD.image_of_continuousOn hf).isClosed
    exact closure_minimal (fun y hy => by
      rw [← hfD] at hy
      exact image_mono subset_closure hy) hc
  have hcont : Continuous (hmaps.restrict f (closure D) (closure D)) := hf.mapsToRestrict hmaps
  have hbij : Function.Bijective (hmaps.restrict f (closure D) (closure D)) :=
    ⟨fun x y hxy => Subtype.ext (hinj x.2 y.2 (congrArg Subtype.val hxy)),
      fun γ => by
        obtain ⟨γ', hγ', h⟩ := hsurj γ.2
        exact ⟨⟨γ', hγ'⟩, Subtype.ext h⟩⟩
  haveI : CompactSpace (closure D) := isCompact_iff_compactSpace.1 hD
  exact ⟨@Continuous.homeoOfEquivCompactToT2 _ _ _ _ _ _ (Equiv.ofBijective _ hbij) hcont,
    fun _ => rfl⟩

namespace CoordinateSymmetry

variable {a : AutPair v} {ι : Λ →+ V} {G : C} {obj : S → C} {J : Type} [Fintype J]
  (D : CoordinateSymmetry a ι G obj J)

/-- The co-ordinates of a set of classes which the autoequivalence maps onto itself are mapped
onto themselves. -/
theorem image_action_image_coordinates (hv : Function.Surjective v)
    (hι : StableNorm.HasBoundedCoordinates ι) (hcob : StableNorm.IsCobounded ι)
    (hG : ¬IsZero G) {A : Set (ComplexQuotient C v)}
    (hA : ComplexQuotient.mk '' (a.act '' (ComplexQuotient.mk ⁻¹' A)) = A) :
    D.action '' (ComplexQuotient.coordinates ι G obj '' A) =
      ComplexQuotient.coordinates ι G obj '' A := by
  ext γ
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    induction x using _root_.Quotient.inductionOn with | h σ => ?_
    refine ⟨ComplexQuotient.mk (a.act σ), ?_, (D.coordinates_mk_act hv hι hcob hG σ)⟩
    rw [← hA]
    exact ⟨a.act σ, ⟨σ, hx, rfl⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    rw [← hA] at hx
    obtain ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩ := hx
    exact ⟨_, ⟨ComplexQuotient.mk σ, hσ, rfl⟩, (D.coordinates_mk_act hv hι hcob hG σ).symm⟩

/-- On the closure of the image of any set of classes, `q` is bounded below by a positive
constant and the normalized masses of the summands of `G` sum to `1`. -/
theorem closure_subset_normalized (hG : ¬IsZero G) {Y : Type*} [TopologicalSpace Y]
    {m : Y → (S → ℝ)} (hm : Continuous m) {T : Set Y}
    (hT : ∀ y ∈ T, ∃ σ : StabilityCondition.WithClassMap C v, m y = σ.normalizedMasses G obj) :
    ∃ c > 0, ∀ y ∈ closure T, c ≤ actionDenom D.perm D.gen (m y) ∧
      ∑ j, m y (D.gen j) = 1 := by
  obtain ⟨c, hc, hle⟩ := D.exists_le_actionDenom hG
  refine ⟨c, hc, fun y hy => ?_⟩
  have hclosed : IsClosed {y : Y | c ≤ actionDenom D.perm D.gen (m y) ∧
      ∑ j, m y (D.gen j) = 1} := by
    rw [Set.ofPred_and]
    exact (isClosed_le continuous_const ((continuous_actionDenom _ _).comp hm)).inter
      (isClosed_eq (continuous_finsetSum _ fun _ _ => (continuous_apply _).comp hm)
        continuous_const)
  refine closure_minimal (fun y hy => ?_) hclosed hy
  obtain ⟨σ, hσ⟩ := hT y hy
  show c ≤ _ ∧ _
  rw [hσ]
  exact ⟨hle σ, D.sum_normalizedMasses_gen hG σ⟩

omit [NormedSpace ℝ V] in
/-- Every co-ordinate point of a class has the normalized masses of a stability condition. -/
theorem coordinates_masses (A : Set (ComplexQuotient C v)) :
    ∀ γ ∈ ComplexQuotient.coordinates ι G obj '' A, ∃ σ : StabilityCondition.WithClassMap C v,
      γ.1 = σ.normalizedMasses G obj := by
  rintro _ ⟨x, -, rfl⟩
  induction x using _root_.Quotient.inductionOn with | h σ => exact ⟨σ, rfl⟩

/-- **Autoequivalences act on the closure of the co-ordinates by homeomorphisms.** If the
autoequivalence maps the set `A` of classes onto itself, its action on the three co-ordinates is
a homeomorphism of the closure `Γ^ν` of their image. -/
theorem exists_homeomorph_closure_coordinates (hv : Function.Surjective v)
    (hι : StableNorm.HasBoundedCoordinates ι) (hcob : StableNorm.IsCobounded ι)
    (hB : IsMassBounding v G) (hG : ¬IsZero G) {A : Set (ComplexQuotient C v)}
    (hA : ComplexQuotient.mk '' (a.act '' (ComplexQuotient.mk ⁻¹' A)) = A) :
    ∃ h : closure (ComplexQuotient.coordinates ι G obj '' A) ≃ₜ
        closure (ComplexQuotient.coordinates ι G obj '' A),
      ∀ γ, (h γ : (S → ℝ) × ChargeModRotation Λ × (V → ℝ)) = D.action γ := by
  obtain ⟨c, hc, hT⟩ := D.closure_subset_normalized hG continuous_fst
    (coordinates_masses (ι := ι) (G := G) (obj := obj) A)
  refine exists_homeomorph_closure_of_image_eq
    (isCompact_closure_image_coordinates hB hG hv hι hcob obj A)
    (continuousOn_coordinateAction _ _ D.L _
      fun γ hγ => (hc.trans_le (hT γ hγ).1).ne')
    (D.image_action_image_coordinates hv hι hcob hG hA) ?_
  intro γ hγ γ' hγ' h
  have hq' := (hc.trans_le (hT γ' hγ').1).ne'
  have hp : γ.1 = γ'.1 := eq_of_massAction_eq D.perm_surjective (hT γ hγ).2 (hT γ' hγ').2 hq'
    (congrArg _root_.Prod.fst h)
  have h2 := congrArg (fun γ => γ.2) h
  simp only [action, coordinateAction, hp, Prod.mk.injEq] at h2
  refine Prod.ext hp (Prod.ext ?_ ?_)
  · exact eq_of_chargeAction_eq a.lam.surjective (inv_ne_zero hq') h2.1
  · funext w
    have := congrFun h2.2 (D.L.symm w)
    rw [ContinuousLinearEquiv.apply_symm_apply] at this
    exact mul_right_cancel₀ (inv_ne_zero hq') this

/-- **Autoequivalences act on the closure of the masses and charges by homeomorphisms**, by the
same formulae. -/
theorem exists_homeomorph_closure_periods (hv : Function.Surjective v)
    (hι : StableNorm.HasBoundedCoordinates ι) (hcob : StableNorm.IsCobounded ι)
    (hB : IsMassBounding v G) (hG : ¬IsZero G) {A : Set (ComplexQuotient C v)}
    (hA : ComplexQuotient.mk '' (a.act '' (ComplexQuotient.mk ⁻¹' A)) = A) :
    ∃ h : closure ((fun x => ((ComplexQuotient.coordinates ι G obj x).1,
          (ComplexQuotient.coordinates ι G obj x).2.1)) '' A) ≃ₜ
        closure ((fun x => ((ComplexQuotient.coordinates ι G obj x).1,
          (ComplexQuotient.coordinates ι G obj x).2.1)) '' A),
      ∀ β, (h β : (S → ℝ) × ChargeModRotation Λ) = D.periodAction' β := by
  set P : (S → ℝ) × ChargeModRotation Λ × (V → ℝ) → (S → ℝ) × ChargeModRotation Λ :=
    fun γ => (γ.1, γ.2.1) with hPdef
  have hPc : Continuous P := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have himg : (fun x => ((ComplexQuotient.coordinates ι G obj x).1,
      (ComplexQuotient.coordinates ι G obj x).2.1)) '' A =
      P '' (ComplexQuotient.coordinates ι G obj '' A) := by
    rw [image_image]
  obtain ⟨c, hc, hT⟩ := D.closure_subset_normalized hG continuous_fst
    (T := (fun x => ((ComplexQuotient.coordinates ι G obj x).1,
      (ComplexQuotient.coordinates ι G obj x).2.1)) '' A)
    (by rintro _ ⟨x, -, rfl⟩
        induction x using _root_.Quotient.inductionOn with | h σ => exact ⟨σ, rfl⟩)
  refine exists_homeomorph_closure_of_image_eq ?_
    (continuousOn_periodAction _ _ _ fun β hβ => (hc.trans_le (hT β hβ).1).ne') ?_ ?_
  · rw [← image_closure_image_coordinates_forget_stableNorm hB hG hv hι hcob obj A]
    exact (isCompact_closure_image_coordinates hB hG hv hι hcob obj A).image hPc
  · rw [himg, image_image]
    change (fun γ => P (D.action γ)) '' _ = _
    rw [← image_image P D.action, D.image_action_image_coordinates hv hι hcob hG hA]
  · intro β hβ β' hβ' h
    have hq' := (hc.trans_le (hT β' hβ').1).ne'
    have hp : β.1 = β'.1 := eq_of_massAction_eq D.perm_surjective (hT β hβ).2 (hT β' hβ').2
      hq' (congrArg _root_.Prod.fst h)
    have h2 := congrArg _root_.Prod.snd h
    simp only [periodAction', periodAction, hp] at h2
    exact Prod.ext hp (eq_of_chargeAction_eq a.lam.surjective (inv_ne_zero hq') h2)

/-- **Autoequivalences act on the mass closure by homeomorphisms**, by the same formula. -/
theorem exists_homeomorph_closure_masses (hv : Function.Surjective v)
    (hι : StableNorm.HasBoundedCoordinates ι) (hcob : StableNorm.IsCobounded ι)
    (hB : IsMassBounding v G) (hG : ¬IsZero G) {A : Set (ComplexQuotient C v)}
    (hA : ComplexQuotient.mk '' (a.act '' (ComplexQuotient.mk ⁻¹' A)) = A) :
    ∃ h : closure ((fun x => (ComplexQuotient.coordinates ι G obj x).1) '' A) ≃ₜ
        closure ((fun x => (ComplexQuotient.coordinates ι G obj x).1) '' A),
      ∀ p, (h p : S → ℝ) = D.massAction' p := by
  have himg : (fun x => (ComplexQuotient.coordinates ι G obj x).1) '' A =
      _root_.Prod.fst '' (ComplexQuotient.coordinates ι G obj '' A) := by
    rw [image_image]
  obtain ⟨c, hc, hT⟩ := D.closure_subset_normalized hG continuous_id
    (T := (fun x => (ComplexQuotient.coordinates ι G obj x).1) '' A)
    (by rintro _ ⟨x, -, rfl⟩
        induction x using _root_.Quotient.inductionOn with | h σ => exact ⟨σ, rfl⟩)
  refine exists_homeomorph_closure_of_image_eq ?_
    (continuousOn_massAction _ _ fun p hp => (hc.trans_le (hT p hp).1).ne') ?_ ?_
  · rw [himg, ← image_closure_of_isCompact
      (isCompact_closure_image_coordinates hB hG hv hι hcob obj A) continuous_fst.continuousOn]
    exact (isCompact_closure_image_coordinates hB hG hv hι hcob obj A).image continuous_fst
  · rw [himg, image_image]
    change (fun γ => (D.action γ).1) '' _ = _
    rw [← image_image _root_.Prod.fst D.action, D.image_action_image_coordinates hv hι hcob hG hA]
  · intro p hp p' hp' h
    exact eq_of_massAction_eq D.perm_surjective (hT p hp).2 (hT p' hp').2
      (hc.trans_le (hT p' hp').1).ne' h

end CoordinateSymmetry

end

end CategoryTheory.Triangulated.StabilityCondition.WithClassMap
