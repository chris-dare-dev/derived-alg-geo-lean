/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Gluing.StabilityCondition
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.StableNorm.Winding

/-!
# Rotating the second piece of a glued stability condition

Let `⟨D₁, D₂⟩` be a semiorthogonal decomposition with slicings `Q₁`, `Q₂` of the pieces,
charges `Z₁`, `Z₂` (each compatible with its piece and vanishing on the other) and the support
property along a lattice map `ι`. Suppose the gluing condition holds for `Q₁` and the rotated
slicing `Q₂(· - t)` for every `t ≥ 0` (`WindingGluingData`). Gluing `Q₁` with `Q₂(· - t)`
and the charge `Z_t = Z₁ + exp (i π t) Z₂` gives stability conditions `σ_t`
(`WindingGluingData.σ`), and these form a `PhaseWindingFamily`
(`WindingGluingData.phaseWindingFamily`):

* `Z_{t + 2} = Z_t` since `exp (2 π i) = 1`;
* the mass of `E` is the sum of `‖Z₁‖` over the HN factors of its first piece and of `‖Z₂‖`
  over those of its second piece, which does not depend on `t`;
* the phases of the HN factors of `E` for `σ_t` are those of its first piece together with
  those of its second piece moved by `t`, so the extreme phases move by at most `|t - t'|`;
* for nonzero `S₁ ∈ Q₁(φ₁)` and `S₂ ∈ Q₂(φ₂)`, `φ⁺(S₂) - φ⁺(S₁) = t + (φ₂ - φ₁)`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped ZeroObject ENNReal

universe u v

namespace CategoryTheory.Triangulated

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

variable (C) in
/-- Data for gluing a slicing of `D₁` with every rotation `Q₂(· - t)`, `t ≥ 0`, of a slicing
of `D₂`, with charges and support property on each piece. -/
structure WindingGluingData {Λ : Type*} [AddCommGroup Λ] (v : K₀ C →+ Λ)
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] where
  /-- The first piece. -/
  D₁ : ObjectProperty C
  /-- The second piece. -/
  D₂ : ObjectProperty C
  /-- The decomposition. -/
  sod : SemiorthogonalPair C D₁ D₂
  /-- The slicing of the first piece. -/
  Q₁ : RelativeSlicing C D₁
  /-- The slicing of the second piece. -/
  Q₂ : RelativeSlicing C D₂
  /-- The gluing condition for every rotation of the second piece by `t ≥ 0`. -/
  gluing : ∀ t : ℝ, 0 ≤ t → ∀ φ ψ A B, ψ ≤ φ + 1 → Q₁.P φ A → (Q₂.rotate t).P ψ B →
    ∀ f : A ⟶ B, f = 0
  /-- The charge of the first piece. -/
  Z₁ : Λ →+ ℂ
  /-- The charge of the second piece. -/
  Z₂ : Λ →+ ℂ
  /-- The first charge is compatible with the first slicing. -/
  compatible₁ : Q₁.IsCompatible v Z₁
  /-- The second charge is compatible with the second slicing. -/
  compatible₂ : Q₂.IsCompatible v Z₂
  /-- The second charge vanishes on the first piece. -/
  Z₂_eq_zero : ∀ φ X, Q₁.P φ X → Z₂ (v (K₀.of C X)) = 0
  /-- The first charge vanishes on the second piece. -/
  Z₁_eq_zero : ∀ φ X, Q₂.P φ X → Z₁ (v (K₀.of C X)) = 0
  /-- The lattice map. -/
  ι : Λ →+ V
  /-- The lattice map has discrete image. -/
  discrete : DiscreteTopology (Set.range ι)
  /-- The first charge, real-linearly on `V`. -/
  Zlin₁ : V →ₗ[ℝ] ℂ
  /-- The second charge, real-linearly on `V`. -/
  Zlin₂ : V →ₗ[ℝ] ℂ
  /-- `Zlin₁` realizes `Z₁`. -/
  Zlin₁_apply : ∀ x, Zlin₁ (ι x) = Z₁ x
  /-- `Zlin₂` realizes `Z₂`. -/
  Zlin₂_apply : ∀ x, Zlin₂ (ι x) = Z₂ x
  /-- The support property of the first piece. -/
  support₁ : Q₁.HasSupport v Z₁ ι
  /-- The support property of the second piece. -/
  support₂ : Q₂.HasSupport v Z₂ ι

namespace WindingGluingData

variable {Λ : Type*} [AddCommGroup Λ] {v : K₀ C →+ Λ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (W : WindingGluingData C v V)

/-- The rotation factor `exp (i π t)`. -/
abbrev rot (t : ℝ) : ℂ := Complex.exp ((Real.pi * t : ℝ) * Complex.I)

theorem norm_rot (t : ℝ) : ‖rot t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem rot_add_two (t : ℝ) : rot (t + 2) = rot t := by
  rw [rot, rot, show ((Real.pi * (t + 2) : ℝ) : ℂ) * Complex.I =
      ((Real.pi * t : ℝ) : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- The charge `Z₁ + exp (i π t) Z₂`. -/
def charge (t : ℝ) : Λ →+ ℂ := W.Z₁ + (AddMonoidHom.mulLeft (rot t)).comp W.Z₂

theorem charge_apply (t : ℝ) (x : Λ) : W.charge t x = W.Z₁ x + rot t * W.Z₂ x := rfl

theorem charge_add_two (t : ℝ) : W.charge (t + 2) = W.charge t := by
  ext x
  simp only [charge_apply, rot_add_two]

/-- The glued slicing data at parameter `max t 0`. -/
def gluingData (t : ℝ) : SlicingGluingData C W.D₁ W.D₂ where
  sod := W.sod
  Q₁ := W.Q₁
  Q₂ := W.Q₂.rotate (max t 0)
  gluing := W.gluing (max t 0) (le_max_right _ _)

theorem compatible_first (t : ℝ) : W.Q₁.IsCompatible v (W.charge t) := by
  intro φ X hX hz
  obtain ⟨m, hm, hZ⟩ := W.compatible₁ φ X hX hz
  exact ⟨m, hm, by rw [charge_apply, W.Z₂_eq_zero φ X hX, mul_zero, add_zero, hZ]⟩

theorem compatible_second (t : ℝ) : (W.Q₂.rotate t).IsCompatible v (W.charge t) := by
  intro φ X hX hz
  obtain ⟨m, hm, hZ⟩ := W.compatible₂ (φ - t) X hX hz
  refine ⟨m, hm, ?_⟩
  rw [charge_apply, W.Z₁_eq_zero _ X hX, zero_add, hZ, rot, mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem norm_charge_first (t : ℝ) {φ : ℝ} {X : C} (hX : W.Q₁.P φ X) :
    ‖W.charge t (v (K₀.of C X))‖ = ‖W.Z₁ (v (K₀.of C X))‖ := by
  rw [charge_apply, W.Z₂_eq_zero φ X hX, mul_zero, add_zero]

theorem norm_charge_second (t : ℝ) {φ : ℝ} {X : C} (hX : W.Q₂.P φ X) :
    ‖W.charge t (v (K₀.of C X))‖ = ‖W.Z₂ (v (K₀.of C X))‖ := by
  rw [charge_apply, W.Z₁_eq_zero φ X hX, zero_add, norm_mul, norm_rot, one_mul]

theorem support_first (t : ℝ) : W.Q₁.HasSupport v (W.charge t) W.ι := by
  obtain ⟨K, hK, hb⟩ := W.support₁
  exact ⟨K, hK, fun φ X hX hz => by rw [W.norm_charge_first t hX]; exact hb φ X hX hz⟩

theorem support_second (t : ℝ) : (W.Q₂.rotate t).HasSupport v (W.charge t) W.ι := by
  obtain ⟨K, hK, hb⟩ := W.support₂
  exact ⟨K, hK, fun φ X hX hz => by rw [W.norm_charge_second t hX]; exact hb _ X hX hz⟩

/-- The real-linear form of the charge at `t`. -/
def chargeLin (t : ℝ) : V →ₗ[ℝ] ℂ := W.Zlin₁ + (LinearMap.mulLeft ℝ (rot t)).comp W.Zlin₂

theorem chargeLin_apply (t : ℝ) (x : Λ) : W.chargeLin t (W.ι x) = W.charge t x := by
  simp [chargeLin, charge_apply, W.Zlin₁_apply, W.Zlin₂_apply]

variable [IsTriangulated C]

/-- The glued stability condition `σ_t`, defined for every real `t` by gluing at `max t 0`. -/
def σ (t : ℝ) : StabilityCondition.WithClassMap C v :=
  (W.gluingData t).stabilityCondition (W.charge (max t 0)) (W.compatible_first _)
    (W.compatible_second _) W.ι W.discrete (W.chargeLin _) (W.chargeLin_apply _)
    (W.support_first _) (W.support_second _)

theorem σ_slicing (t : ℝ) : (W.σ t).slicing = (W.gluingData t).slicing := rfl

theorem σ_Z (t : ℝ) : (W.σ t).Z = W.charge (max t 0) := rfl

/-- The mass for `σ_t` in terms of HN filtrations of the two pieces, independent of `t`. -/
theorem stabilityMass_σ (t : ℝ) {E E₁ E₂ : C} {f : E₂ ⟶ E} {g : E ⟶ E₁}
    {h : E₁ ⟶ E₂⟦(1 : ℤ)⟧} (hT : Triangle.mk f g h ∈ distTriang C)
    (F₁ : HNFiltration C W.Q₁.P E₁) (F₂ : HNFiltration C W.Q₂.P E₂) :
    stabilityMass (W.σ t) E =
      ∑ i, ENNReal.ofReal ‖W.Z₁ (v (K₀.of C (F₁.factor i)))‖ +
        ∑ i, ENNReal.ofReal ‖W.Z₂ (v (K₀.of C (F₂.factor i)))‖ := by
  let F₂' : HNFiltration C (W.Q₂.rotate (max t 0)).P E₂ :=
    F₂.mapPhase (· + max t 0) (strictMono_id.add_const _) (fun φ X hX => by simpa using hX)
  refine ((W.gluingData t).stabilityMass_eq_sum (W.charge (max t 0)) (W.compatible_first _)
    (W.compatible_second _) W.ι W.discrete (W.chargeLin _) (W.chargeLin_apply _)
    (W.support_first _) (W.support_second _) hT F₁ F₂').trans ?_
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by
      rw [W.norm_charge_first _ (F₁.semistable i)]
  · exact Finset.sum_congr rfl fun i _ =>
      congrArg ENNReal.ofReal (W.norm_charge_second _ (F₂.semistable i))

/-- Phase comparison of `σ_t` and `σ_{t'}` on one nonzero object. -/
theorem phases_close {E : C} (hE : ¬IsZero E) (t t' : ℝ) :
    |(W.σ t).slicing.phiPlus C E hE - (W.σ t').slicing.phiPlus C E hE| ≤
        |max t 0 - max t' 0| ∧
      |(W.σ t).slicing.phiMinus C E hE - (W.σ t').slicing.phiMinus C E hE| ≤
        |max t 0 - max t' 0| := by
  obtain ⟨E₁, E₂, f, g, h, hT, hD₁, hD₂⟩ := W.sod.exists_triangle E
  obtain ⟨F₁, hF₁⟩ := (W.gluingData 0).exists_hn_first_forall_not_isZero hD₁
  obtain ⟨F₂⟩ := W.Q₂.hn_exists E₂ hD₂
  obtain ⟨F₂, hF₂, -⟩ := HNFiltration.exists_forall_not_isZero _ F₂ rfl
  have key : ∀ s : ℝ, ∃ G : HNFiltration C (W.σ s).slicing.P E,
      (∀ j, ¬IsZero (G.factor j)) ∧
        ∀ x, (∃ j, G.φ j = x) ↔ (∃ i, F₁.φ i = x) ∨ (∃ i, F₂.φ i + max s 0 = x) := by
    intro s
    let F₂' : HNFiltration C (W.Q₂.rotate (max s 0)).P E₂ :=
      F₂.mapPhase (· + max s 0) (strictMono_id.add_const _) (fun φ X hX => by simpa using hX)
    obtain ⟨G, hG, hGφ⟩ := (W.gluingData s).exists_hn_phases hT F₁ F₂' hF₁ hF₂
    exact ⟨G, hG, hGφ⟩
  obtain ⟨G, hG, hGφ⟩ := key t
  obtain ⟨G', hG', hG'φ⟩ := key t'
  have hmatch : ∀ (s s' : ℝ) (A B : ℝ → Prop),
      (∀ x, A x ↔ (∃ i, F₁.φ i = x) ∨ (∃ i, F₂.φ i + max s 0 = x)) →
      (∀ x, B x ↔ (∃ i, F₁.φ i = x) ∨ (∃ i, F₂.φ i + max s' 0 = x)) →
      ∀ x, A x → ∃ y, B y ∧ |x - y| ≤ |max s 0 - max s' 0| := by
    intro s s' A B hA hB x hx
    rcases (hA x).1 hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨F₁.φ i, (hB _).2 (Or.inl ⟨i, rfl⟩), by simp⟩
    · exact ⟨F₂.φ i + max s' 0, (hB _).2 (Or.inr ⟨i, rfl⟩), by
        rw [show F₂.φ i + max s 0 - (F₂.φ i + max s' 0) = max s 0 - max s' 0 by ring]⟩
  have h₁ : ∀ j, ∃ j', |G.φ j - G'.φ j'| ≤ |max t 0 - max t' 0| := by
    intro j
    obtain ⟨y, ⟨j', rfl⟩, hy⟩ := hmatch t t' (fun x => ∃ j, G.φ j = x)
      (fun x => ∃ j, G'.φ j = x) hGφ hG'φ _ ⟨j, rfl⟩
    exact ⟨j', hy⟩
  have h₂ : ∀ j', ∃ j, |G.φ j - G'.φ j'| ≤ |max t 0 - max t' 0| := by
    intro j'
    obtain ⟨y, ⟨j, rfl⟩, hy⟩ := hmatch t' t (fun x => ∃ j, G'.φ j = x)
      (fun x => ∃ j, G.φ j = x) hG'φ hGφ _ ⟨j', rfl⟩
    exact ⟨j, by rw [abs_sub_comm, abs_sub_comm (max t 0)]; exact hy⟩
  exact ⟨Slicing.abs_phiPlus_sub_le_of_phases _ _ hE G hG G' hG' h₁ h₂,
    Slicing.abs_phiMinus_sub_le_of_phases _ _ hE G hG G' hG' h₁ h₂⟩

/-- **The glued stability conditions with the second piece rotated form a phase winding
family.** The marked objects are nonzero semistable objects `S₁ ∈ Q₁(φ₁)` and `S₂ ∈ Q₂(φ₂)`,
and the phase gap at `t` is `t + (φ₂ - φ₁)`. -/
def phaseWindingFamily {S₁ S₂ : C} {φ₁ φ₂ : ℝ} (hS₁ : W.Q₁.P φ₁ S₁) (hS₂ : W.Q₂.P φ₂ S₂)
    (hz₁ : ¬IsZero S₁) (hz₂ : ¬IsZero S₂) :
    StabilityCondition.WithClassMap.PhaseWindingFamily C v where
  σ := W.σ
  Z_add_two t ht := by
    rw [σ_Z, σ_Z, max_eq_left (by linarith), max_eq_left ht, charge_add_two]
  mass_eq t _ t' _ E := by
    obtain ⟨E₁, E₂, f, g, h, hT, hD₁, hD₂⟩ := W.sod.exists_triangle E
    obtain ⟨F₁⟩ := W.Q₁.hn_exists E₁ hD₁
    obtain ⟨F₂⟩ := W.Q₂.hn_exists E₂ hD₂
    rw [W.stabilityMass_σ t hT F₁ F₂, W.stabilityMass_σ t' hT F₁ F₂]
  abs_phiPlus_sub_le t ht t' ht' E hE := by
    have := (W.phases_close hE t t').1
    rwa [max_eq_left ht, max_eq_left ht'] at this
  abs_phiMinus_sub_le t ht t' ht' E hE := by
    have := (W.phases_close hE t t').2
    rwa [max_eq_left ht, max_eq_left ht'] at this
  hS₁ := hz₁
  hS₂ := hz₂
  c := φ₂ - φ₁
  phaseGap_eq t ht := by
    have h₂ : (W.σ t).slicing.P (φ₂ + max t 0) S₂ :=
      (W.gluingData t).P_of_Q₂ (show W.Q₂.P (φ₂ + max t 0 - max t 0) S₂ by simpa using hS₂)
    have h₁ : (W.σ t).slicing.P φ₁ S₁ := (W.gluingData t).P_of_Q₁ hS₁
    simp only [StabilityCondition.WithClassMap.phaseGap]
    rw [(W.σ t).slicing.phiPlus_eq_of_semistable C S₂ hz₂ _ h₂,
      (W.σ t).slicing.phiPlus_eq_of_semistable C S₁ hz₁ _ h₁, max_eq_left ht]
    ring

end WindingGluingData

end CategoryTheory.Triangulated
