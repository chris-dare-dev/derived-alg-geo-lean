/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MITNC-1.1 license, as described in the file LICENSE.md.
-/
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
import Mathlib.Algebra.Category.ModuleCat.Localization
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Data.Int.Interval

/-!
# Localization of Hom-complex cochains under finite effective support

When the source complex is supported in a finite interval and its terms are
finitely presented, localization of modules commutes with each degree of its
Hom complex. The comparison also commutes with the Hom-complex differential.
Finite projective terms provide a useful specialization.

In each fixed degree, a termwise strictly bounded-above source and a termwise
strictly bounded-below target also have finite effective support. Finite
presentation of the source terms on that degree-dependent interval gives the
same localization comparison.

This is a cochain-level statement. It does not yet identify cohomology of Hom
complexes, derived-category Homs, or bounded-coherent geometric base change.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open CategoryTheory
open CategoryTheory.Limits
open CochainComplex.HomComplex
open scoped ModuleCat.Algebra

namespace CochainComplex.HomComplex

universe u v w

noncomputable section

section FiniteCochains

variable {R : Type u} [CommRing R]
  {C : Type w} [Category.{v} C] [Preadditive C] [Linear R C]
  (P Q : CochainComplex C ℤ)
  (a b n : ℤ) [P.IsStrictlyGE a] [P.IsStrictlyLE b]

private abbrev finiteCochain :=
  (i : {p : ℤ // p ∈ Finset.Icc a b}) → (P.X i.1 ⟶ Q.X (i.1 + n))

private def cochainRestrict :
    Cochain P Q n →ₗ[R] finiteCochain P Q a b n where
  toFun γ i := γ.v i.1 (i.1 + n) rfl
  map_add' x y := by
    funext i
    rfl
  map_smul' r x := by
    funext i
    rfl

private lemma cochain_eq_zero_outside (γ : Cochain P Q n) (p : ℤ)
    (hp : p ∉ Finset.Icc a b) : γ.v p (p + n) rfl = 0 := by
  simp only [Finset.mem_Icc, not_and_or, not_le] at hp
  rcases hp with h | h
  · exact (P.isZero_of_isStrictlyGE a p h).eq_zero_of_src _
  · exact (P.isZero_of_isStrictlyLE b p h).eq_zero_of_src _

private def cochainExtend :
    finiteCochain P Q a b n →ₗ[R] Cochain P Q n where
  toFun v := Cochain.mk fun p q hpq => by
    subst q
    exact if hp : p ∈ Finset.Icc a b then v ⟨p, hp⟩ else 0
  map_add' x y := by
    apply Cochain.ext
    intro p q hpq
    subst q
    by_cases hp : a ≤ p ∧ p ≤ b
    · simp [Cochain.mk_v, Finset.mem_Icc, hp, Cochain.add_v]
    · simp [Cochain.mk_v, Finset.mem_Icc, hp, Cochain.add_v]
  map_smul' r x := by
    apply Cochain.ext
    intro p q hpq
    subst q
    by_cases hp : a ≤ p ∧ p ≤ b
    · simp [Cochain.mk_v, Finset.mem_Icc, hp, Cochain.smul_v]
    · simp [Cochain.mk_v, Finset.mem_Icc, hp, Cochain.smul_v]

private def cochainFiniteEquiv :
    Cochain P Q n ≃ₗ[R] finiteCochain P Q a b n where
  toLinearMap := cochainRestrict (R := R) P Q a b n
  invFun := cochainExtend (R := R) P Q a b n
  left_inv γ := by
    apply Cochain.ext
    intro p q hpq
    subst q
    by_cases hp : a ≤ p ∧ p ≤ b
    · simp [cochainExtend, cochainRestrict, Cochain.mk_v, Finset.mem_Icc, hp]
    · have hfin : p ∉ Finset.Icc a b := by simpa only [Finset.mem_Icc] using hp
      simp [cochainExtend, Cochain.mk_v, Finset.mem_Icc, hp,
        cochain_eq_zero_outside P Q a b n γ p hfin]
  right_inv v := by
    funext i
    have hi : a ≤ (i : ℤ) ∧ (i : ℤ) ≤ b := Finset.mem_Icc.mp i.2
    simp [cochainExtend, cochainRestrict, Cochain.mk_v, Finset.mem_Icc, hi]

end FiniteCochains

variable {R : Type u} [CommRing R]
  (P Q : CochainComplex (ModuleCat.{u} R) ℤ)
  (a b n : ℤ) [P.IsStrictlyGE a] [P.IsStrictlyLE b]

variable (S : Submonoid R)

private abbrev localizedP :=
  ((ModuleCat.localizedModuleFunctor.{u} S).mapHomologicalComplex (.up ℤ)).obj P

private abbrev localizedQ :=
  ((ModuleCat.localizedModuleFunctor.{u} S).mapHomologicalComplex (.up ℤ)).obj Q

private instance localizedP_ge : CochainComplex.IsStrictlyGE (localizedP P S) a := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  change IsZero ((ModuleCat.localizedModuleFunctor.{u} S).obj (P.X i))
  exact (ModuleCat.localizedModuleFunctor.{u} S).map_isZero
    (P.isZero_of_isStrictlyGE a i hi)

private instance localizedP_le : CochainComplex.IsStrictlyLE (localizedP P S) b := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro i hi
  change IsZero ((ModuleCat.localizedModuleFunctor.{u} S).obj (P.X i))
  exact (ModuleCat.localizedModuleFunctor.{u} S).map_isZero
    (P.isZero_of_isStrictlyLE b i hi)

/-- The cochain map induced by localizing both complexes degreewise. -/
def cochainLocalizedMap :
    Cochain P Q n →ₗ[R]
      Cochain
        (((ModuleCat.localizedModuleFunctor.{u} S).mapHomologicalComplex (.up ℤ)).obj P)
        (((ModuleCat.localizedModuleFunctor.{u} S).mapHomologicalComplex (.up ℤ)).obj Q)
        n where
  toFun γ := γ.map (ModuleCat.localizedModuleFunctor.{u} S)
  map_add' x y := by
    exact Cochain.map_add x y (ModuleCat.localizedModuleFunctor.{u} S)
  map_smul' r x := by
    apply Cochain.ext
    intro p q hpq
    simp only [Cochain.map_v, Cochain.smul_v]
    apply ModuleCat.hom_ext
    dsimp [ModuleCat.localizedModuleFunctor, ModuleCat.localizedModuleMap]
    simp only [map_smul]
    ext y
    change r •
      ((IsLocalizedModule.mapExtendScalars S
        ((P.X p).localizedModuleMkLinearMap S)
        ((Q.X q).localizedModuleMkLinearMap S) (Localization S))
        (x.v p q hpq).hom) y =
      (algebraMap R (Localization S) r) •
        ((IsLocalizedModule.mapExtendScalars S
          ((P.X p).localizedModuleMkLinearMap S)
          ((Q.X q).localizedModuleMkLinearMap S) (Localization S))
          (x.v p q hpq).hom) y
    exact (IsScalarTower.algebraMap_smul (Localization S) r _).symm

private def homLocalizedMap (M N : ModuleCat.{u} R) :
    (M ⟶ N) →ₗ[R] (M.localizedModule S ⟶ N.localizedModule S) := by
  let eR : (M ⟶ N) ≃ₗ[R] (M →ₗ[R] N) := ModuleCat.homLinearEquiv
  let eA : (M.localizedModule S ⟶ N.localizedModule S) ≃ₗ[R]
      (M.localizedModule S →ₗ[Localization S] N.localizedModule S) :=
    ModuleCat.homLinearEquiv
  exact eA.symm.toLinearMap ∘ₗ
    (IsLocalizedModule.mapExtendScalars S
      (M.localizedModuleMkLinearMap S) (N.localizedModuleMkLinearMap S)
      (Localization S)) ∘ₗ eR.toLinearMap

private lemma homLocalizedMap_isLocalized (M N : ModuleCat.{u} R)
    [Module.FinitePresentation R M] :
    IsLocalizedModule S (homLocalizedMap S M N) := by
  let eR : (M ⟶ N) ≃ₗ[R] (M →ₗ[R] N) := ModuleCat.homLinearEquiv
  let eA : (M.localizedModule S ⟶ N.localizedModule S) ≃ₗ[R]
      (M.localizedModule S →ₗ[Localization S] N.localizedModule S) :=
    ModuleCat.homLinearEquiv
  let f := IsLocalizedModule.mapExtendScalars S
    (M.localizedModuleMkLinearMap S) (N.localizedModuleMkLinearMap S)
    (Localization S)
  change IsLocalizedModule S (eA.symm.toLinearMap ∘ₗ f ∘ₗ eR.toLinearMap)
  letI : IsLocalizedModule S f := inferInstance
  letI : IsLocalizedModule S (eA.symm.toLinearMap ∘ₗ f) :=
    IsLocalizedModule.of_linearEquiv S f eA.symm
  exact IsLocalizedModule.of_linearEquiv_right S
    (eA.symm.toLinearMap ∘ₗ f) eR

/-- Degreewise localization respects the Hom-complex differential. -/
theorem cochainLocalizedMap_delta (m : ℤ) (γ : Cochain P Q n) :
    cochainLocalizedMap P Q m S (δ n m γ) =
      δ n m (cochainLocalizedMap P Q n S γ) := by
  exact (δ_map n m γ (ModuleCat.localizedModuleFunctor.{u} S)).symm

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
private def localizedHomEquiv (M N : ModuleCat.{u} R) :
    ((ModuleCat.localizedModuleFunctor.{u} S).obj M ⟶
      (ModuleCat.localizedModuleFunctor.{u} S).obj N) ≃ₗ[R]
      (M.localizedModule S ⟶ N.localizedModule S) where
  toFun f := f
  invFun f := f
  left_inv f := rfl
  right_inv f := rfl
  map_add' _ _ := rfl
  map_smul' r f := by
    apply ModuleCat.hom_ext
    ext x
    let f' : M.localizedModule S ⟶ N.localizedModule S := f
    have he :=
      (ModuleCat.homLinearEquiv (M := M.localizedModule S)
        (N := N.localizedModule S) (S := R)).map_smul r f'
    have hx := congrArg
      (fun g : (M.localizedModule S →ₗ[Localization S] N.localizedModule S) => g x) he
    simp only [ModuleCat.homLinearEquiv_apply, LinearMap.smul_apply] at hx
    change r • f.hom x = (r • f' : M.localizedModule S ⟶ N.localizedModule S).hom x
    rw [show (ModuleCat.homAddEquiv.toFun (r • f')) x =
      (r • f' : M.localizedModule S ⟶ N.localizedModule S).hom x from rfl] at hx
    rw [hx]
    calc
      (r • f.hom x : (ModuleCat.localizedModuleFunctor.{u} S).obj N) =
          (algebraMap R (Localization S) r) • f.hom x :=
        (IsScalarTower.algebraMap_smul (Localization S) r _).symm
      _ = (r • f'.hom x : N.localizedModule S) := by
        letI : Module R (N.localizedModule S) :=
          ModuleCat.instModuleCarrierLocalizationLocalizedModule N S
        letI : IsScalarTower R (Localization S) (N.localizedModule S) :=
          (equivShrink (LocalizedModule S N)).symm.isScalarTower R (Localization S)
        have h : (algebraMap R (Localization S) r) •
            (f'.hom x : N.localizedModule S) =
            (r • (f'.hom x : N.localizedModule S) : N.localizedModule S) :=
          IsScalarTower.algebraMap_smul (Localization S) r _
        exact h

private def homLocalizedMapGeneric (M N : ModuleCat.{u} R) :
    (M ⟶ N) →ₗ[R]
      ((ModuleCat.localizedModuleFunctor.{u} S).obj M ⟶
        (ModuleCat.localizedModuleFunctor.{u} S).obj N) :=
  (localizedHomEquiv S M N).symm.toLinearMap ∘ₗ homLocalizedMap S M N

private lemma homLocalizedMapGeneric_isLocalized (M N : ModuleCat.{u} R)
    [Module.FinitePresentation R M] :
    IsLocalizedModule S (homLocalizedMapGeneric S M N) := by
  letI : IsLocalizedModule S (homLocalizedMap S M N) :=
    homLocalizedMap_isLocalized S M N
  exact IsLocalizedModule.of_linearEquiv S (homLocalizedMap S M N)
    (localizedHomEquiv S M N).symm

private def finiteLocalizedMap :
    finiteCochain P Q a b n →ₗ[R]
      finiteCochain (localizedP P S) (localizedQ Q S) a b n :=
  LinearMap.pi fun i =>
    (homLocalizedMapGeneric S (P.X i.1) (Q.X (i.1 + n))) ∘ₗ LinearMap.proj i

omit [P.IsStrictlyGE a] [P.IsStrictlyLE b] in
private lemma finiteLocalizedMap_isLocalized
    [∀ i : {p : ℤ // p ∈ Finset.Icc a b}, Module.FinitePresentation R (P.X i.1)] :
    IsLocalizedModule S (finiteLocalizedMap P Q a b n S) := by
  letI (i : {p : ℤ // p ∈ Finset.Icc a b}) :
      IsLocalizedModule S
        (homLocalizedMapGeneric S (P.X i.1) (Q.X (i.1 + n))) :=
    homLocalizedMapGeneric_isLocalized S (P.X i.1) (Q.X (i.1 + n))
  change IsLocalizedModule S (LinearMap.pi fun (i : {p : ℤ // p ∈ Finset.Icc a b}) =>
    (homLocalizedMapGeneric S (P.X i.1) (Q.X (i.1 + n))) ∘ₗ LinearMap.proj i)
  infer_instance

omit [P.IsStrictlyGE a] [P.IsStrictlyLE b] in
private lemma cochainFinite_localized_comm :
    (cochainRestrict (R := R) (localizedP P S) (localizedQ Q S) a b n) ∘ₗ
        cochainLocalizedMap P Q n S =
      (finiteLocalizedMap P Q a b n S) ∘ₗ
        cochainRestrict P Q a b n := by
  ext γ i
  rfl

/-- A strictly bounded source with finitely presented terms makes every
degree of the Hom complex commute with localization. -/
theorem cochainLocalizedMap_isLocalized (a b : ℤ)
    [P.IsStrictlyGE a] [P.IsStrictlyLE b]
    [∀ i : {p : ℤ // p ∈ Finset.Icc a b}, Module.FinitePresentation R (P.X i.1)] :
    IsLocalizedModule S (cochainLocalizedMap P Q n S) := by
  letI : IsLocalizedModule S (finiteLocalizedMap P Q a b n S) :=
    finiteLocalizedMap_isLocalized P Q a b n S
  have h₁ : IsLocalizedModule S
      ((finiteLocalizedMap P Q a b n S) ∘ₗ
        (cochainFiniteEquiv (R := R) P Q a b n).toLinearMap) :=
    IsLocalizedModule.of_linearEquiv_right S
      (finiteLocalizedMap P Q a b n S) (cochainFiniteEquiv (R := R) P Q a b n)
  have h₂ : IsLocalizedModule S
      ((cochainFiniteEquiv (R := R) (localizedP P S) (localizedQ Q S) a b n).symm.toLinearMap ∘ₗ
        (finiteLocalizedMap P Q a b n S) ∘ₗ
          (cochainFiniteEquiv (R := R) P Q a b n).toLinearMap) :=
    IsLocalizedModule.of_linearEquiv S _
      (cochainFiniteEquiv (R := R) (localizedP P S) (localizedQ Q S) a b n).symm
  convert h₂ using 1
  apply LinearMap.ext
  intro γ
  apply (cochainFiniteEquiv (R := R) (localizedP P S) (localizedQ Q S) a b n).injective
  have hcomm := LinearMap.congr_fun (cochainFinite_localized_comm P Q a b n S) γ
  change (cochainFiniteEquiv (R := R) (localizedP P S) (localizedQ Q S) a b n)
      (cochainLocalizedMap P Q n S γ) =
    (cochainFiniteEquiv (R := R) (localizedP P S) (localizedQ Q S) a b n)
      ((cochainFiniteEquiv (R := R) (localizedP P S) (localizedQ Q S) a b n).symm
        ((finiteLocalizedMap P Q a b n S)
          ((cochainFiniteEquiv (R := R) P Q a b n) γ)))
  rw [LinearEquiv.apply_symm_apply]
  change (cochainFiniteEquiv (R := R) (localizedP P S) (localizedQ Q S) a b n)
      (cochainLocalizedMap P Q n S γ) =
    (finiteLocalizedMap P Q a b n S) ((cochainFiniteEquiv (R := R) P Q a b n) γ) at hcomm
  exact hcomm

/-- Finite projective source terms satisfy the finite-presentation hypothesis
of degreewise Hom-complex localization. -/
theorem cochainLocalizedMap_isLocalized_of_finite_projective (a b : ℤ)
    [P.IsStrictlyGE a] [P.IsStrictlyLE b]
    [∀ i : {p : ℤ // p ∈ Finset.Icc a b}, Module.Finite R (P.X i.1)]
    [∀ i : {p : ℤ // p ∈ Finset.Icc a b}, Module.Projective R (P.X i.1)] :
    IsLocalizedModule S (cochainLocalizedMap P Q n S) := by
  letI (i : {p : ℤ // p ∈ Finset.Icc a b}) :
      Module.FinitePresentation R (P.X i.1) :=
    Module.finitePresentation_of_projective R (P.X i.1)
  exact cochainLocalizedMap_isLocalized P Q n S a b

end

end CochainComplex.HomComplex

namespace CochainComplex.HomComplex

universe u v w

noncomputable section

section HalfBoundedCochains

variable {R : Type u} [CommRing R]
  {C : Type w} [Category.{v} C] [Preadditive C] [Linear R C]
  (P Q : CochainComplex C ℤ) (c b n : ℤ)
  [P.IsStrictlyLE b] [Q.IsStrictlyGE c]

private lemma halfBounded_eq_zero_outside (γ : Cochain P Q n) (p : ℤ)
    (hp : p ∉ Finset.Icc (c - n) b) : γ.v p (p + n) rfl = 0 := by
  simp only [Finset.mem_Icc, not_and_or, not_le] at hp
  rcases hp with h | h
  · exact (Q.isZero_of_isStrictlyGE c (p + n) (by omega)).eq_zero_of_tgt _
  · exact (P.isZero_of_isStrictlyLE b p h).eq_zero_of_src _

private def halfBoundedFiniteEquiv :
    Cochain P Q n ≃ₗ[R] finiteCochain P Q (c - n) b n where
  toLinearMap := cochainRestrict (R := R) P Q (c - n) b n
  invFun := cochainExtend (R := R) P Q (c - n) b n
  left_inv γ := by
    apply Cochain.ext
    intro p q hpq
    subst q
    by_cases hp : p ∈ Finset.Icc (c - n) b
    · change (if h : p ∈ Finset.Icc (c - n) b then
          γ.v p (p + n) rfl else 0) = γ.v p (p + n) rfl
      simp only [dite_eq_left hp]
    · rw [halfBounded_eq_zero_outside P Q c b n γ p hp]
      change (if h : p ∈ Finset.Icc (c - n) b then
          γ.v p (p + n) rfl else 0) = 0
      simp only [dite_eq_right hp]
  right_inv v := by
    funext i
    change (if h : (i : ℤ) ∈ Finset.Icc (c - n) b then
        v ⟨i.1, h⟩ else 0) = v i
    simp only [dite_eq_left i.2]

end HalfBoundedCochains

variable {R : Type u} [CommRing R]
  (P Q : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℤ) (S : Submonoid R)

private instance localizedQ_ge_half (c : ℤ) [Q.IsStrictlyGE c] :
    CochainComplex.IsStrictlyGE (localizedQ Q S) c := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  change IsZero ((ModuleCat.localizedModuleFunctor.{u} S).obj (Q.X i))
  exact (ModuleCat.localizedModuleFunctor.{u} S).map_isZero
    (Q.isZero_of_isStrictlyGE c i hi)

/-- If the source is termwise strictly bounded above and the target termwise
strictly bounded below, each fixed
degree of their Hom complex commutes with localization, provided the finitely
many source terms that contribute in that degree are finitely presented. The
support interval depends on the degree; this is not yet derived-Hom base change. -/
theorem cochainLocalizedMap_isLocalized_of_bounded_above_below (c b : ℤ)
    [P.IsStrictlyLE b] [Q.IsStrictlyGE c]
    [∀ i : {p : ℤ // p ∈ Finset.Icc (c - n) b},
      Module.FinitePresentation R (P.X i.1)] :
    IsLocalizedModule S (cochainLocalizedMap P Q n S) := by
  letI : IsLocalizedModule S (finiteLocalizedMap P Q (c - n) b n S) :=
    finiteLocalizedMap_isLocalized P Q (c - n) b n S
  have h₁ : IsLocalizedModule S
      ((finiteLocalizedMap P Q (c - n) b n S) ∘ₗ
        (halfBoundedFiniteEquiv (R := R) P Q c b n).toLinearMap) :=
    IsLocalizedModule.of_linearEquiv_right S
      (finiteLocalizedMap P Q (c - n) b n S)
      (halfBoundedFiniteEquiv (R := R) P Q c b n)
  have h₂ : IsLocalizedModule S
      ((halfBoundedFiniteEquiv (R := R) (localizedP P S) (localizedQ Q S)
          c b n).symm.toLinearMap ∘ₗ
        (finiteLocalizedMap P Q (c - n) b n S) ∘ₗ
          (halfBoundedFiniteEquiv (R := R) P Q c b n).toLinearMap) :=
    IsLocalizedModule.of_linearEquiv S _
      (halfBoundedFiniteEquiv (R := R) (localizedP P S) (localizedQ Q S)
        c b n).symm
  convert h₂ using 1
  apply LinearMap.ext
  intro γ
  apply (halfBoundedFiniteEquiv (R := R) (localizedP P S) (localizedQ Q S)
    c b n).injective
  have hcomm := LinearMap.congr_fun
    (cochainFinite_localized_comm P Q (c - n) b n S) γ
  change (halfBoundedFiniteEquiv (R := R) (localizedP P S) (localizedQ Q S)
      c b n) (cochainLocalizedMap P Q n S γ) =
    (halfBoundedFiniteEquiv (R := R) (localizedP P S) (localizedQ Q S)
      c b n)
      ((halfBoundedFiniteEquiv (R := R) (localizedP P S) (localizedQ Q S)
        c b n).symm
        ((finiteLocalizedMap P Q (c - n) b n S)
          ((halfBoundedFiniteEquiv (R := R) P Q c b n) γ)))
  rw [LinearEquiv.apply_symm_apply]
  change (halfBoundedFiniteEquiv (R := R) (localizedP P S) (localizedQ Q S)
      c b n) (cochainLocalizedMap P Q n S γ) =
    (finiteLocalizedMap P Q (c - n) b n S)
      ((halfBoundedFiniteEquiv (R := R) P Q c b n) γ) at hcomm
  exact hcomm

end

end CochainComplex.HomComplex
