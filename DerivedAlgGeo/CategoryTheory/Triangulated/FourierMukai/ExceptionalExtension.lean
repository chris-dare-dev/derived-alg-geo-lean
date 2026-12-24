/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MITNC-1.1 license, as described in the file LICENSE.md.
-/
import DerivedAlgGeo.CategoryTheory.Triangulated.FourierMukai.Adjunction
import DerivedAlgGeo.CategoryTheory.Triangulated.SemiorthogonalDecomposition.Mutation
import Mathlib.CategoryTheory.Adjunction.Restrict

/-!
# Fourier--Mukai extension across exceptional blocks

This file gives precise interfaces for the extension results used in
arXiv:1912.04332v2, Propositions 2.4--2.5 and Theorem 5.1, and
arXiv:2104.13610v2, Proposition 3.2 and Theorem 3.3.

There are three layers.

* `KernelEquivalence` is a Fourier--Mukai transform known to be an
  equivalence.  Its constructor from a kernel-presented right adjoint with
  invertible unit and counit is a theorem, not supplied data.
* `OneStepExtensionData` is the exact conclusion of the one-object extension
  proposition: a new kernel agrees on the old component, maps the new
  exceptional object, kills the remaining orthogonal, and is an equivalence
  on the enlarged triangulated span.
* `ExceptionalBlockExtensionHypotheses` is the finite iteration's conclusion: an
  ambient kernel equivalence extending the residual equivalence and matching
  every object of every exceptional block, with one common shift per block.

## Main definitions

* `CategoryTheory.Triangulated.FourierMukai.KernelEquivalence` — an equivalence
  presented by a Fourier--Mukai kernel; `KernelEquivalence.ofRightAdjointKernel`
  builds one from a kernel-presented right adjoint with invertible unit and
  counit.
* `FourierMukai.ResidualKernelEquivalence` — a kernel whose transform restricts
  to a given equivalence of residual components.
* `FourierMukai.OneStepExtensionData`, `FourierMukai.OneStepExtensionCriterion`
  — the conclusion of one extension step, and the criterion that derives the
  enlarged equivalence from full faithfulness and essential surjectivity.
* `FourierMukai.ExceptionalBlockExtensionHypotheses` — the conclusion of the finite
  blockwise extension.

## Main results

* `KernelEquivalence.transform_isEquivalence` — the transform of a kernel
  equivalence is an equivalence.
* `OneStepExtensionCriterion.toExtensionData` — the criterion yields the
  one-step result consumed by finite extension induction.
* `OneStepExtensionData.restrictedFunctor_isEquivalence` and
  `RightAdjunctionHypotheses.restrictedRightAdjoint_isEquivalence` — the restricted
  functors of a one-step extension are equivalences.
* `ExceptionalBlockExtensionHypotheses.toKernelEquivalence` and
  `ExceptionalBlockExtensionHypotheses.transform_isEquivalence` — the ambient
  equivalence is derived from the stored adjunction data.

## Implementation notes

The kernel constructed in the papers is a cone of a morphism of kernels.  The
abstract functorial dg-cone construction is rooted at
`DGFunctor.HomogeneousNatTrans.ConeData`; `FourierMukai.KernelCone` maps such
cones pointwise through a correspondence, and
`FourierMukai.CounitKernelConeData` is the reusable specialization when the
kernel morphism realizes an adjunction counit.  The geometric identification
of the kernel category with an `H⁰`, the ordinary kernel morphism with its
exact counit-transform equation, an enhancement, and exactness of kernel
evaluation lie outside this file, at the geometric realization boundary.
Accordingly the two extension structures are explicitly *result data*.  Once
their adjunction fields are supplied, however, the ambient equivalence itself
is derived through `Adjunction.toEquivalence`.

## References

* arXiv:1912.04332v2 (Paper I), Propositions 2.4--2.5 and Theorem 5.1.
* arXiv:2104.13610v2 (Paper II), Proposition 3.2 and Theorem 3.3.

## Tags

Fourier--Mukai transform, kernel equivalence, exceptional collection,
semiorthogonal decomposition, mutation, extension
-/

open CategoryTheory

universe w v v' v'' v''' u u' u'' u''' t t'

namespace CategoryTheory.Triangulated.FourierMukai

open CategoryTheory.Limits CategoryTheory.ObjectProperty

section KernelEquivalence

variable {X : Type u} {Y : Type u'} {W : Type u''} {W' : Type u'''}
  [Category.{v} X] [Category.{v'} Y] [Category.{v''} W] [Category.{v'''} W']

/-- An equivalence between two categories presented by a Fourier--Mukai
kernel.  Unlike `KernelAutoequivalence`, the source and target may differ. -/
structure KernelEquivalence (corr : Correspondence X Y W) where
  /-- The kernel presenting the forward equivalence. -/
  kernel : W
  /-- The underlying equivalence. -/
  equiv : X ≌ Y
  /-- Identification of the equivalence functor with the kernel transform. -/
  iso : equiv.functor ≅ corr.transform kernel

namespace KernelEquivalence

/-- A kernel-presented right adjunction with invertible unit and counit gives
a kernel equivalence.  The equivalence is `Adjunction.toEquivalence`, and the
forward functor is the original transform definitionally. -/
@[reducible] noncomputable def ofRightAdjointKernel
    (corr : Correspondence X Y W) (corr' : Correspondence Y X W') (K : W)
    (R : RightAdjointKernelData corr corr' K)
    [∀ A, IsIso (R.adj.unit.app A)] [∀ B, IsIso (R.adj.counit.app B)] :
    KernelEquivalence corr where
  kernel := K
  equiv :=
    { functor := corr.transform K
      inverse := corr'.transform R.adjKernel
      unitIso := R.adj.toEquivalence.unitIso
      counitIso := R.adj.toEquivalence.counitIso
      functor_unitIso_comp := R.adj.toEquivalence.functor_unitIso_comp }
  iso := Iso.refl _

@[simp]
theorem ofRightAdjointKernel_kernel
    (corr : Correspondence X Y W) (corr' : Correspondence Y X W') (K : W)
    (R : RightAdjointKernelData corr corr' K)
    [∀ A, IsIso (R.adj.unit.app A)] [∀ B, IsIso (R.adj.counit.app B)] :
    (ofRightAdjointKernel corr corr' K R).kernel = K := rfl

/-- The transform presented by a kernel equivalence is an equivalence. -/
theorem transform_isEquivalence (corr : Correspondence X Y W)
    (A : KernelEquivalence corr) :
    (corr.transform A.kernel).IsEquivalence := by
  exact Functor.isEquivalence_of_iso A.iso

end KernelEquivalence

end KernelEquivalence

section ExtensionStages

variable {X : Type u} [Category.{v} X] [Limits.HasZeroObject X]
  [HasShift X ℤ] [Preadditive X]
  [∀ n : ℤ, (shiftFunctor X n).Additive] [Pretriangulated X]

/-- The full triangulated property generated by an old component `P` and one
new object `E`. -/
abbrev adjoinObject (P : ObjectProperty X) (E : X) : ObjectProperty X :=
  (P ⊔ ObjectProperty.singleton E).triangEnvelope

end ExtensionStages

section Results

variable {k : Type w} [Field k]
variable {X : Type u} {Y : Type u'} {W : Type u''} {W' : Type u'''}
  [Category.{v} X] [Preadditive X] [Linear k X]
  [HasZeroObject X] [HasShift X ℤ]
  [∀ n : ℤ, (shiftFunctor X n).Additive] [Pretriangulated X]
  [Category.{v'} Y] [Preadditive Y] [Linear k Y]
  [HasZeroObject Y] [HasShift Y ℤ]
  [∀ n : ℤ, (shiftFunctor Y n).Additive] [Pretriangulated Y]
  [Category.{v''} W] [Category.{v'''} W']

/-- A residual equivalence presented by the restriction of an ambient
Fourier--Mukai transform.

This is the papers' phrase "an equivalence of Fourier--Mukai type" written
against the existing correspondence interface. -/
structure ResidualKernelEquivalence
    {I : Type t} {J : Type t'}
    (B_X : Triangulated.OrthogonalExceptionalBlocks k X I)
    (B_Y : Triangulated.OrthogonalExceptionalBlocks k Y J)
    (corr : Correspondence X Y W) where
  /-- The equivalence of residual categories. -/
  equiv : B_X.ResidualCategory ≌ B_Y.ResidualCategory
  /-- An ambient kernel inducing that equivalence on the residual category. -/
  kernel : W
  /-- The restriction of the transform is the given residual equivalence. -/
  restrictionIso :
    B_X.residual.ι ⋙ corr.transform kernel ≅
      equiv.functor ⋙ B_Y.residual.ι

/-- The conclusion of one application of the Fourier--Mukai extension
proposition across a single exceptional object.

The fields are intentionally conclusions rather than assumptions disguised as
a theorem: constructing `newKernel` requires the geometric realization of the
functorial cone of kernels, which this file does not supply. -/
structure OneStepExtensionData
    (P : ObjectProperty X) (Q : ObjectProperty Y) (E : X) (F : Y)
    (base : P.FullSubcategory ≌ Q.FullSubcategory)
    (corr : Correspondence X Y W) (oldKernel : W) where
  /-- The extended Fourier--Mukai kernel. -/
  newKernel : W
  /-- The kernel morphism from the extension to the preceding kernel, as in
  Paper I, Proposition 2.4. -/
  kernelMap : newKernel ⟶ oldKernel
  /-- The induced transform comparison is an isomorphism on the old
  component.  This is the categorical content of Proposition 2.4(1). -/
  agreesWithOld :
    P.ι ⋙ corr.transform newKernel ≅ P.ι ⋙ corr.transform oldKernel
  /-- The extended transform commutes with shifts. -/
  transformCommShift : (corr.transform newKernel).CommShift ℤ
  /-- The extended transform is exact. -/
  transformTriangulated : (corr.transform newKernel).IsTriangulated
  /-- The extended transform maps the enlarged source span into the enlarged
  target span. -/
  mapsAdjoin : ∀ A : (adjoinObject P E).FullSubcategory,
    adjoinObject Q F ((corr.transform newKernel).obj A.obj)
  /-- The induced equivalence of enlarged components. -/
  enlargedEquiv :
    (adjoinObject P E).FullSubcategory ≌
      (adjoinObject Q F).FullSubcategory
  /-- The enlarged equivalence is induced by the extended transform. -/
  enlargedIso :
    (adjoinObject P E).ι ⋙ corr.transform newKernel ≅
      enlargedEquiv.functor ⋙ (adjoinObject Q F).ι
  /-- On the old component the new transform agrees with the old
  equivalence. -/
  agreesOnBase :
    P.ι ⋙ corr.transform newKernel ≅ base.functor ⋙ Q.ι
  /-- The newly adjoined source object is sent to the newly adjoined target
  object. -/
  objectIso : (corr.transform newKernel).obj E ≅ F
  /-- The remaining left orthogonal is annihilated, allowing the next
  induction step. -/
  annihilates : ∀ A : X, (adjoinObject P E).leftOrthogonal A →
    IsZero ((corr.transform newKernel).obj A)

/-- The restriction of a kernel transform to a one-object enlargement,
provided the transform maps that enlargement to the target enlargement. -/
noncomputable def restrictedTransform
    (P : ObjectProperty X) (Q : ObjectProperty Y) (E : X) (F : Y)
    (corr : Correspondence X Y W) (kernel : W)
    (mapsAdjoin : ∀ A : (adjoinObject P E).FullSubcategory,
      adjoinObject Q F ((corr.transform kernel).obj A.obj)) :
    Functor (adjoinObject P E).FullSubcategory
      (adjoinObject Q F).FullSubcategory :=
  (adjoinObject Q F).lift
    ((adjoinObject P E).ι ⋙ corr.transform kernel) mapsAdjoin

/-- A one-step extension criterion in the form proved in the papers.

The enlarged equivalence is not a field: it follows from full faithfulness
and essential surjectivity of the restricted extended transform.  This is the
categorical implication in the final part of the one-object extension
argument, separated from the geometric/dg construction of `newKernel`. -/
structure OneStepExtensionCriterion
    (P : ObjectProperty X) (Q : ObjectProperty Y) (E : X) (F : Y)
    (base : P.FullSubcategory ≌ Q.FullSubcategory)
    (corr : Correspondence X Y W) (oldKernel : W) where
  /-- The extended Fourier--Mukai kernel. -/
  newKernel : W
  /-- The kernel morphism from the extension to the preceding kernel. -/
  kernelMap : newKernel ⟶ oldKernel
  /-- The extended transform agrees with the old one on the old component. -/
  agreesWithOld :
    P.ι ⋙ corr.transform newKernel ≅ P.ι ⋙ corr.transform oldKernel
  /-- The extended transform commutes with shifts. -/
  transformCommShift : (corr.transform newKernel).CommShift ℤ
  /-- The extended transform is exact. -/
  transformTriangulated : (corr.transform newKernel).IsTriangulated
  /-- The extended transform preserves the enlarged spans. -/
  mapsAdjoin : ∀ A : (adjoinObject P E).FullSubcategory,
    adjoinObject Q F ((corr.transform newKernel).obj A.obj)
  /-- The restricted transform is fully faithful. -/
  restrictedFullyFaithful :
    (restrictedTransform P Q E F corr newKernel mapsAdjoin).FullyFaithful
  /-- The restricted transform is essentially surjective. -/
  restrictedEssSurj :
    (restrictedTransform P Q E F corr newKernel mapsAdjoin).EssSurj
  /-- On the old component the new transform induces the old equivalence. -/
  agreesOnBase :
    P.ι ⋙ corr.transform newKernel ≅ base.functor ⋙ Q.ι
  /-- The newly adjoined object maps to its target. -/
  objectIso : (corr.transform newKernel).obj E ≅ F
  /-- The remaining left orthogonal is annihilated. -/
  annihilates : ∀ A : X, (adjoinObject P E).leftOrthogonal A →
    IsZero ((corr.transform newKernel).obj A)

namespace OneStepExtensionCriterion

variable {P : ObjectProperty X} {Q : ObjectProperty Y} {E : X} {F : Y}
  {base : P.FullSubcategory ≌ Q.FullSubcategory}
  {corr : Correspondence X Y W} {oldKernel : W}
  (A : OneStepExtensionCriterion P Q E F base corr oldKernel)

/-- The equivalence of enlarged spans derived from full faithfulness and
essential surjectivity of the restricted transform. -/
noncomputable def enlargedEquiv :
    (adjoinObject P E).FullSubcategory ≌
      (adjoinObject Q F).FullSubcategory := by
  let G := restrictedTransform P Q E F corr A.newKernel A.mapsAdjoin
  letI : G.Full := A.restrictedFullyFaithful.full
  letI : G.Faithful := A.restrictedFullyFaithful.faithful
  letI : G.EssSurj := A.restrictedEssSurj
  letI : G.IsEquivalence := {}
  exact G.asEquivalence

/-- The derived enlarged equivalence is induced by the extended kernel
transform. -/
noncomputable def enlargedIso :
    (adjoinObject P E).ι ⋙ corr.transform A.newKernel ≅
      A.enlargedEquiv.functor ⋙ (adjoinObject Q F).ι :=
  ((adjoinObject Q F).liftCompιIso
    ((adjoinObject P E).ι ⋙ corr.transform A.newKernel)
    A.mapsAdjoin).symm

/-- Package the criterion as the one-step result consumed by finite
extension induction. -/
noncomputable def toExtensionData :
    OneStepExtensionData P Q E F base corr oldKernel where
  newKernel := A.newKernel
  kernelMap := A.kernelMap
  agreesWithOld := A.agreesWithOld
  transformCommShift := A.transformCommShift
  transformTriangulated := A.transformTriangulated
  mapsAdjoin := A.mapsAdjoin
  enlargedEquiv := A.enlargedEquiv
  enlargedIso := A.enlargedIso
  agreesOnBase := A.agreesOnBase
  objectIso := A.objectIso
  annihilates := A.annihilates

end OneStepExtensionCriterion

namespace OneStepExtensionData

variable {P : ObjectProperty X} {Q : ObjectProperty Y} {E : X} {F : Y}
  {base : P.FullSubcategory ≌ Q.FullSubcategory}
  {corr : Correspondence X Y W} {oldKernel : W}
  (A : OneStepExtensionData P Q E F base corr oldKernel)

/-- The actual restricted functor induced by the new kernel. -/
noncomputable def restrictedFunctor :
    Functor (adjoinObject P E).FullSubcategory
      (adjoinObject Q F).FullSubcategory :=
  restrictedTransform P Q E F corr A.newKernel A.mapsAdjoin

/-- The supplied enlarged equivalence has the restricted transform as its
underlying functor, up to natural isomorphism. -/
noncomputable def restrictedFunctorIso :
    restrictedFunctor A ≅ A.enlargedEquiv.functor :=
  (adjoinObject Q F).fullyFaithfulι.whiskeringRight _ |>.preimageIso
    (((adjoinObject Q F).liftCompιIso
        ((adjoinObject P E).ι ⋙ corr.transform A.newKernel)
        A.mapsAdjoin) ≪≫ A.enlargedIso)

/-- The supplied kernel map has a canonical transform map. This is the
  natural-transformation seam consumed by an eventual dg kernel-cone
  construction; the extension data still supplies the kernel and the map. -/
def transformKernelMap :
    corr.transform A.newKernel ⟶ corr.transform oldKernel :=
  corr.kernelTransform.map A.kernelMap

@[simp]
theorem transformKernelMap_app (E : X) :
    (A.transformKernelMap).app E =
      corr.push.map ((corr.tensor.map A.kernelMap).app (corr.pull.obj E)) :=
  rfl

/-- The old transform also presents the original base equivalence.

The supplied comparison `agreesWithOld` points from the new transform to the
old one, while `agreesOnBase` points from the new transform to the base
equivalence.  Cancelling the former is the restriction statement that is
needed when the kernel-cone stage is fed into the next induction step. -/
def oldAgreesOnBase :
    P.ι ⋙ corr.transform oldKernel ≅ base.functor ⋙ Q.ι :=
  A.agreesWithOld.symm ≪≫ A.agreesOnBase

/-- The restricted transform, followed by the target inclusion, is the
ambient transform restricted to the enlarged source.

This is the canonical comparison supplied by the full-subcategory lift; it
does not use the enlarged equivalence and therefore remains available at the
kernel-cone boundary. -/
def restrictedTransformCompιIso :
    A.restrictedFunctor ⋙ (adjoinObject Q F).ι ≅
      (adjoinObject P E).ι ⋙ corr.transform A.newKernel :=
  (adjoinObject Q F).liftCompιIso
    ((adjoinObject P E).ι ⋙ corr.transform A.newKernel)
    A.mapsAdjoin

/-- The enlarged equivalence with its functor changed to the actual
restricted transform. -/
noncomputable def restrictedEquivalence :
    (adjoinObject P E).FullSubcategory ≌
      (adjoinObject Q F).FullSubcategory :=
  A.enlargedEquiv.changeFunctor A.restrictedFunctorIso.symm

@[simp]
theorem restrictedEquivalence_functor :
    A.restrictedEquivalence.functor = A.restrictedFunctor :=
  rfl

/-- The adjunction between the restricted transform and the inverse of the
enlarged equivalence.  It is derived from the equivalence and the comparison
`restrictedFunctorIso`; no ambient adjoint is being asserted here. -/
noncomputable def restrictedAdjunction :
    A.restrictedFunctor ⊣ A.enlargedEquiv.inverse :=
  A.enlargedEquiv.toAdjunction.ofNatIsoLeft A.restrictedFunctorIso.symm

theorem restrictedFunctor_isEquivalence :
    A.restrictedFunctor.IsEquivalence :=
  A.restrictedEquivalence.isEquivalence_functor

end OneStepExtensionData

/-! ### Kernel-presented adjunctions on one extension stages -/

section OneStepRightAdjunction

variable {P : ObjectProperty X} {Q : ObjectProperty Y} {E : X} {F : Y}
  {base : P.FullSubcategory ≌ Q.FullSubcategory}
  {corr : Correspondence X Y W} {oldKernel : W}
  (A : OneStepExtensionData P Q E F base corr oldKernel)

/-- Data which restricts a kernel-presented ambient right adjoint to the
enlarged one-step stages.

The ambient adjunction and the target-to-source preservation are genuine
geometric inputs.  The comparison between the restricted right adjoint and
the inverse of the enlarged equivalence is deliberately not a field: both are
right adjoint to the same restricted transform, so right-adjoint uniqueness
supplies the canonical comparison. -/
structure RightAdjunctionHypotheses
    {W' : Type u'''} [Category.{v'''} W']
    (corr' : Correspondence Y X W') where
  /-- A kernel-presented right adjoint of the extended transform. -/
  rightAdjoint : RightAdjointKernelData corr corr' A.newKernel
  /-- The right-adjoint transform preserves the target enlarged span. -/
  mapsAdjoin : ∀ B : (adjoinObject Q F).FullSubcategory,
    adjoinObject P E ((corr'.transform rightAdjoint.adjKernel).obj B.obj)

namespace RightAdjunctionHypotheses

variable {W' : Type u'''} [Category.{v'''} W']
  {corr' : Correspondence Y X W'}
  (R : RightAdjunctionHypotheses A corr')

/-- The right adjoint restricted to the enlarged target and source spans. -/
noncomputable def restrictedRightAdjoint :
    Functor (adjoinObject Q F).FullSubcategory
      (adjoinObject P E).FullSubcategory :=
  restrictedTransform Q P F E corr' R.rightAdjoint.adjKernel R.mapsAdjoin

/-- Restrict the ambient kernel-presented adjunction to the two enlarged
stages.  The two comparison isomorphisms are the canonical lift comparisons,
so the construction is exactly `Adjunction.restrictFullyFaithful`. -/
noncomputable def kernelRestrictedAdjunction :
    A.restrictedFunctor ⊣ R.restrictedRightAdjoint :=
  R.rightAdjoint.adj.restrictFullyFaithful
    (adjoinObject P E).fullyFaithfulι
    (adjoinObject Q F).fullyFaithfulι
    A.restrictedTransformCompιIso.symm
    ((adjoinObject P E).liftCompιIso
      ((adjoinObject Q F).ι ⋙ corr'.transform R.rightAdjoint.adjKernel)
      R.mapsAdjoin).symm

/-- The canonical comparison between the restricted kernel-presented right
adjoint and the inverse of the enlarged equivalence.  It is forced by the two
adjunctions with common left adjoint `A.restrictedFunctor`. -/
noncomputable def restrictedInverseIso :
    R.restrictedRightAdjoint ≅ A.enlargedEquiv.inverse :=
  Adjunction.rightAdjointUniq R.kernelRestrictedAdjunction A.restrictedAdjunction

/-- The restricted kernel-presented right adjoint is an equivalence because it
is canonically isomorphic to the inverse of the enlarged equivalence. -/
theorem restrictedRightAdjoint_isEquivalence :
    R.restrictedRightAdjoint.IsEquivalence := by
  exact Functor.isEquivalence_of_iso R.restrictedInverseIso.symm

/-- Express the canonical restricted kernel adjunction with the inverse of the
supplied stage equivalence as its right adjoint. -/
noncomputable def stageAdjunction :
    A.restrictedFunctor ⊣ A.enlargedEquiv.inverse :=
  R.kernelRestrictedAdjunction.ofNatIsoRight R.restrictedInverseIso

end RightAdjunctionHypotheses

end OneStepRightAdjunction

/-- The finite blockwise extension conclusion of Paper I, Theorem 5.1 and
Paper II, Theorem 3.3.

`blockEquiv` and `length_eq` record equality of decomposition type.
`objectIso` uses the same shift for every member of a block, exactly as in
Paper II.  The ambient equivalence is not stored redundantly: a
kernel-presented right adjoint and pointwise invertibility of its unit and
counit are stored, and `toKernelEquivalence` derives it. -/
structure ExceptionalBlockExtensionHypotheses
    {I : Type t} {J : Type t'}
    (B_X : Triangulated.OrthogonalExceptionalBlocks k X I)
    (B_Y : Triangulated.OrthogonalExceptionalBlocks k Y J)
    (corr : Correspondence X Y W) (corr' : Correspondence Y X W')
    (R : ResidualKernelEquivalence B_X B_Y corr) where
  /-- The final extended kernel. -/
  kernel : W
  /-- A kernel-presented right adjoint of the final transform. -/
  rightAdjoint : RightAdjointKernelData corr corr' kernel
  /-- Full faithfulness half of the final equivalence. -/
  unitIsIso : ∀ A, IsIso (rightAdjoint.adj.unit.app A)
  /-- Essential-surjectivity half of the final equivalence. -/
  counitIsIso : ∀ B, IsIso (rightAdjoint.adj.counit.app B)
  /-- The final transform commutes with shifts. -/
  transformCommShift : (corr.transform kernel).CommShift ℤ
  /-- The final transform is exact. -/
  transformTriangulated : (corr.transform kernel).IsTriangulated
  /-- The final transform still restricts to the original residual
  equivalence. -/
  residualIso :
    B_X.residual.ι ⋙ corr.transform kernel ≅
      R.equiv.functor ⋙ B_Y.residual.ι
  /-- Reordering of the exceptional blocks. -/
  blockEquiv : I ≃ J
  /-- Corresponding blocks have equal length. -/
  length_eq : ∀ i, B_X.length i = B_Y.length (blockEquiv i)
  /-- The common shift attached to each source block. -/
  shift : I → ℤ
  /-- Every member of a source block maps to the corresponding member of the
  target block with the common block shift. -/
  objectIso : ∀ (i : I) (j : Fin (B_X.length i)),
    (corr.transform kernel).obj ((B_X.collection i).obj j) ≅
      ((B_Y.collection (blockEquiv i)).obj
        (Fin.cast (length_eq i) j))⟦shift i⟧

namespace ExceptionalBlockExtensionHypotheses

variable {I : Type t} {J : Type t'}
  {B_X : Triangulated.OrthogonalExceptionalBlocks k X I}
  {B_Y : Triangulated.OrthogonalExceptionalBlocks k Y J}
  {corr : Correspondence X Y W} {corr' : Correspondence Y X W'}
  {R : ResidualKernelEquivalence B_X B_Y corr}
  (A : ExceptionalBlockExtensionHypotheses B_X B_Y corr corr' R)

/-- The ambient Fourier--Mukai equivalence, derived from the final adjunction
and its invertible unit and counit. -/
noncomputable def toKernelEquivalence : KernelEquivalence corr := by
  letI (X : X) : IsIso (A.rightAdjoint.adj.unit.app X) := A.unitIsIso X
  letI (Y : Y) : IsIso (A.rightAdjoint.adj.counit.app Y) := A.counitIsIso Y
  exact KernelEquivalence.ofRightAdjointKernel corr corr' A.kernel A.rightAdjoint

@[simp]
theorem toKernelEquivalence_kernel : A.toKernelEquivalence.kernel = A.kernel := rfl

/-- The final kernel transform is an equivalence of the ambient categories. -/
theorem transform_isEquivalence : (corr.transform A.kernel).IsEquivalence := by
  letI (X : X) : IsIso (A.rightAdjoint.adj.unit.app X) := A.unitIsIso X
  letI (Y : Y) : IsIso (A.rightAdjoint.adj.counit.app Y) := A.counitIsIso Y
  exact (A.toKernelEquivalence.equiv.isEquivalence_functor)

/-- The induced ambient equivalence, exposed directly for downstream Torelli
consumers. -/
noncomputable def ambientEquivalence : X ≌ Y :=
  A.toKernelEquivalence.equiv

@[simp]
theorem ambientEquivalence_functor :
    A.ambientEquivalence.functor = corr.transform A.kernel := rfl

end ExceptionalBlockExtensionHypotheses

end Results

end CategoryTheory.Triangulated.FourierMukai
