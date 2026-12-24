/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MITNC-1.1 license, as described in the file LICENSE.md.
-/
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import DerivedAlgGeo.Algebra.Category.ModuleCat.Sheaf.GeneratingSections
import DerivedAlgGeo.Algebra.Category.ModuleCat.Sheaf.Invertible

/-!
# Local generator data transported along functors on slices

Local generator data for `M` on a covering family `X` is transported to local generator data
for `N` on a covering family `Y` of another ringed site, given on each member a colimit
preserving functor `F i` between the slice categories that fixes the structure sheaf and an
identification `(F i).obj (M.over (X i)) ≅ N.over (Y i)`: the generators on `Y i` are
Mathlib's `GeneratingSections.map` along `F i`, pushed along the identification.  Locally free
data is transported to locally free data, with the same index types.

The construction is stated on general ringed sites because its instance is proved by reducing
projections of the structure, and that reduction does not terminate in the default heartbeat
budget once the sites carry scheme-level instances; `Modules/Pullback/LocallyFree.lean`
applies it to pullback on the slices of a scheme.

## Main definitions

* `SheafOfModules.LocalGeneratorsData.transport`: the transported local generator data;
* `SheafOfModules.IsLocallyFreeOfRank`: locally free of a fixed rank `r`, meaning that some
  locally free local frame has `r` generators on every member of its cover.

## Main results

* `SheafOfModules.LocalGeneratorsData.isLocallyFreeData_transport`: locally free data is
  transported to locally free data;
* `SheafOfModules.LocalGeneratorsData.transport_generators_I`: the index types are unchanged;
* `SheafOfModules.IsLocallyFreeOfRank.ofIso`: local freeness of rank `r` is invariant under
  isomorphism;
* `SheafOfModules.isLocallyFreeOfRank_free`: the free sheaf on `I` is locally free of rank
  `Nat.card I`;
* `SheafOfModules.LocalGeneratorsData.bind`: local generator data on the members of a cover of
  the terminal object glue to local generator data on the whole sheaf, with the same index
  types and locally free data staying locally free data;
* `SheafOfModules.IsLocallyFreeOfRank.of_coversTop`: local freeness of rank `r` descends from
  a family of objects covering the terminal object.
-/

open CategoryTheory Limits

namespace SheafOfModules

universe u w w' u₁ v₁ u₂ v₂

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  {C' : Type u₂} [Category.{v₂} C'] {J' : GrothendieckTopology C'} {R' : Sheaf J' RingCat.{u}}
  [∀ X, HasSheafify (J.over X) AddCommGrpCat.{u}]
  [∀ X, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ X, HasSheafify (J'.over X) AddCommGrpCat.{u}]
  [∀ X, (J'.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]

namespace LocalGeneratorsData

variable {M : SheafOfModules.{u} R} {N : SheafOfModules.{u} R'} (q : M.LocalGeneratorsData.{w})
  (Y : q.I → C') (hY : J'.CoversTop Y)
  (F : ∀ i, SheafOfModules.{u} (R.over (q.X i)) ⥤ SheafOfModules.{u} (R'.over (Y i)))
  [∀ i, PreservesColimitsOfSize.{u, u} (F i)]
  (η : ∀ i, unit (R'.over (Y i)) ≅ (F i).obj (unit (R.over (q.X i))))
  (e : ∀ i, (F i).obj (M.over (q.X i)) ≅ N.over (Y i))

/-- Transport local generator data along colimit-preserving functors on slices that fix the
structure sheaf: on `Y i` the generators are `GeneratingSections.map` along `F i`, pushed
along `e i`. -/
noncomputable def transport : N.LocalGeneratorsData.{w} where
  I := q.I
  X := Y
  coversTop := hY
  generators i := ((q.generators i).map (F i) (η i)).ofEpi (e i).hom

/-- Neither `GeneratingSections.map` nor `ofEpi` changes the index type of the generators, so
a fixed-rank atlas is transported with its rank. -/
@[simp]
lemma transport_generators_I (i : q.I) :
    ((q.transport Y hY F η e).generators i).I = (q.generators i).I :=
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- Locally free data is transported to locally free data: `GeneratingSections.map` sends an
isomorphism `π` to an isomorphism, and so does pushing along `e i`. -/
instance isLocallyFreeData_transport [q.IsLocallyFreeData] :
    (q.transport Y hY F η e).IsLocallyFreeData where
  isIso i := by
    change q.I at i
    haveI : IsIso (q.generators i).π := IsLocallyFreeData.isIso i
    haveI : IsIso ((q.generators i).map (F i) (η i)).π := by
      rw [GeneratingSections.map_π_eq]
      exact IsIso.comp_isIso' inferInstance (Functor.map_isIso _ _)
    change IsIso (((q.generators i).map (F i) (η i)).ofEpi (e i).hom).π
    exact GeneratingSections.isIso_ofEpi_π ((q.generators i).map (F i) (η i)) (e i).hom

end LocalGeneratorsData

section Rank

/-- A sheaf of modules is locally free of rank `r` when some local frame is locally free data
whose generating family has `r` indices on every member of its cover. This refines
`IsLocallyFree`, which constrains no index type. -/
def IsLocallyFreeOfRank (M : SheafOfModules.{u} R) (r : ℕ) : Prop :=
  ∃ q : M.LocalGeneratorsData.{u₁}, q.IsLocallyFreeData ∧ ∀ i, Nat.card (q.generators i).I = r

/-- A sheaf locally free of some rank is locally free. -/
theorem IsLocallyFreeOfRank.isLocallyFree {M : SheafOfModules.{u} R} {r : ℕ}
    (h : IsLocallyFreeOfRank M r) : M.IsLocallyFree :=
  ⟨h.choose, h.choose_spec.1⟩

/-- Local freeness of rank `r` is invariant under isomorphism of module sheaves. -/
theorem IsLocallyFreeOfRank.ofIso {M N : SheafOfModules.{u} R} {r : ℕ}
    (h : IsLocallyFreeOfRank M r) (e : M ≅ N) : IsLocallyFreeOfRank N r := by
  obtain ⟨q, hq, hrank⟩ := h
  letI : q.IsLocallyFreeData := hq
  exact ⟨q.ofIso e, inferInstance, hrank⟩

/-- Local freeness of rank `r` is invariant under isomorphism of module sheaves, as an
equivalence. -/
theorem isLocallyFreeOfRank_congr {M N : SheafOfModules.{u} R} (e : M ≅ N) (r : ℕ) :
    IsLocallyFreeOfRank M r ↔ IsLocallyFreeOfRank N r :=
  ⟨fun h ↦ h.ofIso e, fun h ↦ h.ofIso e.symm⟩

end Rank

section Free

variable [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasBinaryProducts C]

/-- The free sheaf of modules on the index type `I` is locally free of rank `Nat.card I`. -/
theorem isLocallyFreeOfRank_free (I : Type u) :
    IsLocallyFreeOfRank (free (R := R) I) (Nat.card I) :=
  ⟨(free.generatingSections I).localGeneratorsData, inferInstance, fun _ ↦ rfl⟩

/-- The free sheaf of modules on `Fin r`, lifted to the universe of the sheaf of rings, is
locally free of rank `r`. -/
theorem isLocallyFreeOfRank_free_ulift_fin (r : ℕ) :
    IsLocallyFreeOfRank (free (R := R) (ULift.{u} (Fin r))) r := by
  simpa using isLocallyFreeOfRank_free (R := R) (ULift.{u} (Fin r))

end Free

section Bind

variable {C₀ : Type u₁} [Category.{u₁} C₀] {J₀ : GrothendieckTopology C₀}
  {R₀ : Sheaf J₀ RingCat.{u}}
  [∀ X, HasSheafify (J₀.over X) AddCommGrpCat.{u}]
  [∀ X, (J₀.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ X Y, HasSheafify ((J₀.over X).over Y) AddCommGrpCat.{u}]
  [∀ X Y, ((J₀.over X).over Y).WEqualsLocallyBijective AddCommGrpCat.{u}]

set_option backward.isDefEq.respectTransparency false in
/-- Local generator data on the restrictions of a sheaf of modules to the members of a cover of
the terminal object glue to local generator data on the sheaf itself: the new cover consists of
the members of the covers of the restrictions, and the new generators are the old ones, moved
along the identification of the iterated slice with the slice. This is `QuasicoherentData.bind`
for generating sections. -/
noncomputable def LocalGeneratorsData.bind (M : SheafOfModules.{u} R₀) {I : Type w}
    (X : I → C₀) (hX : J₀.CoversTop X)
    (D : ∀ i, LocalGeneratorsData.{w'} (M.over (X i))) : M.LocalGeneratorsData.{max w w'} where
  I := (i : I) × (D i).I
  X ij := ((D ij.1).X ij.2).left
  coversTop := hX.over (fun i ↦ (D i).coversTop)
  generators i :=
    letI e := pushforwardPushforwardEquivalence (Over.iteratedSliceEquiv ((D i.1).X i.2))
      (S := (R₀.over _).over _) (R := R₀.over _) (𝟙 _) (𝟙 _)
      (by ext : 2; exact R₀.1.map_id _) (by ext : 2; exact R₀.1.map_id _)
    (((D i.1).generators i.2).map e.inverse (.refl _)).ofEpi
      (e.fullyFaithfulFunctor.preimageIso
      (by exact e.counitIso.app ((M.over (X i.1)).over ((D i.1).X i.2)))).hom

set_option backward.isDefEq.respectTransparency false in
/-- Gluing local generator data keeps the index types of the generators. -/
@[simp]
lemma LocalGeneratorsData.bind_generators_I (M : SheafOfModules.{u} R₀) {I : Type w}
    (X : I → C₀) (hX : J₀.CoversTop X) (D : ∀ i, LocalGeneratorsData.{w'} (M.over (X i)))
    (ij : (i : I) × (D i).I) :
    ((bind M X hX D).generators ij).I = ((D ij.1).generators ij.2).I :=
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- Gluing locally free data gives locally free data: moving generating sections along
equivalences keeps `π` an isomorphism. -/
instance LocalGeneratorsData.isLocallyFreeData_bind (M : SheafOfModules.{u} R₀) {I : Type w}
    (X : I → C₀) (hX : J₀.CoversTop X) (D : ∀ i, LocalGeneratorsData.{w'} (M.over (X i)))
    [∀ i, (D i).IsLocallyFreeData] : (bind M X hX D).IsLocallyFreeData where
  isIso ij := by
    have : IsIso ((D ij.1).generators ij.2).π := IsLocallyFreeData.isIso ij.2
    dsimp only [LocalGeneratorsData.bind]
    exact GeneratingSections.isIso_ofEpi_π _ _

set_option backward.isDefEq.respectTransparency false in
/-- Local freeness of rank `r` descends from the restrictions of a sheaf of modules to the
members of a family of objects covering the terminal object. -/
theorem IsLocallyFreeOfRank.of_coversTop (M : SheafOfModules.{u} R₀) {r : ℕ} {I : Type u₁}
    (X : I → C₀) (hX : J₀.CoversTop X) (h : ∀ i, IsLocallyFreeOfRank (M.over (X i)) r) :
    IsLocallyFreeOfRank M r := by
  choose D hD hrank using h
  have (i : I) : (D i).IsLocallyFreeData := hD i
  refine ⟨LocalGeneratorsData.bind M X hX D, inferInstance, fun ij ↦ ?_⟩
  exact (congrArg Nat.card (LocalGeneratorsData.bind_generators_I M X hX D ij)).trans (hrank _ _)

end Bind

end SheafOfModules
