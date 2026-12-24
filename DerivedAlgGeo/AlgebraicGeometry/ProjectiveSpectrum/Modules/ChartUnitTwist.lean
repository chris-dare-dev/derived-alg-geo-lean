/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MITNC-1.1 license, as described in the file LICENSE.md.
-/
import DerivedAlgGeo.AlgebraicGeometry.Modules.Restriction.OpenImmersion
import DerivedAlgGeo.AlgebraicGeometry.ProjectiveSpectrum.Modules.TwistBridge

/-!
# The two charts' multiplications differ by a morphism, not a scalar

Gluing chart sections into a twist compares `fⁿ` and `gⁿ` as multiplications into `O(n)`. They
differ by the function `fⁿ/gⁿ`, which exists only on `D₊(g)`, so the comparison is a statement
about the restriction of `unitToTwist` to that open — and this file proves it.

## Main definitions

* `AlgebraicGeometry.Proj.fracPowSection`: the function `fⁿ / gⁿ` as a section of the structure
  sheaf over an open inside `D₊(g)`.
* `AlgebraicGeometry.Proj.chartOpen`, `AlgebraicGeometry.Proj.chartRestrictFunctor`: the basic open
  `D₊(g)` as an open subscheme, and restriction of module sheaves to it.
* `AlgebraicGeometry.Proj.chartUnitToTwist`: `unitToTwist` restricted to `D₊(g)`.
* `AlgebraicGeometry.Proj.chartFracPowAt`, `AlgebraicGeometry.Proj.chartFracPowSections`:
  `fⁿ / gⁿ` over one open of `D₊(g)`, and as a global section of the unit there.
* `AlgebraicGeometry.Proj.chartFracPowMul`: multiplication by `fⁿ / gⁿ` as an endomorphism of the
  unit on `D₊(g)`.
* `AlgebraicGeometry.Proj.chartTwistBy`: `twistBy` for a module sheaf on `D₊(g)`.
* `AlgebraicGeometry.Proj.chartFracPowOn`: multiplication by `fⁿ / gⁿ`, carried onto `F`.

## Main results

* `AlgebraicGeometry.Proj.chartUnitToTwist_app_one`: the restricted map still sends `1` to
  `aᵐ / 1`.
* `AlgebraicGeometry.Proj.chartUnitToTwist_eq`: over `D₊(g)`, multiplying by `fⁿ` is multiplying by
  `fⁿ / gⁿ` and then by `gⁿ`.
* `AlgebraicGeometry.Proj.chartTwistBy_eq`: the same factorisation on an arbitrary `F` over the
  chart.

## Notation

`X` is local notation for the underlying space `ProjectiveSpectrum.top 𝒜`.

## Implementation notes

### Why the scalar form is unreachable, and this one is not

The statement one first writes is `c • unitToTwist gⁿ = unitToTwist fⁿ`. That needs the scalar to
cross `tensorHom` at the next step, and it cannot: `Linear Γ(X, ⊤) X.PresheafOfModules` does not
synthesize, and supplying it would mean a `Γ`-linear structure on presheaves of modules, linearity
of `toPresheafOfModules` and of `associatedSheaf`, and a `MonoidalLinear` instance. None exists.

So the scalar is carried as a **morphism** instead. `chartFracPowMul` is multiplication by `fⁿ/gⁿ`
as an endomorphism of the unit on `D₊(g)`, and `chartUnitToTwist_eq` is a factorisation through it.
`tensorHom (𝟙 F) −` then only has to be *functorial* (`Scheme.Modules.tensorHom_id_comp`), which it
is, rather than linear, which it is not.

### The open subscheme, not the affine chart

`D₊(g)` is used here as an open subscheme of `Proj 𝒜`, not through `awayι`. The reason is
`Scheme.Opens.ι_image_top`: sections of the subscheme over `⊤` are *definitionally* sections of
`𝒪_Proj` over `D₊(g)`, so `fracPowSection` is already a global function there and no `ΓSpecIso` and
no degree-zero away ring appear anywhere in this file.

### Two separate reasons things are spelled out here

`chartFracPowAt` is named at an explicit result type: written inline the value elaborates at the
`⋙ forget Ab` type of the unit's sections, where the scalar action does not synthesize at all.

`chartUnitToTwist_app_one` is not that technique. It is the analogue of `unitToTwist_app_one` one
level down — a theorem pinning what an otherwise opaque map does, where the opacity comes from
`restrictUnitIso` and the restriction functor both being crossed before anything is applied.
Without it the restricted map asserts nothing and a wrong definition would go unnoticed.

`chartFracPowSections` is built openwise on the `Proj` side rather than by restricting one global
function down from `⊤`. Restricting downward puts its values at points of the *subscheme*, which
then do not compare with `fracPow` at points of `Proj`; built openwise the compatibility is `rfl`
and the comparison is `fracPow_smul_sectionOfMem` unchanged.

### Carrying it up to `F`

`chartTwistBy` is `twistBy` for a module sheaf on `D₊(g)`, and `chartTwistBy_eq` is the same
factorisation there, with the correction now an endomorphism of `F` itself (`chartFracPowOn`).

The correction has to be conjugated by the right unitor rather than left in front. `tensorHom`
lands in `F ⊗ 𝟙`, so `ρ.inv ≫ tensorHom (𝟙 F) −` cannot simply be pulled out of a composite;
`chartFracPowOn` is `ρ.inv ≫ tensorHom (𝟙 F) − ≫ ρ.hom`, and the two unitors cancel against each
other in the middle of the proof. Nothing else is needed beyond `tensorHom_id_comp`.

### Scope

The factorisation, on the unit and on an arbitrary `F` over the chart. Two things are **not** here:
identifying `chartFracPowOn` with multiplication by the section `fⁿ/gⁿ` on `F` (which needs the
right unitor's action on sections), and comparing `chartTwistBy (F.restrict ι)` with the
restriction of `twistBy F` (which needs restriction to commute with the tensor product). Gluing
the charts is not here either.

## References

`AlgebraicGeometry.Scheme.Modules.tensorHom_id_comp`,
`AlgebraicGeometry.Scheme.Modules.restrict_smul_eq` and Mathlib's
`SheafOfModules.unitHomEquiv`.

## Tags

projective spectrum, twisting sheaf, open subscheme, tensor product
-/

noncomputable section

open CategoryTheory Opposite SetLike TopCat TopologicalSpace

namespace AlgebraicGeometry.Proj

universe u

variable {A σA : Type u} [CommRing A] [SetLike σA A] [AddSubgroupClass σA A]
variable (𝒜 : ℕ → σA) [GradedRing 𝒜]

local notation3 "X" => ProjectiveSpectrum.top 𝒜

/-- **The function `fⁿ / gⁿ`, as a section of the structure sheaf over an open inside `D₊(g)`.**

`fracSection` at `a = fⁿ`, `b = gⁿ`, defined from it rather than as a second copy of the same
construction. -/
def fracPowSection {f g : A} (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1) (n : ℕ)
    {U : Opens X} (hU : U ≤ ProjectiveSpectrum.basicOpen 𝒜 g) :
    (ProjectiveSpectrum.Proj.structureSheaf 𝒜).1.obj (op U) :=
  fracSection 𝒜 (pow_mem_deg 𝒜 hf n) (pow_mem_deg 𝒜 hg n)
    (hU.trans (basicOpen_le_basicOpen_pow 𝒜 g n))

section Chart

variable {f g : A} (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1) (n : ℕ)

/-- **The basic open `D₊(g)`, as an open subscheme of `Proj 𝒜`.** -/
abbrev chartOpen : (Proj 𝒜).Opens := ProjectiveSpectrum.basicOpen 𝒜 g

/-- Restriction of module sheaves from `Proj 𝒜` to the open subscheme `D₊(g)`. -/
abbrev chartRestrictFunctor :
    (Proj 𝒜).Modules ⥤ (↑(chartOpen 𝒜 (g := g)) : Scheme).Modules :=
  Scheme.Modules.restrictFunctor (chartOpen 𝒜 (g := g)).ι

/-- **`unitToTwist`, restricted to `D₊(g)` and read as a map out of that subscheme's unit.** -/
def chartUnitToTwist (m : ℕ) {a : A} (ha : a ∈ 𝒜 m) :
    SheafOfModules.unit (↑(chartOpen 𝒜 (g := g)) : Scheme).ringCatSheaf ⟶
      (chartRestrictFunctor 𝒜 (g := g)).obj
        (show (Proj 𝒜).Modules from sheafTwist 𝒜 𝒜 (m : ℤ)) :=
  (Scheme.Modules.restrictUnitIso (chartOpen 𝒜 (g := g)).ι).inv ≫
    (chartRestrictFunctor 𝒜 (g := g)).map (unitToTwist 𝒜 𝒜 m ha)

/-- Every open of the subscheme `D₊(g)` has image inside `D₊(g)`. -/
theorem chartOpen_image_le (U : (↑(chartOpen 𝒜 (g := g)) : Scheme).Opens) :
    ((chartOpen 𝒜 (g := g)).ι ''ᵁ U) ≤ ProjectiveSpectrum.basicOpen 𝒜 g :=
  le_trans (Scheme.Hom.image_mono _ le_top)
    (le_of_eq (chartOpen 𝒜 (g := g)).ι_image_top)

/-- `fⁿ/gⁿ` over one open of `D₊(g)`, named at the subscheme's own section type.

Written inline the value elaborates at the `⋙ forget Ab` type of the unit's sections, where the
scalar action does not synthesize. -/
def chartFracPowAt (U : (↑(chartOpen 𝒜 (g := g)) : Scheme).Opensᵒᵖ) :
    Γ((↑(chartOpen 𝒜 (g := g)) : Scheme), U.unop) :=
  fracPowSection 𝒜 hf hg n (chartOpen_image_le 𝒜 U.unop)

/-- **`fⁿ/gⁿ` as a global section of the unit sheaf on `D₊(g)`.**

Built openwise on the `Proj` side; the compatibility is then `rfl`. -/
def chartFracPowSections :
    (SheafOfModules.unit (↑(chartOpen 𝒜 (g := g)) : Scheme).ringCatSheaf).sections :=
  PresheafOfModules.sectionsMk (fun U => chartFracPowAt 𝒜 hf hg n U) (fun _ _ _ => rfl)

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- **What the restricted map does to `1`: it is still `aᵐ / 1`.**

`unitToTwist_app_one`'s role, one level down. Both `restrictUnitIso` and the restriction functor
are crossed before anything is applied, so without this the restricted map asserts nothing. -/
theorem chartUnitToTwist_app_one (m : ℕ) {a : A} (ha : a ∈ 𝒜 m)
    (U : (↑(chartOpen 𝒜 (g := g)) : Scheme).Opensᵒᵖ) :
    ((chartUnitToTwist 𝒜 (g := g) m ha).val.app U).hom
        (1 : Γ((↑(chartOpen 𝒜 (g := g)) : Scheme), U.unop))
      = sectionOfMem 𝒜 𝒜 ((chartOpen 𝒜 (g := g)).ι ''ᵁ U.unop) m ha := by
  simp only [chartUnitToTwist, SheafOfModules.comp_val, PresheafOfModules.comp_app,
    ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply]
  have h1 : ((Scheme.Modules.restrictUnitIso (chartOpen 𝒜 (g := g)).ι).inv.val.app U).hom
      (1 : Γ((↑(chartOpen 𝒜 (g := g)) : Scheme), U.unop))
      = (1 : Γ(Proj 𝒜, (chartOpen 𝒜 (g := g)).ι ''ᵁ U.unop)) :=
    map_one (Scheme.Hom.appIso (chartOpen 𝒜 (g := g)).ι U.unop).inv.hom
  rw [h1]
  exact unitToTwist_app_one 𝒜 𝒜 m ha _

/-- **Multiplication by `fⁿ/gⁿ`, as an endomorphism of the unit on `D₊(g)`.**

A morphism, not a scalar — which is the whole point: a scalar cannot cross `tensorHom`, and a
morphism can. -/
def chartFracPowMul :
    SheafOfModules.unit (↑(chartOpen 𝒜 (g := g)) : Scheme).ringCatSheaf ⟶
      SheafOfModules.unit (↑(chartOpen 𝒜 (g := g)) : Scheme).ringCatSheaf :=
  (SheafOfModules.unitHomEquiv _).symm (chartFracPowSections 𝒜 hf hg n)

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- **Over `D₊(g)`, multiplying by `fⁿ` is multiplying by `fⁿ/gⁿ` and then by `gⁿ`.**

The comparison the gluing needs between two charts, with the correction carried as a morphism out
of the unit rather than as a scalar. Applying `tensorHom (𝟙 F) −` to it — which preserves
composition by `Scheme.Modules.tensorHom_id_comp` — is what carries it to `F(n)`.

The proof is the pointwise identity `fracPow_smul_sectionOfMem` read through `unitHomEquiv`, plus
one change of shape: `Scheme.Modules.restrict_smul_eq` moves the equation from the restricted
scalar action to the `Proj` one, which is where that pointwise lemma lives. That lemma is `rfl` —
the two actions *are* definitionally equal — so this is bookkeeping, not a defeq barrier. It is
instantiated as a `have` rather than rewritten with, because the goal at that point carries
`show`-ascription residue that `rw` will not match against. -/
theorem chartUnitToTwist_eq :
    chartUnitToTwist 𝒜 (g := g) n (pow_mem_deg 𝒜 hf n)
      = chartFracPowMul 𝒜 hf hg n ≫ chartUnitToTwist 𝒜 (g := g) n (pow_mem_deg 𝒜 hg n) := by
  rw [chartFracPowMul, SheafOfModules.unitHomEquiv_symm_comp, Equiv.eq_symm_apply]
  ext U
  rw [SheafOfModules.unitHomEquiv_apply_coe]
  show ((chartUnitToTwist 𝒜 (g := g) n (pow_mem_deg 𝒜 hf n)).val.app U).hom
      (1 : Γ((↑(chartOpen 𝒜 (g := g)) : Scheme), U.unop))
    = ((chartUnitToTwist 𝒜 (g := g) n (pow_mem_deg 𝒜 hg n)).val.app U).hom
      (show Γ((↑(chartOpen 𝒜 (g := g)) : Scheme), U.unop) from
        (chartFracPowSections 𝒜 hf hg n).val U)
  have hone : (show Γ((↑(chartOpen 𝒜 (g := g)) : Scheme), U.unop) from
        (chartFracPowSections 𝒜 hf hg n).val U)
      = (show Γ((↑(chartOpen 𝒜 (g := g)) : Scheme), U.unop) from
        (chartFracPowSections 𝒜 hf hg n).val U) •
        (1 : Γ((↑(chartOpen 𝒜 (g := g)) : Scheme), U.unop)) := by
    simp
  have hlin : ((chartUnitToTwist 𝒜 (g := g) n (pow_mem_deg 𝒜 hg n)).val.app U).hom
      ((show Γ((↑(chartOpen 𝒜 (g := g)) : Scheme), U.unop) from
          (chartFracPowSections 𝒜 hf hg n).val U) •
        (1 : Γ((↑(chartOpen 𝒜 (g := g)) : Scheme), U.unop)))
      = (show Γ((↑(chartOpen 𝒜 (g := g)) : Scheme), U.unop) from
          (chartFracPowSections 𝒜 hf hg n).val U) •
        ((chartUnitToTwist 𝒜 (g := g) n (pow_mem_deg 𝒜 hg n)).val.app U).hom
          (1 : Γ((↑(chartOpen 𝒜 (g := g)) : Scheme), U.unop)) :=
    LinearMap.map_smul _ _ _
  rw [hone, hlin, chartUnitToTwist_app_one, chartUnitToTwist_app_one]
  have hbridge := Scheme.Modules.restrict_smul_eq (chartOpen 𝒜 (g := g)).ι
    (show (Proj 𝒜).Modules from sheafTwist 𝒜 𝒜 (n : ℤ)) U.unop
    (chartFracPowAt 𝒜 hf hg n U)
    (sectionOfMem 𝒜 𝒜 ((chartOpen 𝒜 (g := g)).ι ''ᵁ U.unop) n (pow_mem_deg 𝒜 hg n))
  rw [Scheme.Opens.ι_appIso] at hbridge
  refine (hbridge.trans ?_).symm
  apply section_ext
  funext x
  exact fracPow_smul_sectionOfMem 𝒜 hf hg n (chartOpen_image_le 𝒜 (g := g) U.unop) x

/-- **`twistBy`, for a module sheaf on the open subscheme `D₊(g)`.**

The same shape as `twistBy`: tensor the map out of the unit with `F` and read it through the right
unitor. `F` is arbitrary — nothing here asks it to come from `Proj 𝒜`. -/
def chartTwistBy (F : (↑(chartOpen 𝒜 (g := g)) : Scheme).Modules) (m : ℕ) {a : A}
    (ha : a ∈ 𝒜 m) :
    F ⟶ Scheme.Modules.tensorObj F
      ((chartRestrictFunctor 𝒜 (g := g)).obj
        (show (Proj 𝒜).Modules from sheafTwist 𝒜 𝒜 (m : ℤ))) :=
  (Scheme.Modules.tensorUnitRightIso F).inv ≫
    Scheme.Modules.tensorHom (𝟙 F) (chartUnitToTwist 𝒜 (g := g) m ha)

/-- **Multiplication by `fⁿ/gⁿ`, carried from the unit onto `F` itself.**

Conjugated by the right unitor rather than left in front of the tensor. `tensorHom (𝟙 F) −` lands
in `F ⊗ 𝟙`, so it cannot be pulled out of `chartTwistBy`'s composite as it stands; conjugating puts
it back on `F`, and the two unitors then cancel against `chartTwistBy`'s own in
`chartTwistBy_eq`. -/
def chartFracPowOn (F : (↑(chartOpen 𝒜 (g := g)) : Scheme).Modules) : F ⟶ F :=
  (Scheme.Modules.tensorUnitRightIso F).inv ≫
    Scheme.Modules.tensorHom (𝟙 F) (chartFracPowMul 𝒜 hf hg n) ≫
    (Scheme.Modules.tensorUnitRightIso F).hom

/-- **The same factorisation, on an arbitrary `F` over the chart: `·fⁿ = ·(fⁿ/gⁿ)` then `·gⁿ`.**

`chartUnitToTwist_eq` tensored with `F`. The only input beyond it is that `tensorHom (𝟙 F) −`
preserves composition (`Scheme.Modules.tensorHom_id_comp`) — never that it is linear, which it is
not. This is the whole payoff of carrying the correction as a morphism.

The last step is `congrArg` rather than `rw`. The pattern is syntactically present in the goal, but
the goal mentions `(↑(chartOpen 𝒜)).ringCatSheaf` and so is not type-correct under the `instances`
transparency level, which is enough to stop `rw` and `simp only` matching inside it. `congrArg`
works by defeq and is unaffected. -/
theorem chartTwistBy_eq (F : (↑(chartOpen 𝒜 (g := g)) : Scheme).Modules) :
    chartTwistBy 𝒜 (g := g) F n (pow_mem_deg 𝒜 hf n)
      = chartFracPowOn 𝒜 hf hg n F ≫ chartTwistBy 𝒜 (g := g) F n (pow_mem_deg 𝒜 hg n) := by
  simp only [chartTwistBy, chartFracPowOn, chartUnitToTwist_eq 𝒜 hf hg n,
    Category.assoc, Iso.hom_inv_id_assoc]
  exact congrArg (fun φ => (Scheme.Modules.tensorUnitRightIso F).inv ≫ φ)
    (Scheme.Modules.tensorHom_id_comp F (chartFracPowMul 𝒜 hf hg n)
      (chartUnitToTwist 𝒜 (g := g) n (pow_mem_deg 𝒜 hg n)))

end Chart

end AlgebraicGeometry.Proj
