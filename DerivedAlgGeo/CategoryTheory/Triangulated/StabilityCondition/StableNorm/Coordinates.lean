/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.StableNorm.Norm

/-!
# The three co-ordinates of a stability condition

Fix an object `G` (in practice a split generator), a family `S → C` of marked objects and a map
`ι : Λ →+ V` into a real normed space. The co-ordinates of a stability condition `σ`, measured in
units of the mass of `G`, are

* the normalized masses `p_σ(s) = m_σ(S_s) / m_σ(G)` of the marked objects;
* the normalized charge `W_σ = Z_σ / m_σ(G)` (whose class modulo rotations of `ℂ` is the
  period);
* the normalized stable norm `ν_σ / m_σ(G)` on `V`.

They are determined by the central charge and the masses of all objects
(`normalizedCoordinates_eq_of_Z_eq`): the stable norm is defined by the masses alone. So two
stability conditions with the same charge and the same mass on every object have the same
co-ordinates, for every choice of `G` and of the marked objects.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory.Triangulated.StabilityCondition.WithClassMap

noncomputable section

universe w u u' u'' u'''

variable {C : Type u} [Category.{w} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
variable {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ}
variable {V : Type u''} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {S : Type u'''}

/-- The normalized masses `m_σ(S_s) / m_σ(G)` of the marked objects. -/
def normalizedMasses (σ : StabilityCondition.WithClassMap C v) (G : C) (obj : S → C) : S → ℝ :=
  fun s => (stabilityMass σ (obj s)).toReal / (stabilityMass σ G).toReal

/-- The normalized central charge `Z_σ / m_σ(G)`. -/
def normalizedCharge (σ : StabilityCondition.WithClassMap C v) (G : C) : Λ → ℂ :=
  fun x => σ.Z x / ((stabilityMass σ G).toReal : ℂ)

/-- The normalized stable norm `ν_σ / m_σ(G)` on `V`. -/
def normalizedStableNorm (σ : StabilityCondition.WithClassMap C v) (ι : Λ →+ V) (G : C) :
    V → ℝ :=
  fun u => σ.stableNorm ι u / (stabilityMass σ G).toReal

/-- **The three co-ordinates** of `σ`: normalized masses of the marked objects, normalized
charge and normalized stable norm. -/
def normalizedCoordinates (σ : StabilityCondition.WithClassMap C v) (ι : Λ →+ V) (G : C)
    (obj : S → C) : (S → ℝ) × (Λ → ℂ) × (V → ℝ) :=
  (σ.normalizedMasses G obj, σ.normalizedCharge G, σ.normalizedStableNorm ι G)

omit [IsTriangulated C] [NormedSpace ℝ V] in
/-- **Charges and masses determine the co-ordinates.** Two stability conditions with the same
central charge and the same mass on every object have the same co-ordinates, for every choice of
`G` and of the marked objects. -/
theorem normalizedCoordinates_eq_of_Z_eq {σ τ : StabilityCondition.WithClassMap C v}
    (hZ : σ.Z = τ.Z) (hm : ∀ E : C, stabilityMass σ E = stabilityMass τ E) (ι : Λ →+ V)
    (G : C) (obj : S → C) :
    σ.normalizedCoordinates ι G obj = τ.normalizedCoordinates ι G obj := by
  have h1 : σ.normalizedMasses G obj = τ.normalizedMasses G obj := by
    funext s
    simp only [normalizedMasses, hm]
  have h2 : σ.normalizedCharge G = τ.normalizedCharge G := by
    funext x
    simp only [normalizedCharge, hZ, hm]
  have h3 : σ.normalizedStableNorm ι G = τ.normalizedStableNorm ι G := by
    funext u
    simp only [normalizedStableNorm, stableNorm_congr hm, hm]
  simp only [normalizedCoordinates, h1, h2, h3]

end

end CategoryTheory.Triangulated.StabilityCondition.WithClassMap
