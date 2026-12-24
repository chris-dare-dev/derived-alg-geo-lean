/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MITNC-1.1 license, as described in the file LICENSE.md.
-/
import DerivedAlgGeo.CategoryTheory.Preadditive.Biproducts
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Mass.Subadditivity.Triangle.MassAdditivity

/-!
# Mass is additive on direct sums

The mass of `E ⊞ F` is the sum of the masses of `E` and `F` (`stabilityMass_toReal_biprod`), and
the mass of a finite biproduct is the sum of the masses of its summands
(`stabilityMass_toReal_biproduct`).

The proof peels the highest HN factors. If `A` is the first HN factor of `E`, of phase `φ`, and
the phases of `F` are below `φ`, then `A → E ⊞ F → E' ⊞ F` (with `E'` the rest of `E`) is
distinguished and cut at a phase just below `φ`, so mass splits along it exactly. If `F` also
has first factor `B` of phase `φ`, then `A ⊞ B → E ⊞ F → E' ⊞ F'` is cut in the same way, and
`A ⊞ B` is semistable of phase `φ` with charge `Z(A) + Z(B)` on one ray. The direct sum of two
distinguished triangles is distinguished as the product of the two
(`exists_distinguished_biprod`).
-/

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped ENNReal ZeroObject

namespace CategoryTheory.Triangulated

noncomputable section

universe w u u'

variable {C : Type u} [Category.{w} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [IsTriangulated C]
variable {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ}

omit [IsTriangulated C] in
/-- The product of a pair of objects is their biproduct. -/
def piWalkingPairIsoBiprod (F : WalkingPair → C) :
    ∏ᶜ F ≅ F WalkingPair.left ⊞ F WalkingPair.right :=
  let α := diagramIsoPair (Discrete.functor F)
  let c : Fan F := Fan.mk (∏ᶜ F) (Pi.π F)
  let d := (Cone.postcompose α.hom).obj c
  have hMid : IsLimit d :=
    (IsLimit.equivOfNatIsoOfIso α c d (Iso.refl d)).toFun (productIsProduct F)
  IsLimit.conePointUniqueUpToIso hMid (BinaryBiproduct.isLimit _ _)

omit [IsTriangulated C] in
/-- Two distinguished triangles have a distinguished direct sum. -/
theorem exists_distinguished_biprod (T₁ T₂ : Triangle C) (h₁ : T₁ ∈ distTriang C)
    (h₂ : T₂ ∈ distTriang C) :
    ∃ U ∈ distTriang C, Nonempty (U.obj₁ ≅ T₁.obj₁ ⊞ T₂.obj₁) ∧
      Nonempty (U.obj₂ ≅ T₁.obj₂ ⊞ T₂.obj₂) ∧ Nonempty (U.obj₃ ≅ T₁.obj₃ ⊞ T₂.obj₃) := by
  let T : WalkingPair → Triangle C := fun j => j.casesOn T₁ T₂
  have hT : ∀ j, T j ∈ distTriang C := by
    intro j
    cases j with
    | left => exact h₁
    | right => exact h₂
  exact ⟨productTriangle T, productTriangle_distinguished T hT,
    ⟨piWalkingPairIsoBiprod fun j => (T j).obj₁⟩,
    ⟨piWalkingPairIsoBiprod fun j => (T j).obj₂⟩,
    ⟨piWalkingPairIsoBiprod fun j => (T j).obj₃⟩⟩

theorem stabilityMass_toReal_biprod_of_isZero_left (σ : StabilityCondition.WithClassMap C v)
    {E : C} (F : C) (hE : IsZero E) :
    (stabilityMass σ (E ⊞ F)).toReal = (stabilityMass σ E).toReal + (stabilityMass σ F).toReal := by
  have hT := binaryBiproductTriangle_distinguished E F
  have : IsIso (biprod.snd : E ⊞ F ⟶ F) := (Triangle.isZero₁_iff_isIso₂ _ hT).mp hE
  rw [stabilityMass_congr σ (asIso (biprod.snd : E ⊞ F ⟶ F)),
    (stabilityMass_eq_zero_iff σ E).2 hE]
  simp

theorem stabilityMass_toReal_biprod_of_isZero_right (σ : StabilityCondition.WithClassMap C v)
    (E : C) {F : C} (hF : IsZero F) :
    (stabilityMass σ (E ⊞ F)).toReal = (stabilityMass σ E).toReal + (stabilityMass σ F).toReal := by
  have hT := binaryBiproductTriangle_distinguished E F
  have : IsIso (biprod.inl : E ⟶ E ⊞ F) := (Triangle.isZero₃_iff_isIso₁ _ hT).mp hF
  rw [← stabilityMass_congr σ (asIso (biprod.inl : E ⟶ E ⊞ F)),
    (stabilityMass_eq_zero_iff σ F).2 hF]
  simp

theorem isZero_of_hn_n_eq_zero (σ : StabilityCondition.WithClassMap C v) {E : C}
    (F : HNFiltration C σ.slicing.P E) (hn : F.n = 0) : IsZero E := by
  have h := stabilityMass_toReal_eq_sum σ F
  have h0 : (stabilityMass σ E).toReal = 0 := by
    rw [h]
    exact Finset.sum_eq_zero fun i _ => absurd i.isLt (by omega)
  exact (stabilityMass_eq_zero_iff σ E).1
    ((ENNReal.toReal_eq_zero_iff _).1 h0 |>.resolve_right (stabilityMass_ne_top σ E))

/-- Mass splits across two cut triangles at once: if `X₁ → E → Y₁` and `X₂ → F → Y₂` are
distinguished with the `X`s strictly above `t` and the `Y`s at most `t`, then the mass of
`E ⊞ F` is that of `X₁ ⊞ X₂` plus that of `Y₁ ⊞ Y₂`. -/
theorem stabilityMass_toReal_biprod_eq_of_cut (σ : StabilityCondition.WithClassMap C v)
    (T₁ T₂ : Triangle C) (h₁ : T₁ ∈ distTriang C) (h₂ : T₂ ∈ distTriang C) (t : ℝ)
    (hX₁ : σ.slicing.gtProp C t T₁.obj₁) (hX₂ : σ.slicing.gtProp C t T₂.obj₁)
    (hY₁ : σ.slicing.leProp C t T₁.obj₃) (hY₂ : σ.slicing.leProp C t T₂.obj₃) :
    (stabilityMass σ (T₁.obj₂ ⊞ T₂.obj₂)).toReal =
      (stabilityMass σ (T₁.obj₁ ⊞ T₂.obj₁)).toReal +
        (stabilityMass σ (T₁.obj₃ ⊞ T₂.obj₃)).toReal := by
  obtain ⟨U, hU, ⟨e₁⟩, ⟨e₂⟩, ⟨e₃⟩⟩ := exists_distinguished_biprod T₁ T₂ h₁ h₂
  have hgt : σ.slicing.gtProp C t U.obj₁ :=
    (σ.slicing.gtProp C t).prop_of_iso e₁.symm
      (σ.slicing.gtProp_of_triangle C t hX₁ hX₂ (binaryBiproductTriangle_distinguished _ _))
  have hle : σ.slicing.leProp C t U.obj₃ :=
    (σ.slicing.leProp C t).prop_of_iso e₃.symm
      (σ.slicing.leProp_of_triangle C t hY₁ hY₂ (binaryBiproductTriangle_distinguished _ _))
  have := stabilityMass_toReal_triangle_eq_add_of_gtProp_leProp σ U.mor₁ U.mor₂ U.mor₃ hU t
    hgt hle
  rwa [stabilityMass_congr σ e₁, stabilityMass_congr σ e₂, stabilityMass_congr σ e₃] at this

/-- **Mass is additive on direct sums.** -/
theorem stabilityMass_toReal_biprod (σ : StabilityCondition.WithClassMap C v) (E F : C) :
    (stabilityMass σ (E ⊞ F)).toReal = (stabilityMass σ E).toReal + (stabilityMass σ F).toReal := by
  suffices H : ∀ m : ℕ, ∀ {E F : C} (FE : HNFiltration C σ.slicing.P E)
      (FF : HNFiltration C σ.slicing.P F), FE.n + FF.n ≤ m →
      (stabilityMass σ (E ⊞ F)).toReal =
        (stabilityMass σ E).toReal + (stabilityMass σ F).toReal by
    obtain ⟨FE⟩ := σ.slicing.hn_exists E
    obtain ⟨FF⟩ := σ.slicing.hn_exists F
    exact H _ FE FF le_rfl
  -- an object whose HN phases are all below `φ` lies below some cut `s < φ`
  have hcut : ∀ {Y : C} (G : HNFiltration C σ.slicing.P Y) (φ : ℝ), (∀ j, G.φ j < φ) →
      ∃ s < φ, σ.slicing.leProp C s Y := by
    intro Y G φ hG
    by_cases hn : 0 < G.n
    · exact ⟨G.φ ⟨0, hn⟩, hG _, σ.slicing.leProp_of_hn C G _
        (fun i => G.hφ.antitone (Fin.mk_le_mk.mpr (Nat.zero_le i.val))) hn⟩
    · exact ⟨φ - 1, by linarith,
        σ.slicing.leProp_of_isZero C (isZero_of_hn_n_eq_zero σ G (by omega)) _⟩
  -- the tail of an HN filtration lies strictly below its first phase
  have htail : ∀ {Y Y' : C} (G : HNFiltration C σ.slicing.P Y)
      (G' : HNFiltration C σ.slicing.P Y') (hn : 0 < G.n),
      (∀ j : Fin G'.n, ∃ i : Fin G.n, i.val = j.val + 1 ∧ G'.φ j = G.φ i) →
      ∀ j, G'.φ j < G.φ ⟨0, hn⟩ := by
    intro Y Y' G G' hn h j
    obtain ⟨i, hi, hφ⟩ := h j
    rw [hφ]
    exact G.hφ (Fin.mk_lt_mk.mpr (by omega) : (⟨0, hn⟩ : Fin G.n) < i)
  intro m
  induction m with
  | zero =>
    intro E F FE FF h
    exact stabilityMass_toReal_biprod_of_isZero_left σ F (isZero_of_hn_n_eq_zero σ FE (by omega))
  | succ m ih =>
    have step : ∀ {E F : C} (FE : HNFiltration C σ.slicing.P E)
        (FF : HNFiltration C σ.slicing.P F) (hE : 0 < FE.n) (hF : 0 < FF.n),
        FE.n + FF.n ≤ m + 1 → FF.φ ⟨0, hF⟩ ≤ FE.φ ⟨0, hE⟩ →
        (stabilityMass σ (E ⊞ F)).toReal =
          (stabilityMass σ E).toReal + (stabilityMass σ F).toReal := by
      intro E F FE FF hE hF hn hle
      obtain ⟨E', GE, f, g, h, hT, hmE, hGn, hGφ⟩ := HNFiltration.exists_headTail_mass σ FE hE
      have hA : σ.slicing.P (FE.φ ⟨0, hE⟩) (FE.factor ⟨0, hE⟩) := FE.semistable ⟨0, hE⟩
      have hmA := stabilityMass_toReal_eq_norm_charge σ hA
      obtain ⟨s, hs, hsE'⟩ := hcut GE _ (htail FE GE hE hGφ)
      rcases hle.lt_or_eq with hlt | heq
      · let t := max s (FF.φ ⟨0, hF⟩)
        have hFt : σ.slicing.leProp C t F := σ.slicing.leProp_of_hn C FF t
          (fun i => (FF.hφ.antitone (Fin.mk_le_mk.mpr (Nat.zero_le i.val))).trans
            (le_max_right _ _)) hF
        have key := stabilityMass_toReal_biprod_eq_of_cut σ (Triangle.mk f g h)
          (Triangle.mk (0 : (0 : C) ⟶ F) (𝟙 F) 0) hT (contractible_distinguished₁ F) t
          (σ.slicing.gtProp_of_semistable C hA (max_lt hs hlt))
          (σ.slicing.gtProp_of_isZero C (isZero_zero C) t)
          (σ.slicing.leProp_mono C (le_max_left _ _) _ hsE') hFt
        change (stabilityMass σ (E ⊞ F)).toReal =
          (stabilityMass σ (FE.factor ⟨0, hE⟩ ⊞ (0 : C))).toReal +
            (stabilityMass σ (E' ⊞ F)).toReal at key
        rw [stabilityMass_toReal_biprod_of_isZero_right σ _ (isZero_zero C),
          ih GE FF (by omega)] at key
        rw [(stabilityMass_eq_zero_iff σ (0 : C)).2 (isZero_zero C)] at key
        simp only [ENNReal.toReal_zero, add_zero] at key
        rw [key, hmE, hmA]
        ring
      · obtain ⟨F', GF, f', g', h', hT', hmF, hGFn, hGFφ⟩ :=
          HNFiltration.exists_headTail_mass σ FF hF
        have hB : σ.slicing.P (FE.φ ⟨0, hE⟩) (FF.factor ⟨0, hF⟩) :=
          heq ▸ FF.semistable ⟨0, hF⟩
        have hmB := stabilityMass_toReal_eq_norm_charge σ hB
        obtain ⟨s', hs', hsF'⟩ := hcut GF _ (heq ▸ htail FF GF hF hGFφ)
        let t := max s s'
        have key := stabilityMass_toReal_biprod_eq_of_cut σ (Triangle.mk f g h)
          (Triangle.mk f' g' h') hT hT' t
          (σ.slicing.gtProp_of_semistable C hA (max_lt hs hs'))
          (σ.slicing.gtProp_of_semistable C hB (max_lt hs hs'))
          (σ.slicing.leProp_mono C (le_max_left _ _) _ hsE')
          (σ.slicing.leProp_mono C (le_max_right _ _) _ hsF')
        change (stabilityMass σ (E ⊞ F)).toReal =
          (stabilityMass σ (FE.factor ⟨0, hE⟩ ⊞ FF.factor ⟨0, hF⟩)).toReal +
            (stabilityMass σ (E' ⊞ F')).toReal at key
        have hAB : (stabilityMass σ (FE.factor ⟨0, hE⟩ ⊞ FF.factor ⟨0, hF⟩)).toReal =
            (stabilityMass σ (FE.factor ⟨0, hE⟩)).toReal +
              (stabilityMass σ (FF.factor ⟨0, hF⟩)).toReal :=
          stabilityMass_toReal_triangle_eq_add_of_same_phase σ
            (binaryBiproductTriangle _ _) (binaryBiproductTriangle_distinguished _ _) _ hA hB
        rw [hAB, ih GE GF (by omega), hmA, hmB] at key
        rw [key, hmE, hmF]
        ring
    intro E F FE FF hn
    by_cases hE0 : FE.n = 0
    · exact stabilityMass_toReal_biprod_of_isZero_left σ F (isZero_of_hn_n_eq_zero σ FE hE0)
    by_cases hF0 : FF.n = 0
    · exact stabilityMass_toReal_biprod_of_isZero_right σ E (isZero_of_hn_n_eq_zero σ FF hF0)
    rcases le_total (FF.φ ⟨0, by omega⟩) (FE.φ ⟨0, by omega⟩) with hle | hle
    · exact step FE FF _ _ hn hle
    · rw [stabilityMass_congr σ (biprod.braiding E F), step FF FE _ _ (by omega) hle]
      ring


/-- **Mass is additive on finite biproducts indexed by `Fin n`.** -/
theorem stabilityMass_toReal_biproduct_fin (σ : StabilityCondition.WithClassMap C v) :
    ∀ {n : ℕ} (f : Fin n → C),
      (stabilityMass σ (⨁ f)).toReal = ∑ i, (stabilityMass σ (f i)).toReal
  | 0, f => by
    rw [(stabilityMass_eq_zero_iff σ _).2 (isZero_biproduct_fin_zero f)]
    simp
  | n + 1, f => by
    rw [stabilityMass_congr σ (biproductFinSuccIso f), stabilityMass_toReal_biprod,
      stabilityMass_toReal_biproduct_fin σ, Fin.sum_univ_succ]

/-- **Mass is additive on finite biproducts.** -/
theorem stabilityMass_toReal_biproduct (σ : StabilityCondition.WithClassMap C v) {J : Type}
    [Fintype J] (f : J → C) :
    (stabilityMass σ (⨁ f)).toReal = ∑ j, (stabilityMass σ (f j)).toReal := by
  let e := Fintype.equivFin J
  rw [stabilityMass_congr σ (biproduct.whiskerEquiv e.symm fun _ => Iso.refl _).symm,
    stabilityMass_toReal_biproduct_fin σ]
  exact Equiv.sum_comp e.symm (fun j => (stabilityMass σ (f j)).toReal)

end

end CategoryTheory.Triangulated
