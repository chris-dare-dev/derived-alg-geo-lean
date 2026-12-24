/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MITNC-1.1 license, as described in the file LICENSE.md.
-/
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.CentralCharge.Exponential.Kernel
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.CentralCharge.Numerical.SurfaceFamily
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.CentralCharge.Numerical.Threefold

/-!
# The surface and threefold charges are one kernel

`CentralCharge/Exponential/Kernel.lean` states the exponential charge once,
indexed by truncation degree. This file proves that the surface charge of
`CentralCharge/Numerical/SurfaceFamily.lean` and the Bayer--Macrì--Toda charge
of `CentralCharge/Numerical/Threefold.lean` are that kernel at `m = 2` and
`m = 3`, so neither is an independent root.

## Main definitions

* `surfaceVec` — the additive equivalence between the surface tuple carrier
  `NumClass` and the compressed degree vectors `Exp.HDeg 2`.

## Main results

* `stCharge_eq_exp` — the surface charge is the kernel at `m = 2`,
  `w = s + tI`.
* `threefold_charge_eq_exp` — the Bayer--Macrì--Toda charge is the same kernel
  at `m = 3`, `w = β + αI`.
* `stChargeFamily_eq`, `threefold_chargeFamily_eq` — the two family-level
  statements, which is the form a consumer needs: each of the two
  `ChargeFamily` values is a `reindex` of `Exp.chargeFamily` along its chart,
  pulled back along the coordinate identification.

## Implementation notes

### The comparison is downstream of the kernel

The kernel imports `CentralCharge/Family.lean` and Mathlib and nothing else, so
it imports no leaf; this file may import both leaves because it is the
comparison and not the root. Putting the comparisons in the kernel would make
the root depend on the things it parents.

### The coordinate identifications are equivalences, not projections

`surfaceVec` and `threefoldVec` are `≃+`, not one-way maps. The compressed
degree vectors and the tuple carriers hold the same data in the same order, so
nothing is lost passing between them, and stating them as equivalences is what
lets wall theory be pushed in either direction. This is in contrast to the
divisorial charge of `CentralCharge/Exponential/Divisorial.lean`, where the
`H`-compression genuinely loses information once the Picard rank exceeds one.

### What this does not claim

That the two families have the same walls, or that either is a stability
condition. A charge is one datum of a stability condition; the heart, the
slicing and the support property are elsewhere and are untouched.

## References

The kernel `Exp.charge` and `Exp.chargeFamily` of
`CentralCharge/Exponential/Kernel.lean`, and `ChargeFamily.reindex` and
`ChargeFamily.pullback` of `CentralCharge/Family.lean`.

## Tags

central charge, exponential charge, surface charge, threefold charge
-/

open Complex

namespace CategoryTheory.Triangulated.WeakStabilityCondition.StabilityCondition.Wall

noncomputable section

/-- The surface charge's tuple carrier `NumClass` and the kernel's compressed
degrees hold the same three reals, in the same order. -/
def surfaceVec : NumClass ≃+ Exp.HDeg 2 where
  toFun v := ![v.1, v.2.1, v.2.2]
  invFun d := (d 0, d 1, d 2)
  left_inv := by intro v; simp
  right_inv := by intro d; funext k; fin_cases k <;> simp
  map_add' := by intro v w; funext k; fin_cases k <;> simp [Prod.fst_add, Prod.snd_add]

/-- The surface charge is the kernel at `m = 2`, `w = s + tI`. -/
theorem stCharge_eq_exp (s t : ℝ) (v : NumClass) :
    stCharge s t v = Exp.charge 2 (Exp.stChart (s, t)) ![v.rk, v.deg, v.ch2] := by
  simp only [Exp.charge, AddMonoidHom.mk'_apply, Exp.ofMoments, Exp.moments, Exp.coeff,
    Exp.stChart, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.factorial]
  apply Complex.ext <;>
    simp [stCharge, reZ, imZ, pow_two, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im] <;> ring

/-- The Bayer--Macrì--Toda threefold charge is the same kernel at `m = 3`,
`w = β + αI`. Note the chart transposition against the surface case. -/
theorem threefold_charge_eq_exp (a b : ℝ) (v : Threefold.NumClass) :
    Threefold.charge a b v
      = Exp.charge 3 (Exp.alphaBetaChart (a, b)) ![v.deg0, v.deg1, v.deg2, v.deg3] := by
  simp only [Exp.charge, AddMonoidHom.mk'_apply, Exp.ofMoments, Exp.moments, Exp.coeff,
    Exp.alphaBetaChart, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.factorial]
  apply Complex.ext <;>
    simp [Threefold.charge, Threefold.reZ, Threefold.imZ, pow_two, pow_three,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] <;> ring

/-- The surface charge family is the kernel's family, reindexed by its chart and
pulled back along the coordinate identification. -/
theorem stChargeFamily_eq :
    stChargeFamily
      = ((Exp.chargeFamily 2).reindex Exp.stChart).pullback surfaceVec.toAddMonoidHom := by
  apply ChargeFamily.ext
  intro p
  ext v
  exact stCharge_eq_exp p.1 p.2 v

/-- The threefold charge family, likewise. -/
theorem threefold_chargeFamily_eq :
    Threefold.chargeFamily
      = ((Exp.chargeFamily 3).reindex Exp.alphaBetaChart).pullback
          threefoldVec.toAddMonoidHom := by
  apply ChargeFamily.ext
  intro p
  ext v
  exact threefold_charge_eq_exp p.1 p.2 v

end

end CategoryTheory.Triangulated.WeakStabilityCondition.StabilityCondition.Wall
