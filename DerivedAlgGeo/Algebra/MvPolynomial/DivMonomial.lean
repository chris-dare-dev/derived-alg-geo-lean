/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MITNC-1.1 license, as described in the file LICENSE.md.
-/
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Division by monomials

This file extends Mathlib's `MvPolynomial.divMonomial` API with homogeneous
degree bookkeeping and identities for moving monomial factors through a
division. The statements depend only on finitely supported exponent vectors
and multivariate polynomials. They include exact division by a power of one
variable and cross-variable cancellation; projective localization and Čech
constructions import these facts as consumers.
-/

universe u

namespace Finsupp

/-- `Finsupp.degree` is `Finsupp.weight 1`, pointwise. -/
theorem degree_eq_weight_one_apply {ι : Type u} (e : ι →₀ ℕ) :
    degree e = weight 1 e := by
  rw [degree_eq_weight_one]
  rfl

end Finsupp

namespace MvPolynomial

variable {ι R : Type u} [CommRing R]

/-- Dividing by a monomial drops homogeneous degree by the degree of that
monomial. -/
theorem isHomogeneous_divMonomial {p : MvPolynomial ι R} {s : ι →₀ ℕ}
    {k : ℕ} (hp : p.IsHomogeneous (s.degree + k)) :
    (divMonomial p s).IsHomogeneous k := by
  intro e he
  rw [coeff_divMonomial] at he
  have h := hp he
  rw [map_add, ← Finsupp.degree_eq_weight_one_apply,
    ← Finsupp.degree_eq_weight_one_apply] at h
  rw [← Finsupp.degree_eq_weight_one_apply]
  exact Nat.add_left_cancel h

/-- Dividing off a factor already present leaves the rest of the division to
do. -/
theorem divMonomial_monomial_mul_add (a b : ι →₀ ℕ)
    (x : MvPolynomial ι R) :
    divMonomial (monomial a 1 * x) (a + b) = divMonomial x b := by
  rw [divMonomial_add, divMonomial_monomial_mul]

/-- A monomial factor passes through a division when the factor and divisor
have disjoint support. -/
theorem divMonomial_monomial_mul_comm {a s : ι →₀ ℕ}
    (hd : ∀ j, a j = 0 ∨ s j = 0) (p : MvPolynomial ι R) :
    divMonomial (monomial a 1 * p) s =
      monomial a 1 * divMonomial p s := by
  have hiff : ∀ β : ι →₀ ℕ, a ≤ s + β ↔ a ≤ β := by
    intro β
    constructor
    · intro h j
      rcases hd j with hj | hj
      · simp [hj]
      · have := h j
        simpa [hj] using this
    · intro h j
      exact le_trans (h j) (by simp)
  ext β
  rw [coeff_divMonomial, coeff_monomial_mul', coeff_monomial_mul']
  by_cases h : a ≤ β
  · rw [ite_eq_left ((hiff β).mpr h), ite_eq_left h, coeff_divMonomial]
    congr 2
    ext j
    have := h j
    simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.coe_add, Pi.add_apply]
    omega
  · rw [ite_eq_right (fun hc => h ((hiff β).mp hc)), ite_eq_right h]

set_option maxHeartbeats 800000 in
/-- Raising a numerator by a power of one monomial and then dividing off one
of its factors agrees with first dividing and then multiplying by the
disjoint remaining factor. -/
theorem divMonomial_pow_mul {γ γ' : ι →₀ ℕ} {i₀ : ι} {c : ℕ}
    (hγ : γ = Finsupp.single i₀ c + γ') (hγ' : γ' i₀ = 0)
    (m t : ℕ) (p : MvPolynomial ι R) :
    divMonomial ((monomial γ (1 : R)) ^ t * p)
        (Finsupp.single i₀ ((m + t) * c)) =
      (monomial γ' (1 : R)) ^ t *
        divMonomial p (Finsupp.single i₀ (m * c)) := by
  have hpow : (monomial γ (1 : R)) ^ t =
      monomial (Finsupp.single i₀ (t * c)) 1 *
        monomial (t • γ') 1 := by
    rw [monomial_pow, one_pow, monomial_mul_monomial, one_mul, hγ, smul_add,
      Finsupp.smul_single, smul_eq_mul]
  have hsplit : Finsupp.single i₀ ((m + t) * c) =
      Finsupp.single i₀ (t * c) + Finsupp.single i₀ (m * c) := by
    rw [← Finsupp.single_add]
    congr 1
    ring
  have hdisj : ∀ j : ι,
      (t • γ') j = 0 ∨ (Finsupp.single i₀ (m * c)) j = 0 := by
    intro j
    by_cases hj : j = i₀
    · exact Or.inl (by simp [hj, hγ'])
    · exact Or.inr (by simp [Ne.symm hj])
  rw [hpow, hsplit, mul_assoc, divMonomial_monomial_mul_add,
    divMonomial_monomial_mul_comm hdisj, monomial_pow, one_pow]

/-! ## Exact division by a power of one variable -/

/-- Dividing a homogeneous polynomial of degree `n + d` by `Xᵢⁿ`, when the division is exact,
produces a homogeneous polynomial of degree `d`. -/
theorem divMonomial_single_mem_homogeneousSubmodule
    (ι k : Type u) [CommSemiring k] (i : ι) (n d : ℕ) (p : MvPolynomial ι k)
    (hp : p ∈ homogeneousSubmodule ι k (n + d)) :
    p.divMonomial (Finsupp.single i n) ∈ homogeneousSubmodule ι k d := by
  intro s hs
  have hcoeff : p.coeff (Finsupp.single i n + s) ≠ 0 := by
    simpa only [coeff_divMonomial] using hs
  have hdeg := hp hcoeff
  simp only [map_add, Finsupp.weight_single, Pi.one_apply, nsmul_eq_mul, mul_one] at hdeg
  exact Nat.add_left_cancel hdeg

/-- Exact division by `Xᵢⁿ` reconstructs the original polynomial. -/
theorem X_pow_mul_divMonomial_single
    (ι k : Type u) [CommSemiring k] (i : ι) (n : ℕ) (p : MvPolynomial ι k)
    (hdiv : (X i : MvPolynomial ι k) ^ n ∣ p) :
    X i ^ n * p.divMonomial (Finsupp.single i n) = p := by
  rw [X_pow_eq_monomial]
  have hmod : p.modMonomial (Finsupp.single i n) = 0 :=
    monomial_one_dvd_iff_modMonomial_eq_zero.mp
      (by simpa only [X_pow_eq_monomial] using hdiv)
  simpa only [hmod, add_zero] using
    divMonomial_add_modMonomial p (Finsupp.single i n)

/-- If a fraction with denominator a power of `Xᵢ` also admits a denominator involving only a
different variable, then its numerator is divisible by the entire power of `Xᵢ`.

The proof reads coefficients, so it holds over any commutative semiring: a monomial `Xˢ` of `p` with
`s i < n` survives in `Xⱼᵐ * p` as `X^(s + m • eⱼ)`, whose `Xᵢ`-exponent is still `s i < n`, so it
cannot occur in a multiple of `Xᵢⁿ`. -/
theorem X_pow_dvd_of_cross_mul
    (ι k : Type u) [CommSemiring k] {i j : ι} (hij : i ≠ j) (n m : ℕ)
    (p q : MvPolynomial ι k) (hcross : X j ^ m * p = X i ^ n * q) :
    (X i : MvPolynomial ι k) ^ n ∣ p := by
  classical
  rw [X_pow_eq_monomial, monomial_one_dvd_iff_modMonomial_eq_zero]
  ext s
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
  by_cases hle : Finsupp.single i n ≤ s
  · exact coeff_modMonomial_of_le p hle
  · rw [coeff_modMonomial_of_not_le p hle]
    have h := congrArg (fun r : MvPolynomial ι k => r.coeff (Finsupp.single j m + s)) hcross
    rw [X_pow_eq_monomial, X_pow_eq_monomial, coeff_monomial_mul, one_mul,
      coeff_monomial_mul', ite_eq_right] at h
    · exact h
    · rw [Finsupp.single_le_iff] at hle ⊢
      simpa [Finsupp.single_apply, Ne.symm hij] using hle

/-- A homogeneous polynomial divisible by `X i ^ a` but of degree below `a`
is zero.

Every monomial of a multiple of `X i ^ a` carries `X i` to at least the
power `a`, so its total degree is at least `a`. A homogeneous polynomial of
degree `m < a` therefore has no monomials at all. -/
theorem eq_zero_of_X_pow_dvd_of_isHomogeneous_of_lt
    (ι k : Type u) [CommSemiring k] (i : ι) (a m : ℕ) (p : MvPolynomial ι k)
    (hp : p ∈ homogeneousSubmodule ι k m)
    (hdvd : (X i : MvPolynomial ι k) ^ a ∣ p)
    (hlt : m < a) :
    p = 0 := by
  classical
  by_contra hne
  obtain ⟨s, hs⟩ : ∃ s, p.coeff s ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (ext _ _ (by simpa using hall))
  have hsi : a ≤ s i := by
    by_contra hlt'
    push Not at hlt'
    obtain ⟨q, rfl⟩ := hdvd
    rw [X_pow_eq_monomial, coeff_monomial_mul'] at hs
    refine hs ?_
    rw [ite_eq_right]
    intro hle
    exact absurd (by simpa using hle i) (by omega)
  have hdeg : (Finsupp.weight 1) s = m := hp hs
  have hle : s i ≤ (Finsupp.weight 1) s := by
    simpa [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul] using
      Finset.single_le_sum (f := fun j => s j) (fun _ _ => Nat.zero_le _)
        (Finsupp.mem_support_iff.mpr (by omega : s i ≠ 0))
  omega

/-- A homogeneous numerator in a negative shifted degree vanishes when a
cross-variable equation forces divisibility by its own denominator power.

The cross equation makes `X i ^ a` divide `p`, while `m = a + d` and `d < 0`
put the homogeneous degree of `p` strictly below `a`. -/
theorem num_eq_zero_of_cross_of_neg
    (ι k : Type u) [CommSemiring k] {i j : ι} (hij : i ≠ j) (d : ℤ) (hd : d < 0)
    (a b m : ℕ) (p q : MvPolynomial ι k) (hm : (m : ℤ) = (a : ℤ) + d)
    (hp : p ∈ homogeneousSubmodule ι k m)
    (hcross : X j ^ b * p = X i ^ a * q) :
    p = 0 :=
  eq_zero_of_X_pow_dvd_of_isHomogeneous_of_lt ι k i a m p hp
    (X_pow_dvd_of_cross_mul ι k hij a b p q hcross) (by omega)

end MvPolynomial
