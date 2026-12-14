import GrGenerators
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Homogeneous relations on a family of degree-one elements

Each evaluation at degree-one symbols lifts to the Rees algebra.
Taking its q-th coefficient modulo m^(q+1) computes the evaluation
of the homogeneous part of total degree q.
-/

open IsLocalRing MvPolynomial
noncomputable section
namespace Orthant.Form

variable {R : Type*} [CommRing R]

/-- Extract the coefficient of degree q as a class in the associated graded ring. -/
def piece (m : Ideal R) (q : ℕ) : reesAlgebra m →ₗ[R] Gr m :=
  (symbol m q).comp
    (((Polynomial.lcoeff R q).comp (reesAlgebra m).val.toLinearMap).codRestrict
      (m ^ q : Ideal R) (fun p => p.property q))

lemma piece_monomial {m : Ideal R} (q n : ℕ) {p : reesAlgebra m} {r : R}
    (hp : p.val = Polynomial.monomial n r) :
    piece m q p = if q = n then toGr m p else 0 := by
  change symbol m q ⟨p.val.coeff q, p.property q⟩ = _
  split
  · subst q
    rw [symbol_apply]
    apply congrArg (toGr m)
    apply Subtype.ext
    change Polynomial.monomial n (p.val.coeff n) = p.val
    rw [hp, Polynomial.coeff_monomial_same]
  · rename_i h
    rw [← map_zero (symbol m q)]
    apply congrArg (symbol m q)
    apply Subtype.ext
    change p.val.coeff q = 0
    rw [hp, Polynomial.coeff_monomial_of_ne _ h]

lemma piece_zero {m : Ideal R} {p : reesAlgebra m} (hp : toGr m p = 0) (q : ℕ) :
    piece m q p = 0 := by
  rw [← map_zero (toGr m), toGr_eq, sub_zero] at hp
  change symbol m q ⟨p.val.coeff q, p.property q⟩ = _
  rw [symbol_apply, ← map_zero (toGr m), toGr_eq, sub_zero]
  intro j
  change (Polynomial.monomial q (p.val.coeff q)).coeff j ∈ _
  by_cases hj : j = q
  · subst j
    rw [Polynomial.coeff_monomial_same]
    exact hp q
  · rw [Polynomial.coeff_monomial_of_ne _ hj]
    exact Ideal.zero_mem _

variable [IsLocalRing R] {n : ℕ} (z : Fin n → Gr (maximalIdeal R))
  (hz : ∀ i, z i ∈ degreeOne)
include hz

/-- Each monomial admits a lift with a single possible nonzero coefficient. -/
lemma lift_monomial (u : Fin n →₀ ℕ) (c : ResidueField R) :
    ∃ p : reesAlgebra (maximalIdeal R),
      toGr (maximalIdeal R) p = aeval z (monomial u c) ∧
      ∃ a : R, p.val = Polynomial.monomial u.degree a := by
  let m := maximalIdeal R
  induction u using Finsupp.induction₂ with
  | zero =>
    obtain ⟨r,rfl⟩ := residue_surjective c
    refine ⟨algebraMap R (reesAlgebra m) r, ?_, r, ?_⟩
    · rw [← C_apply, aeval_C, ← ResidueField.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply]
      exact (toGr m).commutes r
    · rw [Subalgebra.coe_algebraMap, Polynomial.algebraMap_eq,
        map_zero, Polynomial.monomial_zero_left]
  | add_single i b u _ _ ih =>
    obtain ⟨p,hp,a,ha⟩ := ih
    obtain ⟨r,hr,he⟩ := mem_degreeOne.mp (hz i)
    let t : reesAlgebra m := ⟨Polynomial.monomial 1 r, reesAlgebra.monomial_mem.mpr hr⟩
    refine ⟨p*t^b, ?_, a*r^b, ?_⟩
    · rw [map_mul, map_pow, hp, monomial_add_single, map_mul, map_pow, aeval_X]
      exact congrArg (fun x => aeval z (monomial u c) * x^b) he
    · rw [Subalgebra.coe_mul, Subalgebra.coe_pow, ha]
      change Polynomial.monomial u.degree a * (Polynomial.monomial 1 r)^b = _
      rw [Polynomial.monomial_pow, one_mul, Polynomial.monomial_mul_monomial,
        map_add, Finsupp.degree_single]

theorem lift_components (f : MvPolynomial (Fin n) (ResidueField R)) :
    ∃ p : reesAlgebra (maximalIdeal R), toGr (maximalIdeal R) p = aeval z f ∧
      ∀ q : ℕ, piece (maximalIdeal R) q p = aeval z (homogeneousComponent q f) := by
  induction f using MvPolynomial.induction_on' with
  | monomial u c =>
    obtain ⟨p,hp,a,ha⟩ := lift_monomial z hz u c
    refine ⟨p,hp,fun q => ?_⟩
    rw [piece_monomial q _ ha, hp,
      homogeneousComponent_of_mem (isHomogeneous_monomial c (rfl : u.degree = u.degree))]
    split <;> simp
  | add f g hf hg =>
    obtain ⟨p,hp,hp'⟩ := hf
    obtain ⟨r,hr,hr'⟩ := hg
    refine ⟨p+r,by rw [map_add, hp, hr, map_add],fun q => ?_⟩
    rw [map_add, hp', hr', map_add, map_add]

theorem component_relation {f : MvPolynomial (Fin n) (ResidueField R)}
    (h : aeval z f = 0) (q : ℕ) :
    aeval z (homogeneousComponent q f) = 0 := by
  obtain ⟨p,hp,he⟩ := lift_components z hz f
  rw [← he]
  exact piece_zero (hp.trans h) q

theorem homogeneous_relation {f : MvPolynomial (Fin n) (ResidueField R)}
    (hf : f ≠ 0) (h : aeval z f = 0) :
    ∃ q : ℕ, ∃ F : MvPolynomial (Fin n) (ResidueField R),
      F.IsHomogeneous q ∧ F ≠ 0 ∧ aeval z F = 0 := by
  obtain ⟨q,_,hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((sum_homogeneousComponent f).trans_ne hf)
  exact ⟨q,_,homogeneousComponent_isHomogeneous q f,hq,component_relation z hz h q⟩

end Orthant.Form

#print axioms Orthant.Form.lift_components
#print axioms Orthant.Form.component_relation
#print axioms Orthant.Form.homogeneous_relation
