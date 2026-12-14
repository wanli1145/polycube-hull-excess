import InitialDefs
import Newton

open MonomialOrder
noncomputable section
namespace Orthant.Initial

variable {s d : ℕ} {k : Type*} [Field k]

/-- Normalize the leading coefficient without altering the leading exponent. -/
theorem exists_monic {I : Ideal (MvPolynomial (Fin d) k)} {a : Fin d →₀ ℕ}
    (ha : a ∈ leading I) :
    ∃ f ∈ I, f ≠ 0 ∧ lex.degree f = a ∧ lex.leadingCoeff f = 1 := by
  obtain ⟨f, hf, hn, rfl⟩ := ha
  have hc : lex.leadingCoeff f ≠ 0 := lex.leadingCoeff_ne_zero_iff.mpr hn
  have hi : (MvPolynomial.C (lex.leadingCoeff f)⁻¹ : MvPolynomial (Fin d) k) ≠ 0 :=
    MvPolynomial.C_ne_zero.mpr (inv_ne_zero hc)
  refine ⟨_, I.mul_mem_left _ hf, mul_ne_zero hi hn, ?_, ?_⟩
  · rw [lex.degree_mul hi hn, lex.degree_C, zero_add]
  · rw [lex.leadingCoeff_mul, lex.leadingCoeff_C, inv_mul_cancel₀ hc]

/-- The order on exponent vectors here is pointwise divisibility, even
though the leading term itself is chosen in lexicographic order. -/
theorem leading_upper (I : Ideal (MvPolynomial (Fin d) k)) :
    IsUpperSet (leading I) := by
  classical
  rintro a b hab ⟨f, hf, hn, rfl⟩
  obtain ⟨c, rfl⟩ := le_iff_exists_add.mp hab
  have hm : MvPolynomial.monomial c (1 : k) ≠ 0 :=
    mt MvPolynomial.monomial_eq_zero.mp one_ne_zero
  refine ⟨_, I.mul_mem_right _ hf, mul_ne_zero hn hm, ?_⟩
  rw [lex.degree_mul hn hm, lex.degree_monomial, ite_eq_right one_ne_zero]

/-- An explicit product realizes the sum of exponents, including the empty
product at n = 0. -/
theorem leading_product (I : Ideal (MvPolynomial (Fin d) k))
    (a : Fin s → Fin d →₀ ℕ) (ha : ∀ i, a i ∈ leading I) (c : Fin s → ℕ) :
    (∑ i, c i • a i) ∈ leading (I^(∑ i, c i)) := by
  have h : ∀ i, ∃ f ∈ I, f ≠ 0 ∧ lex.degree f = a i := ha
  choose f hf hn he using h
  have hm : (∏ i, f i ^ c i) ∈ ∏ i, I ^ c i :=
    Ideal.prod_mem_prod (fun i _ => Ideal.pow_mem_pow (hf i) (c i))
  rw [Finset.prod_pow_eq_pow_sum] at hm
  have hne : ∀ i ∈ Finset.univ, f i ^ c i ≠ 0 := fun i _ => pow_ne_zero _ (hn i)
  refine ⟨_, hm, Finset.prod_ne_zero_iff.mpr hne, ?_⟩
  rw [lex.degree_prod hne]
  exact Finset.sum_congr rfl (fun i _ => by rw [lex.degree_pow, he i])

/-- The exponent set of the n-th power of the monomial family is included
in the initial exponent set of the n-th power of the original ideal. -/
theorem power_subset (A : Fin s → Fin d → ℕ) (I : Ideal (MvPolynomial (Fin d) k))
    (hA : ∀ i, Finsupp.equivFunOnFinite.symm (A i) ∈ leading I) (n : ℕ) :
    ∀ m ∈ Newton.powerExponents A n, Finsupp.equivFunOnFinite.symm m ∈ leading (I^n) := by
  rintro m ⟨c, hc, hm⟩
  have hx := leading_product I (fun i => Finsupp.equivFunOnFinite.symm (A i)) hA c
  rw [hc] at hx
  apply leading_upper _ _ hx
  refine Finsupp.le_def.mpr (fun j => ?_)
  rw [Finsupp.finsetSum_apply, Finsupp.equivFunOnFinite_symm_apply_apply]
  simpa only [Finsupp.smul_apply, Finsupp.equivFunOnFinite_symm_apply_apply,
    nsmul_eq_mul, Nat.cast_id] using hm j

#print axioms exists_monic
#print axioms leading_upper
#print axioms leading_product
#print axioms power_subset

end Orthant.Initial
