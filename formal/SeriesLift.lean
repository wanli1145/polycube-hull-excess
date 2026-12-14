import Standard
import Initial
import SeriesLength
import SeriesSupport
import Mathlib.RingTheory.MvPowerSeries.Trunc

/-!
# Contracting ideals of a formal power series ring

If an ideal contains a power of every variable, rectangular truncation
produces polynomial representatives for its quotient. Its contraction
to the polynomial ring has the same colength. For an arbitrary power,
the corresponding power of the contraction is contained in the new
contraction, giving an upper bound in terms of polynomial quotients.
-/

open MvPowerSeries
noncomputable section
namespace Orthant.Initial
variable {d : ℕ} {k : Type*} [Field k]

local notation "R" => MvPowerSeries (Fin d) k
local notation "S" => MvPolynomial (Fin d) k

def contract (I : Ideal R) : Ideal S := I.comap (algebraMap S R)

lemma poly_coe (f : S) : algebraMap S R f = (f : R) := by
  rw [MvPowerSeries.algebraMap_apply']
  simp

lemma mem_contract {I : Ideal R} (f : S) : f ∈ contract I ↔ (f : R) ∈ I := by
  change algebraMap S R f ∈ I ↔ _
  rw [poly_coe]

theorem contract_powers {I : Ideal R}
    (h : I.radical = IsLocalRing.maximalIdeal R) :
    ∃ b : ℕ, ∀ i : Fin d, MvPolynomial.X i ^ b ∈ contract I := by
  have hj (i : Fin d) : ∃ b : ℕ, (X i : R) ^ b ∈ I := by
    apply Ideal.mem_radical_iff.mp
    rw [h, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_constantCoeff,
      constantCoeff_X]
    exact not_isUnit_zero
  choose b hb using hj
  refine ⟨Finset.univ.sup b, fun i => ?_⟩
  rw [mem_contract, MvPolynomial.coe_pow, MvPolynomial.coe_X]
  exact I.pow_mem_of_pow_mem (hb i) (Finset.le_sup (Finset.mem_univ i))

theorem pow_contract_le (I : Ideal R) (n : ℕ) :
    (contract I)^n ≤ contract (I^n) := by
  unfold contract
  apply Ideal.map_le_iff_le_comap.mp
  rw [Ideal.map_pow]
  exact Ideal.pow_right_mono Ideal.map_comap_le _

/-- A box containing every standard monomial gives finite dimension. -/
theorem finite_standard_of_X_pow {J : Ideal S} {b : ℕ}
    (hb : ∀ i : Fin d, MvPolynomial.X i ^ b ∈ J) :
    (leading J)ᶜ.Finite := by
  classical
  apply (Set.finite_Iic (Finsupp.equivFunOnFinite.symm (fun _ : Fin d => b))).subset
  intro a ha
  refine Finsupp.le_def.mpr (fun i => ?_)
  rw [Finsupp.equivFunOnFinite_symm_apply_apply]
  by_contra! h
  apply ha
  apply leading_upper _ (Finsupp.single_le_iff.mpr h.le)
  refine ⟨_, hb i, pow_ne_zero _ (MvPolynomial.X_ne_zero _), ?_⟩
  rw [MvPolynomial.X_pow_eq_monomial, MonomialOrder.lex.degree_monomial,
    ite_eq_right one_ne_zero]

/-- Truncation leaves only terms divisible by some Xᵢ^b in the difference. -/
lemma exists_polynomial {I : Ideal R} {b : ℕ}
    (hb : ∀ i : Fin d, MvPolynomial.X i ^ b ∈ contract I) (f : R) :
    ∃ p : S, f - (p : R) ∈ I := by
  let t := Finsupp.equivFunOnFinite.symm (fun _ : Fin d => b)
  let E := Set.range (fun i : Fin d => Finsupp.single i b)
  have hE : Orthant.Series.monomialIdeal k E ≤ I := by
    apply Ideal.span_le.mpr
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    have hi := hb i
    rw [mem_contract, MvPolynomial.coe_pow, MvPolynomial.coe_X, X_pow_eq] at hi
    exact hi
  refine ⟨trunc' k t f, hE (Orthant.Series.mem_monomialIdeal_iff.mpr ?_)⟩
  intro a ha
  by_cases ht : a ≤ t
  · rw [map_sub, MvPolynomial.coeff_coe, coeff_trunc', ite_eq_left ht, sub_self] at ha
    exact (ha rfl).elim
  · rw [Finsupp.le_def] at ht
    push Not at ht
    obtain ⟨i,hi⟩ := ht
    refine ⟨_,⟨i,rfl⟩,Finsupp.single_le_iff.mpr ?_⟩
    simpa [t] using hi.le

/-- Reduction of polynomials modulo I, with its kernel removed. -/
def contractionEquiv {I : Ideal R} {b : ℕ}
    (hb : ∀ i : Fin d, MvPolynomial.X i ^ b ∈ contract I) :
    (S ⧸ contract I) ≃ₗ[k] (R ⧸ I) := by
  let F := (Ideal.Quotient.mkₐ k I).comp (IsScalarTower.toAlgHom k S R)
  have hF : ∀ p ∈ contract I, F p = 0 := fun _ hp => Ideal.Quotient.eq_zero_iff_mem.mpr hp
  let G := Ideal.Quotient.liftₐ (contract I) F hF
  have hG (p : S) :
      G.toLinearMap (Ideal.Quotient.mk (contract I) p) = Ideal.Quotient.mk I (algebraMap S R p) := rfl
  refine LinearEquiv.ofBijective G.toLinearMap
    ⟨LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_), ?_⟩
  · intro x hx
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [hG, Ideal.Quotient.eq_zero_iff_mem] at hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  · intro x
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨p,hp⟩ := exists_polynomial hb f
    refine ⟨Ideal.Quotient.mk _ p, ?_⟩
    rw [hG, poly_coe]
    exact (Ideal.Quotient.eq.mpr hp).symm

theorem contract_length_eq {I : Ideal R} {b : ℕ}
    (hb : ∀ i : Fin d, MvPolynomial.X i ^ b ∈ contract I) :
    Module.length R (R ⧸ I) = (Module.finrank k (S ⧸ contract I) : ℕ∞) := by
  have := finite_quotient _ (finite_standard_of_X_pow hb)
  rw [Orthant.SeriesLength.series_length, ← (contractionEquiv hb).length_eq,
    Module.length_eq_finrank]

theorem contracted_length {I : Ideal R}
    (h : I.radical = IsLocalRing.maximalIdeal R) :
    (Module.length R (R ⧸ I)).toNat = Module.finrank k (S ⧸ contract I) := by
  obtain ⟨_,hb⟩ := contract_powers h
  rw [contract_length_eq hb, ENat.toNat_natCast]

theorem contracted_length_pow {I : Ideal R}
    (h : I.radical = IsLocalRing.maximalIdeal R) (n : ℕ) :
    Module.length R (R ⧸ I^n) ≠ ⊤ ∧
      (Module.length R (R ⧸ I^n)).toNat ≤ Module.finrank k (S ⧸ (contract I)^n) := by
  obtain ⟨b,hb⟩ := contract_powers h
  have hp (i : Fin d) : MvPolynomial.X i ^ (b*n) ∈ (contract I)^n := by
    rw [pow_mul]
    exact Ideal.pow_mem_pow (hb i) n
  have hp' (i : Fin d) : MvPolynomial.X i ^ (b*n) ∈ contract (I^n) :=
    pow_contract_le I n (hp i)
  rw [contract_length_eq hp', ENat.toNat_natCast, finrank_quotient, finrank_quotient]
  refine ⟨ENat.natCast_ne_top _, Set.ncard_le_ncard ?_ (finite_standard_of_X_pow hp)⟩
  apply Set.compl_subset_compl.mpr
  rintro a ⟨f,hf,hn,hfa⟩
  exact ⟨f,pow_contract_le I n hf,hn,hfa⟩

end Orthant.Initial

#print axioms Orthant.Initial.contract_powers
#print axioms Orthant.Initial.contractionEquiv
#print axioms Orthant.Initial.contracted_length
#print axioms Orthant.Initial.contracted_length_pow
