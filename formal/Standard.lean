import InitialDefs
import Mathlib.RingTheory.MvPolynomial.Groebner
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Data.Set.Card

/-!
# Standard monomials for a polynomial quotient

Divide by the set of all nonzero elements of the ideal. The remainder
is supported outside the leading exponents. Uniqueness follows since
the leading degree of a nonzero polynomial belongs to its support.
-/

open MvPolynomial MonomialOrder
noncomputable section
namespace Orthant.Initial

variable {d : ℕ} {k : Type*} [Field k] (I : Ideal (MvPolynomial (Fin d) k))

/-- Each polynomial has a representative with only standard terms. -/
theorem exists_standard (f : MvPolynomial (Fin d) k) :
    ∃ r ∈ restrictSupport k (leading I)ᶜ, f - r ∈ I := by
  let B : Set (MvPolynomial (Fin d) k) := {b | b ∈ I ∧ b ≠ 0}
  have hb : ∀ b ∈ B, IsUnit (lex.leadingCoeff b) :=
    fun _ h => isUnit_iff_ne_zero.mpr (lex.leadingCoeff_ne_zero_iff.mpr h.2)
  obtain ⟨g,r,heq,-,hs⟩ := lex.div_set hb f
  refine ⟨r, (mem_restrictSupport_iff k).mpr ?_, ?_⟩
  · intro a ha
    rintro ⟨b,hbI,hb0,hba⟩
    exact hs a ha b ⟨hbI,hb0⟩ hba.le
  · have hspan : Submodule.span (MvPolynomial (Fin d) k) B ≤ I :=
      Submodule.span_le.mpr (fun _ h => h.1)
    apply hspan
    rw [heq, add_sub_cancel_right]
    exact (Finsupp.mem_span_iff_linearCombination _ B _).mpr ⟨g,rfl⟩

/-- Passage to the quotient on standard polynomials is a linear isomorphism. -/
def standardEquiv :
    restrictSupport k (leading I)ᶜ ≃ₗ[k] (MvPolynomial (Fin d) k ⧸ I) := by
  refine LinearEquiv.ofBijective
    ((Ideal.Quotient.mkₐ k I).toLinearMap.domRestrict (restrictSupport k (leading I)ᶜ))
    ⟨LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_), ?_⟩
  · rintro ⟨r,hr⟩ h
    change Ideal.Quotient.mk I r = 0 at h
    have hrI := Ideal.Quotient.eq_zero_iff_mem.mp h
    apply Subtype.ext
    change r = 0
    by_contra hn
    exact (mem_restrictSupport_iff k).mp hr (lex.degree_mem_support hn) ⟨r,hrI,hn,rfl⟩
  · intro x
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨r,hr,hfr⟩ := exists_standard I f
    exact ⟨⟨r,hr⟩,(Ideal.Quotient.eq.mpr hfr).symm⟩

/-- The basis indexed by standard monomials, without any finiteness assumption. -/
def standardBasis :
    Module.Basis ↥((leading I)ᶜ) k (MvPolynomial (Fin d) k ⧸ I) :=
  (basisRestrictSupport k (leading I)ᶜ).map (standardEquiv I)

@[simp]
theorem standardBasis_apply (a : ↥((leading I)ᶜ)) :
    standardBasis I a = Ideal.Quotient.mk I (monomial a.val (1 : k)) := by
  rw [standardBasis, Module.Basis.map_apply]
  change Ideal.Quotient.mk I _ = _
  congr 1
  exact congrArg AddMonoidAlgebra.ofCoeff
    (Finsupp.supportedEquivFinsupp_symm_single (R := k) (leading I)ᶜ a (1 : k))

theorem finite_quotient (hf : (leading I)ᶜ.Finite) :
    Module.Finite k (MvPolynomial (Fin d) k ⧸ I) := by
  let _ := hf.fintype
  exact Module.Finite.of_basis (standardBasis I)

theorem finrank_quotient :
    Module.finrank k (MvPolynomial (Fin d) k ⧸ I) = (leading I)ᶜ.ncard := by
  rw [Module.finrank_eq_nat_card_basis (standardBasis I)]
  exact Nat.card_coe_set_eq _

end Orthant.Initial

#print axioms Orthant.Initial.standardBasis_apply
#print axioms Orthant.Initial.finite_quotient
#print axioms Orthant.Initial.finrank_quotient
