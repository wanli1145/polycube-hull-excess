import Mathlib.RingTheory.MvPolynomial.MonomialOrder
import Mathlib.RingTheory.Ideal.Operations

/-! Leading exponents for the lexicographic order on the polynomial variables. -/

namespace Orthant.Initial

/-- Exponents of leading monomials of **nonzero** polynomials in I.
The zero polynomial is excluded, since its degree is defined as zero. -/
def leading {d : ℕ} {k : Type*} [Field k] (I : Ideal (MvPolynomial (Fin d) k)) :
    Set (Fin d →₀ ℕ) :=
  {a | ∃ f ∈ I, f ≠ 0 ∧ MonomialOrder.lex.degree f = a}

end Orthant.Initial
