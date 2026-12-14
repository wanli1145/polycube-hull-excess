import Transfer
import SeriesLift
import Equality
import RankLower

/-! The powers of the irrelevant ideal of a polynomial ring contain
no terms of total degree less than the exponent. -/
open MvPolynomial Module
noncomputable section
namespace Orthant.Initial
variable (k : Type*) [Field k] (d : ℕ)
def origin : Ideal (Polys k d) := Ideal.span (Set.range X)

theorem finite_origin : (leading (origin k d))ᶜ.Finite := by
  apply finite_standard_of_X_pow (b:=1)
  intro i
  rw [pow_one]
  exact Ideal.subset_span (Set.mem_range_self i)

theorem low_coeff {n : ℕ} {f : Polys k d} (hf : f ∈ origin k d ^ n) :
    ∀ a : Fin d →₀ ℕ, (∑ i, a i) < n → f.coeff a = 0 := by
  induction n generalizing f with
  | zero => exact fun _ h => False.elim ((Nat.not_lt_zero _) h)
  | succ n ih =>
    rw [pow_succ] at hf
    refine Submodule.mul_induction_on hf ?_ ?_
    · intro f hf g hg a ha
      rw [coeff_mul]
      apply Finset.sum_eq_zero
      intro uv huv
      have he := Finset.mem_antidiagonal.mp huv
      rw [← he] at ha
      simp only [Finsupp.add_apply, Finset.sum_add_distrib] at ha
      by_cases h : (∑ i, uv.1 i) < n
      · rw [ih hf _ h, zero_mul]
      have hsum : (∑ i, uv.2 i) = 0 := by omega
      have hv : uv.2 = 0 := by
        ext i
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp
          hsum i (Finset.mem_univ i)
      have hk : origin k d ≤ RingHom.ker constantCoeff := by
        apply Ideal.span_le.mpr
        rintro _ ⟨i,rfl⟩
        simp [RingHom.mem_ker]
      have hg' := RingHom.mem_ker.mp (hk hg)
      rw [hv, ← constantCoeff_eq, hg', mul_zero]
    · intro f g hf hg a ha
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hf a ha, hg a ha, add_zero]

theorem origin_lower (hd : 0 < d) (n : ℕ) :
    (n:ℝ)^d ≤ (d.factorial:ℝ) * (finrank k (Polys k d ⧸ (origin k d)^n):ℝ) := by
  rw [finrank_quotient]
  have hcard : (Corner.deltaLattice d n).ncard ≤ (leading (origin k d ^ n))ᶜ.ncard := by
    apply Set.ncard_le_ncard_of_injOn Finsupp.equivFunOnFinite.symm _
      Finsupp.equivFunOnFinite.symm.injective.injOn
      (finite_standard_pow _ (finite_origin k d) n)
    intro a ha
    rintro ⟨f,hf,hne,he⟩
    apply (mem_support_iff.mp (MonomialOrder.lex.degree_mem_support hne))
    apply low_coeff k d hf
    rw [he]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
    change (∑ i, (a i:ℝ)) < (n:ℝ) at ha
    exact_mod_cast ha
  have hc := Nat.cast_le (α:=ℝ) |>.mpr hcard
  rw [Corner.cast_ncard_deltaLattice hd, Nat.ceil_natCast] at hc
  rw [mul_comm]
  apply le_trans _ ((div_le_iff₀ (by positivity : (0:ℝ)<d.factorial)).mp hc)
  calc
    _ = ∏ _i ∈ Finset.range d, (n:ℝ) := by simp
    _ ≤ _ := by
      apply Finset.prod_le_prod₀
      · exact fun _ _ => by positivity
      · exact fun i _ => le_add_of_nonneg_right (Nat.cast_nonneg i)
end Orthant.Initial

#print axioms Orthant.Initial.origin_lower
