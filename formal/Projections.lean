import SeriesLength
import SeriesSupport
import SeriesSection

/-!
The sections in the projection estimate are formed by adding actual variables
in the power series ring. Their lengths are finite and computed by counting
exponents, with the index zero retained throughout.
-/

open MvPowerSeries Finset
noncomputable section
namespace Orthant.Series

variable {p s : ℕ} {k : Type*} [Field k]
abbrev PS (k : Type*) [Field k] (d : ℕ) := MvPowerSeries (Fin d) k

def qLength {d : ℕ} (I : Ideal (PS k d)) : ℕ :=
  (Module.length (PS k d) (PS k d ⧸ I)).toNat

def projected (I : Ideal (PS k (p+1))) (S : Finset (Fin p)) : ℝ :=
  qLength (I ⊔ removedVars k S)

def projectionSum (I : Ideal (PS k (p+1))) : ℝ :=
  ∑ j ∈ range (p+1), (-1 : ℝ)^j * ((p+1-j).factorial : ℝ) *
    (Nat.stirlingSecond (p+1) (p+1-j) : ℝ) * Stirling.mean univ (p-j) (projected I)

theorem projected_length (k : Type*) [Field k] {A : Fin s → Fin (p+1) → ℕ}
    (h : Newton.PurePowers A) (S : Finset (Fin p)) :
    Module.length (PS k (p+1)) (PS k (p+1) ⧸
      (monomialIdeal k (Set.range (fun i => Finsupp.equivFunOnFinite.symm (A i))) ⊔
        removedVars k S)) = ((omitted A S).ncard : ℕ∞) := by
  rw [← section_ideal,← uncovered_card]
  exact SeriesLength.length_quotient _ _ (uncovered_finite h S)
    (fun _ => mem_monomialIdeal_iff_vanish)

theorem projected_eq (k : Type*) [Field k] {A : Fin s → Fin (p+1) → ℕ}
    (h : Newton.PurePowers A) :
    projected (monomialIdeal k (Set.range (fun i => Finsupp.equivFunOnFinite.symm (A i)))) =
      Newton.sectionLength A := by
  funext S
  rw [projected,qLength,projected_length k h S,ENat.toNat_natCast]
  rfl

end Orthant.Series
#print axioms Orthant.Series.projected_length
#print axioms Orthant.Series.projected_eq
