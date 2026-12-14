import Hinges
import Symmetry
import Main

/-! Formula (2) of the ordinary powers supplement. Index k runs from 0
to p, so k+1 is the dimension retained. The height variable is never killed. -/
open Finset Orthant.Newton Orthant.Series
noncomputable section
namespace Ordinary
variable {s p m : ℕ} {A : Fin s → Fin (p+1) → ℕ}

theorem bound_family (K : Type*) [Field K] (hm : 0 < m) (h : PurePowers A) :
    (qLength ((familyIdeal K A)^m) : ℝ) ≤
      projection m univ (projected (familyIdeal K A)) := by
  let P : Plan p m := cyclePlan hm
  obtain ⟨w,hw⟩ := sym_weight P
  apply total_length K hm h (relabel P) w hw
  intro N _ _ σ
  exact calibrate_plan hm _ (RelabelBalanced P σ (cyclePlan_balanced hm)) N

/-- Actual quotient lengths, arbitrary generating exponent set, all
positive powers and all fields. This theorem asserts the inequality only. -/
theorem ordinary_powers_explicit {K : Type*} [Field K] {E : Set (Fin (p+1) →₀ ℕ)}
    (h : (monomialIdeal K E).radical = IsLocalRing.maximalIdeal (PS K (p+1))) :
    let I := monomialIdeal K E
    FiniteLengths I ∧ ∀ m : ℕ, 0 < m →
      ((Module.length (PS K (p+1)) (PS K (p+1) ⧸ I^m)).toNat : ℝ) ≤
      ∑ k ∈ range (p+1),
        (((1 - (1 - Polynomial.X : Polynomial ℝ)^m)^(k+1)).coeff (p+1)) *
        ((∑ J ∈ (univ : Finset (Fin p)).powersetCard (p-k),
          ((Module.length (PS K (p+1)) (PS K (p+1) ⧸ (I ⊔ kill K J))).toNat : ℝ)) /
          (p.choose (p-k) : ℝ)) := by
  obtain ⟨s,A,hA,heq⟩ := exists_purePowers h
  change monomialIdeal K E = familyIdeal K A at heq
  rw [heq]
  constructor
  · constructor
    · intro n
      rw [pow_length K hA n]
      exact ENat.natCast_ne_top _
    · intro S
      unfold familyIdeal
      rw [projected_length K hA S]
      exact ENat.natCast_ne_top _
  · intro n hn
    refine (bound_family K hn hA).trans_eq ?_
    rw [projection, card_univ, Fintype.card_fin]
    refine sum_congr rfl (fun j hj => ?_)
    have he := complement_mean (familyIdeal K A) (Nat.sub_le p j)
    rw [Nat.sub_sub_self (mem_range_succ_iff.mp hj)] at he
    rw [he]
    rfl

#print axioms bound_family
#print axioms ordinary_powers_explicit
end Ordinary
