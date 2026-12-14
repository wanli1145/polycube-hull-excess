import Contraction
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! A uniform denominator without a torsion-free hypothesis.
Choose a maximal independent family in a finite module over a domain.
Its cokernel is torsion and finite, so one nonzero element kills it. -/
open Module
noncomputable section
namespace Orthant.Contraction

theorem full_rank_map (S M : Type*) [CommRing S] [IsDomain S]
    [AddCommGroup M] [Module S M] [Module.Finite S M] :
    ∃ φ : (Fin (finrank S M) → S) →ₗ[S] M, Function.Injective φ ∧
      ∃ h : S, h ≠ 0 ∧ ∀ u : M ⧸ φ.range, h • u = 0 := by
  obtain ⟨v,hv⟩ := exists_linearIndependent_of_le_finrank (le_refl (finrank S M))
  let φ := Fintype.linearCombination S v
  have hi : Function.Injective φ := hv.fintypeLinearCombination_injective
  have hr : finrank S φ.range = finrank S M := by
    rw [LinearMap.finrank_range_of_inj hi, Module.finrank_pi, Fintype.card_fin]
  have hz := Module.finrank_quotient_add_finrank_le φ.range
  rw [hr] at hz
  have htor : Module.IsTorsion S (M ⧸ φ.range) :=
    Module.finrank_eq_zero_iff_isTorsion.mp (by omega)
  obtain ⟨h,ha,hn⟩ := Submodule.annihilator_top_inter_nonZeroDivisors htor
  exact ⟨φ,hi,h,nonZeroDivisors.ne_zero hn,fun u =>
    Submodule.mem_annihilator.mp ha u (Submodule.mem_top)⟩

end Orthant.Contraction
#print axioms Orthant.Contraction.full_rank_map
