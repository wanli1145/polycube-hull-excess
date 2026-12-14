import GrowthLower
import GrowthPrimary
import LocalTransfer
import HilbertLimits

/-! Positive multiplicities in the Krull dimension from eventual polynomiality. -/
open IsLocalRing Filter
open scoped Topology
noncomputable section
namespace Orthant.Local

variable {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
  {d : ℕ} {I : Ideal R}

theorem growth_limit (hd : ringKrullDim R = d) (h : I.radical = maximalIdeal R)
    (hp : Hilbert.EventualPolynomial (fun n => (counts I n:ℝ))) :
    ∃ e : ℝ, 0 < e ∧ Length.HasMultiplicity d (counts I) e := by
  obtain ⟨B,hB⟩ := Growth.growth_lower R hd.ge
  obtain ⟨C,hC⟩ := Growth.primary_upper hd h
  apply Hilbert.positive_limit (B:=B) (C:=C) hp
  · intro n hn
    have hi : I^n ≤ maximalIdeal R ^ n := Ideal.pow_right_mono (Ideal.le_radical.trans_eq h) n
    have hs := Module.length_le_of_surjective (Submodule.factor hi) (Submodule.factor_surjective hi)
    exact (hB n hn).trans (Nat.mul_le_mul_left _ (ENat.toNat_le_toNat hs (Growth.primary_finite h n)))
  · intro n _
    have hs := ENat.toNat_le_toNat (hC n) (WithTop.coe_lt_top (C*n^d)).ne
    rw [ENat.toNat_natCast] at hs
    exact hs

end Orthant.Local
#print axioms Orthant.Local.growth_limit
