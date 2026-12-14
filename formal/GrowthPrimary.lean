import GrowthUpper

/-!
# Polynomial upper growth for arbitrary primary ideals

If m^b lies in I, then m^(bn) lies in I^n. This gives the same growth
exponent for all ideals whose radical is the maximal ideal.
-/

open Module IsLocalRing
namespace Orthant.Growth

variable {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
  {I : Ideal R} {d : ℕ}

theorem primary_upper (hd : ringKrullDim R = d) (h : I.radical = maximalIdeal R) :
    ∃ C : ℕ, ∀ n : ℕ, length R (R ⧸ I^n) ≤ ((C*n^d : ℕ) : ℕ∞) := by
  obtain ⟨b,hb⟩ := Ideal.exists_pow_le_of_le_radical_of_fg h.ge (IsNoetherian.noetherian _)
  obtain ⟨A,hA⟩ := growth_upper_enat R hd
  refine ⟨A*b^d,fun n => ?_⟩
  have hle : maximalIdeal R ^ (b*n) ≤ I^n := by
    rw [pow_mul]
    exact Ideal.pow_right_mono hb n
  have hu := hA (b*n)
  rw [mul_pow, ← mul_assoc] at hu
  exact (Module.length_le_of_surjective (Submodule.factor hle)
    (Submodule.factor_surjective hle)).trans hu

theorem primary_finite (h : I.radical = maximalIdeal R) (n : ℕ) :
    length R (R ⧸ I^n) ≠ ⊤ := by
  obtain ⟨s,-,hs⟩ := (maximalIdeal R).exists_finset_card_eq_height_of_isNoetherianRing
  have hd : ringKrullDim R = s.card := by
    rw [← maximalIdeal_height_eq_ringKrullDim, ← hs, WithBot.coe_natCast]
  obtain ⟨C,hC⟩ := primary_upper hd h
  exact ((hC n).trans_lt (WithTop.coe_lt_top _)).ne

end Orthant.Growth

#print axioms Orthant.Growth.primary_upper
#print axioms Orthant.Growth.primary_finite
