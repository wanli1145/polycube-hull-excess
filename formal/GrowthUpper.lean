import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Growth of lengths from Krull dimension

Replacing one generator by its nth power increases colength by at most
a factor of n. Iterating over d parameters bounds the colength of the
nth power of the maximal ideal without using a Hilbert polynomial.
-/

open Module IsLocalRing
noncomputable section
namespace Orthant.Growth

variable {R : Type*} [CommRing R]

/-- Multiplication by y surjects onto the kernel of reduction modulo y.
The background ideal J allows the other parameters to remain fixed. -/
theorem length_product (J : Ideal R) (x y : R) :
    length R (R ⧸ (J ⊔ Ideal.span {x*y})) ≤
      length R (R ⧸ (J ⊔ Ideal.span {x})) + length R (R ⧸ (J ⊔ Ideal.span {y})) := by
  let A := J ⊔ Ideal.span {x}
  let B := J ⊔ Ideal.span {x*y}
  let D := J ⊔ Ideal.span {y}
  have hBD : B ≤ D :=
    sup_le_sup_left ((Ideal.span_singleton_le_iff_mem _).mpr
      (Ideal.mem_span_singleton.mpr (dvd_mul_left _ _))) _
  let g : (R ⧸ B) →ₗ[R] (R ⧸ D) := Submodule.factor hBD
  have hg (r : R) : g (B.mkQ r) = D.mkQ r := Submodule.factor_mk hBD _
  let f : R →ₗ[R] LinearMap.ker g :=
    (B.mkQ.comp (LinearMap.mulLeft R y)).codRestrict _ (by
      intro a
      rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mulLeft_apply, hg]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        ((show Ideal.span {y} ≤ D from le_sup_right)
          (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))))
  have hA : A ≤ LinearMap.ker f := by
    intro a ha
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp ha
    obtain ⟨w,rfl⟩ := Ideal.mem_span_singleton.mp hv
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    change Ideal.Quotient.mk B (y * (u + x*w)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, mul_add, ← mul_assoc, mul_comm y x]
    exact B.add_mem ((show J ≤ B from le_sup_left) (J.mul_mem_left _ hu))
      ((show Ideal.span {x*y} ≤ B from le_sup_right)
        (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)))
  have hsurj : Function.Surjective (A.liftQ f hA) := by
    rintro ⟨z,hz⟩
    obtain ⟨r,rfl⟩ := B.mkQ_surjective z
    rw [LinearMap.mem_ker, hg] at hz
    have hr : r ∈ D := Ideal.Quotient.eq_zero_iff_mem.mp hz
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hr
    obtain ⟨w,rfl⟩ := Ideal.mem_span_singleton.mp hv
    refine ⟨A.mkQ w, ?_⟩
    apply Subtype.ext
    change Ideal.Quotient.mk B (y*w) = Ideal.Quotient.mk B (u + y*w)
    rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr ((show J ≤ B from le_sup_left) hu), zero_add]
  have hlen := Module.length_eq_add_of_exact _ g (Submodule.subtype_injective _)
    (Submodule.factor_surjective hBD) (LinearMap.exact_subtype_ker_map g)
  exact hlen.le.trans (add_le_add_left (Module.length_le_of_surjective _ hsurj) _)

/-- No regularity or nonzerodivisor assumption is needed. -/
theorem length_single_power (J : Ideal R) (x : R) (n : ℕ) :
    length R (R ⧸ (J ⊔ Ideal.span {x^n})) ≤
      length R (R ⧸ (J ⊔ Ideal.span {x})) * (n : ℕ∞) := by
  induction n with
  | zero =>
    rw [pow_zero, Ideal.span_singleton_one, sup_top_eq, Module.length_eq_zero]
    exact bot_le
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, mul_add, mul_one]
    exact (length_product J (x^n) x).trans (add_le_add_left ih _)

/-- Raise all selected generators to the nth power, one at a time. -/
theorem length_parameter_powers (s : Finset R) (J : Ideal R) (n : ℕ) :
    length R (R ⧸ (J ⊔ Ideal.span ((fun x => x^n) '' (s : Set R)))) ≤
      length R (R ⧸ (J ⊔ Ideal.span (s : Set R))) * (n : ℕ∞)^s.card := by
  classical
  induction s using Finset.induction_on generalizing J with
  | empty => rw [Finset.coe_empty, Set.image_empty, Finset.card_empty, pow_zero, mul_one]
  | @insert x s hx ih =>
    rw [Finset.coe_insert, Set.image_insert_eq, Ideal.span_insert, Ideal.span_insert,
      ← sup_assoc, ← sup_assoc, Finset.card_insert_of_notMem hx, pow_succ', ← mul_assoc]
    refine (ih (J ⊔ Ideal.span {x^n})).trans ?_
    rw [sup_right_comm J (Ideal.span {x^n}), sup_right_comm J (Ideal.span {x})]
    exact mul_le_mul_left (length_single_power _ x n) _

variable (R : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

/-- The Krull dimension controls every length, including n = 0. -/
theorem growth_upper_enat {d : ℕ} (hd : ringKrullDim R = d) :
    ∃ C : ℕ, ∀ n : ℕ,
      length R (R ⧸ maximalIdeal R ^ n) ≤ ((C*n^d : ℕ) : ℕ∞) := by
  obtain ⟨s,hs,hcard⟩ := (maximalIdeal R).exists_finset_card_eq_height_of_isNoetherianRing
  have hc : s.card = d := by
    have he : (s.card : WithBot ℕ∞) = d := by
      rw [← WithBot.coe_natCast, hcard, maximalIdeal_height_eq_ringKrullDim, hd]
    exact_mod_cast he
  let J := Ideal.span (s : Set R)
  have hfin : length R (R ⧸ J) ≠ ⊤ := by
    have : IsArtinianRing (R ⧸ J) :=
      quotient_artinian_of_mem_minimalPrimes_of_isLocalRing J hs
    rw [Module.length_eq_of_surjective (R := R ⧸ J) (S := R) Ideal.Quotient.mk_surjective]
    exact Module.length_ne_top
  refine ⟨(length R (R ⧸ J)).toNat, fun n => ?_⟩
  rw [Nat.cast_mul, ENat.natCast_toNat hfin, Nat.cast_pow, ← hc]
  have hle : Ideal.span ((fun x => x^n) '' (s : Set R)) ≤ maximalIdeal R ^ n := by
    apply Ideal.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact Ideal.pow_mem_pow (hs.le (Ideal.subset_span hx)) n
  have hbound := length_parameter_powers s ⊥ n
  rw [bot_sup_eq, bot_sup_eq] at hbound
  exact (Module.length_le_of_surjective (Submodule.factor hle)
    (Submodule.factor_surjective hle)).trans hbound

theorem growth_upper {d : ℕ} (hd : ringKrullDim R = d) :
    ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n →
      (length R (R ⧸ maximalIdeal R ^ n)).toNat ≤ C*n^d := by
  obtain ⟨C,hC⟩ := growth_upper_enat R hd
  refine ⟨C, fun n _ => ?_⟩
  simpa only [ENat.toNat_natCast] using ENat.toNat_le_toNat (hC n) (ENat.natCast_ne_top _)

end Orthant.Growth

#print axioms Orthant.Growth.length_product
#print axioms Orthant.Growth.length_parameter_powers
#print axioms Orthant.Growth.growth_upper_enat
#print axioms Orthant.Growth.growth_upper
