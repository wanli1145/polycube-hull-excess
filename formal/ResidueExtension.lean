import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.KrullDimension.Polynomial

/-!
# Passing to an infinite residue field

The flat local extension R → R[X] localized at mR[X] has maximal ideal
mS. The residue field of the extension contains (R/m)[X]. Every power
of every ideal has the same colength after extension, including powers
of the maximal ideal. Lengths are compared in ℕ∞ before taking any limits.
-/

open IsLocalRing Polynomial
noncomputable section
namespace Orthant.ResidueExtension

section Flat
variable {R S : Type*} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]
  [Algebra R S]

/-- Equality of extended maximal ideals makes the map local. -/
theorem local_of_map_maximal (hm : (maximalIdeal R).map (algebraMap R S) = maximalIdeal S) :
    IsLocalHom (algebraMap R S) :=
  ((local_hom_tfae _).out 1 3).mpr hm.le

/-- The radical of an extended primary ideal is the new maximal ideal. -/
theorem radical_map (hm : (maximalIdeal R).map (algebraMap R S) = maximalIdeal S)
    {I : Ideal R} (h : I.radical = maximalIdeal R) :
    (I.map (algebraMap R S)).radical = maximalIdeal S := by
  apply le_antisymm
  · have hle : I.map (algebraMap R S) ≤ maximalIdeal S := by
      rw [← hm]
      exact Ideal.map_mono (Ideal.le_radical.trans_eq h)
    exact (Ideal.radical_mono hle).trans_eq (maximalIdeal.isMaximal S).isPrime.radical
  · rw [← hm, ← h]
    exact Ideal.map_radical_le _

variable [Module.Flat R S]

/-- The closed fiber has length one. No finite length assumption is required. -/
theorem length_map (hm : (maximalIdeal R).map (algebraMap R S) = maximalIdeal S)
    (I : Ideal R) :
    Module.length S (S ⧸ I.map (algebraMap R S)) = Module.length R (R ⧸ I) := by
  have := local_of_map_maximal hm
  have hs : Module.length S (S ⧸ maximalIdeal S) = 1 := by
    apply Module.length_eq_one_iff.mpr
    exact isSimpleModule_iff_quot_maximal.mpr
      ⟨_, maximalIdeal.isMaximal S, ⟨LinearEquiv.refl _ _⟩⟩
  rw [(Algebra.TensorProduct.quotIdealMapEquivTensorQuot S I).toLinearEquiv.length_eq,
    IsLocalRing.length_baseChange, hm, hs, mul_one]

theorem length_map_pow (hm : (maximalIdeal R).map (algebraMap R S) = maximalIdeal S)
    (I : Ideal R) (n : ℕ) :
    Module.length S (S ⧸ (I.map (algebraMap R S))^n) = Module.length R (R ⧸ I^n) := by
  rw [← Ideal.map_pow]
  exact length_map hm _

end Flat

universe u
variable (R : Type u) [CommRing R] [IsLocalRing R]

/-- The extension of the maximal ideal to the polynomial algebra is prime. -/
abbrev polyPrime := (maximalIdeal R).map (C : R →+* R[X])

/-- The generic residue field extension R[X] localized at mR[X]. -/
abbrev Generic := Localization.AtPrime (polyPrime R)

theorem generic_maximal :
    (maximalIdeal R).map (algebraMap R (Generic R)) = maximalIdeal (Generic R) := by
  rw [IsScalarTower.algebraMap_eq R R[X], ← Ideal.map_map]
  exact IsLocalization.AtPrime.map_eq_maximalIdeal (polyPrime R) (Generic R)

theorem generic_local : IsLocalHom (algebraMap R (Generic R)) :=
  local_of_map_maximal (generic_maximal R)

/-- The residue field contains the infinite polynomial ring (R/m)[X]. -/
theorem generic_infinite : Infinite (ResidueField (Generic R)) := by
  let e := (maximalIdeal R).polynomialQuotientEquivQuotientPolynomial
  have : Infinite (R[X] ⧸ polyPrime R) := Infinite.of_injective e e.injective
  change Infinite (polyPrime R).ResidueField
  exact Infinite.of_injective _ (IsFractionRing.injective (R[X] ⧸ polyPrime R) _)

theorem generic_radical {R : Type u} [CommRing R] [IsLocalRing R]
    {I : Ideal R} (h : I.radical = maximalIdeal R) :
    (I.map (algebraMap R (Generic R))).radical = maximalIdeal (Generic R) :=
  radical_map (generic_maximal R) h

theorem generic_length_pow {R : Type u} [CommRing R] [IsLocalRing R]
    (I : Ideal R) (n : ℕ) :
    Module.length (Generic R) (Generic R ⧸ (I.map (algebraMap R (Generic R)))^n) =
      Module.length R (R ⧸ I^n) :=
  length_map_pow (generic_maximal R) I n

theorem generic_maximal_length_pow (n : ℕ) :
    Module.length (Generic R) (Generic R ⧸ (maximalIdeal (Generic R))^n) =
      Module.length R (R ⧸ (maximalIdeal R)^n) := by
  rw [← generic_maximal]
  exact generic_length_pow _ n

/-- Localizing at mR[X] leaves the Krull dimension of a Noetherian local ring unchanged. -/
theorem generic_dim [IsNoetherianRing R] :
    ringKrullDim (Generic R) = ringKrullDim R := by
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height (polyPrime R), polyPrime,
    Polynomial.height_map_C, maximalIdeal_height_eq_ringKrullDim]

/-- A same-universe Noetherian extension preserving all quotient lengths and dimension. -/
theorem exists_infinite_extension [IsNoetherianRing R] :
    ∃ (S : Type u) (_ : CommRing S) (_ : IsLocalRing S) (_ : Algebra R S),
      IsNoetherianRing S ∧ Module.Flat R S ∧ IsLocalHom (algebraMap R S) ∧
      Infinite (ResidueField S) ∧ (maximalIdeal R).map (algebraMap R S) = maximalIdeal S ∧
      (∀ I : Ideal R, I.radical = maximalIdeal R →
        (I.map (algebraMap R S)).radical = maximalIdeal S) ∧
      (∀ (I : Ideal R) (n : ℕ),
        Module.length S (S ⧸ (I.map (algebraMap R S))^n) = Module.length R (R ⧸ I^n)) ∧
      (∀ n : ℕ, Module.length S (S ⧸ (maximalIdeal S)^n) =
        Module.length R (R ⧸ (maximalIdeal R)^n)) ∧
      ringKrullDim S = ringKrullDim R :=
  ⟨Generic R, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    generic_local R, generic_infinite R, generic_maximal R, fun _ => generic_radical,
    generic_length_pow, generic_maximal_length_pow R, generic_dim R⟩

end Orthant.ResidueExtension

#print axioms Orthant.ResidueExtension.length_map
#print axioms Orthant.ResidueExtension.generic_infinite
#print axioms Orthant.ResidueExtension.generic_radical
#print axioms Orthant.ResidueExtension.generic_length_pow
#print axioms Orthant.ResidueExtension.generic_maximal_length_pow
#print axioms Orthant.ResidueExtension.generic_dim
#print axioms Orthant.ResidueExtension.exists_infinite_extension
