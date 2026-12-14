import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Set.Card

/-!
# Length of a coefficient quotient of a formal power series ring

Let R be the multivariate power series ring over a field k. Suppose an
ideal I consists exactly of the series vanishing on an exponent set C.
Restriction to C identifies R/I with the k-vector space of functions on C.
For finite C this gives both dimension over k and length as an R-module.
The residue field calculation is included.
-/

open IsLocalRing MvPowerSeries
open scoped Classical

noncomputable section
namespace Orthant.SeriesLength

variable {σ k : Type*} [Field k]

/-- Restrict the coefficient function to the specified exponent set. -/
def coefficients (k : Type*) [Field k] (C : Set (σ →₀ ℕ)) :
    MvPowerSeries σ k →ₗ[k] (C → k) :=
  LinearMap.pi (fun a : C => MvPowerSeries.coeff (R := k) a.val)

@[simp] theorem coefficients_apply (C : Set (σ →₀ ℕ)) (f : MvPowerSeries σ k) (a : C) :
    coefficients k C f a = MvPowerSeries.coeff a.val f := rfl

/-- Extend an arbitrary family of coefficients by zero outside C. -/
theorem coefficients_surjective (k : Type*) [Field k] (C : Set (σ →₀ ℕ)) :
    Function.Surjective (coefficients k C) := by
  intro g
  let f : MvPowerSeries σ k := Function.extend (Subtype.val : C → σ →₀ ℕ) g (fun _ => 0)
  refine ⟨f, ?_⟩
  funext a
  exact Subtype.val_injective.extend_apply g (fun _ => 0) a

/-- The isomorphism is valid even for infinite exponent sets. -/
def quotientEquiv (I : Ideal (MvPowerSeries σ k)) (C : Set (σ →₀ ℕ))
    (hI : ∀ f, f ∈ I ↔ ∀ a ∈ C, MvPowerSeries.coeff a f = 0) :
    (MvPowerSeries σ k ⧸ I) ≃ₗ[k] (C → k) := by
  let q := (Ideal.Quotient.mkₐ k I).toLinearMap
  have hq : Function.Surjective q := Ideal.Quotient.mkₐ_surjective k I
  have hker : q.ker = (coefficients k C).ker := by
    ext f
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    change Ideal.Quotient.mk I f = 0 ↔ coefficients k C f = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, hI]
    constructor
    · intro h
      funext a
      exact h a.val a.property
    · intro h a ha
      exact congrFun h ⟨a, ha⟩
  exact (q.quotKerEquivOfSurjective hq).symm.trans
    ((Submodule.quotEquivOfEq _ _ hker).trans
      ((coefficients k C).quotKerEquivOfSurjective (coefficients_surjective k C)))

theorem finrank_quotient (I : Ideal (MvPowerSeries σ k)) (C : Set (σ →₀ ℕ))
    (hc : C.Finite) (hI : ∀ f, f ∈ I ↔ ∀ a ∈ C, MvPowerSeries.coeff a f = 0) :
    Module.finrank k (MvPowerSeries σ k ⧸ I) = C.ncard := by
  let _ := hc.fintype
  rw [(quotientEquiv I C hI).finrank_eq, Module.finrank_pi, ← Nat.card_coe_set_eq,
    Nat.card_eq_fintype_card]

/-- Every residue class is represented by the constant coefficient. -/
theorem residue_surj (σ k : Type*) [Field k] :
    Function.Surjective (algebraMap (ResidueField k) (ResidueField (MvPowerSeries σ k))) := by
  intro y
  obtain ⟨f, rfl⟩ := residue_surjective y
  refine ⟨residue k (MvPowerSeries.constantCoeff f), ?_⟩
  rw [ResidueField.algebraMap_residue, ← sub_eq_zero, ← map_sub]
  by_contra hne
  replace hne := (residue_ne_zero_iff_isUnit _).mp hne
  rw [MvPowerSeries.isUnit_iff_constantCoeff, map_sub,
    ← MvPowerSeries.c_eq_algebraMap, MvPowerSeries.constantCoeff_C, sub_self] at hne
  exact not_isUnit_zero hne

theorem residue_length (σ k : Type*) [Field k] :
    Module.length (ResidueField k) (ResidueField (MvPowerSeries σ k)) = 1 := by
  rw [Module.length_eq_of_surjective (M := ResidueField (MvPowerSeries σ k))
    (residue_surj σ k)]
  exact Module.length_eq_one _ _

/-- Comparing the two scalar rings does not change the length. -/
theorem series_length (I : Ideal (MvPowerSeries σ k)) :
    Module.length (MvPowerSeries σ k) (MvPowerSeries σ k ⧸ I) =
      Module.length k (MvPowerSeries σ k ⧸ I) := by
  rw [IsLocalRing.length_restrictScalars k (MvPowerSeries σ k) (MvPowerSeries σ k ⧸ I),
    residue_length, mul_one]

theorem length_quotient (I : Ideal (MvPowerSeries σ k)) (C : Set (σ →₀ ℕ))
    (hc : C.Finite) (hI : ∀ f, f ∈ I ↔ ∀ a ∈ C, MvPowerSeries.coeff a f = 0) :
    Module.length (MvPowerSeries σ k) (MvPowerSeries σ k ⧸ I) = (C.ncard : ℕ∞) := by
  let _ := hc.fintype
  rw [series_length, (quotientEquiv I C hI).length_eq, Module.length_eq_finrank,
    Module.finrank_pi, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]

end Orthant.SeriesLength
end

#print axioms Orthant.SeriesLength.quotientEquiv
#print axioms Orthant.SeriesLength.finrank_quotient
#print axioms Orthant.SeriesLength.residue_surj
#print axioms Orthant.SeriesLength.residue_length
#print axioms Orthant.SeriesLength.series_length
#print axioms Orthant.SeriesLength.length_quotient
