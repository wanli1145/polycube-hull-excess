import SeriesSupport
import Monomial
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.MvPowerSeries.Inverse

namespace Orthant.Series

open MvPowerSeries
variable {d : ℕ} {k : Type*} [Field k]

/-- Dickson's lemma allows any monomial ideal in finitely many variables
to be written using a finite family of ordinary exponent vectors. -/
theorem exists_family (k : Type*) [Field k] (E : Set (Fin d →₀ ℕ)) :
    ∃ (s : ℕ) (A : Fin s → Fin d → ℕ),
      monomialIdeal k E = monomialIdeal k (Set.range (fun i => Finsupp.equivFunOnFinite.symm (A i))) := by
  obtain ⟨D, hDE, hD, hcover⟩ := finite_exponent_basis E
  let _ := hD.fintype
  let a := (Fintype.equivFin D).symm
  let A : Fin (Fintype.card D) → Fin d → ℕ := fun i => Finsupp.equivFunOnFinite (a i).val
  refine ⟨_, A, ?_⟩
  have hrange : Set.range (fun i => Finsupp.equivFunOnFinite.symm (A i)) = D := by
    ext e
    simp only [Set.mem_range, A, Equiv.symm_apply_apply]
    constructor
    · rintro ⟨i, rfl⟩
      exact (a i).property
    · intro he
      exact ⟨a.symm ⟨e, he⟩, by rw [Equiv.apply_symm_apply]⟩
  rw [hrange]
  refine le_antisymm ?_ (monomialIdeal_mono k hDE)
  intro f hf
  apply mem_monomialIdeal_iff.mpr
  intro m hm
  obtain ⟨b, hb, hbm⟩ := support_of_mem_monomialIdeal hf m hm
  obtain ⟨e, he, heb⟩ := hcover b hb
  exact ⟨e, he, heb.trans hbm⟩

/-- If the radical is the maximal ideal, every variable has a power in
the ideal. Reading the coefficient of that monomial yields a pure power
in the upper closure of the given exponent family. -/
theorem purePowers_of_range_radical {s : ℕ} {A : Fin s → Fin d → ℕ}
    (h : (monomialIdeal k (Set.range (fun i => Finsupp.equivFunOnFinite.symm (A i)))).radical =
      IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) k)) : Newton.PurePowers A := by
  intro j
  have hx : X j ∈ (monomialIdeal k
      (Set.range (fun i => Finsupp.equivFunOnFinite.symm (A i)))).radical := by
    rw [h, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_constantCoeff, constantCoeff_X]
    exact not_isUnit_zero
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hx
  rw [X_pow_eq] at hn
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := support_of_mem_monomialIdeal hn (Finsupp.single j n)
    (by rw [coeff_monomial_same]; exact one_ne_zero)
  refine ⟨n, Newton.mem_power_one_iff.mpr ⟨i, fun t => ?_⟩⟩
  simpa only [Finsupp.equivFunOnFinite_symm_apply_apply, Finsupp.single_apply, eq_comm] using
    Finsupp.le_def.mp hi t

theorem exists_purePowers {E : Set (Fin d →₀ ℕ)}
    (h : (monomialIdeal k E).radical = IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) k)) :
    ∃ (s : ℕ) (A : Fin s → Fin d → ℕ), Newton.PurePowers A ∧
      monomialIdeal k E = monomialIdeal k (Set.range (fun i => Finsupp.equivFunOnFinite.symm (A i))) := by
  obtain ⟨s, A, hA⟩ := exists_family k E
  rw [hA] at h
  exact ⟨s, A, purePowers_of_range_radical h, hA⟩

#print axioms exists_family
#print axioms purePowers_of_range_radical
#print axioms exists_purePowers

end Orthant.Series
