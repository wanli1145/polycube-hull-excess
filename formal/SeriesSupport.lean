import SeriesDefs
import Mathlib.Data.Finsupp.PWO

namespace Orthant.Series

open MvPowerSeries

variable {σ k : Type*} [Field k] {E : Set (σ →₀ ℕ)} {f : MvPowerSeries σ k}

/-- Enlarging the exponent set enlarges the ideal. -/
theorem monomialIdeal_mono (k : Type*) [Field k] {D : Set (σ →₀ ℕ)} (h : D ⊆ E) :
    monomialIdeal k D ≤ monomialIdeal k E :=
  Ideal.span_mono (Set.image_mono h)

/-- A nonzero coefficient of any element of the generated ideal has a
dividing generator. This direction does not require finiteness. -/
theorem support_of_mem_monomialIdeal (hf : f ∈ monomialIdeal k E) :
    ∀ a, coeff a f ≠ 0 → ∃ e ∈ E, e ≤ a := by
  classical
  change f ∈ Submodule.span (MvPowerSeries σ k) ((fun e => monomial e (1 : k)) '' E) at hf
  induction hf using Submodule.span_induction with
  | mem g hg =>
    rintro a ha
    obtain ⟨e, he, rfl⟩ := hg
    exact ⟨e, he, (eq_of_coeff_monomial_ne_zero ha).symm.le⟩
  | zero => simp
  | add g h _ _ hg hh =>
    intro a ha
    rw [map_add] at ha
    by_cases hz : coeff a g = 0
    · rw [hz, zero_add] at ha
      exact hh a ha
    · exact hg a hz
  | smul g h _ hh =>
    intro a ha
    rw [smul_eq_mul, coeff_mul] at ha
    obtain ⟨p, hp, hprod⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
    obtain ⟨e, he, hep⟩ := hh p.2 (right_ne_zero_of_mul hprod)
    exact ⟨e, he, (Finset.mem_antidiagonal.mp hp) ▸ (le_add_left hep)⟩

/-- Removing all terms divisible by one chosen generator leaves only
terms divisible by one of the other generators. -/
theorem mem_monomialIdeal_of_support_of_finite (hE : E.Finite) :
    (∀ a, coeff a f ≠ 0 → ∃ e ∈ E, e ≤ a) → f ∈ monomialIdeal k E := by
  classical
  induction E, hE using Set.Finite.induction_on generalizing f with
  | empty =>
    intro h
    have hf : f = 0 := by
      apply MvPowerSeries.ext
      intro a
      rw [map_zero]
      by_contra ha
      obtain ⟨_, he, _⟩ := h a ha
      exact he
    rw [hf]
    exact Ideal.zero_mem _
  | @insert e D _ _ ih =>
    intro h
    let q : MvPowerSeries σ k := fun b => coeff (e + b) f
    let g := monomial e (1 : k) * q
    have hg : g ∈ monomialIdeal k (insert e D) :=
      Ideal.mul_mem_right q _ (Ideal.subset_span ⟨e, Set.mem_insert _ _, rfl⟩)
    have hrem : f - g ∈ monomialIdeal k D := by
      apply ih
      intro a ha
      rw [map_sub, show g = monomial e (1 : k) * q from rfl, coeff_monomial_mul] at ha
      by_cases hea : e ≤ a
      · rw [ite_eq_left hea, one_mul, show coeff (a-e) q = coeff (e+(a-e)) f from rfl,
          add_tsub_cancel_of_le hea, sub_self] at ha
        contradiction
      · rw [ite_eq_right hea, sub_zero] at ha
        obtain ⟨b, hb, hba⟩ := h a ha
        exact ⟨b, (Set.mem_insert_iff.mp hb).resolve_left (fun hbe => hea (hbe ▸ hba)), hba⟩
    have hsub : D ⊆ insert e D := Set.subset_insert e D
    simpa only [sub_add_cancel] using
      (monomialIdeal k (insert e D)).add_mem (monomialIdeal_mono k hsub hrem) hg

theorem mem_monomialIdeal_iff_of_finite (hE : E.Finite) :
    f ∈ monomialIdeal k E ↔ ∀ a, coeff a f ≠ 0 → ∃ e ∈ E, e ≤ a :=
  ⟨support_of_mem_monomialIdeal, mem_monomialIdeal_of_support_of_finite hE⟩

/-- Dickson's lemma gives a finite subfamily generating the same upper set. -/
theorem finite_exponent_basis [Finite σ] (E : Set (σ →₀ ℕ)) :
    ∃ D ⊆ E, D.Finite ∧ ∀ a ∈ E, ∃ e ∈ D, e ≤ a := by
  let D := {e | Minimal (fun x => x ∈ E) e}
  refine ⟨D, fun _ he => he.1, ?_, ?_⟩
  · apply WellQuasiOrderedLE.finite_of_isAntichain
    intro a ha b hb hab hle
    exact hab (le_antisymm hle (hb.2 ha.1 hle))
  · intro a ha
    obtain ⟨e, hea, he⟩ := (Set.isPWO_of_wellQuasiOrderedLE E).exists_le_minimal ha
    exact ⟨e, he, hea⟩

/-- With finitely many variables, E may be arbitrary. -/
theorem mem_monomialIdeal_iff [Finite σ] :
    f ∈ monomialIdeal k E ↔ ∀ a, coeff a f ≠ 0 → ∃ e ∈ E, e ≤ a := by
  refine ⟨support_of_mem_monomialIdeal, fun h => ?_⟩
  obtain ⟨D, hDE, hD, hcover⟩ := finite_exponent_basis E
  apply monomialIdeal_mono k hDE
  apply mem_monomialIdeal_of_support_of_finite hD
  intro a ha
  obtain ⟨b, hb, hba⟩ := h a ha
  obtain ⟨e, he, heb⟩ := hcover b hb
  exact ⟨e, he, heb.trans hba⟩

/-- The complement formulation used to identify the quotient coordinates. -/
theorem mem_monomialIdeal_iff_vanish [Finite σ] :
    f ∈ monomialIdeal k E ↔ ∀ a ∈ {a | ∃ e ∈ E, e ≤ a}ᶜ, coeff a f = 0 := by
  rw [mem_monomialIdeal_iff]
  constructor
  · intro h a ha
    by_contra hn
    exact ha (h a hn)
  · intro h a ha
    by_contra hn
    exact ha (h a hn)

#print axioms mem_monomialIdeal_iff_of_finite
#print axioms finite_exponent_basis
#print axioms mem_monomialIdeal_iff
#print axioms mem_monomialIdeal_iff_vanish

end Orthant.Series
