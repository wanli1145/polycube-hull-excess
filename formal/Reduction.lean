import Standard
import Initial
import SeriesPower

/-! The initial ideal comparison for all powers, including non-homogeneous
ideals. Quotient dimensions are taken over the coefficient field. -/

noncomputable section
open MvPolynomial
namespace Orthant.Initial
variable {d p s : ℕ} {k : Type*} [Field k]
abbrev Polys (k : Type*) [Field k] (d : ℕ) := MvPolynomial (Fin d) k

theorem finite_standard (I : Ideal (Polys k d)) [Module.Finite k (Polys k d ⧸ I)] :
    (leading I)ᶜ.Finite := by
  let _ := (standardBasis I).finite_index_of_rank_lt_aleph0 (Module.rank_lt_aleph0 k _)
  exact Set.toFinite _

theorem family (I : Ideal (Polys k d)) :
    ∃ (s : ℕ) (A : Fin s → Fin d → ℕ),
      (∀ i, Finsupp.equivFunOnFinite.symm (A i) ∈ leading I) ∧
      ∀ m, m ∈ Newton.powerExponents A 1 ↔ Finsupp.equivFunOnFinite.symm m ∈ leading I := by
  obtain ⟨D,hsub,hfin,hcover⟩ := Series.finite_exponent_basis (leading I)
  let _ := hfin.fintype
  let e := (Fintype.equivFin D).symm
  let A := fun i => Finsupp.equivFunOnFinite (e i).val
  have hA (i) : Finsupp.equivFunOnFinite.symm (A i) ∈ leading I := by
    rw [show A i = _ from rfl, Equiv.symm_apply_apply]
    exact hsub (e i).property
  refine ⟨_,A,hA,fun m => ⟨fun h => ?_,fun h => ?_⟩⟩
  · have h' := power_subset A I hA 1 m h
    rwa [pow_one] at h'
  · obtain ⟨b,hb,hle⟩ := hcover _ h
    apply Newton.mem_power_one_iff.mpr
    refine ⟨e.symm ⟨b,hb⟩,?_⟩
    intro j
    simp only [A,Equiv.apply_symm_apply]
    simpa using hle j

theorem pure_of_finite {I : Ideal (Polys k d)} {A : Fin s → Fin d → ℕ}
    (hf : (leading I)ᶜ.Finite)
    (he : ∀ m, m ∈ Newton.powerExponents A 1 ↔ Finsupp.equivFunOnFinite.symm m ∈ leading I) :
    Newton.PurePowers A := by
  intro j
  obtain ⟨b,hb⟩ := (hf.image (fun e => e j)).exists_notMem
  refine ⟨b,(he _).mpr (by_contra fun hn => hb ?_)⟩
  exact ⟨_,hn,by simp⟩

theorem pure_of_axes {I : Ideal (Polys k d)} {A : Fin s → Fin d → ℕ}
    (hx : ∃ b : ℕ, ∀ i, (X i)^b ∈ I)
    (he : ∀ m, m ∈ Newton.powerExponents A 1 ↔ Finsupp.equivFunOnFinite.symm m ∈ leading I) :
    Newton.PurePowers A := by
  obtain ⟨b,hb⟩ := hx
  intro i
  refine ⟨b,(he _).mpr ⟨_,hb i,pow_ne_zero _ (X_ne_zero _),?_⟩⟩
  rw [MonomialOrder.degree_pow, MonomialOrder.degree_X]
  ext j
  simp [Finsupp.single_apply,eq_comm]

/-- All quotient lengths are controlled by the powers of a single
monomial ideal and agreement is exact for the original ideal. -/
theorem compare {I : Ideal (Polys k d)} {A : Fin s → Fin d → ℕ}
    (hp : Newton.PurePowers A)
    (hA : ∀ i, Finsupp.equivFunOnFinite.symm (A i) ∈ leading I)
    (he : ∀ m, m ∈ Newton.powerExponents A 1 ↔ Finsupp.equivFunOnFinite.symm m ∈ leading I) :
    (∀ n : ℕ, Module.Finite k (Polys k d ⧸ I^n)) ∧
    (∀ n : ℕ, Module.finrank k (Polys k d ⧸ I^n) ≤ Newton.colengthSeq A n) ∧
    Newton.colengthSeq A 1 = Module.finrank k (Polys k d ⧸ I) := by
  have hf := Series.missing_finite A (Newton.polyhedron_bounded hp)
  have hsub (n : ℕ) : (leading (I^n))ᶜ ⊆ Series.missing A n := by
    intro a ha
    obtain ⟨m,rfl⟩ := Finsupp.equivFunOnFinite.symm.surjective a
    exact ⟨m,fun h => ha (power_subset A I hA n m h),rfl⟩
  refine ⟨fun n => finite_quotient _ ((hf n).subset (hsub n)),fun n => ?_,?_⟩
  · rw [finrank_quotient,← Series.missing_ncard]
    exact Set.ncard_le_ncard (hsub n) (hf n)
  · have heq : Series.missing A 1 = (leading I)ᶜ := by
      ext a
      obtain ⟨m,rfl⟩ := Finsupp.equivFunOnFinite.symm.surjective a
      constructor
      · rintro ⟨u,hu,hu'⟩
        rw [← hu']
        exact mt (he u).mpr hu
      · intro h
        exact ⟨m,mt (he m).mp h,rfl⟩
    rw [← Series.missing_ncard,finrank_quotient,heq]

theorem initial_reduction {I : Ideal (Polys k d)}
    (h : (leading I)ᶜ.Finite ∨ ∃ b : ℕ, ∀ i, (X i)^b ∈ I) :
    ∃ (s : ℕ) (A : Fin s → Fin d → ℕ), Newton.PurePowers A ∧
      (∀ n : ℕ, Module.Finite k (Polys k d ⧸ I^n)) ∧
      (∀ n : ℕ, Module.finrank k (Polys k d ⧸ I^n) ≤ Newton.colengthSeq A n) ∧
      Newton.colengthSeq A 1 = Module.finrank k (Polys k d ⧸ I) := by
  obtain ⟨s,A,hA,he⟩ := family I
  have hp := h.elim (fun hf => pure_of_finite hf he) (fun hx => pure_of_axes hx he)
  exact ⟨s,A,hp,compare hp hA he⟩

end Orthant.Initial
#print axioms Orthant.Initial.finite_standard
#print axioms Orthant.Initial.family
#print axioms Orthant.Initial.initial_reduction
