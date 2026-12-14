import SeriesDefs
import Monomial

/-!
Restriction to the coordinate section retaining S and the height coordinate 0
amounts to adding precisely the variables indexed by its complement.
-/

open MvPowerSeries Finset
noncomputable section
namespace Orthant.Series

variable {p s : ℕ}

def removedVars (k : Type*) [Field k] (S : Finset (Fin p)) : Ideal (MvPowerSeries (Fin (p+1)) k) :=
  Ideal.span ((fun i : Fin p => (X i.succ : MvPowerSeries (Fin (p+1)) k)) '' {i | i ∉ S})

def sectionGenerators (A : Fin s → Fin (p+1) → ℕ) (S : Finset (Fin p)) :
    Set (Fin (p+1) →₀ ℕ) :=
  Set.range (fun i => Finsupp.equivFunOnFinite.symm (A i)) ∪
    (fun i : Fin p => Finsupp.single i.succ 1) '' {i | i ∉ S}

theorem generators_finite (A : Fin s → Fin (p+1) → ℕ) (S : Finset (Fin p)) :
    (sectionGenerators A S).Finite :=
  (Set.finite_range _).union ((Set.toFinite _).image _)

theorem section_ideal (k : Type*) [Field k] (A : Fin s → Fin (p+1) → ℕ)
    (S : Finset (Fin p)) :
    monomialIdeal k (sectionGenerators A S) =
    monomialIdeal k (Set.range (fun i => Finsupp.equivFunOnFinite.symm (A i))) ⊔ removedVars k S := by
  rw [monomialIdeal,sectionGenerators,Set.image_union,Ideal.span_union,Set.image_image]
  rfl

def omitted (A : Fin s → Fin (p+1) → ℕ) (S : Finset (Fin p)) :=
  {m : Fin (p+1) → ℕ | m ∉ Newton.powerExponents A 1 ∧
    ∀ i : Fin p, i ∉ S → m i.succ = 0}

theorem omitted_finite {A : Fin s → Fin (p+1) → ℕ} (h : Newton.PurePowers A)
    (S : Finset (Fin p)) : (omitted A S).Finite := by
  have hsub := (Newton.sites_sandwich A (n:=1) le_rfl).2
  exact (Newton.sites_finite A (Newton.polyhedron_bounded h) (n:=1+s) (by omega)).subset
    (fun _ hm => hsub hm.1)

def uncovered (A : Fin s → Fin (p+1) → ℕ) (S : Finset (Fin p)) :=
  {a | ∃ e ∈ sectionGenerators A S, e ≤ a}ᶜ

theorem uncovered_eq (A : Fin s → Fin (p+1) → ℕ) (S : Finset (Fin p)) :
    uncovered A S = Finsupp.equivFunOnFinite ⁻¹' omitted A S := by
  ext a
  have he (i : Fin s) :
      Finsupp.equivFunOnFinite.symm (A i) ≤ a ↔ A i ≤ Finsupp.equivFunOnFinite a := by
    have h (j : Fin (p+1)) : (Finsupp.equivFunOnFinite.symm (A i)) j = A i j :=
      congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (A i)) j
    change (∀ j, Finsupp.equivFunOnFinite.symm (A i) j ≤ a j) ↔ (∀ j, A i j ≤ a j)
    simp only [h]
  simp only [uncovered,Set.mem_compl_iff,Set.mem_ofPred_eq,sectionGenerators,
    Set.mem_union,Set.mem_range,Set.mem_image,Set.mem_preimage,omitted,Newton.mem_power_one_iff]
  constructor
  · intro h
    constructor
    · rintro ⟨i,hi⟩
      exact h ⟨_,Or.inl ⟨i,rfl⟩,(he i).mpr hi⟩
    · intro i hi
      by_contra hn
      exact h ⟨_,Or.inr ⟨i,hi,rfl⟩,Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hn)⟩
  · rintro ⟨h,hs⟩ ⟨e, (⟨i,rfl⟩|⟨i,hi,rfl⟩),h'⟩
    · exact h ⟨i,(he i).mp h'⟩
    · exact (Nat.ne_of_gt (Finsupp.single_le_iff.mp h')) (hs i hi)

theorem uncovered_finite {A : Fin s → Fin (p+1) → ℕ} (h : Newton.PurePowers A)
    (S : Finset (Fin p)) : (uncovered A S).Finite := by
  rw [uncovered_eq]
  exact (omitted_finite h S).preimage Finsupp.equivFunOnFinite.injective.injOn

theorem uncovered_card (A : Fin s → Fin (p+1) → ℕ) (S : Finset (Fin p)) :
    (uncovered A S).ncard = (omitted A S).ncard := by
  rw [uncovered_eq]
  exact Set.ncard_preimage_of_injective_subset_range Finsupp.equivFunOnFinite.injective
    (fun m _ => Finsupp.equivFunOnFinite.surjective m)

end Orthant.Series
#print axioms Orthant.Series.section_ideal
#print axioms Orthant.Series.uncovered_eq
#print axioms Orthant.Series.uncovered_finite
#print axioms Orthant.Series.uncovered_card
