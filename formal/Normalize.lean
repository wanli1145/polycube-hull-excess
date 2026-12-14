import Eliminate

/-! Repeated linear elimination, with explicit control of the shift of the powers. -/

open MvPolynomial
noncomputable section
namespace Orthant.Elimination

variable {k G : Type*} [Field k] [CommRing G] [Algebra k G] {s t d q : ℕ}

/-- One reduction step at level q gives the full sequence of inclusions. -/
theorem shifted_powers {J B : Ideal G} (h : J^(q+1) ≤ B * J^q) (n : ℕ) :
    J^(n+q) ≤ B^n := by
  have aux (i : ℕ) : J^(i+q) ≤ B^i * J^q := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.succ_add,pow_succ,pow_succ,mul_assoc]
      refine (Ideal.mul_mono ih (le_refl J)).trans ?_
      rw [mul_assoc,← pow_succ]
      exact Ideal.mul_mono le_rfl h
  exact (aux n).trans Ideal.mul_le_left

/-- Zero padding does not change the generated ideal or algebra. -/
theorem pad (k : Type*) [Field k] [Algebra k G] (u : Fin t → G) (ht : t ≤ d) :
    ∃ z : Fin d → G, Ideal.span (Set.range z) = Ideal.span (Set.range u) ∧
      Algebra.adjoin k (Set.range z) = Algebra.adjoin k (Set.range u) := by
  let z := fun j : Fin d => if hj : j.val < t then u ⟨j.val,hj⟩ else 0
  have hin : Set.range u ⊆ Set.range z := by
    rintro _ ⟨i,rfl⟩
    exact ⟨i.castLE ht, by simp [z,i.isLt]⟩
  have hout : Set.range z ⊆ insert 0 (Set.range u) := by
    rintro _ ⟨i,rfl⟩
    by_cases hi : i.val < t
    · exact Set.mem_insert_of_mem _ ⟨⟨i.val,hi⟩,by simp [z,hi]⟩
    · simp [z,hi]
  refine ⟨z, le_antisymm (Ideal.span_le.mpr (hout.trans ?_)) (Ideal.span_mono hin),
    le_antisymm (Algebra.adjoin_le (hout.trans ?_)) (Algebra.adjoin_mono hin)⟩
  · exact Set.insert_subset (zero_mem _) Ideal.subset_span
  · exact Set.insert_subset (zero_mem _) Algebra.subset_adjoin

/-- Relations are only needed for families already produced by the reductions. -/
theorem normalize [Infinite k] (d : ℕ) (y : Fin s → G) {m : Ideal G}
    (hgen : Algebra.adjoin k (Set.range y) = ⊤) (hm : Ideal.span (Set.range y) = m)
    (hrel : ∀ t, d < t → ∀ z : Fin t → G,
      Submodule.span k (Set.range z) ≤ Submodule.span k (Set.range y) →
      (∃ b : ℕ, ∀ n : ℕ, m^(n+b) ≤ Ideal.span (Set.range z)^n) →
      Module.Finite (Algebra.adjoin k (Set.range z)) G →
      ∃ q : ℕ, ∃ F : MvPolynomial (Fin t) k,
        F.IsHomogeneous q ∧ F ≠ 0 ∧ aeval z F = 0) :
    ∃ z : Fin d → G, Ideal.span (Set.range z) ≤ m ∧
      (∃ b : ℕ, ∀ n : ℕ, m^(n+b) ≤ Ideal.span (Set.range z)^n) ∧
      Module.Finite (Algebra.adjoin k (Set.range z)) G := by
  suffices aux : ∀ t, ∀ u : Fin t → G,
      Submodule.span k (Set.range u) ≤ Submodule.span k (Set.range y) →
      Ideal.span (Set.range u) ≤ m →
      (∃ b : ℕ, ∀ n : ℕ, m^(n+b) ≤ Ideal.span (Set.range u)^n) →
      Module.Finite (Algebra.adjoin k (Set.range u)) G →
      ∃ z : Fin d → G, Ideal.span (Set.range z) ≤ m ∧
        (∃ b : ℕ, ∀ n : ℕ, m^(n+b) ≤ Ideal.span (Set.range z)^n) ∧
        Module.Finite (Algebra.adjoin k (Set.range z)) G by
    apply aux s y le_rfl hm.le ⟨0, fun n => by simp [hm]⟩
    rw [hgen]
    exact Module.Finite.of_surjective (Algebra.linearMap (⊤ : Subalgebra k G) G)
      (fun x => ⟨⟨x, trivial⟩,rfl⟩)
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro u hu hu' hs hf
    by_cases ht : t ≤ d
    · obtain ⟨z,hz,hz'⟩ := pad k u ht
      exact ⟨z, by rw [hz]; exact hu', by rw [hz]; exact hs, by rw [hz']; exact hf⟩
    cases t with
    | zero => exact (ht (Nat.zero_le _)).elim
    | succ t =>
      obtain ⟨q,F,hF,hne,hvan⟩ := hrel _ (lt_of_not_ge ht) u hu hs hf
      obtain ⟨v,hv,hv',hr,hvfin⟩ := eliminate u hF hne hvan
      refine ih t (Nat.lt_succ_self _) v (hv.trans hu) (hv'.trans hu') ?_ (hvfin hf)
      obtain ⟨b,hb⟩ := hs
      refine ⟨q+b,fun n => ?_⟩
      rw [← Nat.add_assoc]
      exact (hb (n+q)).trans (shifted_powers hr n)

#print axioms shifted_powers
#print axioms pad
#print axioms normalize

end Orthant.Elimination
