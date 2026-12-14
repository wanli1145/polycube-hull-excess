import Standard
import Initial

/-! A codimension-one bound from a single nonzero polynomial. -/

open MonomialOrder MvPolynomial
noncomputable section
namespace Orthant.Initial
variable {p : ℕ} {k : Type*} [Field k]


/-- Count lattice points in a box which fail to dominate a given exponent.
Record one deficient coordinate and its value, then all other coordinates. -/
theorem count_deficient {E : Set (Fin (p+1) →₀ ℕ)} (L : ℕ) (u : Fin (p+1) →₀ ℕ)
    (hbox : ∀ m ∈ E, ∀ i, m i < L) (hmiss : ∀ m ∈ E, ¬u ≤ m) :
    E.Finite ∧ E.ncard ≤ (∑ i, u i) * L ^ p := by
  classical
  have hex (m : ↥E) : ∃ i, m.val i < u i := by
    have hm := hmiss m m.property
    simpa only [Finsupp.le_def, not_forall, not_le] using hm
  choose idx hidx using hex
  let code : ↥E → (Σ i, Fin (u i)) × (Fin p → Fin L) := fun m =>
    (⟨idx m, ⟨m.val (idx m), hidx m⟩⟩,
      fun j => ⟨m.val ((idx m).succAbove j), hbox _ m.property _⟩)
  have hinj : Function.Injective code := by
    intro a b hab
    have he1 : idx a = idx b := congrArg (fun y => y.1.1) hab
    have he2 : a.val (idx a) = b.val (idx b) := congrArg (fun y => y.1.2.val) hab
    have he3 (j : Fin p) :
        a.val ((idx a).succAbove j) = b.val ((idx b).succAbove j) :=
      congrArg (fun y => (y.2 j).val) hab
    rw [← he1] at he2 he3
    apply Subtype.ext
    exact Finsupp.ext (fun i => Fin.succAboveCases (idx a) he2 he3 i)
  have : Finite ↥E := Finite.of_injective code hinj
  refine ⟨Set.toFinite E, ?_⟩
  have h := Nat.card_le_card_of_injective code hinj
  rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at h
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_sigma, Fintype.card_fin] using h

/-- Every standard monomial avoids each pure power contained in the ideal. -/
theorem standard_lt_of_X_pow_mem {d : ℕ} {I : Ideal (MvPolynomial (Fin d) k)}
    {m : Fin d →₀ ℕ} (hm : m ∈ (leading I)ᶜ) {i : Fin d} {b : ℕ}
    (ht : X i ^ b ∈ I) : m i < b := by
  by_contra! hle
  have hl : Finsupp.single i b ∈ leading I := by
    refine ⟨_, ht, pow_ne_zero b (X_ne_zero i), ?_⟩
    rw [lex.degree_pow, lex.degree_X, Finsupp.smul_single]
    simp
  exact hm (leading_upper I (Finsupp.single_le_iff.mpr hle) hl)

/-- An arbitrary nonzero equation cuts the exponent box down by one dimension.
Neither the ideal nor the equation needs to be homogeneous. -/
theorem hypersurface_estimate {I : Ideal (MvPolynomial (Fin (p+1)) k)} {b : ℕ}
    (hbox : ∀ i, X i ^ b ∈ I) {h : MvPolynomial (Fin (p+1)) k}
    (hh : h ≠ 0) (hmem : h ∈ I) :
    Module.Finite k (MvPolynomial (Fin (p+1)) k ⧸ I) ∧
    Module.finrank k (MvPolynomial (Fin (p+1)) k ⧸ I) ≤
      (∑ i, lex.degree h i) * b ^ p := by
  have hl : lex.degree h ∈ leading I := ⟨h, hmem, hh, rfl⟩
  obtain ⟨hf, hc⟩ := count_deficient (E := (leading I)ᶜ) b (lex.degree h)
    (fun _ hm i => standard_lt_of_X_pow_mem hm (hbox i))
    (fun _ hm hle => hm (leading_upper I hle hl))
  exact ⟨finite_quotient I hf, (finrank_quotient I).trans_le hc⟩

/-- A fixed nonzero polynomial gives an explicit, uniform error of order
`n^p` in a polynomial ring in `p+1` variables, even for `n = 0`. -/
theorem hypersurface_bound {a : Ideal (MvPolynomial (Fin (p+1)) k)} {b : ℕ}
    (ha : ∀ i, X i ^ b ∈ a) {h : MvPolynomial (Fin (p+1)) k} (hh : h ≠ 0) :
    ∃ c : ℕ, ∀ n : ℕ,
      Module.Finite k (MvPolynomial (Fin (p+1)) k ⧸ (a^n ⊔ Ideal.span {h})) ∧
      Module.finrank k (MvPolynomial (Fin (p+1)) k ⧸ (a^n ⊔ Ideal.span {h})) ≤ c * n^p := by
  refine ⟨(∑ i, lex.degree h i) * b^p, fun n => ?_⟩
  rw [mul_assoc, ← mul_pow]
  apply hypersurface_estimate _ hh (Ideal.mem_sup_right (Ideal.mem_span_singleton_self h))
  intro i
  rw [pow_mul]
  exact Ideal.mem_sup_left (Ideal.pow_mem_pow (ha i) n)

#print axioms count_deficient
#print axioms standard_lt_of_X_pow_mem
#print axioms hypersurface_estimate
#print axioms hypersurface_bound

end Orthant.Initial
