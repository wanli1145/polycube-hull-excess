import Standard
import Initial

/-! Dimension comparison for powers of a polynomial ideal of finite colength. -/

open MonomialOrder MvPolynomial
noncomputable section
namespace Orthant.Initial

variable {d : ℕ} {k : Type*} [Field k]

/-- Powers of a witnessing polynomial multiply its leading exponent by q. -/
theorem leading_nsmul {I : Ideal (MvPolynomial (Fin d) k)} {u : Fin d →₀ ℕ}
    (hu : u ∈ leading I) (q : ℕ) : q • u ∈ leading (I ^ q) := by
  obtain ⟨f, hf, hne, rfl⟩ := hu
  exact ⟨_, Ideal.pow_mem_pow hf q, pow_ne_zero _ hne, lex.degree_pow _ _⟩

/-- A standard exponent of a power descends by coordinatewise Euclidean division. -/
theorem standard_div {I : Ideal (MvPolynomial (Fin d) k)} {q : ℕ} {m : Fin d →₀ ℕ}
    (hm : m ∈ (leading (I^q))ᶜ) :
    Finsupp.equivFunOnFinite.symm (fun i => m i / q) ∈ (leading I)ᶜ := by
  intro hu
  apply hm
  apply leading_upper _ _ (leading_nsmul hu q)
  refine Finsupp.le_def.mpr fun i => ?_
  simpa only [Finsupp.smul_apply, Finsupp.equivFunOnFinite_symm_apply_apply,
    nsmul_eq_mul, Nat.cast_id] using Nat.mul_div_le (m i) q

/-- Encode a standard exponent by its residues and its quotient exponent. -/
theorem standard_pow_count (I : Ideal (MvPolynomial (Fin d) k))
    (hf : (leading I)ᶜ.Finite) {q : ℕ} (hq : 1 ≤ q) :
    (leading (I^q))ᶜ.Finite ∧ (leading (I^q))ᶜ.ncard ≤ q^d * (leading I)ᶜ.ncard := by
  let code : ↥((leading (I^q))ᶜ) → (Fin d → Fin q) × ↥((leading I)ᶜ) :=
    fun m => (fun i => ⟨m.val i % q, Nat.mod_lt _ hq⟩, ⟨_, standard_div m.property⟩)
  have hinj : Function.Injective code := by
    intro a b hab
    apply Subtype.ext
    ext i
    have hmod : a.val i % q = b.val i % q :=
      congrArg (fun y => (y.1 i).val) hab
    have hdiv : a.val i / q = b.val i / q :=
      congrArg (fun y => y.2.val i) hab
    calc
      a.val i = q * (a.val i / q) + a.val i % q := (Nat.div_add_mod _ _).symm
      _ = q * (b.val i / q) + b.val i % q := by rw [hdiv, hmod]
      _ = b.val i := Nat.div_add_mod _ _
  have : Finite ↥((leading I)ᶜ) := hf
  refine ⟨Set.finite_coe_iff.mp (Finite.of_injective code hinj), ?_⟩
  have h := Nat.card_le_card_of_injective code hinj
  rw [Nat.card_prod, Nat.card_coe_set_eq, Nat.card_coe_set_eq,
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h
  exact h

variable (I : Ideal (MvPolynomial (Fin d) k)) (hf : (leading I)ᶜ.Finite)
include hf

/-- All powers have finitely many standard exponents, including the unit ideal at n=0. -/
theorem finite_standard_pow (n : ℕ) : (leading (I^n))ᶜ.Finite := by
  cases n with
  | zero =>
    have he : (leading (I^0))ᶜ = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro m hm
      have hl : (0 : Fin d →₀ ℕ) ∈ leading (I^0) :=
        ⟨1, by rw [pow_zero, Ideal.one_eq_top]; trivial, one_ne_zero, lex.degree_one⟩
      exact hm (leading_upper _ (Finsupp.le_def.mpr fun _ => Nat.zero_le _) hl)
    rw [he]
    exact Set.finite_empty
  | succ j => exact (standard_pow_count I hf (Nat.succ_pos j)).1

theorem finite_quotient_pow (n : ℕ) :
    Module.Finite k (MvPolynomial (Fin d) k ⧸ I^n) :=
  finite_quotient _ (finite_standard_pow I hf n)

theorem finrank_pow_le {q : ℕ} (hq : 1 ≤ q) :
    Module.finrank k (MvPolynomial (Fin d) k ⧸ I^q) ≤
      q^d * Module.finrank k (MvPolynomial (Fin d) k ⧸ I) := by
  rw [finrank_quotient, finrank_quotient]
  exact (standard_pow_count I hf hq).2

theorem finrank_pow_mul_le (n : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    Module.finrank k (MvPolynomial (Fin d) k ⧸ I^(n*q)) ≤
      q^d * Module.finrank k (MvPolynomial (Fin d) k ⧸ I^n) := by
  rw [pow_mul]
  exact finrank_pow_le (I^n) (finite_standard_pow I hf n) hq

theorem finrank_pow_mono :
    Monotone (fun n : ℕ => Module.finrank k (MvPolynomial (Fin d) k ⧸ I^n)) := by
  intro m n hmn
  dsimp only
  rw [finrank_quotient, finrank_quotient]
  apply Set.ncard_le_ncard _ (finite_standard_pow I hf n)
  apply Set.compl_subset_compl.mpr
  rintro u ⟨f, hf', hne, he⟩
  exact ⟨f, Ideal.pow_le_pow_right hmn hf', hne, he⟩

#print axioms leading_nsmul
#print axioms standard_div
#print axioms standard_pow_count
#print axioms finite_standard_pow
#print axioms finite_quotient_pow
#print axioms finrank_pow_le
#print axioms finrank_pow_mul_le
#print axioms finrank_pow_mono

end Orthant.Initial
