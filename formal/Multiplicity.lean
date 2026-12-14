import Length

/-!
# A multiplicity limit by integer scaling

A monotone sequence L with L(nq) ≤ q^d L(n) for positive integers n,q
has normalized limit equal to the infimum over all positive indices.
No eventual polynomial formula is needed.
-/

open Filter Topology
noncomputable section
namespace Orthant.Length

variable {d : ℕ} {L : ℕ → ℕ}

def normalized (d : ℕ) (L : ℕ → ℕ) (n : ℕ) : ℝ :=
  (d.factorial : ℝ) * (L n : ℝ) / (n : ℝ)^d

/-- Round N up to the next multiple of n and bound the extra factor. -/
lemma normalized_le_shift (hm : Monotone L)
    (hs : ∀ n q : ℕ, 1 ≤ n → 1 ≤ q → L (n*q) ≤ q^d * L n)
    {n : ℕ} (hn : 1 ≤ n) (N : ℕ) :
    normalized d L N ≤ normalized d L n * (((N+n : ℕ) : ℝ) / (N : ℝ))^d := by
  let q := N / n + 1
  have hq : n*q ≤ N+n := by
    rw [show q = N / n + 1 from rfl, Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le N n) n
  have hcomp : L N * n^d ≤ L n * (N+n)^d := by
    calc
      L N * n^d ≤ (q^d * L n) * n^d :=
        Nat.mul_le_mul_right _ ((hm (Nat.lt_mul_div_succ N hn).le).trans
          (hs n q hn (Nat.succ_pos _)))
      _ = L n * (n*q)^d := by rw [mul_pow]; ring
      _ ≤ L n * (N+n)^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq d)
  have hr : (L N : ℝ) * (n : ℝ)^d ≤ (L n : ℝ) * ((N+n : ℕ) : ℝ)^d := by
    exact_mod_cast hcomp
  have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  unfold normalized
  rw [div_pow, div_mul_div_comm, mul_assoc]
  calc
    _ = (d.factorial : ℝ) * ((L N : ℝ) * (n : ℝ)^d) / ((n : ℝ)^d * (N : ℝ)^d) := by
      rw [← mul_assoc, mul_comm ((n : ℝ)^d), mul_div_mul_right _ _ (pow_ne_zero d hn')]
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _))
      (by positivity)

/-- The normalized limit equals the infimum, including the case d = 0. -/
theorem multiplicity_inf (hm : Monotone L)
    (hs : ∀ n q : ℕ, 1 ≤ n → 1 ≤ q → L (n*q) ≤ q^d * L n) :
    HasMultiplicity d L (sInf (normalized d L '' Set.Ici 1)) := by
  let A := normalized d L '' Set.Ici 1
  have hA : BddBelow A := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, -, rfl⟩
    unfold normalized
    positivity
  change Tendsto (normalized d L) atTop (𝓝 (sInf A))
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact hb.trans_le (csInf_le hA ⟨N,hN,rfl⟩)
  · intro b hb
    obtain ⟨_,⟨n,hn,rfl⟩,hlt⟩ := exists_lt_of_csInf_lt
      (show A.Nonempty from Set.nonempty_Ici.image _) hb
    have hratio : Tendsto (fun N : ℕ => ((N+n : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
      have h := ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
        (n : ℝ)).const_add 1
      rw [mul_zero, add_zero] at h
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN' : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
      rw [Nat.cast_add, add_div, div_self hN', ← mul_div_assoc, mul_one]
    have hupper := (hratio.pow d).const_mul (normalized d L n)
    rw [one_pow, mul_one] at hupper
    filter_upwards [hupper.eventually_lt_const hlt] with N hN
    exact (normalized_le_shift hm hs hn N).trans_lt hN

theorem multiplicity_of_scaling (hm : Monotone L)
    (hs : ∀ n q : ℕ, 1 ≤ n → 1 ≤ q → L (n*q) ≤ q^d * L n) :
    ∃ e : ℝ, HasMultiplicity d L e :=
  ⟨_,multiplicity_inf hm hs⟩

end Orthant.Length

#print axioms Orthant.Length.multiplicity_inf
#print axioms Orthant.Length.multiplicity_of_scaling
