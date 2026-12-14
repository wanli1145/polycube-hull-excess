import Allocation

/-! A cyclic allocation whose rows have balanced numbers of carries. -/
open Finset
noncomputable section
namespace Ordinary

variable {p m : ℕ}

private def rotateBy (hm : 0 < m) (t : ℕ) : Equiv.Perm (Fin m) :=
  letI : NeZero m := ⟨hm.ne'⟩
  Equiv.addRight (⟨t % m, Nat.mod_lt _ hm⟩ : Fin m)

private theorem rotateBy_val (hm : 0 < m) (t : ℕ) (b : Fin m) :
    (rotateBy hm t b).val = (b.val + t) % m := by
  change (b + (⟨t % m, Nat.mod_lt _ hm⟩ : Fin m)).val = _
  rw [Fin.val_add]
  exact Nat.add_mod_mod _ _ _

private def extend (f : Fin p → ℕ) (i : ℕ) : ℕ :=
  if h : i < p then f ⟨i, h⟩ else 0

private theorem extend_sum (f : Fin p → ℕ) :
    (∑ i ∈ range p, extend f i) = ∑ i, f i := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp [extend]

/-- Rotate by the inclusive prefix so a row receives one bump precisely
when its running sum wraps around modulo m. -/
def cyclePlan (hm : 0 < m) : Plan p m :=
  fun r i => rotateBy hm (∑ j ∈ range (i.val + 1), extend (fun k => (r k).val) j)

private theorem div_step (hm : 0 < m) (a d : ℕ) (hd : d < m) :
    a / m + (if (a + d) % m < d then 1 else 0) = (a + d) / m := by
  rw [Nat.add_div hm, Nat.div_eq_of_lt hd, add_zero, Nat.mod_eq_of_lt hd, ← Nat.mod_add_mod]
  have ha := Nat.mod_lt a hm
  by_cases h : m ≤ a % m + d
  · rw [ite_eq_left h, Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega), ite_eq_left (by omega)]
  · rw [ite_eq_right h, Nat.mod_eq_of_lt (by omega), ite_eq_right (by omega)]

theorem cyclePlan_balanced (hm : 0 < m) (r : Residues p m) (b : Fin m) :
    (∑ i, bump (cyclePlan hm) r b i) = (b.val + ∑ i, (r i).val) / m := by
  let f := fun i => (r i).val
  have H (n : ℕ) (hn : n ≤ p) :
      (∑ j ∈ range n, extend (bump (cyclePlan hm) r b) j) =
        (b.val + ∑ j ∈ range n, extend f j) / m := by
    induction n with
    | zero => simp [Nat.div_eq_of_lt b.isLt]
    | succ n ih =>
      have h : n < p := hn
      rw [sum_range_succ, sum_range_succ, ih (by omega), ← add_assoc]
      rw [extend, dite_eq_left h, bump, cyclePlan, rotateBy_val]
      simp only [sum_range_succ, extend, dite_eq_left h, ← add_assoc]
      exact div_step hm _ _ (r ⟨n, h⟩).isLt
  simpa only [extend_sum] using H p le_rfl

theorem sum_cycle_div (hm : 0 < m) (t : ℕ) :
    (∑ b : Fin m, (b.val + t) / m) = t := by
  have hs : (∑ b : Fin m, (b.val + t) % m) = ∑ b : Fin m, b.val := by
    simpa only [rotateBy_val] using (Equiv.sum_comp (rotateBy hm t) Fin.val)
  apply Nat.eq_of_mul_eq_mul_left hm
  apply Nat.add_right_cancel (m := ∑ b : Fin m, b.val)
  rw [← hs, mul_sum, ← sum_add_distrib]
  simp only [Nat.div_add_mod, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  rw [hs, add_comm]

/-- Natural subtraction includes the heights where the entire sum vanishes. -/
theorem sum_cycle_sub_div (hm : 0 < m) (N t : ℕ) :
    (∑ b : Fin m, (N - (b.val + t) / m)) = m * N - t := by
  by_cases ht : t ≤ m * N
  · have hb (b : Fin m) (_ : b ∈ (univ : Finset (Fin m))) : (b.val + t) / m ≤ N := by
      apply Nat.lt_succ_iff.mp
      rw [Nat.div_lt_iff_lt_mul hm, Nat.succ_mul, mul_comm N m]
      omega
    rw [sum_tsub_distrib univ hb, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
      sum_cycle_div hm]
  · rw [Nat.sub_eq_zero_of_le (by omega : m * N ≤ t)]
    refine sum_eq_zero (fun b _ => Nat.sub_eq_zero_of_le ?_)
    rw [Nat.le_div_iff_mul_le hm, mul_comm]
    omega

#print axioms cyclePlan_balanced
#print axioms sum_cycle_div
#print axioms sum_cycle_sub_div

end Ordinary
