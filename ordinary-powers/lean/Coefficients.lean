import Calibration
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Calibration for the lengths of ordinary powers
All substitutions are formal. In particular no convergence hypotheses are needed.
-/

noncomputable section
namespace Ordinary

open Finset PowerSeries Orthant.Calibration

/-- The coefficient of the mean retaining k coordinates, counting the vertical one. -/
def c (d k m : ℕ) : ℝ :=
  ((1 - (1 - Polynomial.X : Polynomial ℝ)^m)^k).coeff d

private def Y (m : ℕ) : ℝ⟦X⟧ := 1 - (1 - X)^m

private theorem Y_zero (m : ℕ) : constantCoeff (Y m) = 0 := by simp [Y]

private theorem c_eq (d k m : ℕ) : c d k m = coeff d (Y m ^ k) := by
  rw [c, ← Polynomial.coeff_coe]
  simp only [Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X, Y]

private theorem coeff_inv (N k : ℕ) :
    coeff (k+1) (invOneSubPow ℝ N).val = hingeCount N k := by
  cases N with
  | zero => simp [invOneSubPow_zero, coeff_one, hingeCount]
  | succ N =>
    rw [invOneSubPow_val_succ_eq_mk_add_choose, coeff_mk, Nat.choose_symm_add, hingeCount,
      show N + (k+1) = N.succ + k by omega]

private theorem subst_inv (m N : ℕ) :
    subst (Y m) (invOneSubPow ℝ N).val = (invOneSubPow ℝ (m*N)).val := by
  have hy := HasSubst.of_constantCoeff_zero' (Y_zero m)
  have h := (invOneSubPow ℝ N).val_inv
  rw [invOneSubPow_inv_eq_one_sub_pow] at h
  have h' := congrArg (substAlgHom (R := ℝ) hy) h
  rw [map_mul, map_pow, map_sub, map_one, substAlgHom_X, coe_substAlgHom] at h'
  change subst (Y m) (invOneSubPow ℝ N).val * (1 - Y m)^N = 1 at h'
  rw [show 1 - Y m = (1 - X)^m by unfold Y; rw [sub_sub_cancel],
    ← pow_mul, ← invOneSubPow_inv_eq_one_sub_pow] at h'
  have hf := congrArg (fun z : ℝ⟦X⟧ => z * (invOneSubPow ℝ (m*N)).val) h'
  rw [mul_assoc, Units.inv_val, mul_one, one_mul] at hf
  exact hf

/-- The formal substitution is a finite sum in each fixed degree. -/
private theorem coeff_Y (m d : ℕ) (f : ℝ⟦X⟧) :
    coeff d (subst (Y m) f) = ∑ k ∈ range (d+1), c d k m * coeff k f := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' (Y_zero m)),
    finsum_eq_sum_of_support_subset _ (s := range (d+1))]
  · exact sum_congr rfl (fun k _ => by rw [c_eq, smul_eq_mul, mul_comm])
  · intro k hk
    apply mem_range_succ_iff.mpr
    by_contra! h
    have hd := X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (X_dvd_iff.mpr (Y_zero m)) k) d h
    exact hk (by simp only [hd, smul_zero])

/-- Calibration in every dimension and at every height, including height zero. -/
theorem c_hinge (p m N : ℕ) :
    ∑ k ∈ range (p+1), c (p+1) (k+1) m * hingeCount N k = hingeCount (m*N) p := by
  have h := coeff_Y m (p+1) (invOneSubPow ℝ N).val
  rw [subst_inv, coeff_inv, sum_range_succ', c_eq _ 0, pow_zero, coeff_one,
    ite_eq_right (Nat.succ_ne_zero _), zero_mul, add_zero] at h
  simpa only [coeff_inv] using h.symm

#print axioms c_hinge

variable {α β : Type*}

/-- Only the first p+1 heights are required to characterize the coefficients. -/
theorem coeff_unique {p m : ℕ} {b : ℕ → ℝ}
    (h : ∀ N, 1 ≤ N → N ≤ p+1 →
      ∑ k ∈ range (p+1), b k * hingeCount N k = hingeCount (m*N) p)
    (k : ℕ) (hk : k ≤ p) :
    b k = c (p+1) (k+1) m :=
  hinge_unique (d := p+1) (b := fun j => c (p+1) (j+1) m)
    (fun N hN hN' => (h N hN hN').trans (c_hinge p m N).symm)
    k (Nat.lt_succ_of_le hk)

/-- Formula (2) on a table of coordinate sections. -/
def projection (m : ℕ) (S : Finset α) (f : Finset α → ℝ) : ℝ :=
  ∑ k ∈ range (S.card+1), c (S.card+1) (k+1) m * Orthant.Stirling.mean S k f

/-- Calibration on hinges determines the value on any section table. -/
theorem projection_of_hinges {S : Finset α} {m : ℕ} {b : ℕ → ℝ}
    (h : ∀ N, 1 ≤ N → N ≤ S.card+1 →
      combination S b (hinge N) = hingeCount (m*N) S.card)
    (f : Finset α → ℝ) :
    combination S b f = projection m S f := by
  simp only [combination_hinge] at h
  exact sum_congr rfl (fun k hk => by rw [coeff_unique h k (mem_range_succ_iff.mp hk)])

variable [DecidableEq α]

/-- Test the symmetric point weights on the lattice, then apply the resulting
section formula to an arbitrary finite set of column labels. -/
theorem weighted_projection {S : Finset α} {m : ℕ} {w : ℕ → ℝ}
    (h : ∀ N, 1 ≤ N → N ≤ S.card+1 →
      weighted S w (simplex S N) Finsupp.support (height N) = hingeCount (m*N) S.card)
    (A : Finset β) (M : β → Finset α) (g : β → ℝ)
    (hM : ∀ z ∈ A, M z ⊆ S) :
    weighted S w A M g = projection m S (table A M g) := by
  rw [weighted_combination S w A M g hM]
  refine projection_of_hinges ?_ _
  intro n hn hn'
  rw [← h n hn hn', weighted_combination S w _ _ _ (fun _ hm => (mem_simplex.mp hm).2)]
  refine sum_congr rfl (fun k _ => ?_)
  unfold Orthant.Stirling.mean
  congr 2
  exact sum_congr rfl (fun U hu => (hinge_table (mem_powersetCard.mp hu).1 n).symm)

#print axioms coeff_unique
#print axioms projection_of_hinges
#print axioms weighted_projection


private theorem expansion (f : Polynomial ℝ) (k d : ℕ) :
    ((1 - f)^k).coeff d = ∑ j ∈ range (k+1),
      (-1 : ℝ)^j * (f^j).coeff d * (k.choose j : ℝ) := by
  rw [sub_eq_add_neg, add_comm, add_pow, ← Polynomial.lcoeff_apply, map_sum]
  refine sum_congr rfl (fun j _ => ?_)
  rw [Polynomial.lcoeff_apply, one_pow, mul_one, neg_pow, Polynomial.coeff_mul_natCast,
    ← Polynomial.C_1, ← Polynomial.C_neg, ← Polynomial.C_pow, Polynomial.coeff_C_mul]

private theorem one_sub_X_coeff (n d : ℕ) :
    ((1 - Polynomial.X : Polynomial ℝ)^n).coeff d = (-1 : ℝ)^d * (n.choose d : ℝ) := by
  rw [expansion, sum_eq_single d, Polynomial.coeff_X_pow_self, mul_one]
  · intro j _ hj
    simp [Polynomial.coeff_X_pow, hj.symm]
  · intro hn
    rw [Nat.choose_eq_zero_of_lt (by simp only [mem_range, not_lt] at hn; omega),
      Nat.cast_zero, mul_zero]

/-- The finite binomial expression used to take the leading term. -/
theorem c_binomial (d k m : ℕ) :
    c d k m = ∑ j ∈ range (k+1),
      (-1 : ℝ)^(d+j) * (k.choose j : ℝ) * ((m*j).choose d : ℝ) := by
  rw [c, expansion]
  refine sum_congr rfl (fun j _ => ?_)
  rw [← pow_mul, one_sub_X_coeff, pow_add]
  ring

#print axioms c_binomial

end Ordinary

