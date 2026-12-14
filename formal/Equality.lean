import Simplex
import Slabs
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.NatCard
import Mathlib.Tactic.Positivity

open MeasureTheory Set OrthantSlabs
open scoped ENNReal
namespace Corner

/-!
Two equality arguments for corner cuts. The first upgrades null symmetric
difference to pointwise equality. The second counts the natural lattice
points of the isotropic simplex with its top hyperplane excluded.
-/

variable {d : ℕ} {K L : Set (Fin d → ℝ)} {F : Fin d → ℝ}

/-- A point in cut K but not in cut L has a positive-volume box above it
in the same difference. Only K needs to be closed, and only L upper. -/
theorem cut_subset_of_diff_null (hK : IsClosed K) (hL : IsUpperSet L)
    (hnull : volume (cut K \ cut L) = 0) : cut K ⊆ cut L := by
  intro x hx
  refine ⟨hx.1, ?_⟩
  intro hxL
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hK.isOpen_compl x hx.2
  let z : Fin d → ℝ := fun i => x i + ε / 2
  have hxz : x ≤ z := fun i => le_add_of_nonneg_right (half_pos hε).le
  have hbox : Icc x z ⊆ cut K \ cut L := by
    intro y hy
    have hyball : y ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_pi_lt_iff hε]
      intro i
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hy.1 i))]
      have hle : y i ≤ x i + ε / 2 := hy.2 i
      exact lt_of_le_of_lt (sub_le_iff_le_add'.mpr hle) (half_lt_self hε)
    exact ⟨⟨hx.1.trans hy.1, hball hyball⟩, fun hyL => hyL.2 (hL hy.1 hxL)⟩
  have hpos : 0 < (volume (Icc x z)).toReal := by
    rw [Real.volume_Icc_pi_toReal hxz]
    apply Finset.prod_pos
    intro i _
    exact sub_pos.mpr (lt_add_of_pos_right _ (half_pos hε))
  rw [measure_mono_null hbox hnull, ENNReal.toReal_zero] at hpos
  exact lt_irrefl _ hpos

/-- Pointwise uniqueness for two closed upper complements, even when their
cuts have infinite measure. The null hypothesis here is ENNReal-valued. -/
theorem cut_eq_of_symmDiff_null (hK : IsClosed K) (hKU : IsUpperSet K)
    (hL : IsClosed L) (hLU : IsUpperSet L)
    (hnull : volume ((cut K \ cut L) ∪ (cut L \ cut K)) = 0) : cut K = cut L :=
  Subset.antisymm
    (cut_subset_of_diff_null hK hLU (measure_mono_null subset_union_left hnull))
    (cut_subset_of_diff_null hL hKU (measure_mono_null subset_union_right hnull))

/-- Equality in volume of the symmetric difference gives literal equality
of cuts. The condition K ⊆ {x | 0 ≤ x} is unnecessary because cut restricts
its argument to the orthant. Convexity is also unnecessary. -/
theorem cut_eq_simplex_of_volumeReal_symmDiff_zero
    (hK : IsClosed K) (hKU : IsUpperSet K)
    (hb : Bornology.IsBounded (cut K)) (hF : ∀ i, 0 < F i)
    (hzero : volume.real ((cut K \ simplex F) ∪ (simplex F \ cut K)) = 0) :
    cut K = simplex F := by
  have hfin : volume ((cut K \ simplex F) ∪ (simplex F \ cut K)) < ⊤ :=
    measure_union_lt_top
      (lt_of_le_of_lt (measure_mono sdiff_subset) hb.measure_lt_top)
      (lt_of_le_of_lt (measure_mono sdiff_subset) (volume_simplex_lt_top hF))
  have hnull : volume ((cut K \ simplex F) ∪ (simplex F \ cut K)) = 0 :=
    ((ENNReal.toReal_eq_zero_iff _).mp hzero).resolve_right hfin.ne
  let L : Set (Fin d → ℝ) := {x | 1 ≤ ∑ i, F i * x i}
  have hL : IsClosed L :=
    isClosed_le continuous_const (continuous_finsetSum _ fun i _ =>
      continuous_const.mul (continuous_apply i))
  have hLU : IsUpperSet L := by
    intro x y hxy hx
    exact le_trans hx (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hxy i) (hF i).le)
  have heq : simplex F = cut L := by
    ext x
    simp only [simplex, cut, L, mem_ofPred_eq, not_le]
    rfl
  rw [heq] at hnull ⊢
  exact cut_eq_of_symmDiff_null hK hKU hL hLU hnull

/-- The lattice points of Δ_T, written as natural tuples. This formulation
also makes sense at T = 0, where the strict cut is empty. -/
def deltaLattice (d : ℕ) (T : ℝ) : Set (Fin d → ℕ) :=
  {m | ∑ i, (m i : ℝ) < T}

theorem deltaLattice_eq_simplex_sites (d : ℕ) {T : ℝ} (hT : 0 < T) :
    deltaLattice d T =
      {m : Fin d → ℕ | (fun i => (m i : ℝ)) ∈ simplex (fun _ => T⁻¹)} := by
  ext m
  simp only [deltaLattice, simplex, mem_ofPred_eq, Nat.cast_nonneg, implies_true, true_and,
    ← div_eq_inv_mul, ← Finset.sum_div, div_lt_one hT]

/-- The extra coordinate records the slack in the inequality. -/
private def addSlack (d q : ℕ) :
    {m : Fin d → ℕ // ∑ i, m i < q + 1} ≃
      {m : Fin (d + 1) → ℕ // ∑ i, m i = q} where
  toFun m := ⟨Fin.cons (α := fun _ => ℕ) (q - ∑ i, m.val i) m.val, by
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    exact Nat.sub_add_cancel (Nat.le_of_lt_succ m.property)⟩
  invFun m := ⟨fun i => m.val i.succ, by
    have hm := m.property
    rw [Fin.sum_univ_succ] at hm
    change ∑ i : Fin d, m.val i.succ < q + 1
    omega⟩
  left_inv m := by
    apply Subtype.ext
    funext i
    simp only [Fin.cons_succ]
  right_inv m := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]
      have hm := m.property
      rw [Fin.sum_univ_succ] at hm
      omega
    · simp only [Fin.cons_succ]

/-- Strict sum bound with integral threshold, including threshold zero. -/
theorem ncard_nat_sum_lt (hd : 0 < d) (N : ℕ) :
    {m : Fin d → ℕ | ∑ i, m i < N}.ncard = (N + d - 1).choose d := by
  cases N with
  | zero =>
    have h : 0 + d - 1 < d := by omega
    rw [Nat.choose_eq_zero_of_lt h]
    simp
  | succ q =>
    rw [← Nat.card_coe_set_eq]
    change Nat.card {m : Fin d → ℕ // ∑ i, m i < q + 1} = _
    rw [Nat.card_congr (addSlack d q),
      ← Nat.card_congr (Sym.equivNatSumOfFintype (Fin (d + 1)) q),
      Sym.natCard_sym_eq_choose, Nat.card_fin]
    rw [show d + 1 + q - 1 = q + d by omega, show q.succ + d - 1 = q + d by omega]
    exact Nat.choose_symm_add

theorem ncard_deltaLattice (hd : 0 < d) (T : ℝ) :
    (deltaLattice d T).ncard = (⌈T⌉₊ + d - 1).choose d := by
  have heq : deltaLattice d T = {m : Fin d → ℕ | ∑ i, m i < ⌈T⌉₊} := by
    ext m
    simp only [deltaLattice, mem_ofPred_eq, Nat.lt_ceil, Nat.cast_sum]
  rw [heq]
  exact ncard_nat_sum_lt hd _

theorem finite_deltaLattice (hd : 0 < d) (T : ℝ) : (deltaLattice d T).Finite := by
  by_cases hT : 0 < T
  · apply Set.finite_of_ncard_ne_zero
    rw [ncard_deltaLattice hd]
    have hc := Nat.ceil_pos.mpr hT
    exact (Nat.choose_pos (by omega)).ne'
  · have hempty : deltaLattice d T = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro m hm
      change ∑ i, (m i : ℝ) < T at hm
      exact hT (lt_of_le_of_lt (Finset.sum_nonneg fun i _ => Nat.cast_nonneg (m i)) hm)
    rw [hempty]
    exact finite_empty

/-- The exact lattice count as a rising product evaluated at the ceiling. -/
theorem cast_ncard_deltaLattice (hd : 0 < d) (T : ℝ) :
    ((deltaLattice d T).ncard : ℝ) =
      (∏ i ∈ Finset.range d, ((⌈T⌉₊ : ℝ) + (i : ℝ))) / (d.factorial : ℝ) := by
  rw [ncard_deltaLattice hd]
  apply (eq_div_iff (Nat.cast_pos.mpr (Nat.factorial_pos d) : (0 : ℝ) < _).ne').mpr
  rw [mul_comm]
  cases ⌈T⌉₊ with
  | zero =>
    rw [Nat.choose_eq_zero_of_lt (show 0 + d - 1 < d by omega), Nat.cast_zero, mul_zero]
    exact (Finset.prod_eq_zero (Finset.mem_range.mpr hd) (by simp)).symm
  | succ q =>
    rw [show q.succ + d - 1 = q + d by omega, ← Nat.cast_mul,
      ← Nat.ascFactorial_eq_factorial_mul_choose, Nat.ascFactorial_eq_prod_range,
      Nat.cast_prod]
    simp only [Nat.cast_add, Nat.cast_succ]

/-- Equality in the sharp polynomial count on Δ_T detects integral T.
The origin is counted exactly when T is positive. -/
theorem deltaLattice_equality_iff (hd : 0 < d) {T : ℝ} (hT : 0 ≤ T) :
    ((deltaLattice d T).ncard : ℝ) =
      (∏ i ∈ Finset.range d, (T + (i : ℝ))) / (d.factorial : ℝ) ↔
      ∃ q : ℕ, T = (q : ℝ) := by
  rw [cast_ncard_deltaLattice hd]
  constructor
  · intro h
    rcases hT.eq_or_lt with hzero | hpos
    · exact ⟨0, by rw [Nat.cast_zero, hzero]⟩
    refine ⟨⌈T⌉₊, ?_⟩
    apply (Nat.le_ceil T).eq_of_not_lt
    intro hlt
    have hprod : (∏ i ∈ Finset.range d, (T + (i : ℝ))) <
        ∏ i ∈ Finset.range d, ((⌈T⌉₊ : ℝ) + (i : ℝ)) := by
      refine Finset.prod_lt_prod₀ (fun i _ => add_pos_of_pos_of_nonneg hpos (Nat.cast_nonneg i))
        (fun i _ => add_le_add_left hlt.le _) ?_
      exact ⟨0, Finset.mem_range.mpr hd, add_lt_add_left hlt _⟩
    exact (div_lt_div_of_pos_right hprod
      (Nat.cast_pos.mpr (Nat.factorial_pos d))).ne h.symm
  · rintro ⟨q, rfl⟩
    rw [Nat.ceil_natCast]

/-- Pointwise rigidity and integrality in a single statement. The hypotheses
are the vanishing real measure of the symmetric difference and the exact
polynomial lattice count. -/
theorem cut_eq_integral_simplex (hd : 0 < d) {T : ℝ} (hT : 0 < T)
    (hK : IsClosed K) (hKU : IsUpperSet K) (hb : Bornology.IsBounded (cut K))
    (hzero : volume.real ((cut K \ simplex (fun _ : Fin d => T⁻¹)) ∪
      (simplex (fun _ : Fin d => T⁻¹) \ cut K)) = 0)
    (hcount : ({m : Fin d → ℕ | (fun i => (m i : ℝ)) ∈ cut K}.ncard : ℝ) =
      (∏ i ∈ Finset.range d, (T + (i : ℝ))) / (d.factorial : ℝ)) :
    ∃ q : ℕ, 0 < q ∧ T = (q : ℝ) ∧ cut K = simplex (fun _ : Fin d => (q : ℝ)⁻¹) := by
  have hset := cut_eq_simplex_of_volumeReal_symmDiff_zero hK hKU hb
    (fun _ => inv_pos.mpr hT) hzero
  rw [hset, ← deltaLattice_eq_simplex_sites d hT] at hcount
  obtain ⟨q, hq⟩ := (deltaLattice_equality_iff hd hT.le).mp hcount
  exact ⟨q, Nat.cast_pos.mp (hq ▸ hT), hq, by rw [← hq, hset]⟩

#print axioms cut_eq_of_symmDiff_null
#print axioms cut_eq_simplex_of_volumeReal_symmDiff_zero
#print axioms ncard_deltaLattice
#print axioms finite_deltaLattice
#print axioms deltaLattice_equality_iff
#print axioms cut_eq_integral_simplex

end Corner
