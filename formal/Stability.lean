import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
First variation of a homothety, and the dimension-explicit deficit estimate.
For volume-normalized cuts, the positive weights F are the normalized
coordinate section volumes. No smoothness of the boundary is used.
-/
noncomputable section
open Finset Filter Topology

namespace Corner

theorem first_variation (d : ℕ) (v H : ℝ)
    (h : ∀ t : ℝ, 0 < t → t < 1 → v ≤ (1-t)^d * v + t*H) :
    (d : ℝ) * v ≤ H := by
  have hd : HasDerivAt (fun t : ℝ => v - (1-t)^d * v) ((d : ℝ)*v) 0 := by
    simpa using ((((hasDerivAt_id' (0:ℝ)).const_sub 1).pow d).mul_const v).const_sub v
  apply le_of_tendsto hd.tendsto_slope_zero_right
  filter_upwards [(self_mem_nhdsWithin : Set.Ioi (0:ℝ) ∈ 𝓝[>] (0:ℝ)), mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht ht'
  change 0 < t at ht
  change t < 1 at ht'
  simp only [zero_add, sub_zero, one_pow, one_mul, sub_self, smul_eq_mul]
  exact (inv_mul_le_iff₀ ht).2 (by linarith [h t ht ht'])

variable {d : ℕ}

theorem amgm_sqrt (hd : 0 < d) (F : Fin d → ℝ) (hp : ∀ i, 0 < F i)
    (hprod : 1 ≤ ∏ i, F i) : (d : ℝ) ≤ ∑ i, Real.sqrt (F i) := by
  have hdd : 0 < (d:ℝ) := by exact_mod_cast hd
  have pos : 0 < ∑ _i : Fin d, (1 : ℝ) := by simpa using hdd
  have h := Real.geom_mean_le_arith_mean univ (fun _ : Fin d => (1:ℝ))
    (fun i => Real.sqrt (F i)) (by simp) pos (fun _ _ => Real.sqrt_nonneg _)
  simp only [Real.rpow_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, one_mul] at h
  have hm : (1:ℝ) ≤ ∏ i, Real.sqrt (F i) := by
    rw [← Real.sqrt_prod univ (fun i _ => (hp i).le)]
    simpa using Real.sqrt_le_sqrt hprod
  have hm' := Real.one_le_rpow hm (inv_nonneg.mpr hdd.le)
  simpa using (le_div_iff₀ hdd).mp (hm'.trans h)

theorem deficit_sq (hd : 0 < d) (F : Fin d → ℝ) (hp : ∀ i, 0 < F i)
    (hprod : 1 ≤ ∏ i, F i) (η : ℝ)
    (hsum : ∑ i, F i = (d:ℝ)*(1+η)) :
    ∑ i, (Real.sqrt (F i) - 1)^2 ≤ (d:ℝ) * η := by
  calc
    _ = ∑ i, (F i - 2 * Real.sqrt (F i) + 1) := by
      apply sum_congr rfl
      intro i _
      nlinarith [Real.sq_sqrt (hp i).le]
    _ ≤ _ := by
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, hsum]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      linarith [amgm_sqrt hd F hp hprod]

theorem one_sub_prod {α : Type*} (s : Finset α) (g : α → ℝ)
    (hg : ∀ i, 0 ≤ g i) (hu : ∀ i, g i ≤ 1) :
    1 - ∏ i ∈ s, g i ≤ ∑ i ∈ s, (1 - g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    have hb : ∏ j ∈ s, g j ≤ 1 := by
      have h := Finset.prod_induction (s := s) g (fun x => 0 ≤ x ∧ x ≤ 1)
        (fun a b ha hb => ⟨mul_nonneg ha.1 hb.1, ((mul_le_mul_of_nonneg_right ha.2 hb.1).trans (by simpa using hb.2))⟩)
        (by simp) (fun i _ => ⟨hg i, hu i⟩)
      exact h.2
    nlinarith [mul_nonneg (sub_nonneg.mpr (hu i)) (sub_nonneg.mpr hb)]

theorem single_deficit {x : ℝ} (hx : 0 < x) :
    1 - (max 1 x)⁻¹ ≤ 2 * |Real.sqrt x - 1| := by
  rcases le_total x 1 with h|h
  · rw [max_eq_left h, inv_one, sub_self]
    positivity
  have h1 : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt h
  have h2 : Real.sqrt x ≤ x := by
    nlinarith [Real.sq_sqrt hx.le]
  rw [max_eq_right h, abs_of_nonneg (sub_nonneg.mpr h1)]
  rw [sub_le_comm, inv_eq_one_div, le_div_iff₀ hx]
  nlinarith [Real.sq_sqrt hx.le, mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]

theorem stability_numeric (hd : 0 < d) (F : Fin d → ℝ) (hp : ∀ i, 0 < F i)
    (hprod : 1 ≤ ∏ i, F i) (η : ℝ)
    (hsum : ∑ i, F i = (d:ℝ)*(1+η)) :
    2 * (1 - (∏ i, max 1 (F i))⁻¹) ≤ 4 * d * Real.sqrt η := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hsq := deficit_sq hd F hp hprod η hsum
  have hη : 0 ≤ η := nonneg_of_mul_nonneg_right
    ((sum_nonneg (fun i _ => sq_nonneg _)).trans hsq) hd'
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin d => (1:ℝ))
    (fun i => |Real.sqrt (F i) - 1|)
  simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, sq_abs] at hcs
  have hb : ∑ i, |Real.sqrt (F i) - 1| ≤ (d:ℝ) * Real.sqrt η := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hη]
    exact hcs.trans (by nlinarith [mul_le_mul_of_nonneg_left hsq hd'.le])
  have hm := one_sub_prod univ (fun i => (max 1 (F i))⁻¹)
    (fun _ => inv_nonneg.mpr (le_max_of_le_left zero_le_one))
    (fun _ => inv_le_one_of_one_le₀ (le_max_left _ _))
  have hi := hm.trans (sum_le_sum (fun i _ => single_deficit (hp i)))
  rw [prod_inv_distrib, ← mul_sum] at hi
  linarith
end Corner

#print axioms Corner.first_variation
#print axioms Corner.amgm_sqrt
#print axioms Corner.deficit_sq
#print axioms Corner.stability_numeric
