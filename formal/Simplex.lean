import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open MeasureTheory Set
open scoped ENNReal

/-!
Weighted open-top simplices with lower faces included. The measure on the
function space is the ordinary finite product of Lebesgue measures. All
results also cover the empty index type, where the volume is one.
-/

namespace Corner

noncomputable def simplex {d : ℕ} (F : Fin d → ℝ) : Set (Fin d → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, F i * x i < 1}

variable {d : ℕ} {F : Fin d → ℝ}

theorem measurableSet_simplex (F : Fin d → ℝ) : MeasurableSet (simplex F) := by
  have hs : Measurable (fun x : Fin d → ℝ => ∑ i, F i * x i) :=
    Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)
  exact measurableSet_Ici.inter (measurableSet_lt hs measurable_const)

theorem simplex_subset_Icc (hF : ∀ i, 0 < F i) :
    simplex F ⊆ Icc (0 : Fin d → ℝ) (fun i => 1 / F i) := by
  intro x hx
  refine ⟨hx.1, fun i => ?_⟩
  apply (le_div_iff₀ (hF i)).mpr
  rw [mul_comm]
  exact (Finset.single_le_sum (f := fun j => F j * x j)
    (fun j _ => mul_nonneg (hF j).le (hx.1 j)) (Finset.mem_univ i)).trans hx.2.le

theorem volume_simplex_lt_top (hF : ∀ i, 0 < F i) :
    volume (simplex F) < ⊤ :=
  lt_of_le_of_lt (measure_mono (simplex_subset_Icc hF)) measure_Icc_lt_top

/-- Multiplying each coordinate by its positive weight identifies the
weighted simplex with the diagonal preimage of the unweighted simplex. -/
theorem volumeReal_simplex_scale (hF : ∀ i, 0 < F i) :
    volume.real (simplex F) =
      volume.real (simplex (fun _ : Fin d => (1 : ℝ))) / ∏ i, F i := by
  let D := Matrix.diagonal F
  let T := Matrix.toLin' D
  let A := simplex (fun _ : Fin d => (1 : ℝ))
  have hprod : 0 < ∏ i, F i := Finset.prod_pos fun i _ => hF i
  have hdet : D.det = ∏ i, F i := Matrix.det_diagonal
  have hd : 0 < D.det := hdet.symm ▸ hprod
  have hT : Measurable T := T.continuous_of_finiteDimensional.measurable
  have hpre : T ⁻¹' A = simplex F := by
    ext x
    have heval : ∀ i, T x i = F i * x i := by
      intro i
      simp only [T, D, Matrix.diagonal_toLin', LinearMap.pi_apply,
        LinearMap.smul_apply, LinearMap.coe_proj, smul_eq_mul]
    simp only [mem_preimage, A, simplex, mem_ofPred_eq, heval, one_mul]
    constructor
    · rintro ⟨hx, hs⟩
      exact ⟨fun i => nonneg_of_mul_nonneg_right (hx i) (hF i), hs⟩
    · rintro ⟨hx, hs⟩
      exact ⟨fun i => mul_nonneg (hF i).le (hx i), hs⟩
  have heq := congrArg (fun μ : Measure (Fin d → ℝ) => μ A)
    (Real.smul_map_diagonal_volume_pi hd.ne')
  change (ENNReal.ofReal |D.det| • Measure.map T volume) A = volume A at heq
  rw [smul_apply, smul_eq_mul, Measure.map_apply hT (measurableSet_simplex _),
      hpre, abs_of_pos hd, hdet] at heq
  have hre := congrArg ENNReal.toReal heq
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hprod.le] at hre
  apply (eq_div_iff hprod.ne').mpr
  rw [mul_comm]
  exact hre

/-- Splitting the first coordinate in product Lebesgue measure. -/
private def band (d : ℕ) : Set (ℝ × (Fin d → ℝ)) :=
  {p | (0 ≤ p.1 ∧ ∀ i, 0 ≤ p.2 i) ∧ p.1 + ∑ i, p.2 i < 1}

private theorem band_preimage (d : ℕ) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm ⁻¹'
      simplex (fun _ => (1 : ℝ)) = band d := by
  ext ⟨t, x⟩
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply, simplex, band, Fin.sum_univ_succ, Fin.forall_fin_succ]

private theorem measurableSet_band (d : ℕ) : MeasurableSet (band d) := by
  rw [← band_preimage]
  exact (measurableSet_simplex _).preimage (MeasurableEquiv.measurable _)

private theorem volume_band (d : ℕ) :
    volume (band d) = volume (simplex (fun _ : Fin (d + 1) => (1 : ℝ))) := by
  rw [← band_preimage]
  exact ((volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm _).measure_preimage
    (measurableSet_simplex _).nullMeasurableSet

private theorem volumeReal_band_fubini (d : ℕ) :
    volume.real (simplex (fun _ : Fin (d + 1) => (1 : ℝ))) =
      ∫ t : ℝ, volume.real ((Prod.mk t) ⁻¹' band d) := by
  have hfin : volume (band d) ≠ ⊤ := by
    rw [volume_band]
    exact (volume_simplex_lt_top (fun _ => zero_lt_one)).ne
  have hint : Integrable ((band d).indicator (1 : ℝ × (Fin d → ℝ) → ℝ)) volume :=
    (integrable_indicator_iff (measurableSet_band d)).mpr (integrableOn_const hfin)
  rw [measureReal_def, ← volume_band, ← measureReal_def, ← integral_indicator_one (measurableSet_band d)]
  change (∫ z, (band d).indicator (1 : ℝ × (Fin d → ℝ) → ℝ) z ∂(volume.prod volume)) = _
  rw [integral_prod _ hint]
  apply integral_congr_ae
  filter_upwards with t
  have ht : MeasurableSet ((Prod.mk t) ⁻¹' band d) :=
    (measurableSet_band d).preimage (measurable_const.prodMk measurable_id)
  rw [← integral_indicator_one ht]
  rfl

/-- The slice over t is a simplex of intercept 1-t for 0 ≤ t < 1.
At t = 1 even the zero-dimensional slice is empty because the top is open. -/
private theorem volumeReal_slice (d : ℕ) (t : ℝ) :
    volume.real ((Prod.mk t) ⁻¹' band d) =
      (Ico (0 : ℝ) 1).indicator
        (fun u => (1 - u) ^ d * volume.real (simplex (fun _ : Fin d => (1 : ℝ)))) t := by
  by_cases ht : t ∈ Ico (0 : ℝ) 1
  · have ht' : 0 < 1 - t := sub_pos.mpr ht.2
    have hs : (Prod.mk t) ⁻¹' band d = simplex (fun _ : Fin d => (1 - t)⁻¹) := by
      ext x
      simp only [band, mem_preimage, mem_ofPred_eq, ht.1, true_and, simplex,
        ← div_eq_inv_mul, ← Finset.sum_div, div_lt_one ht', lt_sub_iff_add_lt']
    rw [hs, indicator_of_mem ht, volumeReal_simplex_scale (fun _ => inv_pos.mpr ht')]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow, div_inv_eq_mul]
    rw [mul_comm]
  · have hs : (Prod.mk t) ⁻¹' band d = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      change (0 ≤ t ∧ ∀ i, 0 ≤ x i) ∧ t + ∑ i, x i < 1 at hx
      have hp : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ => hx.1.2 i
      exact ht ⟨hx.1.1, lt_of_le_of_lt (le_add_of_nonneg_right hp) hx.2⟩
    rw [hs, measureReal_empty, indicator_of_notMem ht]

private theorem volumeReal_simplex_step (d : ℕ) :
    volume.real (simplex (fun _ : Fin (d + 1) => (1 : ℝ))) =
      (1 / ((d : ℝ) + 1)) * volume.real (simplex (fun _ : Fin d => (1 : ℝ))) := by
  rw [volumeReal_band_fubini]
  simp_rw [volumeReal_slice]
  rw [integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ d) 1]
  simp [integral_pow]

/-- The lower boundary is included and the sum constraint is strict. -/
theorem volumeReal_simplex_one (d : ℕ) :
    volume.real (simplex (fun _ : Fin d => (1 : ℝ))) = 1 / (d.factorial : ℝ) := by
  induction d with
  | zero =>
    have hs : simplex (fun _ : Fin 0 => (1 : ℝ)) =
        Icc (0 : Fin 0 → ℝ) 0 := by
      ext x
      simp [simplex]
      exact Subsingleton.elim _ _
    rw [hs, measureReal_def, Real.volume_Icc_pi_toReal le_rfl]
    simp
  | succ d ih =>
    rw [volumeReal_simplex_step, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, div_mul_div_comm, one_mul]

theorem volumeReal_simplex (hF : ∀ i, 0 < F i) :
    volume.real (simplex F) = 1 / ((d.factorial : ℝ) * ∏ i, F i) := by
  rw [volumeReal_simplex_scale hF, volumeReal_simplex_one, div_div]

theorem volumeReal_simplex_pos (hF : ∀ i, 0 < F i) :
    0 < volume.real (simplex F) := by
  rw [volumeReal_simplex hF]
  exact div_pos zero_lt_one (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos d))
    (Finset.prod_pos fun i _ => hF i))

theorem volume_simplex_pos (hF : ∀ i, 0 < F i) : 0 < volume (simplex F) := by
  exact ENNReal.toReal_pos_iff.mp (volumeReal_simplex_pos hF) |>.1

#print axioms measurableSet_simplex
#print axioms volume_simplex_lt_top
#print axioms volumeReal_simplex_scale
#print axioms volumeReal_simplex_one
#print axioms volumeReal_simplex
#print axioms volumeReal_simplex_pos
#print axioms volume_simplex_pos

end Corner
