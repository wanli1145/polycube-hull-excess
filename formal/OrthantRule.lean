import Weights
import Tiling
import Mathlib.Analysis.Convex.Continuous

/-!
# Projection quadrature on the positive orthant

The hypothesis on the sum of coordinates gives a finite support bound.
No regularity of the lattice majorant is required. In particular, replacing
the real heights by integer column counts needs only a pointwise comparison.
-/

noncomputable section
open Set MeasureTheory OrthantQuadrature OrthantTiling
namespace Orthant.Rule

variable {p : ℕ}

@[simp] theorem base_embed (m : Lattice p) : base (embed m) = m := by
  ext i
  simp [embed]

/-- The down-set form needs only a finite lower set covering the anchors
of the support. The truncated table is already a valid upper bound even
if the majorant is nonzero at other lattice points. -/
theorem of_tests (htest : Weights.HingeTests p)
    {A : Finset (Lattice p)} {f : Vec p → ℝ} {g : Lattice p → ℝ}
    (hcv : ConvexOn ℝ (Ici 0) f) (hint : IntegrableOn f (Ici 0))
    (ha : Weights.Lower A)
    (hs : ∀ x ∈ Ici (0 : Vec p), f x ≠ 0 → base x ∈ A)
    (hfg : ∀ m, f (embed m) ≤ g m) :
    (∫ x in Ici (0 : Vec p), f x) ≤
      Stirling.rule (Calibration.table A Finsupp.support g) Finset.univ := by
  have hzero (m : Lattice p) (hm : m ∉ A) : f (Weights.point m) = 0 := by
    by_contra h
    have hmem : embed m ∈ Ici (0 : Vec p) := fun i => Nat.cast_nonneg (m i)
    exact hm (by simpa only [base_embed] using hs (embed m) hmem h)
  have bound := OrthantTiling.quadrature A (g := f) hcv hint hs (fun _ _ _ _ => le_rfl)
  have hcal : Calibration.Calibrated (Finset.univ : Finset (Fin p))
      (Calibration.zeroCoeff (Finset.univ : Finset (Fin p)).card (Weights.pointWeight p)) := by
    simpa only [Finset.card_univ, Fintype.card_fin] using Weights.calibrated htest
  apply Calibration.quadrature hcal (fun z _ => Weights.pointWeight_nonneg p z)
    (fun m _ => Finset.subset_univ _) (fun m _ => hfg m)
  exact bound.trans_eq (Weights.collect ha f hzero)

/-- A lattice section sum over all points, with the omitted coordinates zero. -/
def latticeSum (g : Lattice p → ℝ) (U : Finset (Fin p)) : ℝ :=
  ∑' m : Lattice p, if m.support ⊆ U then g m else 0

theorem latticeSum_eq_table {A : Finset (Lattice p)} {g : Lattice p → ℝ}
    (hg : ∀ m, m ∉ A → g m = 0) :
    latticeSum g = Calibration.table A Finsupp.support g := by
  funext U
  apply tsum_eq_sum
  intro m hm
  simp [hg m hm]

/-- On each ray through the nonempty support, convexity bounds the height
by its value at the origin. This includes points on coordinate faces. -/
theorem height_le_origin (n : ℕ) {f : Vec p → ℝ}
    (hcv : ConvexOn ℝ (Ici 0) f) (h0 : 0 ≤ f 0)
    (hs : ∀ x ∈ Ici (0 : Vec p), f x ≠ 0 → ∑ i, x i < (n : ℝ))
    (x : Vec p) (hx : x ∈ Ici (0 : Vec p)) : f x ≤ f 0 := by
  by_cases hx0 : x = 0
  · rw [hx0]
  by_cases hfx : f x = 0
  · rw [hfx]; exact h0
  have hsum : 0 < ∑ i, x i := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx0
    exact Finset.sum_pos' (fun j _ => hx j)
      ⟨i, Finset.mem_univ _, lt_of_le_of_ne (hx i) (Ne.symm hi)⟩
  let r := (n : ℝ) / ∑ i, x i
  have hr : 1 < r := (one_lt_div hsum).mpr (hs x hx hfx)
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hy : r • x ∈ Ici (0 : Vec p) := fun i => mul_nonneg hr0.le (hx i)
  have hfy : f (r • x) = 0 := by
    by_contra h
    have hlt := hs _ hy h
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, r,
      div_mul_cancel₀ _ hsum.ne', lt_self_iff_false] at hlt
  have hi : 0 ≤ r⁻¹ := (inv_pos.mpr hr0).le
  have hc := hcv.2 hy (show (0 : Vec p) ∈ Ici 0 from mem_Ici.mpr le_rfl) hi
    (sub_nonneg.mpr (inv_le_one_of_one_le₀ hr.le)) (add_sub_cancel _ _)
  rw [smul_zero, add_zero, inv_smul_smul₀ hr0.ne', hfy, smul_zero, zero_add, smul_eq_mul] at hc
  exact hc.trans (mul_le_of_le_one_left h0 (sub_le_self _ hi))

/-- Convexity gives continuity on the interior. Boundary values need not be
continuous: the boundary of a finite box is a null set. -/
theorem integrable (n : ℕ) {f : Vec p → ℝ}
    (hcv : ConvexOn ℝ (Ici 0) f)
    (hnonneg : ∀ x ∈ Ici (0 : Vec p), 0 ≤ f x)
    (hs : ∀ x ∈ Ici (0 : Vec p), f x ≠ 0 → ∑ i, x i < (n : ℝ)) :
    IntegrableOn f (Ici 0) := by
  let b : Vec p := fun _ => n
  have hae : interior (Icc 0 b) =ᵐ[volume] Icc 0 b := by
    rw [volume_pi]
    conv_lhs => rw [← pi_univ_Icc, interior_pi_set finite_univ]
    simp only [interior_Icc]
    exact Measure.univ_pi_Ioo_ae_eq_Icc
  have hmeas : AEStronglyMeasurable f (volume.restrict (Icc 0 b)) := by
    rw [← Measure.restrict_congr_set hae]
    exact (hcv.continuousOn_interior.mono (interior_mono Icc_subset_Ici_self)).aestronglyMeasurable
      isOpen_interior.measurableSet
  have hb : IntegrableOn f (Icc 0 b) := by
    apply IntegrableOn.of_bound measure_Icc_lt_top hmeas (f 0)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Real.norm_of_nonneg (hnonneg x hx.1)]
    exact height_le_origin n hcv (hnonneg _ (mem_Ici.mpr le_rfl)) hs x hx.1
  refine (hb.integrable_indicator measurableSet_Icc).integrableOn.congr_fun ?_ measurableSet_Ici
  intro x hx
  by_cases h : x ∈ Icc 0 b
  · exact indicator_of_mem h _
  rw [indicator_of_notMem h]
  symm
  by_contra hfx
  have hlt := hs x hx hfx
  exact h ⟨hx, fun i => (Finset.single_le_sum (f := x) (fun j _ => hx j)
    (Finset.mem_univ i)).trans hlt.le⟩

/-- Quadrature (7) with the lattice sum taken on all points, expressed as
a tsum. The majorant g need not come from a real function. -/
theorem quadrature_tsum (n : ℕ) {f : Vec p → ℝ} {g : Lattice p → ℝ}
    (hcv : ConvexOn ℝ (Ici 0) f) (hint : IntegrableOn f (Ici 0))
    (hs : ∀ x ∈ Ici (0 : Vec p), f x ≠ 0 → ∑ i, x i < (n : ℝ))
    (hfg : ∀ m, f (embed m) ≤ g m)
    (hg : ∀ m, m ∉ Calibration.simplex Finset.univ n → g m = 0) :
    (∫ x in Ici (0 : Vec p), f x) ≤ Stirling.rule (latticeSum g) Finset.univ := by
  rw [latticeSum_eq_table hg]
  exact of_tests (htests p) hcv hint (Weights.simplex_lower p n)
    (fun x hx h => base_mem_simplex hx (hs x hx h)) hfg

/-- Finite-table form of the alternating projection estimate. -/
theorem quadrature (n : ℕ) {f : Vec p → ℝ} {g : Lattice p → ℝ}
    (hcv : ConvexOn ℝ (Ici 0) f) (hint : IntegrableOn f (Ici 0))
    (hs : ∀ x ∈ Ici (0 : Vec p), f x ≠ 0 → ∑ i, x i < (n : ℝ))
    (hfg : ∀ m, f (embed m) ≤ g m)
    (hg : ∀ m, m ∉ Calibration.simplex Finset.univ n → g m = 0) :
    (∫ x in Ici (0 : Vec p), f x) ≤
      Stirling.rule (Calibration.table (Calibration.simplex Finset.univ n)
        Finsupp.support g) Finset.univ := by
  rw [← latticeSum_eq_table hg]
  exact quadrature_tsum n hcv hint hs hfg hg

/-- Version with the original nonnegativity assumption and no separate
integrability premise. -/
theorem quadrature_nonneg (n : ℕ) {f : Vec p → ℝ} {g : Lattice p → ℝ}
    (hcv : ConvexOn ℝ (Ici 0) f)
    (hnonneg : ∀ x ∈ Ici (0 : Vec p), 0 ≤ f x)
    (hs : ∀ x ∈ Ici (0 : Vec p), f x ≠ 0 → ∑ i, x i < (n : ℝ))
    (hfg : ∀ m, f (embed m) ≤ g m)
    (hg : ∀ m, m ∉ Calibration.simplex Finset.univ n → g m = 0) :
    (∫ x in Ici (0 : Vec p), f x) ≤
      Stirling.rule (Calibration.table (Calibration.simplex Finset.univ n)
        Finsupp.support g) Finset.univ :=
  quadrature n hcv (integrable n hcv hnonneg hs) hs hfg hg

/-- The bounded support of f on the orthant and the finite support of g
can be covered by a common integer simplex. -/
theorem support_cutoff {f : Vec p → ℝ} {g : Lattice p → ℝ}
    (hf : Bornology.IsBounded (Ici (0 : Vec p) ∩ Function.support f))
    (hg : (Function.support g).Finite) :
    ∃ n : ℕ, (∀ x ∈ Ici (0 : Vec p), f x ≠ 0 → ∑ i, x i < (n : ℝ)) ∧
      (∀ m, m ∉ Calibration.simplex Finset.univ n → g m = 0) := by
  obtain ⟨C, hC⟩ := hf.exists_norm_le
  obtain ⟨B, hB⟩ := (hg.image (fun m : Lattice p => m.sum (fun _ e => e))).bddAbove
  obtain ⟨n, hn⟩ := exists_nat_gt (max ((p : ℝ)*C) (B : ℝ))
  refine ⟨n, ?_, ?_⟩
  · intro x hx hnz
    have hxC := hC x ⟨hx, Function.mem_support.mpr hnz⟩
    calc
      _ ≤ ∑ _i : Fin p, C := Finset.sum_le_sum (fun i _ =>
        (le_abs_self (x i)).trans (by rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm x i).trans hxC))
      _ = (p : ℝ)*C := by simp [Finset.sum_const, nsmul_eq_mul]
      _ < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn
  · intro m hm
    by_contra hnz
    have hb : m.sum (fun _ e => e) ≤ B := hB ⟨m, Function.mem_support.mpr hnz, rfl⟩
    have hbn : B < n := Nat.cast_lt (α := ℝ) |>.mp (lt_of_le_of_lt (le_max_right _ _) hn)
    exact hm (Calibration.mem_simplex.mpr ⟨lt_of_le_of_lt hb hbn, Finset.subset_univ _⟩)

/-- Equation (7) in every dimension, including p = 0. There is no explicit
cutoff, integrability hypothesis, or continuity requirement on g. The alternating coefficients are those of
`Orthant.Stirling.quad_row`. -/
theorem orthant_quadrature {f : Vec p → ℝ} {g : Lattice p → ℝ}
    (hcv : ConvexOn ℝ (Ici 0) f)
    (hnonneg : ∀ x ∈ Ici (0 : Vec p), 0 ≤ f x)
    (hf : Bornology.IsBounded (Ici (0 : Vec p) ∩ Function.support f))
    (hfg : ∀ m, f (embed m) ≤ g m)
    (hg : (Function.support g).Finite) :
    (∫ x in Ici (0 : Vec p), f x) ≤ Stirling.rule (latticeSum g) Finset.univ := by
  obtain ⟨n, hs, hz⟩ := support_cutoff hf hg
  exact quadrature_tsum n hcv (integrable n hcv hnonneg hs) hs hfg hz

/-- Display (7) directly in codimension order, without the abbreviation
for the signed transform. -/
theorem expansion (g : Lattice p → ℝ) :
    Stirling.rule (latticeSum g) Finset.univ =
    ∑ j ∈ Finset.range (p+1), (-1 : ℝ)^j *
      ((↑(p+1-j).factorial : ℝ) / (p+1).factorial) *
      (Nat.stirlingSecond (p+1) (p+1-j) : ℝ) *
      Stirling.mean Finset.univ (p-j) (latticeSum g) := by
  unfold Stirling.rule
  rw [Finset.card_univ, Fintype.card_fin, Stirling.quad_row]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Stirling.row, show p+1-j-1 = p-j by omega]

/-- Despite the alternating coefficients, the rule is a nonnegative weighted
sum of individual lattice values. This identity is independent of f. -/
theorem point_expansion {g : Lattice p → ℝ} (hg : (Function.support g).Finite) :
    Stirling.rule (latticeSum g) Finset.univ =
    ∑' m : Lattice p, Weights.pointWeight p (p - m.support.card) * g m := by
  classical
  let A := hg.toFinset
  have hz (m : Lattice p) (hm : m ∉ A) : g m = 0 := by
    by_contra h
    exact hm (hg.mem_toFinset.mpr (Function.mem_support.mpr h))
  have hc : Calibration.Calibrated (Finset.univ : Finset (Fin p))
      (Calibration.zeroCoeff (Finset.univ : Finset (Fin p)).card (Weights.pointWeight p)) := by
    simpa only [Finset.card_univ, Fintype.card_fin] using Weights.calibrated (htests p)
  rw [latticeSum_eq_table hz, ← Calibration.weighted_rule hc A _ _ (fun m _ => Finset.subset_univ _),
    Calibration.weighted, Finset.card_univ, Fintype.card_fin]
  symm
  exact tsum_eq_sum (fun m hm => by rw [hz m hm, mul_zero])

theorem orthant_quadrature_explicit {f : Vec p → ℝ} {g : Lattice p → ℝ}
    (hcv : ConvexOn ℝ (Ici 0) f)
    (hnonneg : ∀ x ∈ Ici (0 : Vec p), 0 ≤ f x)
    (hf : Bornology.IsBounded (Ici (0 : Vec p) ∩ Function.support f))
    (hfg : ∀ m, f (embed m) ≤ g m)
    (hg : (Function.support g).Finite) :
    (∫ x in Ici (0 : Vec p), f x) ≤
    ∑ j ∈ Finset.range (p+1), (-1 : ℝ)^j *
      ((↑(p+1-j).factorial : ℝ) / (p+1).factorial) *
      (Nat.stirlingSecond (p+1) (p+1-j) : ℝ) *
      Stirling.mean Finset.univ (p-j) (latticeSum g) :=
  (orthant_quadrature hcv hnonneg hf hfg hg).trans_eq (expansion g)

#print axioms of_tests
#print axioms latticeSum_eq_table
#print axioms height_le_origin
#print axioms integrable
#print axioms quadrature_tsum
#print axioms quadrature
#print axioms quadrature_nonneg
#print axioms support_cutoff
#print axioms orthant_quadrature

#print axioms expansion
#print axioms point_expansion
#print axioms orthant_quadrature_explicit

end Orthant.Rule
