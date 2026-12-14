import Rounding
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Vertex quadrature on a unit cube

A common uniform shift rounds the prefix sums of x. For each Boolean
vertex v, first integrate its selection indicator over shifts, then
integrate the resulting probability over the cube. These two integrals
define weights independent of the integrand.
-/

open Set MeasureTheory OrthantRounding
open scoped Classical

namespace OrthantQuadrature

noncomputable section

abbrev Vec (p : ℕ) := Fin p → ℝ

variable {p : ℕ}

def cube (p : ℕ) : Set (Vec p) := Icc 0 1

theorem cube_volume (p : ℕ) : volume (cube p) = 1 := by
  simp [cube, Real.volume_Icc_pi]

theorem cube_probability (p : ℕ) :
    IsProbabilityMeasure (volume.restrict (cube p)) := by
  constructor
  simp [cube_volume]

theorem finite_vertices (p : ℕ) :
    {v : Vec p | ∀ i, v i ∈ ({0, 1} : Set ℝ)}.Finite :=
  Set.Finite.pi' (t := fun _ : Fin p => ({0, 1} : Set ℝ)) (fun _ => by simp)

def vertices (p : ℕ) : Finset (Vec p) := (finite_vertices p).toFinset

theorem mem_vertices {v : Vec p} : v ∈ vertices p ↔ ∀ i, v i = 0 ∨ v i = 1 := by
  simp [vertices]

theorem vertices_in_cube {v : Vec p} (hv : v ∈ vertices p) : v ∈ cube p := by
  constructor
  · intro i
    change (0 : ℝ) ≤ v i
    rcases mem_vertices.mp hv i with h | h <;> simp [h]
  · intro i
    change v i ≤ (1 : ℝ)
    rcases mem_vertices.mp hv i with h | h <;> simp [h]

theorem rounded_vertex {x : Vec p} (hx : x ∈ cube p) (u : ℝ) :
    vertex x u ∈ vertices p := by
  apply mem_vertices.mpr
  intro i
  rcases bit_boolean x (fun i => ⟨hx.1 i, hx.2 i⟩) u i with h | h <;> simp [vertex, h]

theorem pref_continuous (p k : ℕ) : Continuous (fun x : Vec p => pref x k) := by
  unfold pref
  apply continuous_finsetSum
  intro j _
  by_cases h : j < p
  · simp only [dite_eq_left h]
    exact continuous_apply _
  · simp only [dite_eq_right h]
    exact continuous_const

theorem vertex_measurable (p : ℕ) :
    Measurable (fun z : Vec p × ℝ => vertex z.1 z.2) := by
  apply measurable_pi_iff.mpr
  intro i
  have hm (k : ℕ) : Measurable (fun z : Vec p × ℝ => floorReal (pref z.1 k + z.2)) :=
    floorReal_mono.measurable.comp
      (((pref_continuous p k).comp continuous_fst).add continuous_snd).measurable
  convert (hm (i.val+1)).sub (hm i.val) using 1
  ext z
  simp [vertex, bit, floorReal]

def pick (v x : Vec p) (u : ℝ) : ℝ := if vertex x u = v then 1 else 0

def prob (v x : Vec p) : ℝ := ∫ u in Ico (0 : ℝ) 1, pick v x u

def weight (v : Vec p) : ℝ := ∫ x in cube p, prob v x

theorem pick_measurable (v : Vec p) : Measurable (Function.uncurry (pick v)) :=
  Measurable.ite (measurableSet_eq_fun (vertex_measurable p) measurable_const)
    measurable_const measurable_const

theorem pick_integrable (v x : Vec p) :
    Integrable (pick v x) (volume.restrict (Ico (0 : ℝ) 1)) := by
  let _ := uniform_probability
  have hm : Measurable (pick v x) := (pick_measurable v).of_uncurry_left
  apply (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun u => by unfold pick; split <;> simp

theorem prob_nonneg (v x : Vec p) : 0 ≤ prob v x :=
  integral_nonneg fun u => by unfold pick; split <;> simp

theorem prob_le_one (v x : Vec p) : prob v x ≤ 1 := by
  let _ := uniform_probability
  have h := integral_mono (pick_integrable v x) (integrable_const (1 : ℝ))
    (show pick v x ≤ fun _ => (1 : ℝ) from fun u => by unfold pick; split <;> simp)
  simpa [prob] using h

theorem prob_measurable (v : Vec p) : StronglyMeasurable (prob v) :=
  StronglyMeasurable.integral_prod_right (f := pick v) (pick_measurable v).stronglyMeasurable

theorem prob_integrable (v : Vec p) : Integrable (prob v) (volume.restrict (cube p)) := by
  let _ := cube_probability p
  apply (integrable_const (1 : ℝ)).mono' (prob_measurable v).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (prob_nonneg v x)]
    exact prob_le_one v x

theorem weight_nonneg (v : Vec p) : 0 ≤ weight v := integral_nonneg (prob_nonneg v)

/-- The finite probability vector is the law of the rounded vertex. -/
theorem prob_eval {x : Vec p} (hx : x ∈ cube p) (f : Vec p → ℝ) :
    (∑ v ∈ vertices p, prob v x * f v) =
      ∫ u in Ico (0 : ℝ) 1, f (vertex x u) := by
  have h (v : Vec p) (_ : v ∈ vertices p) :
      Integrable (fun u => pick v x u * f v) (volume.restrict (Ico (0 : ℝ) 1)) :=
    (pick_integrable v x).mul_const _
  unfold prob
  simp_rw [← integral_mul_const]
  rw [← integral_finsetSum _ h]
  apply setIntegral_congr_fun measurableSet_Ico
  intro u _
  change ∑ v ∈ vertices p, pick v x u * f v = f (vertex x u)
  rw [Finset.sum_eq_single_of_mem (vertex x u) (rounded_vertex hx u)]
  · simp [pick]
  · intro v _ hv
    simp [pick, Ne.symm hv]

theorem prob_sum {x : Vec p} (hx : x ∈ cube p) :
    ∑ v ∈ vertices p, prob v x = 1 := by
  let _ := uniform_probability
  simpa using prob_eval hx (fun _ => 1)

theorem prob_barycenter {x : Vec p} (hx : x ∈ cube p) :
    ∑ v ∈ vertices p, prob v x • v = x := by
  ext i
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  exact (prob_eval hx (fun v => v i)).trans (vertex_mean x i)

theorem prob_jensen {x : Vec p} (hx : x ∈ cube p) {f : Vec p → ℝ}
    (hf : ConvexOn ℝ (cube p) f) :
    f x ≤ ∑ v ∈ vertices p, prob v x * f v := by
  have h := hf.map_sum_le (t := vertices p) (w := fun v => prob v x) (p := id)
    (fun v _ => prob_nonneg v x) (prob_sum hx) (fun _ hv => vertices_in_cube hv)
  simpa only [id, prob_barycenter hx, smul_eq_mul] using h

/-- Integrating pointwise expectations produces a finite weighted sum. -/
theorem weight_eval (f : Vec p → ℝ) :
    (∑ v ∈ vertices p, weight v * f v) =
      ∫ x in cube p, ∑ v ∈ vertices p, prob v x * f v := by
  have h (v : Vec p) (_ : v ∈ vertices p) :
      Integrable (fun x => prob v x * f v) (volume.restrict (cube p)) :=
    (prob_integrable v).mul_const _
  unfold weight
  simp_rw [← integral_mul_const]
  exact (integral_finsetSum _ h).symm

theorem weight_sum (p : ℕ) : ∑ v ∈ vertices p, weight v = 1 := by
  have h := weight_eval (p := p) (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  calc
    _ = ∫ _ in cube p, (1 : ℝ) := by
      apply setIntegral_congr_fun measurableSet_Icc
      exact fun _ hx => prob_sum hx
    _ = 1 := by simp [measureReal_def, cube_volume]

/-- Unit-box quadrature. Any larger values at vertices may be used. -/
theorem quadrature_majorant {f g : Vec p → ℝ}
    (hf : ConvexOn ℝ (cube p) f) (hint : IntegrableOn f (cube p))
    (hg : ∀ v ∈ vertices p, f v ≤ g v) :
    (∫ x in cube p, f x) ≤ ∑ v ∈ vertices p, weight v * g v := by
  rw [weight_eval]
  have h : IntegrableOn (fun x => ∑ v ∈ vertices p, prob v x * g v) (cube p) :=
    integrable_finsetSum (vertices p) fun v _ => (prob_integrable v).mul_const (g v)
  apply setIntegral_mono_on hint h measurableSet_Icc
  intro x hx
  exact (prob_jensen hx hf).trans
    (Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hg v hv) (prob_nonneg v x))

theorem quadrature {f : Vec p → ℝ} (hf : ConvexOn ℝ (cube p) f)
    (hc : ContinuousOn f (cube p)) :
    (∫ x in cube p, f x) ≤ ∑ v ∈ vertices p, weight v * f v :=
  quadrature_majorant hf (hc.integrableOn_compact isCompact_Icc) (fun _ _ => le_rfl)

/-- Integer hinges are affine on each closed cube band. -/
def hinge (m : ℤ) (x : Vec p) := max ((m : ℝ) - ∑ i, x i) 0

theorem rounded_sum (x : Vec p) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    (∑ i, vertex x u i) = (⌊(∑ i, x i) + u⌋ : ℤ) := by
  unfold vertex
  rw [← Int.cast_sum, bit_total x hu]

theorem prob_hinge {x : Vec p} (hx : x ∈ cube p) (m : ℤ) :
    (∑ v ∈ vertices p, prob v x * hinge m v) = hinge m x := by
  let _ := uniform_probability
  rw [prob_eval hx]
  by_cases hle : (∑ i, x i) ≤ (m : ℝ)
  · have hsum : (∫ u in Ico (0 : ℝ) 1, ∑ i, vertex x u i) = ∑ i, x i := by
      rw [integral_finsetSum _ (fun i _ => integrable_pi_iff.mp (vertex_integrable x) i)]
      exact Finset.sum_congr rfl (fun i _ => vertex_mean x i)
    have hi : Integrable (fun u => ∑ i, vertex x u i) (volume.restrict (Ico (0 : ℝ) 1)) :=
      integrable_finsetSum Finset.univ (fun i _ => integrable_pi_iff.mp (vertex_integrable x) i)
    calc
      _ = ∫ u in Ico (0 : ℝ) 1, (m : ℝ) - ∑ i, vertex x u i := by
        apply setIntegral_congr_fun measurableSet_Ico
        intro u hu
        apply max_eq_left
        apply sub_nonneg.mpr
        rw [rounded_sum x hu]
        exact Int.cast_le.mpr (Int.floor_le_iff.mpr (by linarith [hu.2]))
      _ = hinge m x := by
        rw [integral_sub (integrable_const _) hi, hsum]
        simp [hinge, max_eq_left (sub_nonneg.mpr hle)]
  · have hge := (not_le.mp hle).le
    calc
      _ = ∫ _ in Ico (0 : ℝ) 1, (0 : ℝ) := by
        apply setIntegral_congr_fun measurableSet_Ico
        intro u hu
        apply max_eq_right
        apply sub_nonpos.mpr
        rw [rounded_sum x hu]
        exact Int.cast_le.mpr (Int.le_floor.mpr (by linarith [hu.1]))
      _ = hinge m x := by simp [hinge, max_eq_right (sub_nonpos.mpr hge)]

theorem quadrature_hinge (p : ℕ) (m : ℤ) :
    (∫ x in cube p, hinge m x) = ∑ v ∈ vertices p, weight v * hinge m v := by
  rw [weight_eval]
  apply setIntegral_congr_fun measurableSet_Icc
  exact fun _ hx => (prob_hinge hx m).symm

/-! ## Permutation averaging -/

abbrev Perm (p : ℕ) := Equiv.Perm (Fin p)

def symmetricWeight (v : Vec p) : ℝ :=
  (∑ σ : Perm p, weight (v ∘ σ)) / (Fintype.card (Perm p) : ℝ)

theorem perm_card_pos (p : ℕ) : 0 < (Fintype.card (Perm p) : ℝ) :=
  by exact_mod_cast (Fintype.card_pos (α := Perm p))

theorem symmetricWeight_nonneg (v : Vec p) : 0 ≤ symmetricWeight v :=
  div_nonneg (Finset.sum_nonneg fun _ _ => weight_nonneg _) (perm_card_pos p).le

theorem symmetricWeight_perm (v : Vec p) (τ : Perm p) :
    symmetricWeight (v ∘ τ) = symmetricWeight v := by
  unfold symmetricWeight
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft τ) (fun σ : Perm p => weight (v ∘ σ))

theorem perm_vertex {v : Vec p} (hv : v ∈ vertices p) (σ : Perm p) :
    v ∘ σ ∈ vertices p :=
  mem_vertices.mpr fun i => mem_vertices.mp hv (σ i)

theorem perm_weight_eval (f : Vec p → ℝ) (σ : Perm p) :
    (∑ v ∈ vertices p, weight (v ∘ σ) * f v) =
      ∑ v ∈ vertices p, weight v * f (v ∘ σ.symm) := by
  apply Finset.sum_bij' (fun v _ => v ∘ σ) (fun v _ => v ∘ σ.symm)
  · exact fun _ hv => perm_vertex hv σ
  · exact fun _ hv => perm_vertex hv σ.symm
  · intro v _
    ext i
    simp
  · intro v _
    ext i
    simp
  · intro v _
    have h : (v ∘ σ) ∘ σ.symm = v := by ext i; simp
    rw [h]

theorem symmetricWeight_eval (f : Vec p → ℝ) :
    (∑ v ∈ vertices p, symmetricWeight v * f v) =
      (∑ σ : Perm p, ∑ v ∈ vertices p, weight v * f (v ∘ σ.symm)) /
        (Fintype.card (Perm p) : ℝ) := by
  simp_rw [symmetricWeight, div_mul_eq_mul_div, Finset.sum_mul]
  rw [← Finset.sum_div, Finset.sum_comm]
  simp_rw [perm_weight_eval f]

theorem symmetricWeight_eval_invariant (f : Vec p → ℝ)
    (hf : ∀ v : Vec p, ∀ σ : Perm p, f (v ∘ σ) = f v) :
    (∑ v ∈ vertices p, symmetricWeight v * f v) =
      ∑ v ∈ vertices p, weight v * f v := by
  rw [symmetricWeight_eval]
  simp_rw [hf]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (perm_card_pos p).ne'

theorem symmetricWeight_sum (p : ℕ) : ∑ v ∈ vertices p, symmetricWeight v = 1 := by
  have h := symmetricWeight_eval_invariant (p := p) (fun _ => 1) (fun _ _ => rfl)
  simpa only [mul_one, weight_sum] using h

theorem symmetric_quadrature_hinge (p : ℕ) (m : ℤ) :
    (∫ x in cube p, hinge m x) = ∑ v ∈ vertices p, symmetricWeight v * hinge m v := by
  rw [quadrature_hinge]
  symm
  apply symmetricWeight_eval_invariant
  intro v σ
  simp only [hinge, Function.comp_apply, Equiv.sum_comp σ v]

theorem perm_preimage_cube (σ : Perm p) : (fun x : Vec p => x ∘ σ) ⁻¹' cube p = cube p := by
  ext x
  change (0 ≤ x ∘ σ ∧ x ∘ σ ≤ 1) ↔ (0 ≤ x ∧ x ≤ 1)
  constructor
  · intro h
    constructor
    · intro i
      simpa using h.1 (σ.symm i)
    · intro i
      simpa using h.2 (σ.symm i)
  · exact fun h => ⟨fun i => h.1 (σ i), fun i => h.2 (σ i)⟩

theorem perm_quadrature_majorant {f g : Vec p → ℝ}
    (hf : ConvexOn ℝ (cube p) f) (hint : IntegrableOn f (cube p))
    (hg : ∀ v ∈ vertices p, f v ≤ g v) (σ : Perm p) :
    (∫ x in cube p, f x) ≤ ∑ v ∈ vertices p, weight v * g (v ∘ σ.symm) := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin p => ℝ) σ
  have he : MeasurePreserving e :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin p => ℝ) σ
  have heq : ⇑e = (fun x : Vec p => x ∘ σ.symm) := by
    ext x i
    obtain ⟨j, rfl⟩ := σ.surjective i
    simp [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  have hpre : e ⁻¹' cube p = cube p := by rw [heq, perm_preimage_cube]
  have hint' := (he.integrableOn_comp_preimage e.measurableEmbedding).mpr hint
  rw [hpre, heq] at hint'
  have hcv := hf.comp_linearMap (LinearMap.funLeft ℝ ℝ σ.symm)
  change ConvexOn ℝ ((fun x : Vec p => x ∘ σ.symm) ⁻¹' cube p)
    (f ∘ (fun x : Vec p => x ∘ σ.symm)) at hcv
  rw [perm_preimage_cube] at hcv
  have h := setIntegral_map_equiv (μ := volume) e f (cube p)
  rw [he.map_eq, hpre, heq] at h
  rw [h]
  exact quadrature_majorant (g := fun x => g (x ∘ σ.symm))
    hcv hint' (fun _ hv => hg _ (perm_vertex hv σ.symm))

/-- A symmetric, nonnegative vertex rule on the cube for integrable convex functions.
This version allows arbitrary upper bounds on the vertex values. -/
theorem symmetric_quadrature_majorant {f g : Vec p → ℝ}
    (hf : ConvexOn ℝ (cube p) f) (hint : IntegrableOn f (cube p))
    (hg : ∀ v ∈ vertices p, f v ≤ g v) :
    (∫ x in cube p, f x) ≤ ∑ v ∈ vertices p, symmetricWeight v * g v := by
  rw [symmetricWeight_eval, le_div_iff₀ (perm_card_pos p), mul_comm]
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Perm p)))
    (fun σ _ => perm_quadrature_majorant hf hint hg σ)
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using h

/-- The half-open cell used in the disjoint tiling of the orthant. -/
def cell (p : ℕ) : Set (Vec p) := Set.pi Set.univ fun _ => Ico (0 : ℝ) 1

theorem cell_integral (f : Vec p → ℝ) :
    (∫ x in cell p, f x) = ∫ x in cube p, f x := by
  apply setIntegral_congr_set
  rw [volume_pi]
  exact Measure.univ_pi_Ico_ae_eq_Icc (f := (0 : Vec p)) (g := (1 : Vec p))

theorem cell_quadrature {f : Vec p → ℝ} (hf : ConvexOn ℝ (cube p) f)
    (hc : ContinuousOn f (cube p)) :
    (∫ x in cell p, f x) ≤ ∑ v ∈ vertices p, symmetricWeight v * f v := by
  rw [cell_integral]
  exact symmetric_quadrature_majorant hf (hc.integrableOn_compact isCompact_Icc)
    (fun _ _ => le_rfl)

theorem cell_hinge (p : ℕ) (m : ℤ) :
    (∫ x in cell p, hinge m x) = ∑ v ∈ vertices p, symmetricWeight v * hinge m v := by
  rw [cell_integral, symmetric_quadrature_hinge]

/-- One vertex rule, simultaneous in the integrand, the majorant and the
integer knot. The only assumption on g concerns its values on the vertices.
All dimensions p are allowed, including zero. -/
theorem unit_cell_rule (p : ℕ) :
    ∃ w : Vec p → ℝ, (∀ v, 0 ≤ w v) ∧ (∑ v ∈ vertices p, w v) = 1 ∧
      (∀ v : Vec p, ∀ σ : Perm p, w (v ∘ σ) = w v) ∧
      (∀ f g : Vec p → ℝ, ConvexOn ℝ (cube p) f → IntegrableOn f (cube p) →
        (∀ v ∈ vertices p, f v ≤ g v) →
        (∫ x in cell p, f x) ≤ ∑ v ∈ vertices p, w v * g v) ∧
      (∀ m : ℤ, (∫ x in cell p, hinge m x) = ∑ v ∈ vertices p, w v * hinge m v) := by
  refine ⟨symmetricWeight, symmetricWeight_nonneg, symmetricWeight_sum p,
    symmetricWeight_perm, ?_, cell_hinge p⟩
  intro f g hf hint hg
  rw [cell_integral]
  exact symmetric_quadrature_majorant hf hint hg

end

end OrthantQuadrature

#print axioms OrthantQuadrature.vertex_measurable
#print axioms OrthantQuadrature.weight_nonneg
#print axioms OrthantQuadrature.weight_sum
#print axioms OrthantQuadrature.quadrature_majorant
#print axioms OrthantQuadrature.quadrature
#print axioms OrthantQuadrature.quadrature_hinge
#print axioms OrthantQuadrature.symmetricWeight_nonneg
#print axioms OrthantQuadrature.symmetricWeight_sum
#print axioms OrthantQuadrature.symmetricWeight_perm
#print axioms OrthantQuadrature.symmetric_quadrature_majorant
#print axioms OrthantQuadrature.symmetric_quadrature_hinge

#print axioms OrthantQuadrature.cell_quadrature
#print axioms OrthantQuadrature.cell_hinge
#print axioms OrthantQuadrature.unit_cell_rule
