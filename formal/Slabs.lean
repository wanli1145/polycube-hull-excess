import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Slabs and the contracted corner cut

The coordinates are ordinary finite products with their product Lebesgue measure.
All measure comparisons below use outer measures, so no boundary regularity is needed.
-/

open Set MeasureTheory
open scoped Pointwise ENNReal

namespace OrthantSlabs

noncomputable section

abbrev Vec (n : ℕ) := Fin n → ℝ

variable {d p : ℕ}

def cut (K : Set (Vec d)) : Set (Vec d) := {x | 0 ≤ x ∧ x ∉ K}

/-- The copy of C of ratio 1-t about y. -/
def contracted (C : Set (Vec d)) (y : Vec d) (t : ℝ) : Set (Vec d) :=
  (fun z => t • y + (1-t) • z) '' C

def slab (C : Set (Vec d)) (i : Fin d) (a : ℝ) : Set (Vec d) :=
  {x | x ∈ C ∧ x i < a}

/-- The coordinate section uses its intrinsic dimension and product measure. -/
def sectionZero (C : Set (Vec (p+1))) (i : Fin (p+1)) : Set (Vec p) :=
  {z | i.insertNth (α := fun _ => ℝ) 0 z ∈ C}

def area (K : Set (Vec (p+1))) (i : Fin (p+1)) : ℝ :=
  volume.real (sectionZero (cut K) i)

theorem cut_cover {K : Set (Vec d)} (hK : Convex ℝ K)
    {y : Vec d} (hy : y ∈ K) {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    cut K ⊆ contracted (cut K) y t ∪ ⋃ i, slab (cut K) i (t * y i) := by
  intro x hx
  by_cases hbad : ∃ i, x i < t * y i
  · obtain ⟨i, hi⟩ := hbad
    exact Or.inr (mem_iUnion.mpr ⟨i, hx, hi⟩)
  left
  have hpos : 0 < 1-t := sub_pos.mpr ht1
  let z : Vec d := (1-t)⁻¹ • (x - t • y)
  have hz : 0 ≤ z := by
    intro i
    change 0 ≤ (1-t)⁻¹ * (x i - t * y i)
    exact mul_nonneg (inv_nonneg.mpr hpos.le)
      (sub_nonneg.mpr (le_of_not_gt fun h => hbad ⟨i, h⟩))
  have hxz : t • y + (1-t) • z = x := by
    unfold z
    rw [smul_inv_smul₀ hpos.ne', add_comm, sub_add_cancel]
  refine ⟨z, ⟨hz, ?_⟩, hxz⟩
  intro hzK
  have h := hK hy hzK ht.le hpos.le (by ring)
  exact hx.2 (hxz ▸ h)

theorem contracted_volume (C : Set (Vec d)) (y : Vec d) {t : ℝ} (ht1 : t ≤ 1) :
    volume (contracted C y t) = ENNReal.ofReal ((1-t)^d) * volume C := by
  have hset : contracted C y t = (fun w => t • y + w) '' ((1-t) • C) := by
    rw [← Set.image_smul, Set.image_image]
    rfl
  rw [hset, Set.image_add_left, measure_preimage_add,
    Measure.addHaar_smul_of_nonneg _ (sub_nonneg.mpr ht1)]
  simp [Vec]

theorem sectionZero_bounded {C : Set (Vec (p+1))} (hb : Bornology.IsBounded C)
    (i : Fin (p+1)) : Bornology.IsBounded (sectionZero C i) := by
  let f : Vec (p+1) → Vec p := fun x j => x (i.succAbove j)
  have hf : Continuous f := continuous_pi (fun j => continuous_apply (i.succAbove j))
  apply (hb.isCompact_closure.image hf).isBounded.subset
  intro z hz
  exact ⟨i.insertNth (α := fun _ => ℝ) 0 z, subset_closure hz,
    funext (fun j => i.insertNth_apply_succAbove _ _ j)⟩

theorem slab_volume {K : Set (Vec (p+1))} (hup : IsUpperSet K)
    (i : Fin (p+1)) (a : ℝ) :
    volume (slab (cut K) i a) ≤ ENNReal.ofReal a * volume (sectionZero (cut K) i) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (p+1) => ℝ) i
  have he : MeasurePreserving e :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (p+1) => ℝ) i
  let rect := Ico (0 : ℝ) a ×ˢ sectionZero (cut K) i
  have hsub : slab (cut K) i a ⊆ e ⁻¹' rect := by
    intro x hx
    change (x i, fun j => x (i.succAbove j)) ∈ rect
    refine ⟨⟨hx.1.1 i, hx.2⟩, ?_⟩
    let z : Vec (p+1) := i.insertNth (α := fun _ => ℝ) 0 (fun j => x (i.succAbove j))
    change 0 ≤ z ∧ z ∉ K
    have hzx : z ≤ x := Fin.insertNth_le_iff.mpr ⟨hx.1.1 i, le_rfl⟩
    have hz : 0 ≤ z :=
      Fin.le_insertNth_iff.mpr ⟨le_rfl, fun j => hx.1.1 (i.succAbove j)⟩
    exact ⟨hz, fun h => hx.1.2 (hup hzx h)⟩
  apply (measure_mono hsub).trans
  rw [he.measure_preimage_emb e.measurableEmbedding]
  unfold rect
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, sub_zero]

theorem slab_bound_ennreal {K : Set (Vec (p+1))} (hK : Convex ℝ K)
    (hup : IsUpperSet K) {y : Vec (p+1)} (hy : y ∈ K)
    {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    volume (cut K) ≤ ENNReal.ofReal ((1-t)^(p+1)) * volume (cut K) +
      ∑ i, ENNReal.ofReal (t * y i) * volume (sectionZero (cut K) i) := by
  apply (measure_mono (cut_cover hK hy ht ht1)).trans
  apply (measure_union_le _ _).trans
  rw [contracted_volume _ _ ht1.le]
  apply add_le_add le_rfl
  apply (measure_iUnion_fintype_le volume _).trans
  exact Finset.sum_le_sum fun i _ => slab_volume hup i (t * y i)

theorem slab_bound {K : Set (Vec (p+1))} (hK : Convex ℝ K) (hup : IsUpperSet K)
    (hb : Bornology.IsBounded (cut K)) {y : Vec (p+1)} (hy : y ∈ K) (hy0 : 0 ≤ y)
    {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    volume.real (cut K) ≤ (1-t)^(p+1) * volume.real (cut K) +
      t * ∑ i, area K i * y i := by
  have h0 : ENNReal.ofReal ((1-t)^(p+1)) * volume (cut K) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb.measure_lt_top.ne
  have hi : ∀ i : Fin (p+1), ENNReal.ofReal (t * y i) * volume (sectionZero (cut K) i) ≠ ∞ :=
    fun i => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (sectionZero_bounded hb i).measure_lt_top.ne
  have h := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨h0, ENNReal.sum_ne_top.mpr (fun i _ => hi i)⟩)
    (slab_bound_ennreal hK hup hy ht ht1)
  rw [ENNReal.toReal_add h0 (ENNReal.sum_ne_top.mpr fun i _ => hi i),
      ENNReal.toReal_sum (fun i _ => hi i), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr ht1.le) _)] at h
  apply h.trans
  rw [Finset.mul_sum]
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro i _
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg ht.le (hy0 i))]
  unfold area
  simp only [measureReal_def]
  exact le_of_eq (by ring)

end

end OrthantSlabs

#print axioms OrthantSlabs.cut_cover
#print axioms OrthantSlabs.contracted_volume
#print axioms OrthantSlabs.slab_volume
#print axioms OrthantSlabs.slab_bound_ennreal
#print axioms OrthantSlabs.slab_bound
