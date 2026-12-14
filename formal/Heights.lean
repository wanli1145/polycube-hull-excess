import SectionBridge

open MeasureTheory Set OrthantSlabs
open scoped ENNReal
noncomputable section
namespace Corner
variable {p : ℕ} {K : Set (Vec (p+1))} (i : Fin (p+1))

def col (t : ℝ) (y : Vec p) : Vec (p+1) :=
  i.insertNth (α := fun _ => ℝ) t y

@[simp] lemma col_i (t : ℝ) (y : Vec p) : col i t y i = t :=
  i.insertNth_apply_same _ _

@[simp] lemma col_j (t : ℝ) (y : Vec p) (j : Fin p) :
    col i t y (i.succAbove j) = y j := i.insertNth_apply_succAbove _ _ _

lemma col_nn {t : ℝ} {y : Vec p} : 0 ≤ col i t y ↔ 0 ≤ t ∧ 0 ≤ y :=
  Fin.le_insertNth_iff

def ray (K : Set (Vec (p+1))) (y : Vec p) := {t | 0 ≤ t ∧ col i t y ∈ K}

def height (K : Set (Vec (p+1))) (y : Vec p) :=
  volume.real {t | col i t y ∈ cut K}

lemma height_nn (K : Set (Vec (p+1))) (y : Vec p) : 0 ≤ height i K y :=
  measureReal_nonneg

lemma ray_min (hc : IsClosed K) (hb : Bornology.IsBounded (cut K))
    {y : Vec p} (hy : 0 ≤ y) : IsLeast (ray i K y) (sInf (ray i K y)) := by
  have hcont : Continuous fun t => col i t y := by
    apply continuous_pi
    intro j
    cases j using Fin.succAboveCases i with
    | x => simp; exact continuous_id
    | p j => simp; exact continuous_const
  have hclosed : IsClosed (ray i K y) := isClosed_Ici.inter (hc.preimage hcont)
  refine hclosed.isLeast_csInf ?_ ⟨0, fun _ h => h.1⟩
  obtain ⟨B,hB⟩ := hb.exists_norm_le
  let R := |B|+1
  have hr : 0 < R := by unfold R; positivity
  refine ⟨R,hr.le,?_⟩
  by_contra hm
  have h := (norm_le_pi_norm (col i R y) i).trans (hB _ ⟨(col_nn i).mpr ⟨hr.le,hy⟩,hm⟩)
  rw [col_i,Real.norm_eq_abs,abs_of_pos hr] at h
  unfold R at h
  linarith [le_abs_self B]

theorem height_min (hc : IsClosed K) (hu : IsUpperSet K)
    (hb : Bornology.IsBounded (cut K)) {y : Vec p} (hy : 0 ≤ y) :
    IsLeast (ray i K y) (height i K y) := by
  let r := sInf (ray i K y)
  have hr : IsLeast (ray i K y) r := ray_min i hc hb hy
  have eq : {t | col i t y ∈ cut K} = Ico 0 r := by
    ext t
    constructor
    · intro h
      refine ⟨((col_nn i).mp h.1).1,lt_of_not_ge (fun ht => h.2 (hu ?_ hr.1.2))⟩
      intro j
      cases j using Fin.succAboveCases i with
      | x => simpa using ht
      | p j => simp
    · exact fun h => ⟨(col_nn i).mpr ⟨h.1,hy⟩,fun hm => h.2.not_ge (hr.2 ⟨h.1,hm⟩)⟩
  rw [height,eq,measureReal_def,Real.volume_Ico,sub_zero,ENNReal.toReal_ofReal hr.1.1]
  exact hr

theorem height_convex (hc : IsClosed K) (hu : IsUpperSet K) (hK : Convex ℝ K)
    (hb : Bornology.IsBounded (cut K)) :
    ConvexOn ℝ (Ici 0) (height i K) := by
  refine ⟨convex_Ici _,?_⟩
  intro y hy z hz a b ha hb' hab
  have h := height_min i hc hu hb ((convex_Ici _ hy hz ha hb' hab) : (0:Vec p) ≤ _)
  refine h.2 ⟨add_nonneg (smul_nonneg ha (height_nn _ _ _))
    (smul_nonneg hb' (height_nn _ _ _)),?_⟩
  have he : col i (a • height i K y + b • height i K z) (a • y + b • z) =
      a • col i (height i K y) y + b • col i (height i K z) z := by
    ext j
    cases j using Fin.succAboveCases i with
    | x => simp
    | p j => simp
  rw [he]
  exact hK (height_min i hc hu hb hy).1.2 (height_min i hc hu hb hz).1.2 ha hb' hab

theorem below_height (hc : IsClosed K) (hu : IsUpperSet K)
    (hb : Bornology.IsBounded (cut K)) {y : Vec p} (hy : 0 ≤ y) {t : ℝ} (ht : 0 ≤ t) :
    col i t y ∈ cut K ↔ t < height i K y := by
  have h := height_min i hc hu hb hy
  constructor
  · intro hm
    refine lt_of_not_ge (fun ht' => hm.2 (hu ?_ h.1.2))
    intro j
    cases j using Fin.succAboveCases i with
    | x => simpa using ht'
    | p j => simp
  · exact fun hl => ⟨(col_nn i).mpr ⟨ht,hy⟩, fun hm => hl.not_ge (h.2 ⟨ht,hm⟩)⟩


theorem height_support (hc : IsClosed K) (hu : IsUpperSet K)
    (hb : Bornology.IsBounded (cut K)) :
    ∃ n : ℕ, ∀ y ∈ Ici (0 : Vec p), height i K y ≠ 0 → ∑ j, y j < (n : ℝ) := by
  obtain ⟨B,hB⟩ := hb.exists_norm_le
  obtain ⟨n,hn⟩ := exists_nat_gt ((p:ℝ)*B)
  refine ⟨n,fun y hy h => lt_of_le_of_lt ?_ hn⟩
  have h0 := (below_height i hc hu hb hy le_rfl).mpr (lt_of_le_of_ne
    (height_nn _ _ _) (Ne.symm h))
  calc
    _ ≤ ∑ _ : Fin p, B := by
      refine Finset.sum_le_sum (fun j _ => ?_)
      have hj := (norm_le_pi_norm _ (i.succAbove j)).trans (hB _ h0)
      rw [col_j,Real.norm_eq_abs] at hj
      exact (le_abs_self _).trans hj
    _ = _ := by simp

/-- A column of an arbitrary cut, including its open top, under the product
measure isomorphism. Extending height by zero outside the orthant is automatic. -/
theorem height_integral (hc : IsClosed K) (hb : Bornology.IsBounded (cut K)) :
    Integrable (height i K) ∧
    (∫ y in Ici (0 : Vec p), height i K y) = volume.real (cut K) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (p+1) => ℝ) i
  let D := e.symm ⁻¹' cut K
  have hcut : MeasurableSet (cut K) := measurableSet_Ici.inter hc.measurableSet.compl
  have hm : MeasurableSet D := hcut.preimage e.symm.measurable
  have hv : volume D = volume (cut K) :=
    ((volume_preserving_piFinSuccAbove (fun _ : Fin (p+1) => ℝ) i).symm _).measure_preimage
      hcut.nullMeasurableSet
  have hf : volume D ≠ ∞ := hv ▸ hb.measure_lt_top.ne
  have hi : Integrable (D.indicator (1 : ℝ × Vec p → ℝ)) (volume.prod volume) :=
    (integrable_indicator_iff hm).mpr (integrableOn_const hf)
  have he : height i K = fun y => ∫ t : ℝ, D.indicator (1 : ℝ × Vec p → ℝ) (t,y) := by
    funext y
    have hs : MeasurableSet ((fun t : ℝ => (t,y)) ⁻¹' D) :=
      hm.preimage (measurable_id.prodMk measurable_const)
    rw [← show (∫ t : ℝ, ((fun t : ℝ => (t,y)) ⁻¹' D).indicator (1 : ℝ → ℝ) t) =
       (∫ t : ℝ, D.indicator (1 : ℝ × Vec p → ℝ) (t,y)) from rfl, integral_indicator_one hs]
    rfl
  constructor
  · rw [he]
    exact hi.integral_prod_right
  · rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => ?_),he,
      ← integral_prod_symm _ hi, integral_indicator_one hm, measureReal_def, ← Measure.volume_eq_prod,
      hv,measureReal_def]
    have hy' : {t | col i t y ∈ cut K} = ∅ := eq_empty_of_forall_notMem
      fun _ h => hy (((col_nn i).mp h.1).2)
    simp [height,hy']

end Corner
#print axioms Corner.height_min
#print axioms Corner.height_convex
#print axioms Corner.below_height
#print axioms Corner.height_support
#print axioms Corner.height_integral
