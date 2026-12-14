import Simplex
import Stability
import Slabs

/-!
A support simplex for a bounded cut. No boundary regularity is needed.
The height T is specified by its positive power identity. This avoids
choosing a convention for real roots. The weights W are F_i / T^(d-1).
-/
open OrthantSlabs MeasureTheory Finset
open scoped ENNReal
noncomputable section
namespace Corner

variable {p d : ℕ}

theorem support {K : Set (Vec (p+1))} (hK : Convex ℝ K) (hu : IsUpperSet K)
    (hb : Bornology.IsBounded (cut K)) {y : Vec (p+1)} (hy : y ∈ K) (hy0 : 0 ≤ y) :
    ((p+1 : ℕ) : ℝ) * volume.real (cut K) ≤ ∑ i, area K i * y i :=
  first_variation _ _ _ (fun _ ht ht' => slab_bound hK hu hb hy hy0 ht ht')

theorem area_pos {K : Set (Vec (p+1))} (hK : Convex ℝ K) (hu : IsUpperSet K)
    (hb : Bornology.IsBounded (cut K)) (hv : 0 < volume.real (cut K)) (i : Fin (p+1)) :
    0 < area K i := by
  obtain ⟨B,hB⟩ := hb.exists_norm_le
  let R := |B| + 1
  have hR : 0 < R := by unfold R; positivity
  let y : Vec (p+1) := fun j => if j = i then R else 0
  have hy : 0 ≤ y := fun j => by
    change 0 ≤ if j = i then R else 0
    split <;> positivity
  have hmem : y ∈ K := by
    by_contra h
    have hle := (norm_le_pi_norm y i).trans (hB y ⟨hy,h⟩)
    have hval : y i = R := by simp [y]
    rw [hval, Real.norm_eq_abs, abs_of_pos hR] at hle
    unfold R at hle
    linarith [le_abs_self B]
  have hs := support hK hu hb hmem hy
  simp only [y, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true] at hs
  exact pos_of_mul_pos_left ((mul_pos (by positivity) hv).trans_le hs) hR.le

def weight (K : Set (Vec (p+1))) (T : ℝ) (i : Fin (p+1)) : ℝ :=
    (p.factorial : ℝ) * area K i / T^p

theorem support_simplex {K : Set (Vec (p+1))} (hK : Convex ℝ K) (hu : IsUpperSet K)
    (hb : Bornology.IsBounded (cut K)) {T : ℝ} (ht : 0 < T)
    (he : T^(p+1) = ((p+1).factorial : ℝ) * volume.real (cut K)) :
    simplex (fun i => weight K T i / T) ⊆ cut K := by
  intro y hy
  refine ⟨hy.1, fun h => ?_⟩
  have hs := support hK hu hb h hy.1
  have hf : (0:ℝ) < (p.factorial:ℝ) := by positivity
  have ha := mul_le_mul_of_nonneg_left hs hf.le
  have hy' := hy.2
  simp only [weight, div_div, div_mul_eq_mul_div, ← Finset.sum_div] at hy'
  rw [Nat.factorial_succ, Nat.cast_mul] at he
  have e : (∑ i, p.factorial * area K i * y i) =
      (p.factorial:ℝ) * ∑ i, area K i * y i := by simp_rw [Finset.mul_sum, mul_assoc]
  rw [e] at hy'
  have hsmall := (div_lt_iff₀ (show 0 < T ^ p * T by positivity)).mp hy'
  rw [one_mul, ← pow_succ, he] at hsmall
  exact (not_lt_of_ge ha) (by convert hsmall using 1; ring)

theorem scaled_volume {T : ℝ} (ht : 0 < T) {A : Fin d → ℝ} (ha : ∀ i, 0 < A i) :
    volume.real (simplex (fun i => A i / T)) =
      (T^d / (d.factorial:ℝ)) / ∏ i, A i := by
  rw [volumeReal_simplex (fun i => div_pos (ha i) ht), prod_div_distrib]
  simp only [prod_const, card_univ, Fintype.card_fin]
  have hp := Finset.prod_pos (s := Finset.univ) (fun i _ => ha i)
  have hn : 0 < (d.factorial:ℝ) := by positivity
  field_simp

theorem simplex_antitone {A B : Fin d → ℝ} (h : ∀ i, A i ≤ B i) :
    simplex B ⊆ simplex A := by
  intro x hx
  refine ⟨hx.1, lt_of_le_of_lt ?_ hx.2⟩
  exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (h i) (hx.1 i))

/-- A sharp lower bound on the product of normalized coordinate sections. -/
theorem normalized_product {K : Set (Vec (p+1))} (hK : Convex ℝ K) (hu : IsUpperSet K)
    (hb : Bornology.IsBounded (cut K)) {T : ℝ} (ht : 0 < T)
    (he : T^(p+1) = ((p+1).factorial : ℝ) * volume.real (cut K)) :
    (∀ i, 0 < weight K T i) ∧ 1 ≤ ∏ i, weight K T i := by
  have hv : 0 < volume.real (cut K) :=
    pos_of_mul_pos_right (he ▸ pow_pos ht (p+1)) (by positivity)
  have hp : ∀ i, 0 < weight K T i := fun i =>
    div_pos (mul_pos (by positivity) (area_pos hK hu hb hv i)) (pow_pos ht p)
  have h := measureReal_mono (μ := volume) (support_simplex hK hu hb ht he) hb.measure_lt_top.ne
  rw [scaled_volume ht hp, he, mul_div_cancel_left₀ _ (by positivity)] at h
  have ha := (div_le_iff₀ (prod_pos (s := univ) (fun i _ => hp i))).mp h
  exact ⟨hp, (mul_le_mul_iff_right₀ hv).mp (by simpa using ha)⟩

theorem section_product {K : Set (Vec (p+1))} (hK : Convex ℝ K) (hu : IsUpperSet K)
    (hb : Bornology.IsBounded (cut K)) {T : ℝ} (ht : 0 < T)
    (he : T^(p+1) = ((p+1).factorial : ℝ) * volume.real (cut K)) :
    T^((p+1)*p) ≤ ∏ i, (p.factorial:ℝ) * area K i := by
  have h := (normalized_product hK hu hb ht he).2
  unfold weight at h
  rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin] at h
  rw [Nat.mul_comm, pow_mul]
  simpa only [one_mul] using (le_div_iff₀ (show 0 < (T^p)^(p+1) by positivity)).mp h

theorem sum_bound (hd : 0 < d) (F : Fin d → ℝ) (hp : ∀ i, 0 < F i)
    (hprod : 1 ≤ ∏ i, F i) : (d:ℝ) ≤ ∑ i, F i := by
  have h := Finset.sum_le_sum (s := univ) (f := fun i => 2 * Real.sqrt (F i))
    (g := fun i => F i + 1) (fun i _ => by
      nlinarith [Real.sq_sqrt (hp i).le, sq_nonneg (Real.sqrt (F i) - 1)])
  rw [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at h
  linarith [amgm_sqrt hd F hp hprod]

theorem section_sum {K : Set (Vec (p+1))} (hK : Convex ℝ K) (hu : IsUpperSet K)
    (hb : Bornology.IsBounded (cut K)) {T : ℝ} (ht : 0 < T)
    (he : T^(p+1) = ((p+1).factorial : ℝ) * volume.real (cut K)) :
    ((p+1:ℕ):ℝ)*T^p ≤ ∑ i, (p.factorial:ℝ) * area K i := by
  obtain ⟨hp,hprod⟩ := normalized_product hK hu hb ht he
  have h := sum_bound (Nat.succ_pos p) _ hp hprod
  unfold weight at h
  rw [← sum_div] at h
  exact (le_div_iff₀ (pow_pos ht _)).mp h

/-- Volume bound from a common measurable core, also for nonmeasurable outer sets. -/
theorem common_core {X Y Z : Set (Vec d)} (hx : volume X ≠ ⊤) (hy : volume Y ≠ ⊤)
    (hZ : MeasurableSet Z) (hZX : Z ⊆ X) (hZY : Z ⊆ Y) :
    volume.real ((X \ Y) ∪ (Y \ X)) ≤
      (volume.real X - volume.real Z) + (volume.real Y - volume.real Z) := by
  refine (measureReal_union_le _ _).trans (add_le_add ?_ ?_)
  · rw [← measureReal_sdiff hZX hZ hx]
    exact measureReal_mono (Set.sdiff_subset_sdiff Set.Subset.rfl hZY)
      (measure_ne_top_of_subset Set.sdiff_subset hx)
  · rw [← measureReal_sdiff hZY hZ hy]
    exact measureReal_mono (Set.sdiff_subset_sdiff Set.Subset.rfl hZX)
      (measure_ne_top_of_subset Set.sdiff_subset hy)

/-- Quantitative stability with constant 4d. The symmetric difference is
written out explicitly, so its two boundary conventions are unambiguous. -/
theorem corner_stability {K : Set (Vec (p+1))} (hK : Convex ℝ K) (hu : IsUpperSet K)
    (hb : Bornology.IsBounded (cut K)) {T : ℝ} (ht : 0 < T)
    (he : T^(p+1) = ((p+1).factorial : ℝ) * volume.real (cut K))
    (η : ℝ) (hsum : ∑ i, weight K T i = ((p+1:ℕ):ℝ)*(1+η)) :
    let Δ := simplex (fun _ : Fin (p+1) => 1/T)
    volume.real ((cut K \ Δ) ∪ (Δ \ cut K)) ≤
      4 * ((p+1:ℕ):ℝ) * volume.real (cut K) * Real.sqrt η := by
  intro Δ
  let G := fun i => max 1 (weight K T i)
  have hpG : ∀ i, 0 < G i := fun _ => lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hpos : ∀ _i : Fin (p+1), 0 < 1/T := fun _ => one_div_pos.mpr ht
  let Z := simplex (fun i => G i / T)
  have subC : Z ⊆ cut K := Set.Subset.trans
    (simplex_antitone (fun _ => div_le_div_of_nonneg_right (le_max_right _ _) ht.le))
      (support_simplex hK hu hb ht he)
  have subD : Z ⊆ Δ :=
    simplex_antitone (fun _ => div_le_div_of_nonneg_right (le_max_left _ _) ht.le)
  have hvol : volume.real Δ = volume.real (cut K) := by
    unfold Δ
    rw [scaled_volume ht (fun _ => zero_lt_one), he, mul_div_cancel_left₀ _ (by positivity)]
    simp
  have hvolZ : volume.real Z = volume.real (cut K) / ∏ i, G i := by
    unfold Z
    rw [scaled_volume ht hpG, he, mul_div_cancel_left₀ _ (by positivity)]
  have hc := common_core hb.measure_lt_top.ne (volume_simplex_lt_top hpos).ne
    (measurableSet_simplex _) subC subD
  change _ ≤ (volume.real (cut K) - volume.real Z) + (volume.real Δ - volume.real Z) at hc
  rw [hvol, hvolZ] at hc
  obtain ⟨hp,hprod⟩ := normalized_product hK hu hb ht he
  have hnum : 2 * (1 - (∏ i, G i)⁻¹) ≤ 4 * ((p+1:ℕ):ℝ) * Real.sqrt η :=
    stability_numeric (Nat.succ_pos p) _ hp hprod η hsum
  refine hc.trans ?_
  simp only [div_eq_mul_inv]
  nlinarith [mul_le_mul_of_nonneg_left hnum (measureReal_nonneg (μ := volume) (s := cut K))]
end Corner
#print axioms Corner.support
#print axioms Corner.area_pos
#print axioms Corner.support_simplex
#print axioms Corner.section_product
#print axioms Corner.section_sum
#print axioms Corner.corner_stability
