import Sites
import Deficit
import OrthantRule

/-!
The original geometric hypotheses alone imply the sharp lattice bound.
All retained faces, height choices and counts are constructed here.
The normalization T is the unique nonnegative root of T^d = d! |C|.
-/

open OrthantSlabs OrthantTiling Orthant.Stirling Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace Corner
variable {p d : ℕ}

theorem face_rule {K : Set (Vec d)} (hK : Convex ℝ K) (hc : IsClosed K)
    (hu : IsUpperSet K) (hb : Bornology.IsBounded (cut K))
    {a : Fin d} {U : Finset (Fin d)} (ha : a ∉ U)
    (h : (insert a U).card = p+1) :
    volumes K (insert a U) ≤ rule (fun V => counts K (insert a V)) U := by
  let e := (insert a U).orderEmbOfFin h
  obtain ⟨i,hi⟩ := index_in_face h (mem_insert_self a U)
  let L := face K e
  have hc' := closed_face e hc
  have hu' := upper_face e hu
  have hb' := bounded_face e hb
  obtain ⟨n,hs⟩ := height_support i hc' hu' hb'
  have hcv := height_convex i hc' hu' (convex_face e hK) hb'
  obtain ⟨hint,he⟩ := height_integral i hc' hb'
  have hlev : ∀ m, height i L (embed m) ≤ (levels i L m : ℝ) :=
    fun m => Nat.le_ceil _
  have hzero : ∀ m ∉ Orthant.Calibration.simplex univ n, (levels i L m : ℝ) = 0 := by
    intro m hm
    rw [levels_out i hs m hm, Nat.cast_zero]
  have hQ := Orthant.Rule.quadrature n hcv hint.integrableOn hs hlev hzero
  rw [he] at hQ
  rw [volumes_eq K _ h]
  refine hQ.trans_eq ?_
  have haxes : univ.map (axes e i) = U := axes_univ i ha h hi
  rw [← haxes,rule_map]
  congr 1
  funext T
  have hh : e i = a := hi
  rw [sites_table e i hc hu hb hs T,hh]

theorem all_rules {K : Set (Vec d)} (hK : Convex ℝ K) (hc : IsClosed K)
    (hu : IsUpperSet K) (hb : Bornology.IsBounded (cut K)) :
    SectionRule K (counts K) := by
  intro a _ U hU
  have ha : a ∉ U := fun h => (mem_erase.mp (hU h)).1 rfl
  exact face_rule hK hc hu hb ha (card_insert_of_notMem ha)

variable {K : Set (Vec (p+1))} (hK : Convex ℝ K) (hc : IsClosed K)
    (hu : IsUpperSet K) (hb : Bornology.IsBounded (cut K))
    {T : ℝ} (he : T^(p+1) = ((p+1).factorial : ℝ) * volume.real (cut K))

include hK hc hu hb he

theorem sharp_bound (ht : 0 ≤ T) :
    rising T (p+1) / (p+1).factorial ≤
      ({m : Fin (p+1) → ℕ | (fun i => (m i : ℝ)) ∈ cut K}.ncard : ℝ) := by
  rcases ht.eq_or_lt with h|h
  · rw [← h,rising,prod_eq_zero (mem_range.mpr (Nat.succ_pos p)) (by simp),zero_div]
    exact Nat.cast_nonneg _
  · rw [← counts_univ]
    exact lattice_bound_of_rule hK hu hb h he (all_rules hK hc hu hb)

theorem sharp_deficit (hp : 0 < p) (ht : 0 < T) :
    rising T (p+1) / (p+1).factorial +
      sectionExcess K T * T^p / (2 * ((p-1).factorial : ℝ)) ≤
      ({m : Fin (p+1) → ℕ | (fun i => (m i : ℝ)) ∈ cut K}.ncard : ℝ) := by
  rw [← counts_univ]
  exact lattice_deficit_of_rule hp hK hu hb ht he (all_rules hK hc hu hb)

theorem sharp_stability (hp : 0 < p) (ht : 0 < T) :
    let Δ := simplex (fun _ : Fin (p+1) => T⁻¹)
    volume.real ((cut K \ Δ) ∪ (Δ \ cut K)) ≤
      4 * ((p+1:ℕ):ℝ) * volume.real (cut K) * Real.sqrt (latticeExcessFor (counts K) T) :=
  lattice_stability_of_rule hp hK hu hb ht he (all_rules hK hc hu hb)

def delta (d : ℕ) (T : ℝ) := {x : Vec d | 0 ≤ x ∧ ∑ i, x i < T}

omit hK hc hu hb he in
lemma delta_eq {T : ℝ} (ht : 0 < T) :
    delta d T = simplex (fun _ : Fin d => T⁻¹) := by
  ext x
  simp only [delta,simplex,Set.mem_ofPred_eq,← mul_sum,inv_mul_lt_iff₀ ht,mul_one]
  rfl

omit hK hc hu in
lemma zero_volume (ht : T = 0) : volume (cut K) = 0 := by
  subst T
  rw [zero_pow (by omega : p+1 ≠ 0)] at he
  have hv := (mul_eq_zero.mp he.symm).resolve_left (by positivity)
  exact (ENNReal.toReal_eq_zero_iff _).mp hv |>.resolve_right hb.measure_lt_top.ne

theorem sharp_equality (hp : 0 < p) (ht : 0 ≤ T) :
    ({m : Fin (p+1) → ℕ | (fun i => (m i : ℝ)) ∈ cut K}.ncard : ℝ) =
      rising T (p+1) / (p+1).factorial ↔
      ∃ q : ℕ, T = (q : ℝ) ∧ cut K = delta (p+1) q := by
  rcases ht.eq_or_lt with h|h
  · have hv := zero_volume hb he h.symm
    have hsub : cut K ⊆ cut Set.univ :=
      cut_subset_of_diff_null hc (fun _ _ _ _ => Set.mem_univ _) (measure_mono_null Set.sdiff_subset hv)
    have h0 : cut K = ∅ := by simpa [cut] using hsub
    have hd : delta (p+1) 0 = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hx.2.not_ge (sum_nonneg fun i _ => hx.1 i)
    rw [← h, h0, rising,prod_eq_zero (mem_range.mpr (Nat.succ_pos p)) (by simp)]
    simp
    exact ⟨0, by simp [hd]⟩
  rw [← counts_univ,lattice_equality_iff_of_rule hp hK hc hu hb h he
      (all_rules hK hc hu hb) (counts_univ K)]
  constructor
  · rintro ⟨q,hq,rfl,hc'⟩
    exact ⟨q,rfl,(hc'.trans (delta_eq h).symm)⟩
  · rintro ⟨q,rfl,hc'⟩
    exact ⟨q,by exact_mod_cast h,rfl,hc'.trans (delta_eq h)⟩

end Corner
#print axioms Corner.face_rule
#print axioms Corner.all_rules
#print axioms Corner.sharp_bound
#print axioms Corner.sharp_deficit
#print axioms Corner.sharp_stability
#print axioms Corner.sharp_equality
