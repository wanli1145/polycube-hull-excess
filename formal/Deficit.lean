import SectionBridge
import Equality

open Finset MeasureTheory OrthantSlabs Orthant.Stirling

namespace Corner

noncomputable section

variable {p d : ℕ}

/-!
# From the coordinate quadratures to the exact lattice equality case

Here the dimension is d = p+1 with 0 < p. The input `SectionQuadrature K`
is (7) for each nonempty coordinate section, with each permissible choice
of height coordinate. No normalized section inequalities or equality
conditions are assumed. All counts refer to natural tuples in actual cuts.
-/

/-- A section is taken along the retained coordinates, in increasing order. -/
def latticeCounts (K : Set (Vec d)) (S : Finset (Fin d)) : ℝ :=
  ({m : Fin S.card → ℕ | (fun i => (m i : ℝ)) ∈
    cut (face K (S.orderEmbOfFin rfl))}.ncard : ℝ)

lemma latticeCounts_eq (K : Set (Vec d)) (S : Finset (Fin d)) (h : S.card = p) :
    latticeCounts K S =
      ({m : Fin p → ℕ | (fun i => (m i : ℝ)) ∈ cut (face K (S.orderEmbOfFin h))}.ncard : ℝ) := by
  subst p
  rfl

private lemma full_embedding (d : ℕ) (h : (univ : Finset (Fin d)).card = d) :
    (univ : Finset (Fin d)).orderEmbOfFin h = (OrderIso.refl (Fin d)).toOrderEmbedding :=
  (orderEmbOfFin_unique' _ (fun _ => mem_univ _)).symm

private lemma face_id (K : Set (Vec d)) :
    face K (OrderIso.refl (Fin d)).toOrderEmbedding = K := by
  have he : extend ((OrderIso.refl (Fin d)).toOrderEmbedding) = id := by
    funext x i
    exact extend_apply _ x i
  simp [face, he]

@[simp] theorem latticeCounts_univ (K : Set (Vec d)) :
    latticeCounts K univ = ({m : Fin d → ℕ | (fun i => (m i : ℝ)) ∈ cut K}.ncard : ℝ) := by
  rw [latticeCounts_eq K _ (show (univ : Finset (Fin d)).card = d by simp),
    full_embedding, face_id]

/-- The only quadrature hypothesis needed below. It uses the retained
coordinate conventions of SectionBridge and Stirling. -/
abbrev SectionRule (K : Set (Vec d)) (L : Finset (Fin d) → ℝ) : Prop :=
  ∀ a ∈ (univ : Finset (Fin d)), ∀ U, U ⊆ univ.erase a →
    volumes K (insert a U) ≤ rule (fun V => L (insert a V)) U

abbrev SectionQuadrature (K : Set (Vec d)) : Prop := SectionRule K (latticeCounts K)

/-- The mean of the codimension-one sections is the ordinary coordinate mean. -/
theorem mean_codim_one (K : Set (Vec (p+1))) :
    mean univ p (volumes K) = (∑ i, area K i) / ((p+1 : ℕ) : ℝ) := by
  have hcard : (univ : Finset (Fin (p+1))).card = p+1 := by simp
  have hm := Orthant.Sections.mean_erase (show 1 ≤ (univ : Finset (Fin (p+1))).card by
    rw [hcard]; omega) (volumes K)
  rw [hcard, Nat.add_sub_cancel] at hm
  rw [hm]
  congr 1
  refine sum_congr rfl (fun i _ => ?_)
  have h := volumes_erase K hcard i
  rw [full_embedding, face_id] at h
  exact h

/-- The normalized excess in the sum of codimension-one section volumes. -/
def sectionExcess (K : Set (Vec (p+1))) (T : ℝ) : ℝ :=
  (∑ i, weight K T i) / ((p+1 : ℕ) : ℝ) - 1

lemma weight_sum_sectionExcess (K : Set (Vec (p+1))) (T : ℝ) :
    ∑ i, weight K T i = ((p+1 : ℕ) : ℝ) * (1 + sectionExcess K T) := by
  rw [sectionExcess, add_sub_cancel, mul_div_cancel₀ _ (by positivity)]

lemma mean_sectionExcess (K : Set (Vec (p+1))) {T : ℝ} (ht : 0 < T) :
    mean univ p (volumes K) = T^p / (p.factorial : ℝ) * (1 + sectionExcess K T) := by
  rw [mean_codim_one, sectionExcess, add_sub_cancel]
  simp only [weight, ← sum_div, ← mul_sum]
  have hf : 0 < (p.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos p)
  field_simp

lemma inverseWeight_codim_one (p : ℕ) :
    inverseWeight (p+1) p = (p : ℝ) / 2 := by
  rw [inverseWeight, Nat.stirlingFirst_succ_self_left, Nat.cast_choose_two,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  have hf : 0 < (p.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos p)
  field_simp

/-- Keep the j = 1 summand of the nonnegative difference in (9). -/
theorem recover_with_deficit (hp : 0 < p) {I : ℕ → ℝ} {T : ℝ}
    (hV : ∀ k, 1 ≤ k → k ≤ p+1 → T^k ≤ (k.factorial : ℝ) * I k) :
    rising T (p+1) / (p+1).factorial +
      ((p : ℝ) / 2) * (I p - T^p / p.factorial) ≤ recover I (p+1) := by
  let B := fun k : ℕ => T^k / (k.factorial : ℝ)
  have hbase : rising T (p+1) / (p+1).factorial = recover B (p+1) := by
    have hb : scale B = fun k => T^k := by
      funext k
      exact mul_div_cancel₀ _ (Nat.cast_pos.mpr (Nat.factorial_pos k)).ne'
    rw [recover, hb, rising_eq_first]
  have hpos (j : ℕ) (hj : j ∈ range (p+1)) :
      0 ≤ inverseWeight (p+1) (p+1-j) * I (p+1-j) -
        inverseWeight (p+1) (p+1-j) * B (p+1-j) := by
    have hj' := mem_range.mp hj
    apply sub_nonneg.mpr
    apply mul_le_mul_of_nonneg_left _ (inverseWeight_nonneg _ _)
    apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))).mpr
    rw [mul_comm]
    exact hV _ (by omega) (by omega)
  have hone := single_le_sum hpos (show 1 ∈ range (p+1) from mem_range.mpr (by omega))
  rw [Nat.add_sub_cancel, inverseWeight_codim_one, ← mul_sub] at hone
  rw [hbase, add_comm, ← le_sub_iff_add_le, recover_row, recover_row, ← sum_sub_distrib]
  exact hone

lemma sectionExcess_nonneg {K : Set (Vec (p+1))}
    (hK : Convex ℝ K) (hu : IsUpperSet K) (hb : Bornology.IsBounded (cut K))
    {T : ℝ} (ht : 0 < T)
    (he : T^(p+1) = ((p+1).factorial : ℝ) * volume.real (cut K)) :
    0 ≤ sectionExcess K T := by
  obtain ⟨hp, hprod⟩ := normalized_product hK hu hb ht he
  rw [sectionExcess, sub_nonneg, le_div_iff₀ (by positivity), one_mul]
  exact sum_bound (Nat.succ_pos p) _ hp hprod

/-- The strengthened second inequality of (9), before the quadrature step. -/
theorem section_deficit {K : Set (Vec (p+1))} (hp : 0 < p)
    (hK : Convex ℝ K) (hu : IsUpperSet K) (hb : Bornology.IsBounded (cut K))
    {T : ℝ} (ht : 0 < T)
    (he : T^(p+1) = ((p+1).factorial : ℝ) * volume.real (cut K)) :
    rising T (p+1) / (p+1).factorial +
      sectionExcess K T * T^p / (2 * ((p-1).factorial : ℝ)) ≤
      recover (fun k => mean univ k (volumes K)) (p+1) := by
  refine le_trans (le_of_eq ?_) (recover_with_deficit hp
    (I := fun k => mean univ k (volumes K)) (all_section_means hK hu hb ht he))
  rw [mean_sectionExcess K ht, ← Nat.mul_factorial_pred hp.ne', Nat.cast_mul]
  have hf : 0 < ((p-1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  field_simp
  ring

/-- Formula (10) for an arbitrary table L satisfying the section rules. -/
theorem lattice_deficit_of_rule {K : Set (Vec (p+1))} (hp : 0 < p)
    (hK : Convex ℝ K) (hu : IsUpperSet K) (hb : Bornology.IsBounded (cut K))
    {T : ℝ} (ht : 0 < T)
    (he : T^(p+1) = ((p+1).factorial : ℝ) * volume.real (cut K))
    {L : Finset (Fin (p+1)) → ℝ} (hQ : SectionRule K L) :
    rising T (p+1) / (p+1).factorial +
      sectionExcess K T * T^p / (2 * ((p-1).factorial : ℝ)) ≤ L univ :=
  (section_deficit hp hK hu hb ht he).trans
    (all_heights_bound (V := volumes K) (L := L)
      (by simp : (univ : Finset (Fin (p+1))).card = p+1) hQ)

/-- This is the excess above the rising-factorial lower bound, divided
by the coefficient of the codimension-one term. -/
def latticeExcessFor (L : Finset (Fin (p+1)) → ℝ) (T : ℝ) : ℝ :=
  (L univ - rising T (p+1) / (p+1).factorial) *
    (2 * ((p-1).factorial : ℝ)) / T^p

theorem sectionExcess_le_latticeExcess_of_rule {K : Set (Vec (p+1))} (hp : 0 < p)
    (hK : Convex ℝ K) (hu : IsUpperSet K) (hb : Bornology.IsBounded (cut K))
    {T : ℝ} (ht : 0 < T)
    (he : T^(p+1) = ((p+1).factorial : ℝ) * volume.real (cut K))
    {L : Finset (Fin (p+1)) → ℝ} (hQ : SectionRule K L) :
    sectionExcess K T ≤ latticeExcessFor L T := by
  rw [latticeExcessFor, le_div_iff₀ (pow_pos ht p), ← div_le_iff₀ (by positivity),
    le_sub_iff_add_le, add_comm]
  exact lattice_deficit_of_rule hp hK hu hb ht he hQ

/-- A small lattice gap controls the distance to the isotropic simplex. -/
theorem lattice_stability_of_rule {K : Set (Vec (p+1))} (hp : 0 < p)
    (hK : Convex ℝ K) (hu : IsUpperSet K) (hb : Bornology.IsBounded (cut K))
    {T : ℝ} (ht : 0 < T)
    (he : T^(p+1) = ((p+1).factorial : ℝ) * volume.real (cut K))
    {L : Finset (Fin (p+1)) → ℝ} (hQ : SectionRule K L) :
    let Δ := simplex (fun _ : Fin (p+1) => T⁻¹)
    volume.real ((cut K \ Δ) ∪ (Δ \ cut K)) ≤
      4 * ((p+1:ℕ):ℝ) * volume.real (cut K) * Real.sqrt (latticeExcessFor L T) := by
  have h := corner_stability hK hu hb ht he (sectionExcess K T) (weight_sum_sectionExcess K T)
  simp only [one_div] at h
  refine h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (sectionExcess_le_latticeExcess_of_rule hp hK hu hb ht he hQ)) ?_)
  exact mul_nonneg (by positivity) measureReal_nonneg

/-- Equality in (9) forces integral scale and literal equality with Δ_T.
Closedness is needed here to identify the boundary of the cut. -/
theorem lattice_equality_of_rule {K : Set (Vec (p+1))} (hp : 0 < p)
    (hK : Convex ℝ K) (hc : IsClosed K) (hu : IsUpperSet K)
    (hb : Bornology.IsBounded (cut K)) {T : ℝ} (ht : 0 < T)
    (he : T^(p+1) = ((p+1).factorial : ℝ) * volume.real (cut K))
    {L : Finset (Fin (p+1)) → ℝ} (hQ : SectionRule K L)
    (hfull : L univ = ({m : Fin (p+1) → ℕ | (fun i => (m i : ℝ)) ∈ cut K}.ncard : ℝ))
    (heq : L univ = rising T (p+1) / (p+1).factorial) :
    ∃ q : ℕ, 0 < q ∧ T = (q : ℝ) ∧ cut K = simplex (fun _ : Fin (p+1) => (q : ℝ)⁻¹) := by
  have h := lattice_stability_of_rule hp hK hu hb ht he hQ
  simp only [latticeExcessFor, heq, sub_self, zero_mul, zero_div, Real.sqrt_zero, mul_zero] at h
  rw [hfull] at heq
  exact cut_eq_integral_simplex (Nat.succ_pos p) ht hc hu hb
    (le_antisymm h measureReal_nonneg) heq

/-- Formula (10) for the actual lattice counts of faces. The local
quadratures are the only extra hypothesis beyond the cut and its scale. -/
theorem lattice_deficit {K : Set (Vec (p+1))} (hp : 0 < p)
    (hK : Convex ℝ K) (hu : IsUpperSet K) (hb : Bornology.IsBounded (cut K))
    {T : ℝ} (ht : 0 < T)
    (he : T^(p+1) = ((p+1).factorial : ℝ) * volume.real (cut K))
    (hQ : SectionQuadrature K) :
    rising T (p+1) / (p+1).factorial +
      sectionExcess K T * T^p / (2 * ((p-1).factorial : ℝ)) ≤ latticeCounts K univ :=
    lattice_deficit_of_rule hp hK hu hb ht he hQ

/-- Equality in (9) forces integral scale and literal equality with Δ_T.
Closedness is needed here to identify the boundary of the cut. -/
theorem lattice_equality {K : Set (Vec (p+1))} (hp : 0 < p)
    (hK : Convex ℝ K) (hc : IsClosed K) (hu : IsUpperSet K)
    (hb : Bornology.IsBounded (cut K)) {T : ℝ} (ht : 0 < T)
    (he : T^(p+1) = ((p+1).factorial : ℝ) * volume.real (cut K))
    (hQ : SectionQuadrature K)
    (heq : latticeCounts K univ = rising T (p+1) / (p+1).factorial) :
    ∃ q : ℕ, 0 < q ∧ T = (q : ℝ) ∧ cut K = simplex (fun _ : Fin (p+1) => (q : ℝ)⁻¹) :=
    lattice_equality_of_rule hp hK hc hu hb ht he hQ (latticeCounts_univ K) heq

/-- Every section count in the rule is the cardinality of a finite set.
The natural tuples are bounded coordinatewise by ceilings of a common upper bound. -/
theorem finite_lattice_section {K : Set (Vec d)} (hb : Bornology.IsBounded (cut K))
    (S : Finset (Fin d)) :
    {m : Fin S.card → ℕ | (fun i => (m i : ℝ)) ∈
      cut (face K (S.orderEmbOfFin rfl))}.Finite := by
  obtain ⟨z, hz⟩ := (bounded_face (S.orderEmbOfFin rfl) hb).bddAbove
  apply (Set.Finite.pi' (fun i => Set.finite_Iic ⌈z i⌉₊)).subset
  intro m hm i
  have hle : (m i : ℝ) ≤ z i := hz (a := fun j => (m j : ℝ)) hm i
  exact Nat.cast_le.mp (hle.trans (Nat.le_ceil (z i)))

/-- Formula (9), valid even when p = 0. -/
theorem lattice_bound_of_rule {K : Set (Vec (p+1))}
    (hK : Convex ℝ K) (hu : IsUpperSet K) (hb : Bornology.IsBounded (cut K))
    {T : ℝ} (ht : 0 < T)
    (he : T^(p+1) = ((p+1).factorial : ℝ) * volume.real (cut K))
    {L : Finset (Fin (p+1)) → ℝ} (hQ : SectionRule K L) :
    rising T (p+1) / (p+1).factorial ≤ L univ :=
  Orthant.Stirling.corner_bound (V := volumes K) (L := L)
    (by simp : (univ : Finset (Fin (p+1))).card = p+1)
    (all_section_means hK hu hb ht he) hQ

/-- Equality holds exactly on the integral isotropic simplices when the
full-table entry is the true cardinality of the cut. -/
theorem lattice_equality_iff_of_rule {K : Set (Vec (p+1))} (hp : 0 < p)
    (hK : Convex ℝ K) (hc : IsClosed K) (hu : IsUpperSet K)
    (hb : Bornology.IsBounded (cut K)) {T : ℝ} (ht : 0 < T)
    (he : T^(p+1) = ((p+1).factorial : ℝ) * volume.real (cut K))
    {L : Finset (Fin (p+1)) → ℝ} (hQ : SectionRule K L)
    (hfull : L univ = ({m : Fin (p+1) → ℕ | (fun i => (m i : ℝ)) ∈ cut K}.ncard : ℝ)) :
    L univ = rising T (p+1) / (p+1).factorial ↔
      ∃ q : ℕ, 0 < q ∧ T = (q : ℝ) ∧ cut K = simplex (fun _ : Fin (p+1) => (q : ℝ)⁻¹) := by
  constructor
  · exact lattice_equality_of_rule hp hK hc hu hb ht he hQ hfull
  · rintro ⟨q, _, rfl, hcut⟩
    rw [hfull, hcut, ← deltaLattice_eq_simplex_sites _ ht]
    exact (deltaLattice_equality_iff (Nat.succ_pos p) ht.le).mpr ⟨q, rfl⟩

#print axioms finite_lattice_section
#print axioms lattice_bound_of_rule
#print axioms section_deficit
#print axioms lattice_deficit_of_rule
#print axioms lattice_stability_of_rule
#print axioms lattice_equality_of_rule
#print axioms lattice_equality_iff_of_rule
#print axioms lattice_deficit
#print axioms lattice_equality

end
end Corner
