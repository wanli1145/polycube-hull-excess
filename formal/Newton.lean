import Length
import Stirling
import Slabs
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology

open Set MeasureTheory Filter Topology OrthantSlabs
open scoped Pointwise

namespace Orthant.Newton

noncomputable section
variable {s d p : ℕ}

/-!
# Exponents and the Newton polyhedron

A is a finite family of exponent vectors. We work in the monoid of
exponents and give a separate explicit interface for any interpretation
by lengths. No Riemann limit or analytic quadrature is postulated globally.
-/

/-- Exponent vectors divisible by a product of exactly n generators.
The coefficient c i is the number of copies of the i-th generator. -/
def powerExponents (A : Fin s → Fin d → ℕ) (n : ℕ) : Set (Fin d → ℕ) :=
  {m | ∃ c : Fin s → ℕ, (∑ i, c i) = n ∧ ∀ j, ∑ i, c i * A i j ≤ m j}

/-- A convex combination of the exponents, plus an arbitrary nonnegative vector. -/
def polyhedron (A : Fin s → Fin d → ℕ) : Set (Vec d) :=
  {x | ∃ w : Fin s → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
    ∀ j, ∑ i, w i * (A i j : ℝ) ≤ x j}

theorem polyhedron_eq (A : Fin s → Fin d → ℕ) :
    polyhedron A =
      convexHull ℝ (Set.range (fun (i : Fin s) (j : Fin d) => (A i j : ℝ))) +
        Ici (0 : Vec d) := by
  let v : Fin s → Vec d := fun i j => (A i j : ℝ)
  change polyhedron A = convexHull ℝ (Set.range v) + Ici 0
  rw [convexHull_range_eq_exists_affineCombination]
  ext x
  constructor
  · rintro ⟨w, hw, hs, hle⟩
    let z := ∑ i, w i • v i
    have hzx : z ≤ x := by
      intro j
      rw [show z = ∑ i, w i • v i from rfl, Finset.sum_apply]
      exact hle j
    exact Set.mem_add.mpr ⟨z,
      ⟨Finset.univ, w, fun i _ => hw i, hs,
        Finset.affineCombination_eq_linear_combination _ _ _ hs⟩,
      x - z, sub_nonneg.mpr hzx, add_sub_cancel _ _⟩
  · rintro ⟨z, ⟨S, w, hw, hs, hz⟩, y, hy, rfl⟩
    rw [Finset.affineCombination_eq_linear_combination S v w hs] at hz
    subst z
    refine ⟨fun i => if i ∈ S then w i else 0, ?_, ?_, ?_⟩
    · intro i
      dsimp only
      split
      · exact hw _ ‹_›
      · exact le_rfl
    · simpa only [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter] using
        (show (∑ i ∈ S, w i) = 1 from hs)
    · intro j
      simp only [ite_mul, zero_mul, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.univ_inter, Pi.add_apply, Finset.sum_apply]
      exact le_add_of_nonneg_right (hy j)

theorem polyhedron_closed (A : Fin s → Fin d → ℕ) : IsClosed (polyhedron A) := by
  rw [polyhedron_eq]
  exact isClosed_Ici.add_left_of_isCompact ((Set.finite_range _).isCompact_convexHull ℝ)

theorem polyhedron_convex (A : Fin s → Fin d → ℕ) : Convex ℝ (polyhedron A) := by
  rw [polyhedron_eq]
  exact (convex_convexHull ℝ _).add (convex_Ici _)

theorem polyhedron_upper (A : Fin s → Fin d → ℕ) : IsUpperSet (polyhedron A) := by
  rintro x y hxy ⟨w, hw, hs, hx⟩
  exact ⟨w, hw, hs, fun j => le_trans (hx j) (hxy j)⟩

/-- Discard surplus copies while preserving every coordinate bound. -/
theorem trim {n : ℕ} (b : Fin s → ℕ) (h : n ≤ ∑ i, b i) :
    ∃ c : Fin s → ℕ, (∑ i, c i) = n ∧ ∀ i, c i ≤ b i := by
  induction s generalizing n with
  | zero =>
    simp at h
    exact ⟨b, by simp [h], fun _ => le_rfl⟩
  | succ s ih =>
    let a := min n (b 0)
    rw [Fin.sum_univ_succ] at h
    have htail : n - a ≤ ∑ i : Fin s, b i.succ := by unfold a; omega
    obtain ⟨c, hc, hcb⟩ := ih (n := n - a) (fun i => b i.succ) htail
    refine ⟨Fin.cons (α := fun _ => ℕ) a c, ?_, ?_⟩
    · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hc]
      exact Nat.add_sub_of_le (min_le_left _ _)
    · rw [Fin.forall_fin_succ]
      simpa only [Fin.cons_zero, Fin.cons_succ] using
        (show a ≤ b 0 ∧ ∀ i : Fin s, c i ≤ b i.succ from ⟨min_le_right _ _, hcb⟩)

/-- Rounding a vector of total mass n+s supplies at least n copies, even
if some entries are already integers. -/
theorem round_and_trim {n : ℕ} (w : Fin s → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : (∑ i, w i) = ((n+s : ℕ) : ℝ)) :
    ∃ c : Fin s → ℕ, (∑ i, c i) = n ∧ ∀ i, (c i : ℝ) ≤ w i := by
  have hle : n ≤ ∑ i, ⌊w i⌋₊ := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_sum]
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (Nat.sub_one_lt_floor (w i)).le)
    rw [Finset.sum_sub_distrib, hs, Nat.cast_add, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, add_sub_cancel_right] at h
    exact h
  obtain ⟨c, hsum, hc⟩ := trim _ hle
  exact ⟨c, hsum, fun i => (Nat.cast_le.mpr (hc i)).trans (Nat.floor_le (hw i))⟩

def scaledPoint (m : Fin d → ℕ) (n : ℕ) : Vec d := fun j => (m j : ℝ) / (n : ℝ)

theorem exponent_subset {A : Fin s → Fin d → ℕ} {m : Fin d → ℕ} {n : ℕ}
    (hn : 1 ≤ n) (hm : m ∈ powerExponents A n) : scaledPoint m n ∈ polyhedron A := by
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨c, hc, hle⟩ := hm
  refine ⟨fun i => (c i : ℝ) / (n : ℝ), fun i => div_nonneg (Nat.cast_nonneg _) hn'.le, ?_, ?_⟩
  · rw [← Finset.sum_div, ← Nat.cast_sum, hc, div_self hn'.ne']
  · intro j
    simp only [div_mul_eq_mul_div, ← Finset.sum_div, scaledPoint]
    apply div_le_div_of_nonneg_right _ hn'.le
    have h := (Nat.cast_le (α := ℝ)).mpr (hle j)
    simpa only [Nat.cast_sum, Nat.cast_mul] using h

theorem shifted_subset {A : Fin s → Fin d → ℕ} {m : Fin d → ℕ} {n : ℕ}
    (hn : 1 ≤ n) (hm : scaledPoint m (n+s) ∈ polyhedron A) : m ∈ powerExponents A n := by
  obtain ⟨w, hw, hs, hle⟩ := hm
  let r : ℝ := ((n+s : ℕ) : ℝ)
  have hr : 0 < r := Nat.cast_pos.mpr (Nat.add_pos_left hn s)
  have hmass : (∑ i, r * w i) = ((n+s : ℕ) : ℝ) := by rw [← Finset.mul_sum, hs, mul_one]
  obtain ⟨c, hc, hc'⟩ := round_and_trim (n := n) (fun i => r * w i)
    (fun i => mul_nonneg hr.le (hw i)) hmass
  refine ⟨c, hc, fun j => ?_⟩
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ i, (r * w i) * (A i j : ℝ) := Finset.sum_le_sum (fun i _ => by
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right (hc' i) (Nat.cast_nonneg _))
    _ = r * ∑ i, w i * (A i j : ℝ) := by simp only [mul_assoc, Finset.mul_sum]
    _ ≤ (m j : ℝ) := by rw [mul_comm]; exact (le_div_iff₀ hr).mp (hle j)

theorem mem_dilate {A : Fin s → Fin d → ℕ} {m : Fin d → ℕ} {n : ℕ}
    (hn : 1 ≤ n) :
    (fun j => (m j : ℝ)) ∈ (n : ℝ) • polyhedron A ↔ scaledPoint m n ∈ polyhedron A := by
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hn'.ne']
  have he : (n : ℝ)⁻¹ • (fun j => (m j : ℝ)) = scaledPoint m n := by
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, scaledPoint, div_eq_inv_mul]
  rw [he]

/-- Both Newton-polyhedron inclusions as literal set inclusions. -/
theorem power_sandwich (A : Fin s → Fin d → ℕ) {n : ℕ} (hn : 1 ≤ n) :
    {m : Fin d → ℕ | (fun j => (m j : ℝ)) ∈ ((n+s : ℕ) : ℝ) • polyhedron A} ⊆
      powerExponents A n ∧ powerExponents A n ⊆
      {m : Fin d → ℕ | (fun j => (m j : ℝ)) ∈ (n : ℝ) • polyhedron A} := by
  constructor
  · intro m hm
    exact shifted_subset hn ((mem_dilate (m := m) (A := A) (n := n+s) (by omega)).mp hm)
  · intro m hm
    exact (mem_dilate hn).mpr (exponent_subset hn hm)

def dilatedSites (A : Fin s → Fin d → ℕ) (n : ℕ) : Set (Fin d → ℕ) :=
  {m | scaledPoint m n ∈ cut (polyhedron A)}

def colengthSeq (A : Fin s → Fin d → ℕ) (n : ℕ) : ℕ := (powerExponents A n)ᶜ.ncard

theorem sites_sandwich (A : Fin s → Fin d → ℕ) {n : ℕ} (hn : 1 ≤ n) :
    dilatedSites A n ⊆ (powerExponents A n)ᶜ ∧
      (powerExponents A n)ᶜ ⊆ dilatedSites A (n+s) := by
  constructor
  · intro m hm hex
    exact hm.2 (exponent_subset hn hex)
  · intro m hm
    exact ⟨fun j => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      fun hex => hm (shifted_subset hn hex)⟩

theorem sites_finite (A : Fin s → Fin d → ℕ) (hb : Bornology.IsBounded (cut (polyhedron A)))
    {n : ℕ} (hn : 1 ≤ n) : (dilatedSites A n).Finite := by
  obtain ⟨z, hz⟩ := hb.bddAbove
  apply (Set.Finite.pi' (fun j => Set.finite_Iic ⌈z j * (n : ℝ)⌉₊)).subset
  intro m hm j
  have hle : (m j : ℝ) / (n : ℝ) ≤ z j := hz (a := scaledPoint m n) hm j
  exact Nat.cast_le.mp (((div_le_iff₀ (Nat.cast_pos.mpr hn)).mp hle).trans (Nat.le_ceil _))

theorem count_comparison (A : Fin s → Fin d → ℕ) (hb : Bornology.IsBounded (cut (polyhedron A)))
    {n : ℕ} (hn : 1 ≤ n) : (dilatedSites A n).ncard ≤ colengthSeq A n ∧
      colengthSeq A n ≤ (dilatedSites A (n+s)).ncard := by
  obtain ⟨hl, hu⟩ := sites_sandwich A hn
  have hf := sites_finite A hb (n := n+s) (by omega)
  exact ⟨Set.ncard_le_ncard hl (hf.subset hu), Set.ncard_le_ncard hu hf⟩

/-- The lattice asymptotic on the cut is the only limit input. -/
theorem multiplicity (A : Fin s → Fin d → ℕ) (hb : Bornology.IsBounded (cut (polyhedron A)))
    (hv : Tendsto (fun n : ℕ => ((dilatedSites A n).ncard : ℝ) / (n : ℝ)^d)
      atTop (𝓝 (volume.real (cut (polyhedron A))))) :
    Length.HasMultiplicity d (colengthSeq A) ((d.factorial : ℝ) * volume.real (cut (polyhedron A))) :=
  Length.multiplicity_of_shifted_counts (s := s) (C := fun n => (dilatedSites A n).ncard)
    (fun _ hn => count_comparison A hb hn) hv

/-- The zeroth coordinate is always retained. S indexes the other retained
coordinates. The count uses actual divisibility by generators. -/
def sectionLength (A : Fin s → Fin (p+1) → ℕ) (S : Finset (Fin p)) : ℝ :=
  ({m : Fin (p+1) → ℕ | m ∉ powerExponents A 1 ∧
    ∀ i : Fin p, i ∉ S → m i.succ = 0}.ncard : ℝ)

/-- Numerical form of (14) with the geometric and asymptotic hypotheses explicit. -/
theorem ma_smirnov (A : Fin s → Fin (p+1) → ℕ) (hb : Bornology.IsBounded (cut (polyhedron A)))
    (hv : Tendsto (fun n : ℕ => ((dilatedSites A n).ncard : ℝ) / (n : ℝ)^(p+1))
      atTop (𝓝 (volume.real (cut (polyhedron A)))))
    {e : ℝ} (hHS : Length.HasMultiplicity (p+1) (colengthSeq A) e)
    (hQ : volume.real (cut (polyhedron A)) ≤ Stirling.rule (sectionLength A) Finset.univ) :
    e ≤ ∑ j ∈ Finset.range (p+1), (-1 : ℝ)^j * ((p+1-j).factorial : ℝ) *
      (Nat.stirlingSecond (p+1) (p+1-j) : ℝ) * Stirling.mean Finset.univ (p-j) (sectionLength A) := by
  have he := tendsto_nhds_unique hHS (multiplicity A hb hv)
  rw [he]
  refine (mul_le_mul_of_nonneg_left hQ (Nat.cast_nonneg _)).trans_eq ?_
  rw [Stirling.rule, Finset.card_univ, Fintype.card_fin, Stirling.quad_row, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hj' := Finset.mem_range.mp hj
  rw [Stirling.row, show p+1-j-1 = p-j by omega]
  have hfac : 0 < ((p+1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  field_simp

theorem mem_power_one_iff {A : Fin s → Fin d → ℕ} {m : Fin d → ℕ} :
    m ∈ powerExponents A 1 ↔ ∃ i, A i ≤ m := by
  constructor
  · rintro ⟨c, hc, hle⟩
    obtain ⟨i, hi⟩ : ∃ i, 1 ≤ c i := by
      by_contra! h
      have hz : ∀ i, c i = 0 := fun i => Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (h i))
      simp [hz] at hc
    refine ⟨i, fun j => ?_⟩
    calc
      A i j ≤ c i * A i j := Nat.le_mul_of_pos_left _ hi
      _ ≤ ∑ k, c k * A k j := Finset.single_le_sum (f := fun k => c k * A k j)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      _ ≤ m j := hle j
  · rintro ⟨i, hi⟩
    refine ⟨fun j => if i = j then 1 else 0, by simp, fun j => ?_⟩
    simpa only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true] using hi j

#print axioms mem_power_one_iff
#print axioms power_sandwich
#print axioms polyhedron_eq
#print axioms multiplicity
#print axioms ma_smirnov

end
end Orthant.Newton
