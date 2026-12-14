import Calibration
import Quadrature
import Mathlib.Logic.Equiv.Fintype

/-!
# From symmetric unit-cell quadrature to orthant projection sums

A Boolean vertex is identified with its subset of unit entries. The total
coefficient of a lattice point counts the incident cells. Permutation
invariance makes it depend only on the number of zero coordinates.
The finite down-set A can be the actual support of an integer hinge or
any larger finite down-set containing the nonzero lattice values.
-/

noncomputable section
namespace Orthant.Weights
open Finset Calibration OrthantQuadrature
variable {p : ℕ}
abbrev Lattice (p : ℕ) := Fin p →₀ ℕ

def point (a : Lattice p) : Vec p := fun i => (a i : ℝ)

def bit (U : Finset (Fin p)) : Vec p := fun i => if i ∈ U then 1 else 0

def jump (U : Finset (Fin p)) : Lattice p :=
  Finsupp.equivFunOnFinite.symm (fun i => if i ∈ U then 1 else 0)

def back (m : Lattice p) (U : Finset (Fin p)) : Lattice p :=
  Finsupp.equivFunOnFinite.symm (fun i => m i - jump U i)

@[simp] theorem jump_apply (U : Finset (Fin p)) (i : Fin p) :
    jump U i = if i ∈ U then 1 else 0 := by
  simp [jump]

theorem point_jump (m : Lattice p) (U : Finset (Fin p)) :
    point (m + jump U) = point m + bit U := by
  funext i
  simp [point, bit, apply_ite Nat.cast]

theorem bit_mem (U : Finset (Fin p)) : bit U ∈ vertices p := by
  apply mem_vertices.mpr
  intro i
  simp only [bit]
  split <;> simp

theorem reindex (p : ℕ) (f : Vec p → ℝ) :
    (∑ v ∈ vertices p, f v) =
    ∑ U ∈ (univ : Finset (Fin p)).powerset, f (bit U) := by
  classical
  symm
  apply sum_bij (fun U _ => bit U)
  · exact fun U _ => bit_mem U
  · intro U _ W _ he
    ext i
    have hi := congrFun he i
    by_cases hu : i ∈ U <;> by_cases hw : i ∈ W <;> simp_all [bit]
  · intro v hv
    refine ⟨univ.filter (fun i => v i = 1), mem_powerset.mpr (subset_univ _), ?_⟩
    funext i
    rcases mem_vertices.mp hv i with hi | hi <;> simp [bit, hi]
  · exact fun _ _ => rfl

theorem bit_weight_eq {U W : Finset (Fin p)} (h : U.card = W.card) :
    symmetricWeight (bit U) = symmetricWeight (bit W) := by
  obtain ⟨σ, rfl⟩ := Equiv.Perm.exists_map_finset_eq U W h
  have eq : bit U = bit (U.map σ.toEmbedding) ∘ σ := by
    funext i
    simp [bit]
  rw [eq, symmetricWeight_perm]

def layerWeight (p r : ℕ) : ℝ :=
  if h : ∃ U : Finset (Fin p), U.card = r then
    symmetricWeight (bit h.choose)
  else 0

theorem layerWeight_eq (U : Finset (Fin p)) :
    symmetricWeight (bit U) = layerWeight p U.card := by
  have h : ∃ W : Finset (Fin p), W.card = U.card := ⟨U, rfl⟩
  rw [layerWeight, dite_eq_left h]
  exact bit_weight_eq h.choose_spec.symm

def pointWeight (p z : ℕ) : ℝ :=
  ∑ r ∈ range (p-z+1), ((p-z).choose r : ℝ) * layerWeight p r

theorem pointWeight_nonneg (p z : ℕ) : 0 ≤ pointWeight p z := by
  refine sum_nonneg (fun r _ => mul_nonneg (Nat.cast_nonneg _) ?_)
  unfold layerWeight
  split
  · exact symmetricWeight_nonneg _
  · exact le_rfl

theorem pointWeight_eq (B : Finset (Fin p)) :
    (∑ U ∈ B.powerset, symmetricWeight (bit U)) = pointWeight p (p-B.card) := by
  have hb : B.card ≤ p := by simpa using B.card_le_univ
  rw [pointWeight, Nat.sub_sub_self hb, powerset_card_disjiUnion]
  erw [sum_disjiUnion]
  refine sum_congr rfl (fun r hr => ?_)
  have eq : (∑ U ∈ B.powersetCard r, symmetricWeight (bit U)) =
      ∑ _U ∈ B.powersetCard r, layerWeight p r :=
    sum_congr rfl (fun U hu => by rw [layerWeight_eq, (mem_powersetCard.mp hu).2])
  rw [eq, sum_const, nsmul_eq_mul, card_powersetCard]

/-- A finite down-set of lattice anchors can cover the support exactly. -/
def Lower (A : Finset (Lattice p)) : Prop :=
  ∀ m ∈ A, ∀ a : Lattice p, (∀ i, a i ≤ m i) → a ∈ A

private theorem translated_sum {A : Finset (Lattice p)} (ha : Lower A)
    (g : Lattice p → ℝ) (hg : ∀ m, m ∉ A → g m = 0) (U : Finset (Fin p)) :
    (∑ a ∈ A, g (a + jump U)) = ∑ m ∈ A, if U ⊆ m.support then g m else 0 := by
  classical
  have hf : (∑ a ∈ A, g (a + jump U)) =
      ∑ a ∈ A.filter (fun a => a + jump U ∈ A), g (a + jump U) := by
    symm
    apply sum_subset (filter_subset _ _)
    intro a h hnot
    exact hg _ (fun hm => hnot (mem_filter.mpr ⟨h,hm⟩))
  rw [hf, ← sum_filter]
  apply sum_bij (fun a _ => a + jump U)
  · intro a h
    refine mem_filter.mpr ⟨(mem_filter.mp h).2, ?_⟩
    intro i hi
    simp [Finsupp.mem_support_iff, hi]
  · exact fun _ _ _ _ he => add_right_cancel he
  · intro m hm
    obtain ⟨hmA, hu⟩ := mem_filter.mp hm
    have hback : back m U + jump U = m := by
      ext i
      simp only [back, Finsupp.add_apply, Finsupp.equivFunOnFinite_symm_apply_apply]
      apply Nat.sub_add_cancel
      by_cases hi : i ∈ U
      · rw [jump_apply, ite_eq_left hi]
        exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (hu hi))
      · simp [hi]
    have hmem : back m U ∈ A := ha m hmA _ (fun i => by
      simp only [back, Finsupp.equivFunOnFinite_symm_apply_apply]
      exact Nat.sub_le _ _)
    exact ⟨_, mem_filter.mpr ⟨hmem, by rwa [hback]⟩, hback⟩
  · exact fun _ _ => rfl

/-- Collect the unit-cell vertex contributions at each lattice point.
Only the nonzero coordinates can be upper endpoints of incident cells. -/
theorem collect {A : Finset (Lattice p)} (ha : Lower A) (g : Vec p → ℝ)
    (hg : ∀ m : Lattice p, m ∉ A → g (point m) = 0) :
    (∑ a ∈ A, ∑ v ∈ vertices p, symmetricWeight v * g (point a + v)) =
    weighted univ (pointWeight p) A Finsupp.support (fun m => g (point m)) := by
  classical
  rw [sum_comm, reindex]
  let F (U : Finset (Fin p)) (m : Lattice p) : ℝ :=
    if U ⊆ m.support then symmetricWeight (bit U) * g (point m) else 0
  have heq (U : Finset (Fin p)) :
      (∑ a ∈ A, symmetricWeight (bit U) * g (point a + bit U)) = ∑ m ∈ A, F U m := by
    simp only [← point_jump, ← mul_sum]
    rw [translated_sum ha (fun m => g (point m)) hg, mul_sum]
    refine sum_congr rfl (fun m _ => ?_)
    simp only [F, mul_ite, mul_zero]
  rw [sum_congr rfl (fun U _ => heq U), sum_comm]
  refine sum_congr rfl (fun m _ => ?_)
  have hfilter :
      (univ : Finset (Fin p)).powerset.filter (· ⊆ m.support) = m.support.powerset := by
    ext U
    simp
  unfold F
  rw [← sum_filter, hfilter, ← sum_mul, pointWeight_eq, card_univ, Fintype.card_fin]

theorem simplex_lower (p n : ℕ) :
    Lower (simplex (univ : Finset (Fin p)) n) := by
  intro m hm a ham
  refine mem_simplex.mpr ⟨lt_of_le_of_lt ?_ (mem_simplex.mp hm).1, subset_univ _⟩
  rw [Finsupp.sum_fintype _ _ (by simp), Finsupp.sum_fintype _ _ (by simp)]
  exact sum_le_sum (fun i _ => ham i)

theorem hinge_point (n : ℕ) (m : Lattice p) :
    OrthantQuadrature.hinge (n : ℤ) (point m) = height n m := by
  unfold OrthantQuadrature.hinge height point
  rw [Int.cast_natCast, ← Nat.cast_sum, Finsupp.sum_fintype _ _ (by simp)]
  by_cases h : (∑ i, m i) ≤ n
  · rw [Nat.cast_sub h, max_eq_left (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  · have hh := le_of_not_ge h
    rw [Nat.sub_eq_zero_of_le hh, Nat.cast_zero, max_eq_right (sub_nonpos.mpr (Nat.cast_le.mpr hh))]

theorem hinge_outside (n : ℕ) (m : Lattice p)
    (hm : m ∉ simplex (univ : Finset (Fin p)) n) :
    OrthantQuadrature.hinge (n : ℤ) (point m) = 0 := by
  rw [hinge_point, height]
  have h : n ≤ m.sum (fun _ e => e) := le_of_not_gt
    (fun ht => hm (mem_simplex.mpr ⟨ht, subset_univ _⟩))
  rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]

/-- Only finitely many integrated hinge equalities are required. -/
def HingeTests (p : ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ p+1 →
    (∑ a ∈ simplex (univ : Finset (Fin p)) n, ∑ v ∈ vertices p,
      symmetricWeight v * OrthantQuadrature.hinge (n : ℤ) (point a + v)) =
    (n : ℝ)^(p+1) / (p+1).factorial

theorem calibrated (h : HingeTests p) :
    Calibrated (univ : Finset (Fin p)) (zeroCoeff p (pointWeight p)) := by
  have hh : ∀ n, 1 ≤ n → n ≤ (univ : Finset (Fin p)).card + 1 →
      weighted (univ : Finset (Fin p)) (pointWeight p)
        (simplex univ n) Finsupp.support (height n) =
      volume n (univ : Finset (Fin p)).card := by
    intro n hn hn'
    rw [card_univ, Fintype.card_fin] at hn'
    have ht := h n hn hn'
    rw [collect (simplex_lower p n) _ (hinge_outside n)] at ht
    simpa only [hinge_point, card_univ, Fintype.card_fin, volume] using ht
  simpa only [card_univ, Fintype.card_fin] using calibrate_points hh

/-- All vertex sums have been replaced by (7) on lattice sections.
The remaining inputs are exactly the finite tiling inequality and the
closed-form hinge integrals. -/
theorem vertices_to_rule {A : Finset (Lattice p)}
    (hh : HingeTests p) (ha : Lower A) (g : Vec p → ℝ)
    (hg : ∀ m : Lattice p, m ∉ A → g (point m) = 0) :
    (∑ a ∈ A, ∑ v ∈ vertices p, symmetricWeight v * g (point a + v)) =
      Stirling.rule (table A Finsupp.support (fun m => g (point m))) univ := by
  have hc : Calibrated (univ : Finset (Fin p))
      (zeroCoeff (univ : Finset (Fin p)).card (pointWeight p)) := by
    simpa only [card_univ, Fintype.card_fin] using calibrated hh
  rw [collect ha g hg, weighted_rule hc A Finsupp.support _ (fun m _ => subset_univ _)]

#print axioms reindex
#print axioms bit_weight_eq
#print axioms pointWeight_nonneg
#print axioms pointWeight_eq
#print axioms collect
#print axioms simplex_lower
#print axioms hinge_point
#print axioms hinge_outside
#print axioms calibrated
#print axioms vertices_to_rule

end Orthant.Weights
