import Combine
import Mass
import Balanced

/-! Test the weight of each *ordered* balanced distribution using ordinary
powers of the maximal ideal. -/
open Finset Orthant.Calibration
open scoped Classical
noncomputable section
namespace Ordinary
variable {p m : ℕ}

def EvenPlan (P : Plan p m) : Prop := ∀ r b,
    (∑ i, bump P r b i) = (b.val + ∑ i, (r i).val) / m

def gN (N : ℕ) (u : Base p) := N - ∑ i, u i

theorem degree_slot (hm : 0 < m) (P : Plan p m) (hp : EvenPlan P)
    (u : Base p) (b : Fin m) :
    (∑ i, takeSlot hm P u b i) = (b.val + ∑ i, u i) / m := by
  have hv : (∑ i, u i) = (∑ i, (res hm u i).val) + m * (∑ i, u i / m) := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl (fun i _ => (Nat.mod_add_div (u i) m).symm)
  unfold takeSlot
  rw [sum_add_distrib, hp, hv, ← add_assoc, Nat.add_mul_div_left _ _ hm, add_comm]

theorem hinge_slots (hm : 0 < m) (P : Plan p m) (hp : EvenPlan P) (N : ℕ) (u : Base p) :
    ∑ b, gN N (takeSlot hm P u b) = gN (m*N) u := by
  simp only [gN, degree_slot hm P hp, sum_cycle_sub_div hm]

def triangle (p N : ℕ) := (simplex (univ : Finset (Fin p)) N).image vec

theorem height_vec (N : ℕ) (x : Word p) :
    (gN N (vec x) : ℝ) = height N x := by
  rw [height, Finsupp.sum_fintype _ _ (fun _ => rfl)]
  rfl

theorem out_zero (N : ℕ) (u : Base p) (hu : u ∉ triangle p N) : gN N u = 0 := by
  by_contra hn
  apply hu
  let x : Word p := Finsupp.equivFunOnFinite.symm u
  refine mem_image.mpr ⟨x, mem_simplex.mpr ⟨?_, subset_univ _⟩,
    Finsupp.equivFunOnFinite.apply_symm_apply u⟩
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  change (∑ i, u i) < N
  unfold gN at hn
  omega

theorem calibrate_plan (hm : 0 < m) (P : Plan p m) (hp : EvenPlan P) (N : ℕ) :
    (∑ z ∈ simplex (univ : Finset (Fin p)) N, (wt P (vec z) : ℝ) * height N z) =
      hingeCount (m*N) p := by
  have hu : ∀ u ∉ triangle p (m*N), ∀ b, gN N (takeSlot hm P u b) = 0 := by
    intro u hz b
    have hh := (hinge_slots hm P hp N u).trans (out_zero _ _ hz)
    exact Nat.eq_zero_of_le_zero
      ((single_le_sum (f := fun j => gN N (takeSlot hm P u j))
        (fun _ _ => Nat.zero_le _) (mem_univ b)).trans_eq hh)
  have he := mass_eq hm P (gN N) (triangle p (m*N)) (triangle p N) hu (out_zero N)
  simp only [hinge_slots hm P hp, triangle] at he
  rw [sum_image vec_inj.injOn, sum_image vec_inj.injOn] at he
  have hr := congrArg (fun n : ℕ => (n : ℝ)) he
  simp only [Nat.cast_sum, Nat.cast_mul, height_vec] at hr
  rw [← hr, sum_heights, hinge, card_univ, Fintype.card_fin]

#print axioms calibrate_plan
end Ordinary
