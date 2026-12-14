import Allocation

/-! Exact regrouping by slot and residue vector for a finitely supported cost. -/
open Finset
open scoped Classical
noncomputable section
namespace Ordinary

/-- Each admissible pair (column, residue) has a preimage. -/
theorem slot_preimage {p m : ℕ} (hm : 0 < m) (P : Plan p m)
    (b : Fin m) (z : Base p) (r : Residues p m) (hz : bump P r b ≤ z) :
    ∃ u, takeSlot hm P u b = z ∧ res hm u = r := by
  let u : Base p := fun i => m * (z i - bump P r b i) + (r i).val
  have hr : res hm u = r := by
    funext i
    apply Fin.ext
    dsimp only [res, u]
    rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (r i).isLt]
  refine ⟨u, ?_, hr⟩
  funext i
  rw [takeSlot, hr]
  dsimp only [u]
  rw [Nat.mul_add_div hm, Nat.div_eq_of_lt (r i).isLt, Nat.add_zero, Nat.sub_add_cancel (hz i)]

/-- If the truncations contain both supports, summing the allocation costs
counts every column with precisely its prescribed weight. -/
theorem mass_eq {p m : ℕ} (hm : 0 < m) (P : Plan p m) (g : Base p → ℕ)
    (U V : Finset (Base p)) (hu : ∀ u ∉ U, ∀ b, g (takeSlot hm P u b) = 0)
    (hv : ∀ z ∉ V, g z = 0) :
    ∑ u ∈ U, ∑ b, g (takeSlot hm P u b) = ∑ z ∈ V, wt P z * g z := by
  refine le_antisymm (regroup hm P g U V hv) ?_
  simp only [wt, sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm, sum_comm (s := U)]
  refine sum_le_sum fun b _ => ?_
  let f := fun u => (takeSlot hm P u b, res hm u)
  let C := fun x : Base p × Residues p m => if bump P x.2 b ≤ x.1 then g x.1 else 0
  have he (u) : C (f u) = g (takeSlot hm P u b) := by
    have hb : bump P (res hm u) b ≤ takeSlot hm P u b :=
      fun i => Nat.le_add_left _ _
    exact ite_eq_left hb
  calc
    _ = ∑ x ∈ V ×ˢ (univ : Finset (Residues p m)), C x := by rw [sum_product]
    _ ≤ ∑ x ∈ U.image f, C x := by
      refine sum_le_sum_of_ne_zero ?_
      rintro ⟨z,r⟩ _ hx
      by_cases hz : bump P r b ≤ z
      · obtain ⟨u,hs,hr⟩ := slot_preimage hm P b z r hz
        refine mem_image.mpr ⟨u, ?_, Prod.ext hs hr⟩
        by_contra h
        have hzero := hu u h b
        rw [hs] at hzero
        simp [C, hzero] at hx
      · simp [C, hz] at hx
    _ = _ := by
      rw [sum_image (pair_inj hm P b).injOn]
      exact sum_congr rfl fun u _ => he u

#print axioms slot_preimage
#print axioms mass_eq
end Ordinary

