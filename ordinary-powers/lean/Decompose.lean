import Ordinary

/-! A hit in a positive ordinary power admits an exact decomposition
into hits of the original ideal, including any surplus exponent. -/
open Finset Corner Orthant.Newton Orthant.Series
open scoped Pointwise
namespace Ordinary

theorem decompose_exponents {s d m : ℕ} {A : Fin s → Fin d → ℕ}
    (hm : 0 < m) (x : Fin d → ℕ) (hx : x ∈ powerExponents A m) :
    ∃ w : Fin m → Fin d → ℕ, (∑ b, w b) = x ∧ ∀ b, w b ∈ powerExponents A 1 := by
  induction m generalizing x with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => exact ⟨fun _ => x, by simp, fun _ => hx⟩
    | succ n =>
      obtain ⟨e, he, le⟩ := (powerExponents_iff A _ x).mp hx
      rw [powerGenerators_succ, Set.mem_add] at he
      obtain ⟨r, hr, _, ⟨i, rfl⟩, rfl⟩ := he
      have hle (j : Fin d) : r j + A i j ≤ x j := by
        have h := Finsupp.le_def.mp le j
        simpa only [Finsupp.add_apply, Finsupp.equivFunOnFinite_symm_apply_apply] using h
      have hrest : x - A i ∈ powerExponents A (n+1) := by
        refine (powerExponents_iff A _ _).mpr ⟨r, hr, Finsupp.le_def.mpr ?_⟩
        intro j
        rw [Finsupp.equivFunOnFinite_symm_apply_apply, Pi.sub_apply]
        exact Nat.le_sub_of_add_le (hle j)
      obtain ⟨v, hv, hv1⟩ := ih (by omega) _ hrest
      refine ⟨Fin.cons (A i) v, ?_, ?_⟩
      · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hv]
        funext j
        rw [Pi.add_apply, Pi.sub_apply]
        have hj := hle j
        omega
      · intro b
        cases b using Fin.cases with
        | zero =>
          change A i ∈ powerExponents A 1
          refine ⟨fun k => if k = i then 1 else 0, by simp, fun j => ?_⟩
          simp [ite_mul]
        | succ b => exact hv1 b

theorem decompose_hit {s p m : ℕ} {A : Fin s → Fin (p+1) → ℕ}
    (hm : 0 < m) (h : PurePowers A) (u : Base p) (t : ℕ)
    (hx : pack u t ∈ powerExponents A m) :
    ∃ y : Fin m → Base p, (∑ b, y b) = u ∧ (∑ b, ht h (y b)) ≤ t := by
  obtain ⟨w, hw, hw1⟩ := decompose_exponents hm _ hx
  refine ⟨fun b => tailVec (w b), ?_, ?_⟩
  · funext i
    have hi := congrFun hw i.succ
    simpa only [tailVec, Finset.sum_apply, pack, Fin.cons_succ] using hi
  · have h0 : (∑ b, w b 0) = t := by
      simpa only [Finset.sum_apply, pack, Fin.cons_zero] using congrFun hw 0
    refine le_trans (Finset.sum_le_sum ?_) h0.le
    intro b _
    have he : column (Finsupp.equivFunOnFinite.symm (tailVec (w b))) (w b 0) = w b := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i => simp [tailVec]
    refine le_of_not_gt fun hlt => ?_
    apply (below_steps (cofinal_box h) (exponents_upper A 1)
      (Finsupp.equivFunOnFinite.symm (tailVec (w b))) (w b 0)).mpr hlt
    rw [he]
    exact hw1 b

#print axioms decompose_exponents
#print axioms decompose_hit
end Ordinary
