import Exchange
import Allocation

/-! At the columns mz and mz+eⱼ, every plan has the same cost.
Consequently pointwise optimality of any plan forces a convex profile. -/
open Finset Exchange
namespace Ordinary
variable {p : ℕ} {g : Base p → ℕ}

/-- With at most one extra unit, its slot is irrelevant to the cost. -/
theorem pair_cost_eq {n : ℕ} (z y : Vec p) (hy : y = z ∨ ∃ j, y = z + e j)
    (x : Fin (n+2) → Vec p) (hx : ∀ b, z ≤ x b)
    (hs : ∑ b, x b = ∑ b, Exchange.pair n z y z b) :
    ∑ b, g (x b) = ∑ b, g (Exchange.pair n z y z b) := by
  let d (b : Fin (n+2)) := x b - z
  have hd (b) : x b = z + d b := by
    funext i
    exact (Nat.add_sub_of_le (hx b i)).symm
  have hsum : z + ∑ b, d b = y := by
    have H : (∑ b, x b) = ∑ b, (z + d b) := sum_congr rfl (fun b _ => hd b)
    rw [hs, Exchange.sum_pair, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
        succ_nsmul, succ_nsmul] at H
    apply add_left_cancel (a := z + n • z)
    calc
      _ = n • z + z + z + ∑ b, d b := by ac_rfl
      _ = _ := H.symm
      _ = _ := by ac_rfl
  have hsmall : degree (∑ b, d b) ≤ 1 := by
    have H := congrArg degree hsum
    rw [degree_add] at H
    rcases hy with rfl | ⟨j, rfl⟩
    · omega
    · rw [degree_add, degree_e] at H
      omega
  obtain ⟨b, hb⟩ : ∃ b : Fin (n+2), ∑ c ∈ univ.erase b, d c = 0 := by
    by_cases hall : ∀ c, d c = 0
    · exact ⟨0, by simp [hall]⟩
    push Not at hall
    obtain ⟨b, hb⟩ := hall
    refine ⟨b, degree_eq_zero ?_⟩
    have hn : degree (d b) ≠ 0 := fun h => hb (degree_eq_zero h)
    rw [← add_sum_erase _ _ (mem_univ b), degree_add] at hsmall
    omega
  have hxb : x b = y := by
    rw [← add_sum_erase _ _ (mem_univ b), hb, add_zero] at hsum
    exact (hd b).trans hsum
  have hrest (c) (hc : c ∈ univ.erase b) : g (x c) = g z := by
    have hz : d c = 0 := (sum_eq_zero_iff_of_nonneg (fun _ _ i => Nat.zero_le _)).mp hb c hc
    rw [hd c, hz, add_zero]
  rw [← add_sum_erase _ _ (mem_univ b), hxb, sum_congr rfl hrest, sum_const,
    card_erase_of_mem (mem_univ b), card_univ, Fintype.card_fin, smul_eq_mul, cost_pair]
  rw [show n+2-1 = n+1 by omega, Nat.succ_mul]
  omega

/-- In any order, pointwise optimality and the floor bound alone force
the profile. There is no balance assumption on the other columns. -/
theorem convex_of_optimal (hf : (Function.support g).Finite) {n : ℕ}
    (x : Vec p → Fin (n+2) → Vec p)
    (hs : ∀ u, ∑ b, x u b = u)
    (hlo : ∀ u b i, u i / (n+2) ≤ x u b i)
    (hopt : ∀ u (w : Fin (n+2) → Vec p), ∑ b, w b = u →
      ∑ b, g (x u b) ≤ ∑ b, g (w b)) : ConvexProfile g := by
  apply convex_of_pair_tests hf (n := n)
  intro z y hy w hw
  let u := ∑ b, Exchange.pair n z y z b
  have hz : z ≤ y := by
    rcases hy with rfl | ⟨j, rfl⟩
    · exact le_rfl
    · exact fun i => Nat.le_add_right _ _
  have hx (b) : z ≤ x u b := by
    intro i
    refine le_trans ?_ (hlo u b i)
    apply (Nat.le_div_iff_mul_le (by omega : 0 < n+2)).mpr
    have hi : z i ≤ y i := hz i
    unfold u
    rw [sum_pair, Pi.add_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Nat.mul_add, Nat.mul_comm (z i) n]
    omega
  rw [← pair_cost_eq z y hy (x u) hx (hs u)]
  exact hopt u w hw.symm

#print axioms convex_of_optimal

theorem pair_bridge {p m : ℕ} (hm : 2 ≤ m) (P : Plan p m) (g : Base p → ℕ)
    (hf : (Function.support g).Finite)
    (ho : ∀ u (y : Fin m → Base p), (∑ b, y b) = u →
      (∑ b, g (takeSlot (by omega : 0 < m) P u b)) ≤ ∑ b, g (y b)) :
    Exchange.ConvexProfile g := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, m = n + 2 := ⟨m-2, by omega⟩
  subst m
  have hm' : 0 < n+2 := by omega
  exact convex_of_optimal hf (takeSlot hm' P) (takeSlot_sum hm' P)
    (fun _ _ _ => Nat.le_add_right _ _) ho

#print axioms pair_bridge
end Ordinary
