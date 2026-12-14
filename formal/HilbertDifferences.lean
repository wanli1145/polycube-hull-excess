import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

open Polynomial Filter
namespace Orthant.Hilbert


/-- The forward-difference antidifference of each real monomial exists. -/
theorem discrete_power (n : ℕ) :
    ∃ Q : ℝ[X], ∀ x : ℝ, Q.eval (x+1) - Q.eval x = x ^ n := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have ht : ∀ j : ℕ, ∃ Q : ℝ[X], j < n → ∀ x : ℝ,
        Q.eval (x+1) - Q.eval x = x ^ j := by
      intro j
      by_cases h : j < n
      · obtain ⟨Q, hQ⟩ := ih j h
        exact ⟨Q, fun _ => hQ⟩
      · exact ⟨0, fun hj => (h hj).elim⟩
    choose Q hQ using ht
    let P : ℝ[X] := ∑ j ∈ Finset.range n, Q j * C ((n+1).choose j : ℝ)
    refine ⟨(X ^ (n+1) - P) * C (((n+1 : ℕ) : ℝ)⁻¹), fun x => ?_⟩
    have hP : P.eval (x+1) - P.eval x =
        ∑ j ∈ Finset.range n, x ^ j * ((n+1).choose j : ℝ) := by
      unfold P
      rw [eval_finsetSum, eval_finsetSum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [eval_mul, eval_mul, eval_C, eval_C, ← sub_mul, hQ j (Finset.mem_range.mp hj)]
    have he := add_pow x 1 (n+1)
    rw [Finset.sum_range_succ, Finset.sum_range_succ] at he
    simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one, Nat.choose_succ_self_right] at he
    simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_C]
    have hn : ((n+1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    field_simp
    rw [he, ← hP]
    ring

theorem discrete_integral (P : ℝ[X]) :
    ∃ Q : ℝ[X], ∀ x : ℝ, Q.eval (x+1) - Q.eval x = P.eval x := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    obtain ⟨p, h⟩ := hp
    obtain ⟨q, g⟩ := hq
    refine ⟨p + q, fun x => ?_⟩
    rw [eval_add, eval_add, eval_add, ← h x, ← g x]
    ring
  | monomial n a =>
    obtain ⟨p, h⟩ := discrete_power n
    refine ⟨C a * p, fun x => ?_⟩
    rw [eval_mul, eval_mul, eval_C, eval_C, ← mul_sub, h, eval_monomial]

def EventualPolynomial (f : ℕ → ℝ) : Prop :=
  ∃ P : ℝ[X], ∀ᶠ n : ℕ in atTop, f n = P.eval (n : ℝ)

theorem EventualPolynomial.sub {f g : ℕ → ℝ} (hf : EventualPolynomial f)
    (hg : EventualPolynomial g) : EventualPolynomial (fun n => f n - g n) := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hg
  refine ⟨P - Q, ?_⟩
  filter_upwards [hP, hQ] with n hn hn'
  rw [eval_sub, hn, hn']

theorem of_difference {f : ℕ → ℝ}
    (hf : EventualPolynomial (fun n => f (n+1) - f n)) : EventualPolynomial f := by
  obtain ⟨P, hp⟩ := hf
  obtain ⟨N, hN⟩ := eventually_atTop.mp hp
  obtain ⟨Q, hQ⟩ := discrete_integral P
  refine ⟨Q + C (f N - Q.eval (N : ℝ)), eventually_atTop.mpr ⟨N, fun n hn => ?_⟩⟩
  induction n, hn using Nat.le_induction with
  | base => rw [eval_add, eval_C, add_sub_cancel]
  | succ n hn ih =>
    rw [eval_add, eval_C] at ih ⊢
    rw [Nat.cast_add, Nat.cast_one]
    linear_combination hN n hn - hQ n + ih

#print axioms discrete_integral
#print axioms of_difference

end Orthant.Hilbert
