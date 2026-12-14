import HilbertDifferences
import Length
import Mathlib.Topology.Algebra.Order.Polynomial

/-!
# The leading coefficient from two growth bounds

All bounds are for ordinary natural-valued lengths. Polynomiality holds
only eventually and the two constants need not be optimal.
-/
open Polynomial Filter
open scoped Topology
noncomputable section
namespace Orthant.Hilbert
variable {L : ℕ → ℕ} {d B C : ℕ}

theorem powers_force_degree {P : ℝ[X]}
    (hp : ∀ᶠ n : ℕ in atTop, (L n : ℝ) = P.eval (n:ℝ))
    (hb : ∀ n : ℕ, 1 ≤ n → n^d ≤ B * L n)
    (hc : ∀ n : ℕ, 1 ≤ n → L n ≤ C * n^d) :
    P.degree = (X^d : ℝ[X]).degree := by
  have hnonzero : ∀ n : ℕ, 1 ≤ n → 0 < L n := by
    intro n hn
    have := lt_of_lt_of_le (pow_pos (show 0 < n from hn) d) (hb n hn)
    exact Nat.pos_of_mul_pos_left this
  rcases lt_trichotomy P.degree (X^d : ℝ[X]).degree with h|h|h
  · have hlim := (div_tendsto_atTop_zero_of_degree_lt h).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
    have hx : (1:ℝ) ≤ B * (0:ℝ) := by
      apply ge_of_tendsto (hlim.const_mul (B:ℝ))
      filter_upwards [hp,eventually_ge_atTop 1] with n hn hpos
      simp only [Function.comp_apply,eval_pow,eval_X,← hn]
      rw [← mul_div_assoc,le_div_iff₀ (by positivity : (0:ℝ)<(n:ℝ)^d),one_mul]
      exact_mod_cast hb n hpos
    rw [mul_zero] at hx
    exact (zero_lt_one.not_ge hx).elim
  · exact h
  · have hlim := (div_tendsto_atTop_zero_of_degree_lt h).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
    have hx : (1:ℝ) ≤ C * (0:ℝ) := by
      apply ge_of_tendsto (hlim.const_mul (C:ℝ))
      filter_upwards [hp,eventually_ge_atTop 1] with n hn hpos
      simp only [Function.comp_apply,eval_pow,eval_X,← hn]
      rw [← mul_div_assoc,le_div_iff₀ (Nat.cast_pos.mpr (hnonzero n hpos)),one_mul]
      exact_mod_cast hc n hpos
    rw [mul_zero] at hx
    exact (zero_lt_one.not_ge hx).elim

theorem positive_limit (hp : EventualPolynomial (fun n => (L n:ℝ)))
    (hb : ∀ n : ℕ, 1 ≤ n → n^d ≤ B * L n)
    (hc : ∀ n : ℕ, 1 ≤ n → L n ≤ C * n^d) :
    ∃ e : ℝ, 0 < e ∧ Length.HasMultiplicity d L e := by
  obtain ⟨P,hp⟩ := hp
  have hd := powers_force_degree (L:=L) hp hb hc
  have hlim := (div_tendsto_atTop_leadingCoeff_div_of_degree_eq hd).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hL : Tendsto (fun n : ℕ => (L n:ℝ)/(n:ℝ)^d) atTop (𝓝 P.leadingCoeff) := by
    rw [leadingCoeff_X_pow,div_one] at hlim
    refine hlim.congr' ?_
    filter_upwards [hp] with n hn
    simp only [Function.comp_apply,eval_pow,eval_X,hn]
  have hpos : 0 < P.leadingCoeff := by
    have hx : (1:ℝ) ≤ B * P.leadingCoeff := by
      apply ge_of_tendsto (hL.const_mul (B:ℝ))
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [← mul_div_assoc,le_div_iff₀ (by positivity : (0:ℝ)<(n:ℝ)^d),one_mul]
      exact_mod_cast hb n hn
    exact pos_of_mul_pos_right (zero_lt_one.trans_le hx) (Nat.cast_nonneg B)
  refine ⟨(d.factorial:ℝ)*P.leadingCoeff,by positivity,?_⟩
  simpa only [Length.HasMultiplicity,mul_div_assoc] using hL.const_mul (d.factorial:ℝ)

end Orthant.Hilbert
#print axioms Orthant.Hilbert.positive_limit
