import Stirling
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Dimension descent for normalized coordinate volumes

For nonempty S, `a S` denotes the (card S)!-normalized volume of the
coordinate section retaining precisely S. The sole geometric input is
the product estimate on each such section of dimension at least two.
All means are the same finite-coordinate means as in Stirling.lean.
-/

noncomputable section
namespace Orthant.Sections
open Finset Stirling

variable {α : Type*} [DecidableEq α]

/-- Density whose mean increases when passing to sections of lower dimension. -/
def logDensity (a : Finset α → ℝ) (S : Finset α) :=
  Real.log (a S) / (S.card : ℝ)

/-- A codimension-one section corresponds to deleting exactly one index. -/
theorem mean_erase {S : Finset α} (h : 1 ≤ S.card) (f : Finset α → ℝ) :
    mean S (S.card-1) f = (∑ i ∈ S, f (S.erase i)) / (S.card : ℝ) := by
  have eq : S.powersetCard (S.card-1) = S.image S.erase := by
    apply Finset.ext
    intro T
    rw [mem_powersetCard, mem_image]
    constructor
    · rintro ⟨hTS, hT⟩
      have ht : (S \ T).card = 1 := by rw [card_sdiff_of_subset hTS]; omega
      obtain ⟨i, hi⟩ := card_eq_one.mp ht
      have hm : i ∈ S \ T := by rw [hi]; exact mem_singleton_self _
      exact ⟨i, (mem_sdiff.mp hm).1, by
        rw [← sdiff_singleton_eq_erase, ← hi, Finset.sdiff_sdiff_eq_self hTS]⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨erase_subset _ _, card_erase_of_mem hi⟩
  rw [mean, eq, sum_image S.erase_injOn, Nat.choose_symm h, Nat.choose_one_right]

/-- The product estimate on one section implies a one-level mean bound in log scale. -/
theorem logDensity_step {a : Finset α → ℝ} {S : Finset α} (hs : 2 ≤ S.card)
    (hpos : 0 < a S) (hfaces : ∀ i ∈ S, 0 < a (S.erase i))
    (hprod : a S ^ (S.card-1) ≤ ∏ i ∈ S, a (S.erase i)) :
    logDensity a S ≤ mean S (S.card-1) (logDensity a) := by
  have hlog := Real.log_le_log (pow_pos hpos _) hprod
  rw [Real.log_pow, Real.log_prod (fun i hi => (hfaces i hi).ne')] at hlog
  rw [mean_erase (by omega)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have eq : (∑ i ∈ S, logDensity a (S.erase i)) =
      (∑ i ∈ S, Real.log (a (S.erase i))) / (↑(S.card-1) : ℝ) := by
    rw [div_eq_mul_inv, sum_mul]
    refine sum_congr rfl (fun i hi => ?_)
    rw [logDensity, card_erase_of_mem hi, div_eq_mul_inv]
  rw [eq, le_div_iff₀ (Nat.cast_pos.mpr (show 0 < S.card-1 by omega)), mul_comm]
  exact hlog

omit [DecidableEq α] in
/-- Finite mean descent on all coordinate layers, independent of logarithms. -/
theorem descend {S : Finset α} {f : Finset α → ℝ}
    (hstep : ∀ U, U ⊆ S → 2 ≤ U.card → f U ≤ mean U (U.card-1) f)
    {k : ℕ} (hk : 1 ≤ k) (hks : k ≤ S.card) :
    f S ≤ mean S k f := by
  have aux (r : ℕ) (hkr : k ≤ r) (hrs : r ≤ S.card) :
      mean S r f ≤ mean S k f := by
    induction r, hkr using Nat.le_induction with
    | base => exact le_rfl
    | succ r hkr ih =>
      refine le_trans ?_ (ih (by omega))
      rw [← mean_nested S f (Nat.le_succ r) hrs]
      unfold mean
      refine div_le_div_of_nonneg_right (sum_le_sum ?_) (Nat.cast_nonneg _)
      intro U hu
      obtain ⟨hUS, hc⟩ := mem_powersetCard.mp hu
      have h := hstep U hUS (by omega)
      rwa [hc, Nat.add_sub_cancel] at h
  simpa only [mean_self] using aux S.card hks le_rfl

/-- Normalized log section inequality, before applying AM-GM. -/
theorem log_bound {S : Finset α} {a : Finset α → ℝ}
    (hpos : ∀ U, U ⊆ S → 1 ≤ U.card → 0 < a U)
    (hprod : ∀ U, U ⊆ S → 2 ≤ U.card →
      a U ^ (U.card-1) ≤ ∏ i ∈ U, a (U.erase i))
    {k : ℕ} (hk : 1 ≤ k) (hks : k ≤ S.card) :
    logDensity a S ≤ mean S k (logDensity a) := by
  refine descend (fun U hu hc => logDensity_step hc (hpos U hu (by omega)) ?_
    (hprod U hu hc)) hk hks
  intro i hi
  exact hpos _ ((erase_subset i U).trans hu) (by rw [card_erase_of_mem hi]; omega)
omit [DecidableEq α] in
/-- AM-GM in a form where the proposed lower bound is already given. -/
theorem le_mean_of_log_sum {s : Finset α} {b : α → ℝ} {x : ℝ}
    (hs : 0 < s.card) (hb : ∀ i ∈ s, 0 < b i)
    (hlog : (s.card : ℝ) * Real.log x ≤ ∑ i ∈ s, Real.log (b i)) :
    x ≤ (∑ i ∈ s, b i) / (s.card : ℝ) := by
  by_cases hx : 0 < x
  · have h (i : α) (hi : i ∈ s) :
        Real.log (b i) - Real.log x ≤ b i * x⁻¹ - 1 := by
      rw [← Real.log_div (hb i hi).ne' hx.ne', ← div_eq_mul_inv]
      exact Real.log_le_sub_one_of_pos (div_pos (hb i hi) hx)
    have hsum := sum_le_sum h
    rw [sum_sub_distrib, sum_sub_distrib, sum_const, sum_const, nsmul_eq_mul,
      nsmul_eq_mul, mul_one, ← sum_mul, ← div_eq_mul_inv] at hsum
    have hh := sub_nonneg.mp ((sub_nonneg.mpr hlog).trans hsum)
    rw [le_div_iff₀ hx] at hh
    rw [le_div_iff₀ (Nat.cast_pos.mpr hs), mul_comm]
    exact hh
  · exact le_trans (le_of_not_gt hx)
      (div_nonneg (sum_nonneg (fun i hi => (hb i hi).le)) (Nat.cast_nonneg _))

/-- Equation (6) for `a U = (card U)! * volume U`, for every 1 ≤ k ≤ d.
The full volume is normalized as `x ^ d = a S`. -/
theorem normalized_bound {S : Finset α} {a : Finset α → ℝ} {x : ℝ}
    (hpos : ∀ U, U ⊆ S → 1 ≤ U.card → 0 < a U)
    (hprod : ∀ U, U ⊆ S → 2 ≤ U.card →
      a U ^ (U.card-1) ≤ ∏ i ∈ U, a (U.erase i))
    (hx : x ^ S.card = a S)
    (k : ℕ) (hk : 1 ≤ k) (hks : k ≤ S.card) :
    x^k ≤ mean S k a := by
  have hs : (S.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (show 0 < S.card by omega)).ne'
  have hn : 0 < S.card.choose k := Nat.choose_pos hks
  have hc : 0 < (S.powersetCard k).card := by rwa [card_powersetCard]
  have h := log_bound hpos hprod hk hks
  have hf : logDensity a S = Real.log x := by
    rw [logDensity, ← hx, Real.log_pow, mul_div_cancel_left₀ _ hs]
  have he : (∑ U ∈ S.powersetCard k, logDensity a U) =
      (∑ U ∈ S.powersetCard k, Real.log (a U)) / (k : ℝ) := by
    rw [div_eq_mul_inv, sum_mul]
    refine sum_congr rfl (fun U hu => ?_)
    rw [logDensity, (mem_powersetCard.mp hu).2, div_eq_mul_inv]
  rw [hf, mean, he, le_div_iff₀ (Nat.cast_pos.mpr hn),
    le_div_iff₀ (Nat.cast_pos.mpr hk)] at h
  rw [mean, ← card_powersetCard]
  apply le_mean_of_log_sum hc
  · intro U hu
    obtain ⟨hU, hcard⟩ := mem_powersetCard.mp hu
    exact hpos U hU (by omega)
  · rw [Real.log_pow, card_powersetCard]
    convert h using 1
    ring

/-- Section volumes multiplied by the factorial of the retained dimension. -/
def normalized (V : Finset α → ℝ) (U : Finset α) : ℝ :=
  (U.card.factorial : ℝ) * V U

omit [DecidableEq α] in
theorem mean_normalized (S : Finset α) (V : Finset α → ℝ) (k : ℕ) :
    mean S k (normalized V) = (k.factorial : ℝ) * mean S k V := by
  unfold mean
  rw [← mul_div_assoc, mul_sum]
  congr 1
  exact sum_congr rfl (fun U hu => by rw [normalized, (mem_powersetCard.mp hu).2])

/-- Direct input `hV` for `Orthant.Stirling.corner_bound` in dimension p+1. -/
theorem section_bound {S : Finset α} {p : ℕ} (hs : S.card = p+1)
    {V : Finset α → ℝ} {x : ℝ}
    (hpos : ∀ U, U ⊆ S → 1 ≤ U.card → 0 < normalized V U)
    (hprod : ∀ U, U ⊆ S → 2 ≤ U.card →
      normalized V U ^ (U.card-1) ≤ ∏ i ∈ U, normalized V (U.erase i))
    (hx : x ^ S.card = normalized V S)
    (k : ℕ) (hk : 1 ≤ k) (hks : k ≤ p+1) :
    x^k ≤ (k.factorial : ℝ) * mean S k V := by
  rw [← mean_normalized]
  exact normalized_bound hpos hprod hx k hk (by omega)

/-- Combining the product inequalities on all sections with the local
quadratures suffices for (9), without assuming the averaged bounds (6). -/
theorem corner_from_products {S : Finset α} {p : ℕ} (hs : S.card = p+1)
    {V L : Finset α → ℝ} {x : ℝ}
    (hpos : ∀ U, U ⊆ S → 1 ≤ U.card → 0 < normalized V U)
    (hprod : ∀ U, U ⊆ S → 2 ≤ U.card →
      normalized V U ^ (U.card-1) ≤ ∏ i ∈ U, normalized V (U.erase i))
    (hx : x ^ S.card = normalized V S)
    (hQ : ∀ a ∈ S, ∀ U, U ⊆ S.erase a →
      V (insert a U) ≤ rule (fun T => L (insert a T)) U) :
    rising x (p+1) / (p+1).factorial ≤ L S :=
  Stirling.corner_bound hs (section_bound hs hpos hprod hx) hQ

#print axioms mean_erase
#print axioms logDensity_step
#print axioms descend
#print axioms log_bound
#print axioms le_mean_of_log_sum
#print axioms normalized_bound
#print axioms mean_normalized
#print axioms section_bound
#print axioms corner_from_products

end Orthant.Sections
