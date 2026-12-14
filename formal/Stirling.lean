import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

/-!
# The Stirling transforms in the orthant quadrature formula

`first` and `second` act on arbitrary sequences. Their recurrences involve the
forward shift and the operator f(k+1) - k f(k), respectively. No comparison
of coefficients or assumption about interpolation is needed for inversion.
-/

noncomputable section
namespace Orthant.Stirling
open Finset

section Ring
variable {R : Type*} [CommRing R]

def first (f : ℕ → R) (n : ℕ) : R :=
  ∑ k ∈ range (n+1), (Nat.stirlingFirst n k : R) * f k

def signed (n k : ℕ) : R := (-1 : R) ^ (n-k) * (Nat.stirlingSecond n k : R)

def second (f : ℕ → R) (n : ℕ) : R :=
  ∑ k ∈ range (n+1), signed n k * f k

def rising (x : R) (n : ℕ) : R := ∏ i ∈ range n, (x + (i : R))

private theorem shift_sum (n : ℕ) (g : ℕ → R) (h : g (n+1) = g 0) :
    ∑ k ∈ range (n+1), g (k+1) = ∑ k ∈ range (n+1), g k := by
  rw [sum_range_succ, sum_range_succ' g n, h]

theorem first_succ (f : ℕ → R) (n : ℕ) :
    first f (n+1) = (n : R) * first f n + first (fun k => f (k+1)) n := by
  have endpts : (n : R) * (Nat.stirlingFirst n (n+1) : R) * f (n+1) =
      (n : R) * (Nat.stirlingFirst n 0 : R) * f 0 := by
    cases n <;> simp [Nat.stirlingFirst_eq_zero_of_lt (Nat.lt_succ_self _)]
  unfold first
  rw [sum_range_succ' _ (n+1)]
  simp only [Nat.stirlingFirst_succ_zero, Nat.cast_zero, zero_mul, add_zero,
    Nat.stirlingFirst_succ_succ, Nat.cast_add, Nat.cast_mul, add_mul, sum_add_distrib]
  rw [shift_sum n (fun k => (n : R) * (Nat.stirlingFirst n k : R) * f k) endpts,
    Finset.mul_sum]
  simp only [mul_assoc]

theorem signed_succ (n k : ℕ) :
    (signed (n+1) (k+1) : R) = signed n k - (↑(k+1 : ℕ) : R) * signed n (k+1) := by
  unfold signed
  rw [Nat.succ_sub_succ_eq_sub, Nat.stirlingSecond_succ_succ, Nat.cast_add, Nat.cast_mul]
  by_cases hk : k < n
  · rw [show n - k = n - (k+1) + 1 by omega, pow_succ]
    ring
  · rw [Nat.stirlingSecond_eq_zero_of_lt (show n < k+1 by omega)]
    simp

theorem second_succ (f : ℕ → R) (n : ℕ) :
    second f (n+1) = second (fun k => f (k+1) - (k : R) * f k) n := by
  let g (k : ℕ) : R := ((k : R) * signed n k) * f k
  have endpts : g (n+1) = g 0 := by
    simp [g, signed, Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self _)]
  have h0 : (signed (n+1) 0 : R) = 0 := by simp [signed]
  unfold second
  rw [sum_range_succ' _ (n+1), h0, zero_mul, add_zero]
  simp only [signed_succ, sub_mul, mul_sub, sum_sub_distrib]
  rw [shift_sum n g endpts]
  simp only [g, mul_assoc, mul_left_comm (↑_ : R) (signed n _)]

theorem first_second (f : ℕ → R) (n : ℕ) : first (second f) n = f n := by
  induction n generalizing f with
  | zero => simp [first, second, signed]
  | succ n ih =>
    rw [first_succ, ih]
    simp_rw [second_succ]
    rw [ih]
    ring

theorem second_first (f : ℕ → R) (n : ℕ) : second (first f) n = f n := by
  induction n generalizing f with
  | zero => simp [first, second, signed]
  | succ n ih =>
    rw [second_succ]
    simp_rw [first_succ, add_sub_cancel_left]
    exact ih (fun k => f (k+1))

theorem rising_eq_first (x : R) (n : ℕ) :
    rising x n = first (fun k => x ^ k) n := by
  induction n with
  | zero => simp [rising, first]
  | succ n ih =>
    rw [show rising x (n+1) = rising x n * (x+(n : R)) by
          simp only [rising, prod_range_succ], ih, first_succ]
    simp only [first, pow_succ, ← mul_assoc, ← sum_mul]
    ring

theorem pow_eq_second (x : R) (n : ℕ) :
    x ^ n = second (rising x) n := by
  rw [show rising x = first (fun k => x ^ k) from funext (rising_eq_first x), second_first]

end Ring

/-! ## Factorial normalization

In a row of degree d = p+1, entry k = d-j stands for the uniform
codimension-j section average. The factor 0! is harmless. In positive
rows the k = 0 entry has coefficient zero in both transforms.
-/

def scale (f : ℕ → ℝ) (k : ℕ) : ℝ := (k.factorial : ℝ) * f k

def quad (f : ℕ → ℝ) (d : ℕ) : ℝ := second (scale f) d / d.factorial

def recover (f : ℕ → ℝ) (d : ℕ) : ℝ := first (scale f) d / d.factorial

def inverseWeight (d k : ℕ) : ℝ :=
  ((k.factorial : ℝ) / d.factorial) * (Nat.stirlingFirst d k : ℝ)

theorem inverseWeight_nonneg (d k : ℕ) : 0 ≤ inverseWeight d k :=
  mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

private theorem fac_ne (n : ℕ) : (n.factorial : ℝ) ≠ 0 :=
  (Nat.cast_pos.mpr (Nat.factorial_pos n)).ne'

private theorem scale_div (f : ℕ → ℝ) :
    scale (fun k => f k / k.factorial) = f :=
  funext (fun k => mul_div_cancel₀ _ (fac_ne k))

theorem recover_quad (f : ℕ → ℝ) (d : ℕ) : recover (quad f) d = f d := by
  unfold recover quad
  rw [scale_div, first_second]
  exact mul_div_cancel_left₀ _ (fac_ne _)

theorem quad_recover (f : ℕ → ℝ) (d : ℕ) : quad (recover f) d = f d := by
  unfold quad recover
  rw [scale_div, second_first]
  exact mul_div_cancel_left₀ _ (fac_ne _)

private theorem row_reindex (p : ℕ) (F : ℕ → ℝ) (r : ℝ) (h0 : F 0 = 0) :
    (∑ k ∈ range (p+1+1), F k) / r =
    ∑ j ∈ range (p+1), F (p+1-j) / r := by
  rw [sum_range_succ' F, h0, add_zero, div_eq_mul_inv, sum_mul,
    ← sum_range_reflect (fun k => F (k+1) * r⁻¹)]
  refine sum_congr rfl (fun j hj => ?_)
  have hj' := mem_range.mp hj
  rw [show p+1-1-j+1 = p+1-j by omega, div_eq_mul_inv]

/-- The alternating coefficients of (7), after taking section averages. -/
theorem quad_row (f : ℕ → ℝ) (p : ℕ) :
    quad f (p+1) =
    ∑ j ∈ range (p+1), (-1 : ℝ)^j *
      ((↑(p+1-j).factorial : ℝ) / (p+1).factorial) *
      (Nat.stirlingSecond (p+1) (p+1-j) : ℝ) * f (p+1-j) := by
  unfold quad second
  rw [row_reindex p _ _ (by simp [signed])]
  refine sum_congr rfl (fun j hj => ?_)
  have hj' := mem_range.mp hj
  unfold signed scale
  rw [show p+1-(p+1-j) = j by omega]
  simp only [div_eq_mul_inv]
  ring

/-- The nonnegative coefficients of (8) in codimension order. -/
theorem recover_row (f : ℕ → ℝ) (p : ℕ) :
    recover f (p+1) =
    ∑ j ∈ range (p+1), inverseWeight (p+1) (p+1-j) * f (p+1-j) := by
  unfold recover first
  rw [row_reindex p _ _ (by simp)]
  refine sum_congr rfl (fun j _ => ?_)
  simp only [scale, inverseWeight, div_eq_mul_inv]
  ring

theorem recover_mono {f g : ℕ → ℝ} {p : ℕ}
    (h : ∀ k, 1 ≤ k → k ≤ p+1 → f k ≤ g k) :
    recover f (p+1) ≤ recover g (p+1) := by
  rw [recover_row, recover_row]
  refine sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left ?_ (inverseWeight_nonneg _ _))
  have hj' := mem_range.mp hj
  exact h _ (by omega) (by omega)

/-- Inequality (8) from the averaged bounds (7). -/
theorem recover_lower_bound {I S : ℕ → ℝ} {p : ℕ}
    (h : ∀ k, 1 ≤ k → k ≤ p+1 → I k ≤ quad S k) :
    (∑ j ∈ range (p+1), inverseWeight (p+1) (p+1-j) * I (p+1-j)) ≤ S (p+1) := by
  rw [← recover_row]
  exact (recover_mono h).trans_eq (recover_quad S _)

theorem rising_le_recover {I : ℕ → ℝ} {p : ℕ} {T : ℝ}
    (hV : ∀ k, 1 ≤ k → k ≤ p+1 → T^k ≤ (k.factorial : ℝ) * I k) :
    rising T (p+1) / (p+1).factorial ≤ recover I (p+1) := by
  have h : ∀ k, 1 ≤ k → k ≤ p+1 → T^k / k.factorial ≤ I k := by
    intro k hk hk'
    apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mpr
    rw [mul_comm]
    exact hV k hk hk'
  calc
    _ = recover (fun k => T^k / k.factorial) (p+1) := by
      unfold recover
      rw [scale_div, rising_eq_first]
    _ ≤ recover I (p+1) := recover_mono h

/-- The scalar implication in (9). The first hypothesis is the averaged
quadrature estimate. The second is the normalized section estimate (6).
No claim about the geometric inputs is made by this implication. -/
theorem lattice_bound {S I : ℕ → ℝ} {p : ℕ} {T : ℝ}
    (hQ : ∀ k, 1 ≤ k → k ≤ p+1 → I k ≤ quad S k)
    (hV : ∀ k, 1 ≤ k → k ≤ p+1 → T^k ≤ (k.factorial : ℝ) * I k) :
    rising T (p+1) / (p+1).factorial ≤ S (p+1) := by
  exact (rising_le_recover hV).trans ((recover_mono hQ).trans_eq (recover_quad S _))

private theorem rising_nat (N k : ℕ) :
    rising (N : ℝ) k = (N.ascFactorial k : ℝ) := by
  induction k with
  | zero => simp [rising]
  | succ k ih =>
    unfold rising at *
    rw [prod_range_succ, ih, Nat.ascFactorial_succ, Nat.cast_mul, Nat.cast_add, mul_comm]

/-- Calibration at the positive integer N+1 via the weak-composition counts. -/
theorem quad_choose (N d : ℕ) :
    quad (fun k => ((N+k).choose k : ℝ)) d = ((N+1 : ℕ) : ℝ)^d / d.factorial := by
  have h : scale (fun k => ((N+k).choose k : ℝ)) = rising (↑(N+1 : ℕ) : ℝ) := by
    funext k
    rw [rising_nat, Nat.ascFactorial_eq_factorial_mul_choose, Nat.cast_mul]
    rfl
  unfold quad
  rw [h, ← pow_eq_second]

/-! ## Averaging over the *retained* horizontal coordinates

For a fixed height axis, retaining k-1 horizontal coordinates gives a section
of dimension k. Two successive uniform restrictions reduce to one, by counting
intermediate subsets. This is the combinatorial step in (8).
-/

section Sections

variable {α : Type*}

/-- Uniform mean on the k-element subsets of S. -/
def mean (S : Finset α) (k : ℕ) (f : Finset α → ℝ) : ℝ :=
  (∑ U ∈ S.powersetCard k, f U) / (S.card.choose k : ℝ)

theorem mean_self (S : Finset α) (f : Finset α → ℝ) :
    mean S S.card f = f S := by
  simp [mean, powersetCard_self]

theorem mean_nested (S : Finset α) (f : Finset α → ℝ)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ S.card) :
    mean S j (fun T => mean T i f) = mean S i f := by
  classical
  have inner (T : Finset α) (hT : T ∈ S.powersetCard j) :
      mean T i f =
      (∑ U ∈ S.powersetCard i, if U ⊆ T then f U else 0) * (j.choose i : ℝ)⁻¹ := by
    obtain ⟨hTS, ht⟩ := mem_powersetCard.mp hT
    have eq : (S.powersetCard i).filter (· ⊆ T) = T.powersetCard i := by
      ext U
      simp only [mem_filter, mem_powersetCard]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans hTS, h.2⟩, h.1⟩⟩
    rw [mean, ht, ← sum_filter, eq, div_eq_mul_inv]
  have outer (U : Finset α) (hU : U ∈ S.powersetCard i) :
      (∑ T ∈ S.powersetCard j, if U ⊆ T then f U else 0) =
      ((S.card-i).choose (j-i) : ℝ) * f U := by
    obtain ⟨hUS, hu⟩ := mem_powersetCard.mp hU
    rw [← sum_filter, sum_const, nsmul_eq_mul,
      card_filter_powersetCard_subset U S j hUS (hu ▸ hij), hu]
  have hn : ((S.card-i).choose (j-i) : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.choose_pos (Nat.sub_le_sub_right hj i))).ne'
  unfold mean at *
  rw [sum_congr rfl inner, ← sum_mul, sum_comm, sum_congr rfl outer, ← mul_sum,
      div_eq_mul_inv, mul_assoc, ← mul_inv, mul_comm (↑(j.choose i) : ℝ),
      ← Nat.cast_mul, Nat.choose_mul hij, Nat.cast_mul, ← div_eq_mul_inv,
      mul_comm (↑(S.card.choose i) : ℝ), mul_div_mul_left _ _ hn]
private theorem mean_sum {β : Type*} (S : Finset α) (j : ℕ) (s : Finset β)
    (f : Finset α → β → ℝ) :
    mean S j (fun T => ∑ b ∈ s, f T b) = ∑ b ∈ s, mean S j (fun T => f T b) := by
  simp only [mean, div_eq_mul_inv, ← sum_mul]
  rw [sum_comm]

private theorem mean_mul (S : Finset α) (j : ℕ) (a : ℝ) (f : Finset α → ℝ) :
    mean S j (fun T => a * f T) = a * mean S j f := by
  simp only [mean, ← mul_sum, mul_div_assoc]

theorem mean_mono {S : Finset α} {j : ℕ} {f g : Finset α → ℝ}
    (h : ∀ T, T ⊆ S → f T ≤ g T) : mean S j f ≤ mean S j g := by
  exact div_le_div_of_nonneg_right
    (sum_le_sum (fun T ht => h T (mem_powersetCard.mp ht).1)) (Nat.cast_nonneg _)

/-- The k-th entry retains k-1 horizontal axes besides the fixed height axis. -/
def row (S : Finset α) (f : Finset α → ℝ) (k : ℕ) : ℝ := mean S (k-1) f

/-- The signed expression (7) for a collection f of lattice sums. -/
def rule (f : Finset α → ℝ) (S : Finset α) : ℝ := quad (row S f) (S.card+1)

theorem mean_rule (S : Finset α) (f : Finset α → ℝ) {j : ℕ} (hj : j ≤ S.card) :
    mean S j (rule f) = quad (row S f) (j+1) := by
  have eq : mean S j (rule f) = mean S j (fun T => quad (row T f) (j+1)) := by
    unfold mean rule
    congr 1
    exact sum_congr rfl (fun T ht => by rw [(mem_powersetCard.mp ht).2])
  rw [eq]
  simp only [quad_row, row]
  rw [mean_sum]
  refine sum_congr rfl (fun i hi => ?_)
  rw [mean_mul, mean_nested _ _ (by omega) hj]

/-- First line of (8) for any finite family of coordinate sections.
No sign assumption on the individual lattice sums is needed. -/
theorem section_inverse (S : Finset α) (f : Finset α → ℝ) :
    recover (row S (rule f)) (S.card+1) = f S := by
  have h : recover (row S (rule f)) (S.card+1) =
      recover (quad (row S f)) (S.card+1) := by
    rw [recover_row, recover_row]
    refine sum_congr rfl (fun i hi => ?_)
    have hi' := mem_range.mp hi
    unfold row
    rw [mean_rule S f (by omega), show S.card+1-i-1+1 = S.card+1-i by omega]
    rfl
  rw [h, recover_quad, row, Nat.add_sub_cancel, mean_self]

/-- Full implication (8), with a separate hypothesis (7) for every
restriction. Both rounds of averaging and cancellation are internal. -/
theorem section_bound {S : Finset α} {I f : Finset α → ℝ}
    (h : ∀ T, T ⊆ S → I T ≤ rule f T) :
    (∑ j ∈ range (S.card+1), inverseWeight (S.card+1) (S.card+1-j) *
      mean S (S.card-j) I) ≤ f S := by
  have hm : recover (row S I) (S.card+1) ≤ recover (row S (rule f)) (S.card+1) :=
    recover_mono (fun _ _ _ => mean_mono h)
  rw [section_inverse, recover_row] at hm
  simpa only [row, show ∀ i, S.card+1-i-1 = S.card-i by intro i; omega] using hm
variable [DecidableEq α]

/-- Reinsert the fixed height axis to count each retained section once. -/
private theorem height_sum {S : Finset α} {a : α} (ha : a ∈ S)
    (k : ℕ) (V : Finset α → ℝ) :
    (∑ U ∈ (S.erase a).powersetCard k, V (insert a U)) =
    ∑ T ∈ S.powersetCard (k+1), if a ∈ T then V T else 0 := by
  rw [← sum_filter]
  refine sum_bij' (fun U _ => insert a U) (fun T _ => T.erase a) ?_ ?_ ?_ ?_ (by intros; rfl)
  · intro U hu
    obtain ⟨hU, hc⟩ := mem_powersetCard.mp hu
    have hn : a ∉ U := fun hm => notMem_erase _ _ (hU hm)
    exact mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨insert_subset_iff.mpr ⟨ha, hU.trans (erase_subset _ _)⟩,
        by rw [card_insert_of_notMem hn, hc]⟩, mem_insert_self _ _⟩
  · intro T ht
    obtain ⟨hT, haT⟩ := mem_filter.mp ht
    obtain ⟨hTS, hc⟩ := mem_powersetCard.mp hT
    exact mem_powersetCard.mpr ⟨erase_subset_erase a hTS, by rw [card_erase_of_mem haT, hc, Nat.add_sub_cancel]⟩
  · intro U hu
    exact erase_insert (fun hm => notMem_erase _ _ ((mem_powersetCard.mp hu).1 hm))
  · exact fun T ht => insert_erase (mem_filter.mp ht).2

/-- Averaging a fixed-height section over the choice of height axis gives
the uniform mean over all sections of the prescribed dimension. -/
theorem mean_heights {S : Finset α} {p : ℕ} (hs : S.card = p+1)
    (k : ℕ) (V : Finset α → ℝ) :
    (∑ a ∈ S, mean (S.erase a) k (fun U => V (insert a U))) / (S.card : ℝ) =
    mean S (k+1) V := by
  have term (a : α) (ha : a ∈ S) :
      mean (S.erase a) k (fun U => V (insert a U)) =
      (∑ T ∈ S.powersetCard (k+1), if a ∈ T then V T else 0) * (p.choose k : ℝ)⁻¹ := by
    rw [mean, height_sum ha, card_erase_of_mem ha, hs, Nat.add_sub_cancel, div_eq_mul_inv]
  have cnt (T : Finset α) (ht : T ∈ S.powersetCard (k+1)) :
      (∑ a ∈ S, if a ∈ T then V T else 0) = (↑(k+1 : ℕ) : ℝ) * V T := by
    obtain ⟨hTS, hc⟩ := mem_powersetCard.mp ht
    rw [← sum_filter, sum_const, nsmul_eq_mul, filter_mem_eq_inter, inter_eq_right.mpr hTS, hc]
  have hk : (↑(k+1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  rw [sum_congr rfl term, ← sum_mul, sum_comm, sum_congr rfl cnt, ← mul_sum, mean, hs,
    div_eq_mul_inv, mul_assoc, ← mul_inv, mul_comm (↑(p.choose k) : ℝ),
    ← Nat.cast_mul, Nat.add_one_mul_choose_eq, Nat.cast_mul, ← div_eq_mul_inv,
    mul_comm (↑((p+1).choose (k+1)) : ℝ), mul_div_mul_left _ _ hk]

/-- First inequality in (9). L and V give respectively the lattice counts
and volumes indexed by the retained coordinates. The input is (7) on each
section and for each allowable choice of height axis. -/
theorem all_heights_bound {S : Finset α} {p : ℕ} (hs : S.card = p+1)
    {V L : Finset α → ℝ}
    (hQ : ∀ a ∈ S, ∀ U, U ⊆ S.erase a →
      V (insert a U) ≤ rule (fun T => L (insert a T)) U) :
    recover (fun k => mean S k V) (p+1) ≤ L S := by
  have point (a : α) (ha : a ∈ S) :
      (∑ j ∈ range (p+1), inverseWeight (p+1) (p+1-j) *
        mean (S.erase a) (p-j) (fun U => V (insert a U))) ≤ L S := by
    have h := section_bound (S := S.erase a) (I := fun U => V (insert a U))
      (f := fun U => L (insert a U)) (hQ a ha)
    rwa [insert_erase ha, card_erase_of_mem ha, hs, Nat.add_sub_cancel] at h
  have hn : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum := div_le_div_of_nonneg_right (sum_le_sum point) (Nat.cast_nonneg S.card (α := ℝ))
  rw [sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hn, sum_comm, div_eq_mul_inv,
    sum_mul] at hsum
  rw [recover_row]
  refine (le_of_eq (sum_congr rfl (fun j hj => ?_))).trans hsum
  have hj' := mem_range.mp hj
  rw [← mul_sum, mul_assoc, ← div_eq_mul_inv, mean_heights hs,
    show p-j+1 = p+1-j by omega]

/-- Conclusion (9) with just the geometric premises: the coordinate volume
bound (6) and the local quadrature inequalities (7). -/
theorem corner_bound {S : Finset α} {p : ℕ} (hs : S.card = p+1)
    {V L : Finset α → ℝ} {x : ℝ}
    (hV : ∀ k, 1 ≤ k → k ≤ p+1 → x^k ≤ (k.factorial : ℝ) * mean S k V)
    (hQ : ∀ a ∈ S, ∀ U, U ⊆ S.erase a →
      V (insert a U) ≤ rule (fun T => L (insert a T)) U) :
    rising x (p+1) / (p+1).factorial ≤ L S := by
  exact (rising_le_recover (I := fun k => mean S k V) hV).trans (all_heights_bound hs hQ)

end Sections
#print axioms first_second
#print axioms second_first
#print axioms rising_eq_first
#print axioms pow_eq_second
#print axioms quad_choose
#print axioms quad_row
#print axioms recover_row
#print axioms inverseWeight_nonneg
#print axioms recover_quad
#print axioms quad_recover
#print axioms recover_lower_bound
#print axioms lattice_bound

#print axioms mean_nested
#print axioms mean_rule
#print axioms section_inverse
#print axioms section_bound
#print axioms mean_heights
#print axioms all_heights_bound
#print axioms corner_bound

end Orthant.Stirling
