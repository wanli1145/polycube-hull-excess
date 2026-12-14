import Stirling
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Data.Nat.Choose.Sum

/-!
# Calibration of the alternating projection formula

The k-dimensional section of the integer hinge of height n contributes
choose(n+k,k+1). Its forward difference is choose(n+k,k). Successive
differences therefore determine all p+1 coefficients from the p+1 heights
1,...,p+1. There is no limiting or interpolation hypothesis.
-/

noncomputable section
namespace Orthant.Calibration
open Finset Stirling
variable {α β : Type*}

/-- The section sum of an integer hinge on k horizontal coordinates. -/
def hingeCount (n k : ℕ) : ℝ := ((n+k).choose (k+1) : ℝ)

/-- The convenient first-difference basis. -/
private def basis (n k : ℕ) : ℝ := ((n+k).choose k : ℝ)

private theorem hinge_diff (n k : ℕ) :
    hingeCount (n+1) k - hingeCount n k = basis n k := by
  unfold hingeCount basis
  rw [show n+1+k = n+k+1 by omega, Nat.choose_succ_succ, Nat.cast_add, add_sub_cancel_right]

private theorem basis_diff (n k : ℕ) :
    basis (n+1) (k+1) - basis n (k+1) = basis (n+1) k := by
  unfold basis
  rw [show n+1+(k+1) = n+(k+1)+1 by omega,
    show n+1+k = n+(k+1) by omega, Nat.choose_succ_succ, Nat.cast_add, add_sub_cancel_right]

private theorem difference {n : ℕ} {f g : ℕ → ℝ} {c : ℕ → ℝ}
    (hf : ∑ k ∈ range n, c k * f k = 0)
    (hg : ∑ k ∈ range n, c k * g k = 0) :
    ∑ k ∈ range n, c k * (f k - g k) = 0 := by
  simp only [mul_sub, sum_sub_distrib, hf, hg, sub_zero]

private theorem basis_unique (d : ℕ) (c : ℕ → ℝ) (m : ℕ)
    (h : ∀ n, m ≤ n → n < m+d → ∑ k ∈ range d, c k * basis n k = 0) :
    ∀ k, k < d → c k = 0 := by
  induction d generalizing c m with
  | zero => intro k hk; omega
  | succ d ih =>
    have ht : ∀ k, k < d → c (k+1) = 0 := by
      apply ih (fun k => c (k+1)) (m+1)
      intro n hlo hhi
      obtain _ | n := n
      · omega
      have hd := difference (h (n+1) (by omega) (by omega)) (h n (by omega) (by omega))
      rw [sum_range_succ'] at hd
      simp only [basis_diff, show ∀ t, basis t 0 = 1 by intro t; simp [basis],
        sub_self, mul_zero, add_zero] at hd
      exact hd
    rintro (_|k) hk
    · have hm := h m le_rfl (by omega)
      rw [sum_range_succ', sum_eq_zero (fun k hk => by rw [ht k (mem_range.mp hk), zero_mul]),
        zero_add] at hm
      simpa [basis] using hm
    · exact ht _ (by omega)

/-- Equality at heights 1 to d forces equality of all d coefficients. -/
theorem hinge_unique {d : ℕ} {c b : ℕ → ℝ}
    (h : ∀ n, 1 ≤ n → n ≤ d →
      (∑ k ∈ range d, c k * hingeCount n k) = ∑ k ∈ range d, b k * hingeCount n k)
    (k : ℕ) (hk : k < d) : c k = b k := by
  have h0 (n : ℕ) (hn : n ≤ d) :
      ∑ i ∈ range d, (c i - b i) * hingeCount n i = 0 := by
    by_cases hz : n = 0
    · subst n
      simp [hingeCount]
    simp only [sub_mul, sum_sub_distrib, h n (by omega) hn, sub_self]
  apply sub_eq_zero.mp
  refine basis_unique d (fun i => c i - b i) 0 ?_ k hk
  intro n _ hnd
  have hd := difference (h0 (n+1) (by omega)) (h0 n (by omega))
  simp only [hinge_diff] at hd
  exact hd

/-- A symmetric linear combination in order of increasing retained dimension. -/
def combination (S : Finset α) (c : ℕ → ℝ) (f : Finset α → ℝ) : ℝ :=
  ∑ k ∈ range (S.card+1), c k * mean S k f

def hinge (n : ℕ) (U : Finset α) : ℝ := hingeCount n U.card

def volume (n p : ℕ) : ℝ := (n : ℝ)^(p+1) / (p+1).factorial

/-- Coefficient of the mean retaining k out of p horizontal coordinates. -/
def stirlingCoeff (p k : ℕ) : ℝ :=
  signed (p+1) (k+1) * ((k+1).factorial : ℝ) / (p+1).factorial

theorem combination_hinge (S : Finset α) (c : ℕ → ℝ) (n : ℕ) :
    combination S c (hinge n) =
      ∑ k ∈ range (S.card+1), c k * hingeCount n k := by
  unfold combination
  refine sum_congr rfl (fun k hk => ?_)
  have heq : (∑ U ∈ S.powersetCard k, hinge n U) =
      ∑ _U ∈ S.powersetCard k, hingeCount n k :=
    sum_congr rfl (fun U hu => by rw [hinge, (mem_powersetCard.mp hu).2])
  have hne : (S.card.choose k : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.choose_pos (mem_range_succ_iff.mp hk))).ne'
  rw [mean, heq, sum_const, nsmul_eq_mul, card_powersetCard, mul_div_cancel_left₀ _ hne]

/-- Express the signed normalized Stirling transform by section means. -/
theorem combination_stirling (S : Finset α) (f : Finset α → ℝ) :
    combination S (stirlingCoeff S.card) f = rule f S := by
  unfold rule quad second
  rw [sum_range_succ' _ (S.card+1), show (signed (S.card+1) 0 : ℝ) = 0 by simp [signed],
    zero_mul, add_zero, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl (fun k _ => ?_)
  simp only [stirlingCoeff, scale, row, Nat.add_sub_cancel, div_eq_mul_inv]
  ring

/-- The alternating Stirling coefficients pass every integer hinge test. -/
theorem rule_hinge (S : Finset α) (N : ℕ) :
    rule (hinge (N+1)) S = volume (N+1) S.card := by
  rw [← combination_stirling, combination_hinge]
  unfold volume
  rw [← quad_choose]
  unfold quad second
  rw [sum_range_succ' _ (S.card+1), show (signed (S.card+1) 0 : ℝ) = 0 by simp [signed],
    zero_mul, add_zero, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl (fun k _ => ?_)
  simp only [stirlingCoeff, scale, hingeCount, show N+1+k = N+(k+1) by omega, div_eq_mul_inv]
  ring

/-- It suffices to calibrate at the first p+1 positive integer heights. -/
def Calibrated (S : Finset α) (c : ℕ → ℝ) : Prop :=
  ∀ n, 1 ≤ n → n ≤ S.card+1 → combination S c (hinge n) = volume n S.card

theorem coeff_unique {S : Finset α} {c : ℕ → ℝ} (h : Calibrated S c)
    (k : ℕ) (hk : k ≤ S.card) :
    c k = stirlingCoeff S.card k := by
  refine hinge_unique (d := S.card+1) ?_ k (by omega)
  intro n hn hn'
  rw [← combination_hinge S c, ← combination_hinge S (stirlingCoeff S.card),
    combination_stirling, h n hn hn']
  obtain _ | n := n
  · omega
  exact (rule_hinge S n).symm

/-- Any calibrated symmetric formula agrees with (7) on every section table. -/
theorem calibrated_rule {S : Finset α} {c : ℕ → ℝ} (h : Calibrated S c)
    (f : Finset α → ℝ) :
    combination S c f = rule f S := by
  rw [← combination_stirling]
  exact sum_congr rfl (fun k hk => by rw [coeff_unique h k (mem_range_succ_iff.mp hk)])

theorem all_heights_rule {S : Finset α} {c : ℕ → ℝ}
    (h : ∀ N, combination S c (hinge (N+1)) = volume (N+1) S.card)
    (f : Finset α → ℝ) :
    combination S c f = rule f S := by
  refine calibrated_rule ?_ f
  rintro (_|n) hn _
  · omega
  · exact h n
/-! ## From nonnegative point weights to the signed rule

A point with nonzero-coordinate set M belongs to the section retaining
precisely U if and only if M ⊆ U. Its weight is allowed to depend on the
number of zeros, card S - card M. First expand this weight by the
binomial transform, independently of the finite input point set.
-/

/-- Triangular binomial inversion by forward substitution. -/
def gamma (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  w n - ∑ j ∈ (range n).attach, (n.choose j.val : ℝ) * gamma w j.val
termination_by n
decreasing_by exact mem_range.mp j.property

theorem gamma_spec (w : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ range (n+1), (n.choose j : ℝ) * gamma w j) = w n := by
  have heq : gamma w n = w n - ∑ j ∈ range n, (n.choose j : ℝ) * gamma w j := by
    rw [gamma, sum_attach (range n) (fun j => (n.choose j : ℝ) * gamma w j)]
  rw [sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, heq, add_sub_cancel]

private theorem gamma_reflect (w : ℕ → ℝ) {z p : ℕ} (hz : z ≤ p) :
    (∑ k ∈ range (p+1), gamma w (p-k) * (z.choose (p-k) : ℝ)) = w z := by
  have he := sum_range_reflect (fun j => (z.choose j : ℝ) * gamma w j) (p+1)
  simp only [Nat.add_sub_cancel] at he
  rw [← gamma_spec w z]
  refine (sum_congr rfl (fun k _ => mul_comm _ _)).trans (he.trans ?_)
  symm
  apply sum_subset (range_mono (Nat.succ_le_succ hz))
  intro j _ hj
  rw [Nat.choose_eq_zero_of_lt (show z < j from Nat.lt_of_not_ge
    (fun h => hj (mem_range_succ_iff.mpr h))), Nat.cast_zero, zero_mul]

variable [DecidableEq α]

/-- Lattice sums on all coordinate restrictions, represented by finite data.
The elements of A are point labels, M m records nonzero coordinates of m. -/
def table (A : Finset β) (M : β → Finset α) (g : β → ℝ) (U : Finset α) : ℝ :=
  ∑ m ∈ A, if M m ⊆ U then g m else 0

def weighted (S : Finset α) (w : ℕ → ℝ) (A : Finset β)
    (M : β → Finset α) (g : β → ℝ) : ℝ :=
  ∑ m ∈ A, w (S.card - (M m).card) * g m

def zeroCoeff (p : ℕ) (w : ℕ → ℝ) (k : ℕ) : ℝ :=
  (p.choose k : ℝ) * gamma w (p-k)

private theorem count_point {S B : Finset α} (hB : B ⊆ S) (k : ℕ) (hk : k ≤ S.card) (x : ℝ) :
    (∑ U ∈ S.powersetCard k, if B ⊆ U then x else 0) =
      ((S.card - B.card).choose (S.card-k) : ℝ) * x := by
  by_cases hb : B.card ≤ k
  · rw [← sum_filter, sum_const, nsmul_eq_mul,
        card_filter_powersetCard_subset B S k hB hb,
        ← Nat.choose_symm (show k-B.card ≤ S.card-B.card by omega),
        show S.card-B.card-(k-B.card) = S.card-k by omega]
  · have hh : S.card-B.card < S.card-k := by
      have := card_le_card hB
      omega
    rw [Nat.choose_eq_zero_of_lt hh, Nat.cast_zero, zero_mul]
    refine sum_eq_zero (fun U hu => ite_eq_right ?_)
    intro h
    have hle := card_le_card h
    rw [(mem_powersetCard.mp hu).2] at hle
    exact hb hle

private theorem table_term (S : Finset α) (w : ℕ → ℝ)
    (A : Finset β) (M : β → Finset α) (g : β → ℝ)
    (hM : ∀ m ∈ A, M m ⊆ S) {k : ℕ} (hk : k ≤ S.card) :
    zeroCoeff S.card w k * mean S k (table A M g) =
    ∑ m ∈ A, gamma w (S.card-k) *
      (↑((S.card-(M m).card).choose (S.card-k)) : ℝ) * g m := by
  have hn : (S.card.choose k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos hk)).ne'
  unfold zeroCoeff mean table
  rw [mul_comm (↑(S.card.choose k) : ℝ), mul_assoc, mul_div_cancel₀ _ hn, sum_comm, mul_sum]
  refine sum_congr rfl (fun m hm => ?_)
  rw [count_point (hM m hm) k hk, mul_assoc]

/-- Every point rule depending only on the number of zero coordinates has a
single section expansion, independent of the labels, support or values. -/
theorem weighted_combination (S : Finset α) (w : ℕ → ℝ)
    (A : Finset β) (M : β → Finset α) (g : β → ℝ)
    (hM : ∀ m ∈ A, M m ⊆ S) :
    weighted S w A M g = combination S (zeroCoeff S.card w) (table A M g) := by
  unfold combination
  rw [sum_congr rfl (fun k hk => table_term S w A M g hM (mem_range_succ_iff.mp hk)),
    sum_comm]
  refine sum_congr rfl (fun m hm => ?_)
  rw [← sum_mul, gamma_reflect w (Nat.sub_le S.card (M m).card)]

/-- After hinge calibration the point rule is exactly the Stirling rule. -/
theorem weighted_rule {S : Finset α} {w : ℕ → ℝ}
    (h : Calibrated S (zeroCoeff S.card w))
    (A : Finset β) (M : β → Finset α) (g : β → ℝ)
    (hM : ∀ m ∈ A, M m ⊆ S) :
    weighted S w A M g = rule (table A M g) S :=
  (weighted_combination S w A M g hM).trans (calibrated_rule h _)

/-- The majorization step uses the nonnegative *point* weights.
No positivity of the alternating coefficients is required. -/
theorem quadrature {S : Finset α} {w : ℕ → ℝ}
    (h : Calibrated S (zeroCoeff S.card w))
    (hw : ∀ z, z ≤ S.card → 0 ≤ w z)
    {A : Finset β} {M : β → Finset α} {f g : β → ℝ} {I : ℝ}
    (hM : ∀ m ∈ A, M m ⊆ S)
    (hfg : ∀ m ∈ A, f m ≤ g m)
    (hI : I ≤ weighted S w A M f) :
    I ≤ rule (table A M g) S := by
  rw [← weighted_rule h A M g hM]
  exact hI.trans (sum_le_sum (fun m hm => mul_le_mul_of_nonneg_left (hfg m hm)
    (hw _ (Nat.sub_le _ _))))

/-! ## Integer hinges on the lattice

A lattice point is a finitely supported function into the natural numbers.
Only coordinates in S may be nonzero. For height n its contribution is the
truncated natural difference n - sum(m).
-/

/-- The finite support of the height-n hinge over S. -/
def simplex (S : Finset α) (n : ℕ) : Finset (α →₀ ℕ) :=
  (range n).biUnion (fun t => S.finsuppAntidiag t)

def height (n : ℕ) (m : α →₀ ℕ) : ℝ :=
  ((n - m.sum (fun _ e => e) : ℕ) : ℝ)

theorem mem_simplex {S : Finset α} {n : ℕ} {m : α →₀ ℕ} :
    m ∈ simplex S n ↔ m.sum (fun _ e => e) < n ∧ m.support ⊆ S := by
  simp only [simplex, mem_biUnion, mem_range, mem_finsuppAntidiag']
  constructor
  · rintro ⟨t, ht, he, hs⟩
    exact ⟨he ▸ ht, hs⟩
  · rintro ⟨ht, hs⟩
    exact ⟨_, ht, rfl, hs⟩

private theorem sum_heights_nat (n k : ℕ) :
    ∑ t ∈ range n, k.multichoose t * (n-t) = (n+k).choose (k+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : (∑ t ∈ range (n+1), k.multichoose t * (n+1-t)) =
        ∑ t ∈ range (n+1), (k.multichoose t + k.multichoose t * (n-t)) := by
      refine sum_congr rfl (fun t ht => ?_)
      have ht' := mem_range.mp ht
      rw [show n+1-t = 1+(n-t) by omega, mul_add, mul_one]
    rw [he, sum_add_distrib, Nat.sum_range_multichoose, sum_range_succ, ih,
      Nat.sub_self, mul_zero, add_zero,
      show n.succ+k = n+k+1 by omega, Nat.choose_succ_succ]

/-- Exact lattice column count in every dimension, including dimension zero. -/
theorem sum_heights (S : Finset α) (n : ℕ) :
    (∑ m ∈ simplex S n, height n m) = hinge n S := by
  have hd : (↑(range n) : Set ℕ).PairwiseDisjoint
      (fun t => S.finsuppAntidiag t) := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro m hi hj
    exact hij ((mem_finsuppAntidiag'.mp hi).1.symm.trans (mem_finsuppAntidiag'.mp hj).1)
  rw [simplex, sum_biUnion hd, hinge, hingeCount, ← sum_heights_nat, Nat.cast_sum]
  refine sum_congr rfl (fun t _ => ?_)
  have eq : (∑ m ∈ S.finsuppAntidiag t, height n m) =
      ∑ _m ∈ S.finsuppAntidiag t, ((n-t : ℕ) : ℝ) := by
    refine sum_congr rfl (fun m hm => ?_)
    rw [height, (mem_finsuppAntidiag'.mp hm).1]
  rw [eq, sum_const, nsmul_eq_mul, card_finsuppAntidiag_nat_eq_multichoose, Nat.cast_mul]

theorem hinge_table {S U : Finset α} (hu : U ⊆ S) (n : ℕ) :
    table (simplex S n) Finsupp.support (height n) U = hinge n U := by
  have ht : (simplex S n).filter (fun m => m.support ⊆ U) = simplex U n := by
    ext m
    simp only [mem_filter, mem_simplex]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans hu⟩, h.2⟩⟩
  rw [table, ← sum_filter, ht, sum_heights]

/-- Pass from calibration on actual lattice points to the coefficient tests. -/
theorem calibrate_points {S : Finset α} {w : ℕ → ℝ}
    (h : ∀ n, 1 ≤ n → n ≤ S.card+1 →
      weighted S w (simplex S n) Finsupp.support (height n) = volume n S.card) :
    Calibrated S (zeroCoeff S.card w) := by
  intro n hn hn'
  rw [← h n hn hn', weighted_combination S w _ _ _ (fun _ hm => (mem_simplex.mp hm).2)]
  refine sum_congr rfl (fun k _ => ?_)
  unfold mean
  congr 2
  exact sum_congr rfl (fun U hu => (hinge_table (mem_powersetCard.mp hu).1 n).symm)

/-- The discrete implication in (7), including hinge counting, coefficient
uniqueness and transfer to a majorant. The only analytic inputs are the
bound for f in point weights and equality in the finite hinge tests. -/
theorem quadrature_of_hinges {S : Finset α} {w : ℕ → ℝ}
    (h : ∀ n, 1 ≤ n → n ≤ S.card+1 →
      weighted S w (simplex S n) Finsupp.support (height n) = volume n S.card)
    (hw : ∀ z, z ≤ S.card → 0 ≤ w z)
    {A : Finset (α →₀ ℕ)} {f g : (α →₀ ℕ) → ℝ} {I : ℝ}
    (hM : ∀ m ∈ A, m.support ⊆ S)
    (hfg : ∀ m ∈ A, f m ≤ g m)
    (hI : I ≤ weighted S w A Finsupp.support f) :
    I ≤ rule (table A Finsupp.support g) S :=
  quadrature (calibrate_points h) hw hM hfg hI

#print axioms hinge_unique
#print axioms combination_stirling
#print axioms rule_hinge
#print axioms coeff_unique
#print axioms calibrated_rule
#print axioms all_heights_rule
#print axioms gamma_spec
#print axioms weighted_combination
#print axioms weighted_rule
#print axioms quadrature
#print axioms sum_heights
#print axioms hinge_table
#print axioms calibrate_points
#print axioms quadrature_of_hinges

end Orthant.Calibration
