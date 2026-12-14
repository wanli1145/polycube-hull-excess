import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open Filter Topology

/-!
# The numerical implications at the end of CORNERS.md, section 6

All variables representing multiplicities are real numbers. The product has
exactly d factors, indexed by 0 ≤ i < d. The nonnegative d-th root is written
using real exponentiation, with d positive in the results about roots.

* `hsv_of_normalized` proves the implication (15) → HSV Question 1.1.
* `multiplicity_of_shifted_counts` proves the squeeze between the counts
  for nC and (n+s)C, given the Riemann limit for C.
* `rank_comparison` passes an eventual finite-length comparison with
  an error of order n^(d-1) to the two leading coefficients.
* `length_reduction` combines these steps using natural-valued sequences.
  The finite-length comparisons, existence of the Hilbert–Samuel limit,
  Riemann limit, and lower bound on the number of lattice points are inputs.
  No theorem here constructs the rings, initial ideals or convex cuts.
-/

namespace Orthant.Length

noncomputable section

/-- P_d(x) = x (x+1) ... (x+d-1). -/
def rising (d : ℕ) (x : ℝ) : ℝ :=
  ∏ i ∈ Finset.range d, (x + (i : ℝ))

/-- For d > 0 and z ≥ 0 this is binom(z^(1/d) + d - 1, d). -/
def lengthBound (d : ℕ) (z : ℝ) : ℝ :=
  rising d (z ^ (d : ℝ)⁻¹) / (d.factorial : ℝ)

lemma rising_mono {x y : ℝ} (d : ℕ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    rising d x ≤ rising d y := by
  unfold rising
  apply Finset.prod_le_prod₀
  · intro i _
    exact add_nonneg hx (Nat.cast_nonneg i)
  · intro i _
    exact add_le_add_left hxy _

lemma lengthBound_mono {x y : ℝ} (d : ℕ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    lengthBound d x ≤ lengthBound d y := by
  unfold lengthBound
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact rising_mono d (Real.rpow_nonneg hx _) (Real.rpow_le_rpow hx hxy (by positivity))

/-- Each factor satisfies a*x+i ≤ a*(x+i) for a ≥ 1. -/
theorem rising_scale (d : ℕ) {a x : ℝ} (ha : 1 ≤ a) (hx : 0 ≤ x) :
    rising d (a * x) ≤ a ^ d * rising d x := by
  have ha₀ : 0 ≤ a := zero_le_one.trans ha
  calc
    rising d (a * x) ≤ ∏ i ∈ Finset.range d, a * (x + (i : ℝ)) := by
      unfold rising
      apply Finset.prod_le_prod₀
      · intro i _
        exact add_nonneg (mul_nonneg ha₀ hx) (Nat.cast_nonneg i)
      · intro i _
        rw [mul_add]
        exact add_le_add_right (le_mul_of_one_le_left (Nat.cast_nonneg i) ha) _
    _ = a ^ d * rising d x := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      rfl

/-- Scaling version with the actual nonnegative real d-th root of c. -/
theorem rising_root_scale {d : ℕ} (hd : 0 < d) {c x : ℝ} (hc : 1 ≤ c) (hx : 0 ≤ x) :
    rising d (c ^ (d : ℝ)⁻¹ * x) ≤ c * rising d x := by
  have hc₀ : 0 ≤ c := zero_le_one.trans hc
  have h := rising_scale d (Real.one_le_rpow hc (by positivity : 0 ≤ (d : ℝ)⁻¹)) hx
  rw [Real.rpow_inv_natCast_pow hc₀ hd.ne'] at h
  exact h

/-- Formula (15) implies the ordinary multiplicity inequality in HSV Question 1.1.
Here eI denotes e_R(I), eR denotes e(R), and ℓ is the colength. -/
theorem hsv_of_normalized {d : ℕ} (hd : 0 < d) {eI eR ℓ : ℝ}
    (hI : 0 ≤ eI) (hR : 1 ≤ eR) (h15 : lengthBound d (eI / eR) ≤ ℓ) :
    rising d (eI ^ (d : ℝ)⁻¹) ≤ (d.factorial : ℝ) * ℓ * eR := by
  have hr : 0 < eR := lt_of_lt_of_le zero_lt_one hR
  have hz := div_nonneg hI hr.le
  have hf : 0 < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
  have hprod := (div_le_iff₀ hf).mp h15
  calc
    rising d (eI ^ (d : ℝ)⁻¹) =
        rising d (eR ^ (d : ℝ)⁻¹ * (eI / eR) ^ (d : ℝ)⁻¹) := by
      rw [← Real.mul_rpow hr.le hz, mul_div_cancel₀ eI hr.ne']
    _ ≤ eR * rising d ((eI / eR) ^ (d : ℝ)⁻¹) :=
      rising_root_scale hd hR (Real.rpow_nonneg hz _)
    _ ≤ eR * (ℓ * (d.factorial : ℝ)) := mul_le_mul_of_nonneg_left hprod hr.le
    _ = (d.factorial : ℝ) * ℓ * eR := by ring

/-- The numerical Hilbert–Samuel limit with lengths in ℕ. -/
def HasMultiplicity (d : ℕ) (L : ℕ → ℕ) (e : ℝ) : Prop :=
  Tendsto (fun n : ℕ => (d.factorial : ℝ) * (L n : ℝ) / (n : ℝ) ^ d) atTop (𝓝 e)

/-- Keeping the denominator n^d while replacing C(n) by C(n+s) preserves
the volume limit. All divisions by n are used only eventually for n > 0. -/
lemma shifted_counts_limit {C : ℕ → ℕ} {d : ℕ} {v : ℝ}
    (h : Tendsto (fun n : ℕ => (C n : ℝ) / (n : ℝ) ^ d) atTop (𝓝 v)) (s : ℕ) :
    Tendsto (fun n : ℕ => (C (n + s) : ℝ) / (n : ℝ) ^ d) atTop (𝓝 v) := by
  have hratio : Tendsto (fun n : ℕ => ((n + s : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have haux := ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
      (s : ℝ)).const_add 1
    rw [mul_zero, add_zero] at haux
    refine haux.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn₀ : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    rw [Nat.cast_add, add_div, div_self hn₀, ← mul_div_assoc, mul_one]
  have haux := (h.comp (tendsto_add_atTop_nat s)).mul (hratio.pow d)
  rw [one_pow, mul_one] at haux
  refine haux.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hns : ((n + s : ℕ) : ℝ) ≠ 0 := by
    exact (Nat.cast_pos.mpr (Nat.add_pos_left hn s)).ne'
  simp only [Function.comp_apply, div_pow]
  exact div_mul_div_cancel₀ (pow_ne_zero d hns)

/-- Numerical part of the Newton polyhedron multiplicity formula.
C counts the lattice points in dilated cuts, M counts monomials outside I^n.
The geometric comparison and the Riemann limit are hypotheses. -/
theorem multiplicity_of_shifted_counts {d s : ℕ} {C M : ℕ → ℕ} {v : ℝ}
    (hcount : ∀ n : ℕ, 1 ≤ n → C n ≤ M n ∧ M n ≤ C (n + s))
    (hvol : Tendsto (fun n : ℕ => (C n : ℝ) / (n : ℝ) ^ d) atTop (𝓝 v)) :
    HasMultiplicity d M ((d.factorial : ℝ) * v) := by
  have hmid : Tendsto (fun n : ℕ => (M n : ℝ) / (n : ℝ) ^ d) atTop (𝓝 v) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hvol (shifted_counts_limit hvol s)
    · filter_upwards [eventually_ge_atTop 1] with n hn
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hcount n hn).1) (by positivity)
    · filter_upwards [eventually_ge_atTop 1] with n hn
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hcount n hn).2) (by positivity)
  unfold HasMultiplicity
  simpa only [mul_div_assoc] using hmid.const_mul (d.factorial : ℝ)

/-- Any error bounded above by a constant times n^(d-1) disappears after
dividing the length comparison by n^d. -/
theorem rank_comparison {d : ℕ} (hd : 0 < d) {L M : ℕ → ℕ} {eL eM r A : ℝ}
    (hL : HasMultiplicity d L eL) (hM : HasMultiplicity d M eM)
    (hbound : ∀ᶠ n : ℕ in atTop,
      (L n : ℝ) ≤ r * (M n : ℝ) + A * (n : ℝ) ^ (d - 1)) :
    eL ≤ r * eM := by
  unfold HasMultiplicity at hL hM
  have herror := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
    ((d.factorial : ℝ) * A)
  have hupper := (hM.const_mul r).add herror
  rw [mul_zero, add_zero] at hupper
  apply le_of_tendsto_of_tendsto hL hupper
  filter_upwards [hbound, eventually_ge_atTop 1] with n hcomp hn
  have hn₀ : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hd₀ : (n : ℝ) ^ d = (n : ℝ) ^ (d - 1) * (n : ℝ) := by
    rw [← pow_succ, Nat.sub_add_cancel hd]
  calc
    (d.factorial : ℝ) * (L n : ℝ) / (n : ℝ) ^ d ≤
        (d.factorial : ℝ) * (r * (M n : ℝ) + A * (n : ℝ) ^ (d - 1)) / (n : ℝ) ^ d :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcomp (Nat.cast_nonneg _))
        (by positivity)
    _ = r * ((d.factorial : ℝ) * (M n : ℝ) / (n : ℝ) ^ d) +
        (d.factorial : ℝ) * A * (1 / (n : ℝ)) := by
      rw [hd₀]
      field_simp

/-- Numerical reduction from lattice counts to (15) and then to HSV Question 1.1.

The intended sequence entries at n are the following lengths or counts.
* R, J and G count R/I^n, gr(R)/J^n and gr(R)/a^n gr(R).
* S and M count S/a^n and S/in(a)^n.
* U counts the error module U/a^n U.
* C counts lattice points in the dilated corner nC.

The hypotheses are precisely the inputs needed from commutative algebra,
Riemann integration and the geometric lattice inequality. In particular
neither (15) nor HSV Question 1.1 is assumed in this theorem. -/
theorem length_reduction {d s : ℕ} (hd : 0 < d)
    {R J G S M U C : ℕ → ℕ} {eI eR A v : ℝ}
    (hr : 1 ≤ eR)
    (hR : HasMultiplicity d R eI)
    (hform : ∀ n : ℕ, 1 ≤ n → R n ≤ J n)
    (hcontraction : ∀ n : ℕ, 1 ≤ n → J n ≤ G n)
    (hrank : ∀ n : ℕ, 1 ≤ n → (G n : ℝ) ≤ eR * (S n : ℝ) + (U n : ℝ))
    (herror : ∀ᶠ n : ℕ in atTop, (U n : ℝ) ≤ A * (n : ℝ) ^ (d - 1))
    (hinitial : ∀ n : ℕ, 1 ≤ n → S n ≤ M n)
    (hinj : S 1 ≤ R 1)
    (hstd : M 1 = S 1)
    (hcount : ∀ n : ℕ, 1 ≤ n → C n ≤ M n ∧ M n ≤ C (n + s))
    (hvol : Tendsto (fun n : ℕ => (C n : ℝ) / (n : ℝ) ^ d) atTop (𝓝 v))
    (hlattice : lengthBound d ((d.factorial : ℝ) * v) ≤ (C 1 : ℝ)) :
    eI / eR ≤ (d.factorial : ℝ) * v ∧
    lengthBound d (eI / eR) ≤ (R 1 : ℝ) ∧
    rising d (eI ^ (d : ℝ)⁻¹) ≤ (d.factorial : ℝ) * (R 1 : ℝ) * eR := by
  have hrpos : 0 < eR := lt_of_lt_of_le zero_lt_one hr
  have hI : 0 ≤ eI := by
    unfold HasMultiplicity at hR
    exact ge_of_tendsto' hR (fun _ => by positivity)
  have hM := multiplicity_of_shifted_counts hcount hvol
  have hbound : ∀ᶠ n : ℕ in atTop,
      (R n : ℝ) ≤ eR * (M n : ℝ) + A * (n : ℝ) ^ (d - 1) := by
    filter_upwards [herror, eventually_ge_atTop 1] with n herr hn
    calc
      (R n : ℝ) ≤ (G n : ℝ) := Nat.cast_le.mpr ((hform n hn).trans (hcontraction n hn))
      _ ≤ eR * (S n : ℝ) + (U n : ℝ) := hrank n hn
      _ ≤ eR * (M n : ℝ) + A * (n : ℝ) ^ (d - 1) :=
        add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hinitial n hn)) hrpos.le) herr
  have hratio : eI / eR ≤ (d.factorial : ℝ) * v := by
    apply (div_le_iff₀ hrpos).mpr
    rw [mul_comm ((d.factorial : ℝ) * v) eR]
    exact rank_comparison hd hR hM hbound
  have h15 : lengthBound d (eI / eR) ≤ (R 1 : ℝ) := by
    calc
      lengthBound d (eI / eR) ≤ lengthBound d ((d.factorial : ℝ) * v) :=
        lengthBound_mono d (div_nonneg hI hrpos.le) hratio
      _ ≤ (C 1 : ℝ) := hlattice
      _ ≤ (M 1 : ℝ) := Nat.cast_le.mpr (hcount 1 le_rfl).1
      _ = (S 1 : ℝ) := by rw [hstd]
      _ ≤ (R 1 : ℝ) := Nat.cast_le.mpr hinj
  exact ⟨hratio, h15, hsv_of_normalized hd hI hr h15⟩

#print axioms rising_root_scale
#print axioms hsv_of_normalized
#print axioms multiplicity_of_shifted_counts
#print axioms rank_comparison
#print axioms length_reduction

end

end Orthant.Length
