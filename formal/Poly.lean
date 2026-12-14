import Deficit

/-!
# Combining a finite family of corner cuts

The geometric inputs are explicit hypotheses. Volumes of the removed
regions add, the missing-cell count dominates the sum of the corner
lattice counts, and the individual counts satisfy (9) or (10).
No decomposition of a full-layer polycube is assumed to be automatic.

Write d = p+1. The scale of a corner of volume v is the nonnegative
number a with a^d = d! v. Its normalized radius is a/T, so its volume
fraction is (a/T)^d. All estimates use integer powers.
-/

open Finset Orthant.Stirling
noncomputable section
namespace Orthant.Poly

variable {ι : Type*} [Fintype ι] {p : ℕ} {T V H : ℝ}
variable {a v L η : ι → ℝ}

def bound (p : ℕ) (T : ℝ) : ℝ := rising T (p+1) / (p+1).factorial

def excess (p : ℕ) (T H : ℝ) : ℝ :=
  (H - bound p T) * (2 * ((p-1).factorial : ℝ)) / T^p

theorem powers_add (ht : T^(p+1) = ((p+1).factorial : ℝ) * V)
    (ha : ∀ i, a i ^ (p+1) = ((p+1).factorial : ℝ) * v i)
    (hv : ∑ i, v i = V) : ∑ i, a i ^ (p+1) = T^(p+1) := by
  simp_rw [ha]
  rw [← mul_sum, hv, ht]

theorem radius_le (ht : 0 ≤ T) (ha : ∀ i, 0 ≤ a i)
    (hs : ∑ i, a i ^ (p+1) = T^(p+1)) (i : ι) : a i ≤ T := by
  apply (pow_le_pow_iff_left₀ (ha i) ht (Nat.succ_ne_zero p)).mp
  rw [← hs]
  exact single_le_sum (f := fun j => a j ^ (p+1))
    (fun j _ => pow_nonneg (ha j) _) (mem_univ i)

theorem power_sum (ht : 0 ≤ T) (ha : ∀ i, 0 ≤ a i)
    (hs : ∑ i, a i ^ (p+1) = T^(p+1)) (k : ℕ) (hk : 1 ≤ k) (hkd : k ≤ p+1) :
    T^k ≤ ∑ i, a i ^ k := by
  rcases ht.eq_or_lt with h0 | hpos
  · rw [← h0, zero_pow (by omega : k ≠ 0)]
    exact sum_nonneg (fun i _ => pow_nonneg (ha i) _)
  apply le_of_mul_le_mul_right _ (pow_pos hpos (p+1-k))
  rw [← pow_add, Nat.add_sub_of_le hkd, ← hs, sum_mul]
  apply sum_le_sum
  intro i _
  calc
    a i ^ (p+1) = a i ^ k * a i ^ (p+1-k) := by rw [← pow_add, Nat.add_sub_of_le hkd]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (ha i) (radius_le ht ha hs i) _) (pow_nonneg (ha i) k)

private def moments (a : ι → ℝ) (k : ℕ) := (∑ i, a i ^ k) / (k.factorial : ℝ)

private theorem moments_lower (ht : 0 ≤ T) (ha : ∀ i, 0 ≤ a i)
    (hs : ∑ i, a i ^ (p+1) = T^(p+1)) (k : ℕ) (hk : 1 ≤ k) (hkd : k ≤ p+1) :
    T^k ≤ (k.factorial : ℝ) * moments a k := by
  rw [moments, mul_div_cancel₀ _ (Nat.cast_pos.mpr (Nat.factorial_pos k)).ne']
  exact power_sum ht ha hs k hk hkd

private theorem recover_moments (p : ℕ) (a : ι → ℝ) :
    recover (moments a) (p+1) = ∑ i, bound p (a i) := by
  have he : scale (moments a) = fun k => ∑ i, a i ^ k := by
    ext k
    exact mul_div_cancel₀ _ (Nat.cast_pos.mpr (Nat.factorial_pos k)).ne'
  rw [recover, he]
  simp only [bound, rising_eq_first, first, mul_sum]
  rw [sum_comm, sum_div]

/-- Formula (11). The last two hypotheses are the single-cut bound (9)
and the counting comparison. The zero-volume case is included. -/
theorem combine (ht : 0 ≤ T) (ha : ∀ i, 0 ≤ a i)
    (hT : T^(p+1) = ((p+1).factorial : ℝ) * V)
    (hA : ∀ i, a i ^ (p+1) = ((p+1).factorial : ℝ) * v i)
    (hv : ∑ i, v i = V)
    (h9 : ∀ i, bound p (a i) ≤ L i) (hH : ∑ i, L i ≤ H) :
    bound p T ≤ H := by
  have h := rising_le_recover (moments_lower ht ha (powers_add hT hA hv))
  rw [recover_moments] at h
  exact h.trans ((sum_le_sum (fun i _ => h9 i)).trans hH)

/-- Keep the deficit contributed by the codimension-one term. -/
theorem combine_with_gap (hp : 0 < p) (ht : 0 ≤ T) (ha : ∀ i, 0 ≤ a i)
    (hs : ∑ i, a i ^ (p+1) = T^(p+1))
    (h10 : ∀ i, bound p (a i) + η i * a i ^ p / (2 * ((p-1).factorial : ℝ)) ≤ L i)
    (hH : ∑ i, L i ≤ H) :
    bound p T + ((∑ i, a i ^ p) - T^p + ∑ i, η i * a i ^ p) /
      (2 * ((p-1).factorial : ℝ)) ≤ H := by
  have h := Corner.recover_with_deficit hp (moments_lower ht ha hs)
  rw [recover_moments, moments] at h
  have hf : (p.factorial : ℝ) = (p : ℝ) * ((p-1).factorial : ℝ) := by
    exact_mod_cast (show p.factorial = p * (p-1).factorial by
      simpa only [Nat.sub_add_cancel hp] using Nat.factorial_succ (p-1))
  have he : (p : ℝ)/2 * ((∑ i, a i ^ p) / p.factorial - T^p / p.factorial) =
      ((∑ i, a i ^ p) - T^p) / (2 * ((p-1).factorial : ℝ)) := by
    rw [hf]
    have hp' : 0 < (p : ℝ) := Nat.cast_pos.mpr hp
    field_simp
  rw [he] at h
  have hc := (sum_le_sum (s := univ) (fun i _ => h10 i)).trans hH
  rw [sum_add_distrib, ← sum_div] at hc
  rw [add_div, ← add_assoc]
  exact (add_le_add_left h _).trans hc

/-- Formula (12) with w_i = a_i/T, where w_i^d is the volume fraction. -/
theorem normalized_gap (hp : 0 < p) (ht : 0 < T) (ha : ∀ i, 0 ≤ a i)
    (hs : ∑ i, a i ^ (p+1) = T^(p+1))
    (h10 : ∀ i, bound p (a i) + η i * a i ^ p / (2 * ((p-1).factorial : ℝ)) ≤ L i)
    (hH : ∑ i, L i ≤ H) :
    (∑ i, (a i/T)^p) - 1 + (∑ i, η i * (a i/T)^p) ≤ excess p T H := by
  have h := combine_with_gap hp ht.le ha hs h10 hH
  rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ (by positivity)] at h
  simp only [div_pow, ← mul_div_assoc, ← sum_div]
  rw [excess, ← div_self (pow_pos ht p).ne', ← sub_div, ← add_div]
  exact div_le_div_of_nonneg_right h (pow_pos ht p).le


variable {w : ι → ℝ} {ε : ℝ}

/-- The positive total volume case supplies normalized radii directly. -/
theorem normalize (ht : 0 < T) (hs : ∑ i, a i ^ (p+1) = T^(p+1)) :
    ∑ i, (a i/T)^(p+1) = 1 := by
  simp only [div_pow, ← sum_div, hs, div_self (pow_pos ht _).ne']

private theorem w_le_one (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i ^ (p+1) = 1) (i : ι) : w i ≤ 1 :=
  radius_le zero_le_one hw (p := p) (by simpa using hs) i

theorem gap_controls (hw : ∀ i, 0 ≤ w i) (hη : ∀ i, 0 ≤ η i)
    (hs : ∑ i, w i ^ (p+1) = 1)
    (he : (∑ i, w i ^ p) - 1 + (∑ i, η i * w i ^ p) ≤ ε) :
    0 ≤ ε ∧ (∑ i, w i ^ p) ≤ 1 + ε ∧ ∀ i, η i * w i ^ p ≤ ε := by
  have hfirst : 1 ≤ ∑ i, w i ^ p := by
    rw [← hs]
    exact sum_le_sum fun i _ => pow_le_pow_of_le_one (hw i) (w_le_one hw hs i) (by omega)
  have hn : ∀ i ∈ (univ : Finset ι), 0 ≤ η i * w i ^ p :=
    fun i _ => mul_nonneg (hη i) (pow_nonneg (hw i) _)
  have hsum := sum_nonneg hn
  refine ⟨by linarith, by linarith, fun i => ?_⟩
  exact (single_le_sum hn (mem_univ i)).trans (by linarith)

/-- The quantitative estimate for every largest corner. The volume loss
is at most d ε, and its square-root variant holds for all ε ≥ 0. -/
theorem concentration_at_max (hw : ∀ i, 0 ≤ w i) (hη : ∀ i, 0 ≤ η i)
    (hs : ∑ i, w i ^ (p+1) = 1)
    (he : (∑ i, w i ^ p) - 1 + (∑ i, η i * w i ^ p) ≤ ε)
    {j : ι} (hj : ∀ i, w i ≤ w j) :
    1 / (1+ε)^(p+1) ≤ w j ^ (p+1) ∧
    1 - w j ^ (p+1) ≤ ((p+1 : ℕ) : ℝ) * ε ∧
    1 - w j ^ (p+1) ≤ ((p+1 : ℕ) : ℝ) * Real.sqrt ε ∧
    w j ^ (p+1) * Real.sqrt (η j) ≤ Real.sqrt ε := by
  obtain ⟨he0, hsum, hlocal⟩ := gap_controls hw hη hs he
  have hle := w_le_one hw hs j
  have hwj := hw j
  have hmain : 1 ≤ w j * (1+ε) := by
    calc
      1 = ∑ i, w i ^ (p+1) := hs.symm
      _ ≤ w j * ∑ i, w i ^ p := by
        rw [mul_sum]
        apply sum_le_sum
        intro i _
        rw [pow_succ', mul_comm (w j)]
        exact (mul_le_mul_of_nonneg_right (hj i) (pow_nonneg (hw i) _)).trans_eq (mul_comm _ _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum hwj
  have hfirst : 1 / (1+ε)^(p+1) ≤ w j ^ (p+1) := by
    rw [one_div, ← inv_pow]
    exact pow_le_pow_left₀ (by positivity) ((inv_le_iff_one_le_mul₀ (by positivity)).mpr hmain) _
  have hwloss : 1 - w j ≤ ε := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hle) he0]
  have hwroot : 1 - w j ≤ Real.sqrt ε := by
    apply (Real.le_sqrt (sub_nonneg.mpr hle) he0).mpr
    nlinarith [mul_nonneg hwj (sub_nonneg.mpr hle)]
  have hbern : 1 - w j ^ (p+1) ≤ ((p+1 : ℕ) : ℝ) * (1-w j) := by
    have h := one_add_mul_le_pow (show -2 ≤ w j - 1 by linarith) (p+1)
    rw [add_sub_cancel] at h
    linarith
  refine ⟨hfirst, hbern.trans (mul_le_mul_of_nonneg_left hwloss (by positivity)),
    hbern.trans (mul_le_mul_of_nonneg_left hwroot (by positivity)), ?_⟩
  apply (Real.le_sqrt (by positivity) he0).mpr
  rw [mul_pow, Real.sq_sqrt (hη j), ← pow_mul, mul_comm]
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hwj hle (by omega : p ≤ (p+1)*2)) (hη j)).trans (hlocal j)

/-- If the total error is bounded by twice the volume outside the largest
corner and the one-corner stability estimate, the constant 6d suffices. -/
theorem stability_at_max (hw : ∀ i, 0 ≤ w i) (hη : ∀ i, 0 ≤ η i)
    (hs : ∑ i, w i ^ (p+1) = 1)
    (he : (∑ i, w i ^ p) - 1 + (∑ i, η i * w i ^ p) ≤ ε)
    {j : ι} (hj : ∀ i, w i ≤ w j) (hv : 0 ≤ V) {err : ℝ}
    (herr : err ≤ 2 * (V - V * w j ^ (p+1)) +
      4 * ((p+1 : ℕ) : ℝ) * (V * w j ^ (p+1)) * Real.sqrt (η j)) :
    err ≤ 6 * ((p+1 : ℕ) : ℝ) * V * Real.sqrt ε := by
  obtain ⟨_, _, hloss, hloc⟩ := concentration_at_max hw hη hs he hj
  have h₁ := mul_le_mul_of_nonneg_left hloss hv
  have h₂ := mul_le_mul_of_nonneg_left hloc
    (show 0 ≤ ((p+1 : ℕ) : ℝ) * V from mul_nonneg (Nat.cast_nonneg _) hv)
  linarith


/-- Combined form of (12) and the numerical step in (13).
The local errors η are nonnegative. The geometric comparison for the
symmetric difference appears explicitly in the last implication.
A maximizing index is supplied by the result rather than assumed. -/
theorem dominant_corner (hp : 0 < p) (ht : 0 < T) (ha : ∀ i, 0 ≤ a i)
    (hT : T^(p+1) = ((p+1).factorial : ℝ) * V)
    (hA : ∀ i, a i ^ (p+1) = ((p+1).factorial : ℝ) * v i)
    (hv : ∑ i, v i = V) (hη : ∀ i, 0 ≤ η i)
    (h10 : ∀ i, bound p (a i) + η i * a i ^ p / (2 * ((p-1).factorial : ℝ)) ≤ L i)
    (hH : ∑ i, L i ≤ H) :
    let E := excess p T H
    let d := ((p+1 : ℕ) : ℝ)
    0 ≤ E ∧ ∃ j : ι, (∀ i, v i ≤ v j) ∧
      V / (1+E)^(p+1) ≤ v j ∧ V - v j ≤ d * V * E ∧
      v j * Real.sqrt (η j) ≤ V * Real.sqrt E ∧
      ∀ err : ℝ, err ≤ 2*(V-v j) + 4*d*v j*Real.sqrt (η j) →
        err ≤ 6*d*V*Real.sqrt E := by
  let w := fun i => a i / T
  have hsum := powers_add hT hA hv
  have hw : ∀ i, 0 ≤ w i := fun i => div_nonneg (ha i) ht.le
  have hs : ∑ i, w i^(p+1) = 1 := normalize ht hsum
  have he := normalized_gap hp ht ha hsum h10 hH
  have hf : 0 < ((p+1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hV : 0 < V := pos_of_mul_pos_right (hT ▸ pow_pos ht (p+1)) hf.le
  have hvol (i : ι) : v i = V * w i^(p+1) := by
    unfold w
    rw [div_pow, hA, hT]
    field_simp
  have hne : (univ : Finset ι).Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty.mp hem, sum_empty] at hs
    exact zero_ne_one hs
  obtain ⟨j, _, hj⟩ := exists_max_image univ w hne
  have hm : ∀ i, w i ≤ w j := fun i => hj i (mem_univ _)
  obtain ⟨hmax, hloss, _, hweighted⟩ := concentration_at_max hw hη hs he hm
  refine ⟨(gap_controls hw hη hs he).1, j, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [hvol i, hvol j]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hw i) (hm i) _) hV.le
  · rw [hvol j, ← mul_one_div]
    exact mul_le_mul_of_nonneg_left hmax hV.le
  · rw [hvol j]
    linarith [mul_le_mul_of_nonneg_left hloss hV.le]
  · rw [hvol j, mul_assoc]
    exact mul_le_mul_of_nonneg_left hweighted hV.le
  · intro err herr
    rw [hvol j] at herr
    exact stability_at_max hw hη hs he hm hV.le herr


open MeasureTheory
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Comparing two large sets by comparing two smaller subsets. -/
theorem distance_join {A B C D : Set X} (hc : C ⊆ A) (hd : D ⊆ B)
    (hmc : MeasurableSet C) (hmd : MeasurableSet D)
    (hfa : μ A ≠ ∞) (hfb : μ B ≠ ∞) :
    μ.real ((A \ B) ∪ (B \ A)) ≤
      (μ.real A - μ.real C) + (μ.real B - μ.real D) + μ.real ((C \ D) ∪ (D \ C)) := by
  have sub : (A \ B) ∪ (B \ A) ⊆
      ((A \ C) ∪ (B \ D)) ∪ ((C \ D) ∪ (D \ C)) := by
    intro x hx
    rcases hx with h | h
    · by_cases h' : x ∈ C
      · exact Or.inr (Or.inl ⟨h', fun hD => h.2 (hd hD)⟩)
      · exact Or.inl (Or.inl ⟨h.1,h'⟩)
    · by_cases h' : x ∈ D
      · exact Or.inr (Or.inr ⟨h', fun hC => h.2 (hc hC)⟩)
      · exact Or.inl (Or.inr ⟨h.1,h'⟩)
  have hf : μ (A ∪ B) < ∞ := measure_union_lt_top hfa.lt_top hfb.lt_top
  have hf' : μ (((A \ C) ∪ (B \ D)) ∪ ((C \ D) ∪ (D \ C))) ≠ ∞ := by
    apply measure_ne_top_of_subset _ hf.ne
    intro x hx
    rcases hx with ((h|h)|(h|h))
    · exact Or.inl h.1
    · exact Or.inr h.1
    · exact Or.inl (hc h.1)
    · exact Or.inr (hd h.1)
  apply (measureReal_mono sub hf').trans
  apply (measureReal_union_le _ _).trans
  rw [← measureReal_sdiff hc hmc hfa, ← measureReal_sdiff hd hmd hfb]
  exact add_le_add (measureReal_union_le _ _) le_rfl

/-- Conditional geometric form of (13). In the polycube application A
is the complement of the hull inside the box, C i is its i-th corner,
D i is the equal-volume comparison simplex there, and B i is its dilation
to total volume V. The inclusions, volume identities and single-corner
stability estimate are geometric inputs. No containment of B i in the
original box is required. -/
theorem dominant_corner_distance
    (hp : 0 < p) (ht : 0 < T) (ha : ∀ i, 0 ≤ a i)
    (hT : T^(p+1) = ((p+1).factorial : ℝ) * V)
    (hA : ∀ i, a i ^ (p+1) = ((p+1).factorial : ℝ) * v i)
    (hv : ∑ i, v i = V) (hη : ∀ i, 0 ≤ η i)
    (h10 : ∀ i, bound p (a i) + η i * a i ^ p / (2 * ((p-1).factorial : ℝ)) ≤ L i)
    (hH : ∑ i, L i ≤ H)
    {A : Set X} {B C D : ι → Set X}
    (hfa : μ A ≠ ∞) (hfb : ∀ i, μ (B i) ≠ ∞)
    (hc : ∀ i, C i ⊆ A) (hd : ∀ i, D i ⊆ B i)
    (hmc : ∀ i, MeasurableSet (C i)) (hmd : ∀ i, MeasurableSet (D i))
    (hva : μ.real A = V) (hvb : ∀ i, μ.real (B i) = V)
    (hvc : ∀ i, μ.real (C i) = v i) (hvd : ∀ i, μ.real (D i) = v i)
    (hloc : ∀ i, μ.real ((C i \ D i) ∪ (D i \ C i)) ≤
      4 * ((p+1 : ℕ) : ℝ) * v i * Real.sqrt (η i)) :
    ∃ j : ι, (∀ i, v i ≤ v j) ∧ V / (1 + excess p T H)^(p+1) ≤ v j ∧
      μ.real ((A \ B j) ∪ (B j \ A)) ≤
        6 * ((p+1 : ℕ) : ℝ) * V * Real.sqrt (excess p T H) := by
  obtain ⟨_,j,hm,hshare,_,_,herr⟩ := dominant_corner hp ht ha hT hA hv hη h10 hH
  refine ⟨j,hm,hshare,herr _ ?_⟩
  have hj := distance_join (hc j) (hd j) (hmc j) (hmd j) hfa (hfb j)
  rw [hva, hvb, hvc, hvd, ← two_mul] at hj
  exact hj.trans (add_le_add le_rfl (hloc j))

end Orthant.Poly
end
#print axioms Orthant.Poly.combine
#print axioms Orthant.Poly.combine_with_gap
#print axioms Orthant.Poly.normalized_gap
#print axioms Orthant.Poly.concentration_at_max
#print axioms Orthant.Poly.stability_at_max
#print axioms Orthant.Poly.dominant_corner
#print axioms Orthant.Poly.distance_join
#print axioms Orthant.Poly.dominant_corner_distance
