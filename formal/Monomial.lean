import Columns
import Newton
import Riemann

/-!
A proof of the monomial projection inequality in the model of exponent
vectors. An exponent belongs to the nth power if it dominates the sum of n
generators, with repetition. The sole finiteness hypothesis is that the
ideal contains a power of each variable. No asymptotic formula or comparison
of multiplicities is an input to the existential theorem below.
-/
open MeasureTheory OrthantSlabs Corner Finset Filter Topology
noncomputable section
namespace Orthant.Newton
variable {s d p : ℕ} {A : Fin s → Fin d → ℕ}

def PurePowers (A : Fin s → Fin d → ℕ) : Prop :=
  ∀ i, ∃ b : ℕ, (fun j => if j = i then b else 0) ∈ powerExponents A 1

theorem exponents_upper (A : Fin s → Fin d → ℕ) (n : ℕ) : IsUpperSet (powerExponents A n) := by
  rintro z m h ⟨c,hc,hz⟩
  exact ⟨c,hc,fun j => (hz j).trans (h j)⟩

theorem scaled_one (m : Fin d → ℕ) : scaledPoint m 1 = (fun j => (m j : ℝ)) := by
  ext j
  simp [scaledPoint]

theorem contains_exponents (A : Fin s → Fin d → ℕ) :
    ∀ m ∈ powerExponents A 1, (fun j => (m j : ℝ)) ∈ polyhedron A := by
  intro m hm
  simpa only [scaled_one] using exponent_subset (n:=1) le_rfl hm

theorem cofinal_box (h : PurePowers A) : CofinalBox (powerExponents A 1) := by
  choose b hb using h
  refine ⟨∑ i, b i, ?_⟩
  rintro m ⟨j,hj⟩
  refine exponents_upper A 1 ?_ (hb j)
  intro k
  by_cases hk : k = j
  · subst k
    simp only [ite_true]
    exact (single_le_sum (f:=b) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans hj
  · simp [hk]

theorem polyhedron_bounded (h : PurePowers A) :
    Bornology.IsBounded (cut (polyhedron A)) := by
  choose b hb using h
  apply (isCompact_Icc (a:=(0 : Vec d)) (b:=fun j => (b j : ℝ))).isBounded.subset
  intro x hx
  refine ⟨hx.1,fun j => le_of_not_gt (fun hj => hx.2 ?_)⟩
  refine polyhedron_upper A ?_ (contains_exponents A _ (hb j))
  intro k
  by_cases hk : k = j
  · subst k; simpa using hj.le
  · simpa [hk] using (show 0 ≤ x k from hx.1 k)

theorem exponent_multiplicity (h : PurePowers A) :
    Length.HasMultiplicity d (colengthSeq A) ((d.factorial : ℝ) * volume.real (cut (polyhedron A))) :=
  multiplicity A (polyhedron_bounded h)
    (Riemann.tendsto_count (polyhedron_upper A) (polyhedron_bounded h))

theorem monomial_projection {A : Fin s → Fin (p+1) → ℕ} (h : PurePowers A) :
    volume.real (cut (polyhedron A)) ≤ Stirling.rule (sectionLength A) univ :=
  projection_rule (cofinal_box h) (exponents_upper A 1) (polyhedron_convex A)
    (polyhedron_closed A) (polyhedron_upper A) (polyhedron_bounded h) (contains_exponents A)

/-- (14), with the Hilbert--Samuel limit proved at the same time.
S in sectionLength indexes retained coordinates, in addition to coordinate zero. -/
theorem alternating_bound {A : Fin s → Fin (p+1) → ℕ} (h : PurePowers A) :
    ∃ e : ℝ, Length.HasMultiplicity (p+1) (colengthSeq A) e ∧
      e ≤ ∑ j ∈ range (p+1), (-1 : ℝ)^j * ((p+1-j).factorial : ℝ) *
        (Nat.stirlingSecond (p+1) (p+1-j) : ℝ) * Stirling.mean univ (p-j) (sectionLength A) :=
  ⟨_,exponent_multiplicity h, ma_smirnov A (polyhedron_bounded h)
    (Riemann.tendsto_count (polyhedron_upper A) (polyhedron_bounded h))
    (exponent_multiplicity h) (monomial_projection h)⟩

theorem newton_lattice {A : Fin s → Fin (p+1) → ℕ} (h : PurePowers A) :
    Length.lengthBound (p+1) (((p+1).factorial : ℝ) * volume.real (cut (polyhedron A))) ≤
      ((dilatedSites A 1).ncard : ℝ) := by
  let v := ((p+1).factorial : ℝ) * volume.real (cut (polyhedron A))
  have hv : 0 ≤ v := mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg
  have hroot := Real.rpow_inv_natCast_pow hv (Nat.succ_ne_zero p)
  have hs := sharp_bound (polyhedron_convex A) (polyhedron_closed A) (polyhedron_upper A)
    (polyhedron_bounded h) hroot (Real.rpow_nonneg hv _)
  simpa only [dilatedSites,scaled_one,Stirling.rising,
    Length.lengthBound,Length.rising,v] using hs


theorem monomial_length {A : Fin s → Fin (p+1) → ℕ} (h : PurePowers A) :
    ∃ e : ℝ, Length.HasMultiplicity (p+1) (colengthSeq A) e ∧
      Length.lengthBound (p+1) e ≤ (colengthSeq A 1 : ℝ) :=
  ⟨_,exponent_multiplicity h, (newton_lattice h).trans
    (Nat.cast_le.mpr (count_comparison A (polyhedron_bounded h) le_rfl).1)⟩

/-- Conditional transfer to arbitrary local rings. The hypotheses are
comparisons of lengths and the growth of the torsion error. No geometric
inequality, quadrature, monomial bound or Riemann limit is assumed. -/
theorem general_transfer {A : Fin s → Fin (p+1) → ℕ} (h : PurePowers A)
    {R J G S U : ℕ → ℕ} {eI eR c : ℝ} (hr : 1 ≤ eR)
    (hR : Length.HasMultiplicity (p+1) R eI)
    (hform : ∀ n : ℕ, 1 ≤ n → R n ≤ J n)
    (hcontraction : ∀ n : ℕ, 1 ≤ n → J n ≤ G n)
    (hrank : ∀ n : ℕ, 1 ≤ n → (G n : ℝ) ≤ eR * (S n : ℝ) + (U n : ℝ))
    (herror : ∀ᶠ n : ℕ in atTop, (U n : ℝ) ≤ c * (n : ℝ) ^ p)
    (hinitial : ∀ n : ℕ, 1 ≤ n → S n ≤ colengthSeq A n)
    (hinj : S 1 ≤ R 1) (hstd : colengthSeq A 1 = S 1) :
    Length.lengthBound (p+1) (eI / eR) ≤ (R 1 : ℝ) ∧
      Length.rising (p+1) (eI ^ ((p+1 : ℕ) : ℝ)⁻¹) ≤
        ((p+1).factorial : ℝ) * (R 1 : ℝ) * eR :=
  (Length.length_reduction (s:=s) (C:=fun n => (dilatedSites A n).ncard)
    (Nat.succ_pos p) hr hR hform hcontraction hrank herror hinitial hinj hstd
    (fun _ hn => count_comparison A (polyhedron_bounded h) hn)
    (Riemann.tendsto_count (polyhedron_upper A) (polyhedron_bounded h))
    (newton_lattice h)).2

end Orthant.Newton
#print axioms Orthant.Newton.cofinal_box
#print axioms Orthant.Newton.polyhedron_bounded
#print axioms Orthant.Newton.exponent_multiplicity
#print axioms Orthant.Newton.monomial_projection
#print axioms Orthant.Newton.alternating_bound
#print axioms Orthant.Newton.monomial_length
#print axioms Orthant.Newton.general_transfer
