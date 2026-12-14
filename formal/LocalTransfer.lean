import Parameters
import ResidueExtension

/-!
# A normalized length inequality for local rings

This module uses only the two numerical Hilbert–Samuel limits and
positivity of the multiplicity of the maximal ideal. It constructs
the entire reduction from a local ring with arbitrary residue field.
-/
open Module IsLocalRing Filter
open scoped Topology
noncomputable section
namespace Orthant.Local
open Initial Form ResidueExtension

variable {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
  {p : ℕ} {I : Ideal R} {e r : ℝ}

def counts (I : Ideal R) (n : ℕ) : ℕ := (Module.length R (R ⧸ I^n)).toNat

theorem one_le_of_positive {G k : Type*} [Field k] [CommRing G] [Algebra k G]
    [Algebra (Polys k (p+1)) G] [IsScalarTower k (Polys k (p+1)) G]
    [Module.Finite (Polys k (p+1)) G] (m : Ideal G) [Module.Finite k (G ⧸ m)]
    (hm : Length.HasMultiplicity (p+1) (dims k m) r) (hr : 0 < r)
    (hrk : (finrank (Polys k (p+1)) G : ℝ) ≤ r) : 1 ≤ r := by
  obtain ⟨c,e',_,he',_,hc⟩ := Contraction.uniform_envelope k p m
  have hcomp : ∀ᶠ n : ℕ in atTop, (dims k m n : ℝ) ≤
      (finrank (Polys k (p+1)) G : ℝ) *
        (dims k (m.comap (algebraMap (Polys k (p+1)) G)) n : ℝ) +
      (c:ℝ) * (n:ℝ)^((p+1)-1) := by
    filter_upwards with n
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.add_sub_cancel] using
      (Nat.cast_le (α:=ℝ)).mpr (hc n).2
  have hb := Length.rank_comparison (Nat.succ_pos p) hm he' hcomp
  have hpos : 1 ≤ finrank (Polys k (p+1)) G := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero (by omega : finrank (Polys k (p+1)) G ≤ 0),
      Nat.cast_zero,zero_mul] at hb
    exact hr.not_ge hb
  exact le_trans (by exact_mod_cast hpos) hrk

theorem infinite_bound [Infinite (ResidueField R)] (hI : I.radical = maximalIdeal R)
    (he : Length.HasMultiplicity (p+1) (counts I) e)
    (hm : Length.HasMultiplicity (p+1) (counts (maximalIdeal R)) r) (hr : 0 < r) :
    1 ≤ r ∧ Length.lengthBound (p+1) (e/r) ≤ (counts I 1:ℝ) ∧
    Length.rising (p+1) (e ^ ((p+1:ℕ):ℝ)⁻¹) ≤
      ((p+1).factorial:ℝ) * (counts I 1:ℝ) * r := by
  have hseq : counts (maximalIdeal R) = dims (ResidueField R)
      (formIdeal (maximalIdeal R) (maximalIdeal R)) := by
    ext n
    rw [counts, length_maximal_finrank]
    rfl
  rw [hseq] at hm
  obtain ⟨alg,ht,hf,hrk⟩ := Parameters.parameters R p hm
  have := finite_degree_zero (R:=R)
  have hr' := one_le_of_positive _ hm hr hrk
  obtain ⟨hfin,h₁,hpow⟩ := primary_transfer hI
  refine ⟨hr',?_⟩
  apply Contraction.transfer (ResidueField R) p (formIdeal (maximalIdeal R) I) hr' hrk he
  · intro n _
    have h := ENat.toNat_le_toNat (hpow n) (by simp)
    rw [ENat.toNat_natCast] at h
    exact h
  · rw [counts,pow_one,h₁]
    exact le_rfl

omit [IsNoetherianRing R] in
theorem counts_generic (I : Ideal R) :
    counts (I.map (algebraMap R (Generic R))) = counts I := by
  ext n
  rw [counts,counts,generic_length_pow]

/-- Works for arbitrary residue fields. Both limits refer to the original ring. -/
theorem local_transfer (hI : I.radical = maximalIdeal R)
    (he : Length.HasMultiplicity (p+1) (counts I) e)
    (hm : Length.HasMultiplicity (p+1) (counts (maximalIdeal R)) r) (hr : 0 < r) :
    1 ≤ r ∧ Length.lengthBound (p+1) (e/r) ≤ ((Module.length R (R ⧸ I)).toNat:ℝ) ∧
    Length.rising (p+1) (e ^ ((p+1:ℕ):ℝ)⁻¹) ≤
      ((p+1).factorial:ℝ) * ((Module.length R (R ⧸ I)).toNat:ℝ) * r := by
  have := generic_infinite R
  rw [← counts_generic I] at he
  rw [← counts_generic (maximalIdeal R),generic_maximal] at hm
  have h := infinite_bound (generic_radical hI) he hm hr
  rw [counts_generic,counts,pow_one] at h
  exact h

end Orthant.Local
#print axioms Orthant.Local.one_le_of_positive
#print axioms Orthant.Local.infinite_bound
#print axioms Orthant.Local.local_transfer
