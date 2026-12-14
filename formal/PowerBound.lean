import SeriesLift
import Scaling
import Multiplicity
import Reduction

/-!
# A multiplicity bound for arbitrary primary ideals of a power series ring

For I with maximal radical, contract I itself to compare each power to
the corresponding power of a polynomial ideal. Contracting I^n separately
also controls the scale change n ↦ nq. This proves convergence and the
infimum formula before applying the monomial estimate.
-/

open Filter Topology
noncomputable section
namespace Orthant.Initial

section Scaling
variable {d : ℕ} {k : Type*} [Field k]
local notation "R" => MvPowerSeries (Fin d) k
variable {I : Ideal (MvPowerSeries (Fin d) k)}
  (h : I.radical = IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) k))
include h

theorem length_pow_mono :
    Monotone (fun n : ℕ => (Module.length R (R ⧸ I^n)).toNat) := by
  intro m n hmn
  have hle : I^n ≤ I^m := Ideal.pow_le_pow_right hmn
  exact ENat.toNat_le_toNat
    (Module.length_le_of_surjective (Submodule.factor hle) (Submodule.factor_surjective hle))
    (contracted_length_pow h n).1

/-- Integer scaling for the actual composition lengths. -/
theorem length_pow_le {q : ℕ} (hq : 1 ≤ q) :
    (Module.length R (R ⧸ I^q)).toNat ≤ q^d * (Module.length R (R ⧸ I)).toNat := by
  obtain ⟨_,hb⟩ := contract_powers h
  rw [contracted_length h]
  exact (contracted_length_pow h q).2.trans
    (finrank_pow_le (contract I) (finite_standard_of_X_pow hb) hq)

theorem length_pow_mul_le (n q : ℕ) (hn : 1 ≤ n) (hq : 1 ≤ q) :
    (Module.length R (R ⧸ I^(n*q))).toNat ≤
      q^d * (Module.length R (R ⧸ I^n)).toNat := by
  rw [pow_mul]
  exact length_pow_le ((I.radical_pow (Nat.ne_of_gt hn)).trans h) hq

/-- The ordinary Hilbert--Samuel limit, with the factorial in the normalization. -/
theorem length_multiplicity_inf :
    let L := fun n : ℕ => (Module.length R (R ⧸ I^n)).toNat
    Length.HasMultiplicity d L (sInf (Length.normalized d L '' Set.Ici 1)) :=
  Length.multiplicity_inf (length_pow_mono h) (length_pow_mul_le h)

/-- The same formula without a factorial, expressed directly as an infimum. -/
theorem length_ratio_inf :
    let F := fun n : ℕ => ((Module.length R (R ⧸ I^n)).toNat : ℝ) / (n : ℝ)^d
    Tendsto F atTop (𝓝 (sInf (F '' Set.Ici 1))) := by
  let L := fun n : ℕ => (Module.length R (R ⧸ I^n)).toNat
  let F := fun n : ℕ => (L n : ℝ) / (n : ℝ)^d
  let e := sInf (Length.normalized d L '' Set.Ici 1)
  have hc : 0 < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
  have ht : Tendsto F atTop (𝓝 (e / (d.factorial : ℝ))) := by
    have hu : Length.HasMultiplicity d L e := length_multiplicity_inf h
    unfold Length.HasMultiplicity at hu
    simpa only [mul_div_assoc, mul_div_cancel_left₀ _ hc.ne'] using hu.div_const (d.factorial : ℝ)
  have hb : BddBelow (F '' Set.Ici 1) := by
    refine ⟨0,?_⟩
    rintro _ ⟨n,-,rfl⟩
    unfold F
    positivity
  have he : sInf (F '' Set.Ici 1) = e / (d.factorial : ℝ) := by
    apply le_antisymm
    · apply ge_of_tendsto ht
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact csInf_le hb ⟨n,hn,rfl⟩
    · refine le_csInf (Set.nonempty_Ici.image _) ?_
      rintro _ ⟨n,hn,rfl⟩
      apply (div_le_iff₀ hc).mpr
      rw [mul_comm, show F n = _ from rfl, ← mul_div_assoc]
      change sInf (Length.normalized d L '' Set.Ici 1) ≤ Length.normalized d L n
      refine csInf_le ?_ ⟨n,hn,rfl⟩
      refine ⟨0,?_⟩
      rintro _ ⟨m,-,rfl⟩
      unfold Length.normalized
      positivity
  change Tendsto F atTop (𝓝 (sInf (F '' Set.Ici 1)))
  rw [he]
  exact ht

end Scaling

/-- The sharp length bound for an arbitrary ideal with maximal radical.
All the lengths converted to natural numbers are proved finite. -/
theorem power_series_bound {p : ℕ} {k : Type*} [Field k]
    {I : Ideal (MvPowerSeries (Fin (p+1)) k)}
    (h : I.radical = IsLocalRing.maximalIdeal (MvPowerSeries (Fin (p+1)) k)) :
    let R := MvPowerSeries (Fin (p+1)) k
    (∀ n : ℕ, Module.length R (R ⧸ I^n) ≠ ⊤) ∧
    ∃ e : ℝ, Length.HasMultiplicity (p+1)
      (fun n => (Module.length R (R ⧸ I^n)).toNat) e ∧
      Length.lengthBound (p+1) e ≤ ((Module.length R (R ⧸ I)).toNat : ℝ) := by
  obtain ⟨_,A,hA,-,hupper,hone⟩ :=
    initial_reduction (I := contract I) (Or.inr (contract_powers h))
  obtain ⟨v,hv,hbound⟩ := Newton.monomial_length hA
  let L := fun n : ℕ =>
    (Module.length (MvPowerSeries (Fin (p+1)) k)
      (MvPowerSeries (Fin (p+1)) k ⧸ I^n)).toNat
  let e := sInf (Length.normalized (p+1) L '' Set.Ici 1)
  have he : Length.HasMultiplicity (p+1) L e := length_multiplicity_inf h
  refine ⟨fun n => (contracted_length_pow h n).1,e,he,?_⟩
  unfold Length.HasMultiplicity at he hv
  have hpos : 0 ≤ e := ge_of_tendsto' he (fun _ => by positivity)
  have hle : e ≤ v := by
    apply le_of_tendsto_of_tendsto' he hv
    intro n
    have hn : L n ≤ Newton.colengthSeq A n :=
      (contracted_length_pow h n).2.trans (hupper n)
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) (Nat.cast_nonneg _)) (by positivity)
  rw [hone,← contracted_length h] at hbound
  exact (Length.lengthBound_mono _ hpos hle).trans hbound

end Orthant.Initial

#print axioms Orthant.Initial.length_pow_mono
#print axioms Orthant.Initial.length_pow_le
#print axioms Orthant.Initial.length_pow_mul_le
#print axioms Orthant.Initial.length_multiplicity_inf
#print axioms Orthant.Initial.length_ratio_inf
#print axioms Orthant.Initial.power_series_bound
