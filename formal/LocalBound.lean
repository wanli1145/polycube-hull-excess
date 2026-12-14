import LocalLimits
import HilbertFiltration

/-!
# Multiplicity and colength in Noetherian local rings

The main statement spells out all limits, finiteness assertions, and
products. The first product is the normalized bound (15). The second
is a reading of Question 1.1 of Huneke, Smirnov and Validashti,
arXiv:1711.06951v2. Both concern ordinary Hilbert–Samuel multiplicities.
-/
open IsLocalRing Filter
open scoped Topology
noncomputable section
namespace Orthant.Local

variable {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
  {d : ℕ} {I : Ideal R}

/-- No polynomial or asymptotic hypothesis is needed. -/
theorem hilbert_samuel (hd : ringKrullDim R = d) (h : I.radical = maximalIdeal R) :
    ∃ e : ℝ, 0 < e ∧ Length.HasMultiplicity d (counts I) e :=
  growth_limit hd h (Hilbert.eventual_length h)

/-- The normalized inequality and the ordinary rising-factorial bound. -/
theorem hsv_explicit (hd : ringKrullDim R = d) (hdim : 0 < d)
    (hI : I.radical = maximalIdeal R) :
    (∀ n : ℕ, Module.length R (R ⧸ I^n) ≠ ⊤ ∧
      Module.length R (R ⧸ (maximalIdeal R)^n) ≠ ⊤) ∧
    ∃ e r : ℝ, 0 < e ∧ 1 ≤ r ∧
      Tendsto (fun n : ℕ => (d.factorial:ℝ) * ((Module.length R (R ⧸ I^n)).toNat:ℝ)
        / (n:ℝ)^d) atTop (𝓝 e) ∧
      Tendsto (fun n : ℕ => (d.factorial:ℝ) *
        ((Module.length R (R ⧸ (maximalIdeal R)^n)).toNat:ℝ) / (n:ℝ)^d) atTop (𝓝 r) ∧
      (∏ i ∈ Finset.range d, ((e / r) ^ (d:ℝ)⁻¹ + (i:ℝ))) ≤
        (d.factorial:ℝ) * ((Module.length R (R ⧸ I)).toNat:ℝ) ∧
      (∏ i ∈ Finset.range d, (e ^ (d:ℝ)⁻¹ + (i:ℝ))) ≤
        (d.factorial:ℝ) * ((Module.length R (R ⧸ I)).toNat:ℝ) * r := by
  have hM : (maximalIdeal R).radical = maximalIdeal R := Ideal.IsPrime.radical inferInstance
  refine ⟨fun n => ⟨Growth.primary_finite hI n, Growth.primary_finite hM n⟩,?_⟩
  obtain ⟨e,he0,he⟩ := hilbert_samuel hd hI
  obtain ⟨r,hr0,hr⟩ := hilbert_samuel hd hM
  cases d with
  | zero => omega
  | succ p =>
    obtain ⟨hr1,hnorm,hprod⟩ := local_transfer hI he hr hr0
    refine ⟨e,r,he0,hr1,he,hr,?_,hprod⟩
    rw [mul_comm]
    exact (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos (p+1)))).mp hnorm

end Orthant.Local
#print axioms Orthant.Local.hilbert_samuel
#print axioms Orthant.Local.hsv_explicit
