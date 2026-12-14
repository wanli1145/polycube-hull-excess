import SeriesPower
import SeriesPrimary
import Projections

/-!
# Alternating projections in a power series ring

The only assumptions are a field, an arbitrary family E of exponents in
p+1 variables, and the maximal-ideal radical of its monomial ideal.
We construct the Hilbert--Samuel limit of actual quotient lengths and
prove two bounds on the same limit. All lengths converted to naturals
are proved finite. The sum in ma_smirnov_explicit is indexed by the
variables killed, never including the distinguished height variable.
-/
open Finset Filter Topology
noncomputable section
namespace Orthant.Series
variable {k : Type*} [Field k] {p : ℕ} {E : Set (Fin (p+1) →₀ ℕ)}

def FiniteLengths (I : Ideal (PS k (p+1))) : Prop :=
  (∀ n : ℕ, Module.length (PS k (p+1)) (PS k (p+1) ⧸ I^n) ≠ ⊤) ∧
  ∀ S : Finset (Fin p),
    Module.length (PS k (p+1)) (PS k (p+1) ⧸ (I ⊔ removedVars k S)) ≠ ⊤

theorem main_bounds
    (h : (monomialIdeal k E).radical = IsLocalRing.maximalIdeal (PS k (p+1))) :
    let I := monomialIdeal k E
    FiniteLengths I ∧ ∃ e : ℝ, Length.HasMultiplicity (p+1) (fun n => qLength (I^n)) e ∧
      e ≤ projectionSum I ∧ Length.lengthBound (p+1) e ≤ (qLength I : ℝ) := by
  obtain ⟨s,A,hA,heq⟩ := exists_purePowers h
  change monomialIdeal k E = familyIdeal k A at heq
  rw [heq]
  constructor
  · constructor
    · intro n
      rw [pow_length k hA n]
      exact ENat.natCast_ne_top _
    · intro S
      unfold familyIdeal
      rw [projected_length k hA S]
      exact ENat.natCast_ne_top _
  · obtain ⟨e,hlim,hbound⟩ := Newton.alternating_bound hA
    have hseq : (fun n : ℕ => qLength ((familyIdeal k A)^n)) = Newton.colengthSeq A :=
      funext (pow_length_nat k hA)
    have hone := congrFun hseq 1
    simp only [pow_one] at hone
    refine ⟨e, hseq.symm ▸ hlim, ?_, ?_⟩
    · unfold projectionSum familyIdeal
      rw [projected_eq k hA]
      exact hbound
    · obtain ⟨e',hlim',hb⟩ := Newton.monomial_length hA
      have he : e = e' := tendsto_nhds_unique hlim hlim'
      rw [he,hone]
      exact hb

/-- The ideal of the variables killed by J. The index i.succ runs from 1 to p. -/
def kill (k : Type*) [Field k] (J : Finset (Fin p)) : Ideal (PS k (p+1)) :=
  Ideal.span ((fun i : Fin p => (MvPowerSeries.X i.succ : PS k (p+1))) '' (J : Set (Fin p)))

lemma variables_compl (k : Type*) [Field k] (J : Finset (Fin p)) :
    removedVars k Jᶜ = kill k J := by
  have h : {i | i ∉ Jᶜ} = (J : Set (Fin p)) := by ext; simp
  rw [removedVars,h,kill]

lemma complement_mean (I : Ideal (PS k (p+1))) {j : ℕ} (hj : j ≤ p) :
    Stirling.mean univ (p-j) (projected I) =
      (∑ J ∈ (univ : Finset (Fin p)).powersetCard j,
        (qLength (I ⊔ kill k J) : ℝ)) / (p.choose j : ℝ) := by
  rw [Stirling.mean,card_univ,Fintype.card_fin,Nat.choose_symm hj]
  congr 1
  symm
  refine sum_bij' (fun J _ => Jᶜ) (fun S _ => Sᶜ) ?_ ?_
    (fun _ _ => compl_compl _) (fun _ _ => compl_compl _) ?_
  · intro J hJ
    rw [mem_powersetCard] at hJ ⊢
    exact ⟨subset_univ _,by simp [card_compl,hJ.2]⟩
  · intro S hS
    rw [mem_powersetCard] at hS ⊢
    exact ⟨subset_univ _,by simp [card_compl,hS.2,Nat.sub_sub_self hj]⟩
  · intro J _
    rw [projected,variables_compl]

/-- The limit is the ordinary Hilbert--Samuel multiplicity. All powers
and the projected quotients appearing here use the actual power series
ring and Module.length. This statement includes p = 0. -/
theorem ma_smirnov_explicit
    (h : (monomialIdeal k E).radical = IsLocalRing.maximalIdeal (PS k (p+1))) :
    let I := monomialIdeal k E
    FiniteLengths I ∧
    ∃ e : ℝ, Tendsto (fun n : ℕ => ((p+1).factorial : ℝ) *
      ((Module.length (PS k (p+1)) (PS k (p+1) ⧸ I^n)).toNat : ℝ) / (n:ℝ)^(p+1))
      atTop (𝓝 e) ∧
    e ≤ ∑ j ∈ range (p+1), (-1:ℝ)^j * ((p+1-j).factorial : ℝ) *
      (Nat.stirlingSecond (p+1) (p+1-j) : ℝ) *
      ((∑ J ∈ (univ : Finset (Fin p)).powersetCard j,
        ((Module.length (PS k (p+1)) (PS k (p+1) ⧸ (I ⊔ kill k J))).toNat : ℝ)) /
        (p.choose j : ℝ)) := by
  obtain ⟨hf,e,he,hb,_⟩ := main_bounds h
  refine ⟨hf,e,he,hb.trans_eq ?_⟩
  apply sum_congr rfl
  intro j hj
  rw [complement_mean _ (Nat.le_of_lt_succ (mem_range.mp hj))]
  rfl

end Orthant.Series
#print axioms Orthant.Series.main_bounds
#print axioms Orthant.Series.complement_mean
#print axioms Orthant.Series.ma_smirnov_explicit
