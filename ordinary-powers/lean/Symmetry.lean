import Allocation

/-! Averaging over coordinate orders. Relabeling a plan preserves the
balanced slot totals. The averaged coefficient only remembers how many
coordinates are zero. -/
open Finset
noncomputable section
namespace Ordinary
variable {p m : ℕ}

def reindex (σ : Equiv.Perm (Fin p)) : Equiv.Perm (Residues p m) where
  toFun r := fun i => r (σ i)
  invFun r := fun i => r (σ.symm i)
  left_inv r := by funext i; simp
  right_inv r := by funext i; simp

def relabel (P : Plan p m) (σ : Equiv.Perm (Fin p)) : Plan p m :=
  fun r i => P (reindex σ r) (σ.symm i)

theorem relabel_bump (P : Plan p m) (σ : Equiv.Perm (Fin p)) (r : Residues p m)
    (b : Fin m) (i : Fin p) :
    bump (relabel P σ) r b (σ i) = bump P (reindex σ r) b i := by
  simp [bump, relabel, reindex]

theorem RelabelBalanced (P : Plan p m) (σ : Equiv.Perm (Fin p))
    (h : ∀ r b, (∑ i, bump P r b i) = (b.val + ∑ i, (r i).val) / m) :
    ∀ r b, (∑ i, bump (relabel P σ) r b i) = (b.val + ∑ i, (r i).val) / m := by
  intro r b
  rw [← Equiv.sum_comp σ (bump (relabel P σ) r b)]
  simp only [relabel_bump]
  rw [h, ← Equiv.sum_comp σ (fun i => (r i).val)]
  rfl

theorem relabel_wt (P : Plan p m) (σ : Equiv.Perm (Fin p)) (z : Base p) :
    wt (relabel P σ) z = wt P (z ∘ σ) := by
  unfold wt
  refine sum_congr rfl (fun b _ => Fintype.sum_equiv (reindex σ) _ _ ?_)
  intro r
  have h : bump (relabel P σ) r b ≤ z ↔ bump P (reindex σ r) b ≤ z ∘ σ := by
    constructor
    · intro h i
      rw [← relabel_bump]
      exact h (σ i)
    · intro h j
      obtain ⟨i, rfl⟩ := σ.surjective j
      rw [relabel_bump]
      exact h i
  simp only [h]

def numZeros (z : Base p) : ℕ := p - (univ.filter (fun i => z i ≠ 0)).card

theorem perm_zeros {z y : Base p} (h : numZeros z = numZeros y) :
    ∃ τ : Equiv.Perm (Fin p), ∀ i, z i = 0 ↔ y (τ i) = 0 := by
  let S := univ.filter (fun i => z i ≠ 0)
  let T := univ.filter (fun i => y i ≠ 0)
  have hs : S.card ≤ p := by simpa using S.card_le_univ
  have ht : T.card ≤ p := by simpa using T.card_le_univ
  change p - S.card = p - T.card at h
  have hst : S.card = T.card := by omega
  let e : {i // i ∈ S} ≃ {i // i ∈ T} :=
    Fintype.equivOfCardEq (by simpa using hst)
  refine ⟨e.extendSubtype, fun i => ?_⟩
  have hh : i ∈ S ↔ e.extendSubtype i ∈ T :=
    ⟨e.extendSubtype_mem i, fun hi => by_contra (fun hn => e.extendSubtype_not_mem i hn hi)⟩
  simpa [S, T] using not_congr hh

theorem sym_weight_eq (P : Plan p m) {z y : Base p} (h : numZeros z = numZeros y) :
    (∑ σ : Equiv.Perm (Fin p), (wt (relabel P σ) z : ℝ)) =
    (∑ σ : Equiv.Perm (Fin p), (wt (relabel P σ) y : ℝ)) := by
  obtain ⟨τ, hτ⟩ := perm_zeros h
  refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ (fun σ => ?_)
  rw [relabel_wt, relabel_wt, zeros_only P (z := z ∘ σ) (w := y ∘ (Equiv.mulLeft τ σ))
    (fun i => hτ (σ i))]

theorem sym_weight (P : Plan p m) :
    ∃ w : ℕ → ℝ, ∀ z : Base p, (∑ σ : Equiv.Perm (Fin p), (wt (relabel P σ) z : ℝ)) =
      (Fintype.card (Equiv.Perm (Fin p)) : ℝ) * w (p - (univ.filter (fun i => z i ≠ 0)).card) := by
  let N := (Fintype.card (Equiv.Perm (Fin p)) : ℝ)
  have hn : N ≠ 0 := by unfold N; positivity
  let W (z : Base p) := ∑ σ : Equiv.Perm (Fin p), (wt (relabel P σ) z : ℝ)
  have hh (k : ℕ) : ∃ a : ℝ, ∀ z : Base p, numZeros z = k → W z = N * a := by
    by_cases h : ∃ y : Base p, numZeros y = k
    · obtain ⟨y, hy⟩ := h
      refine ⟨W y / N, fun z hz => ?_⟩
      rw [mul_div_cancel₀ _ hn]
      exact sym_weight_eq P (hz.trans hy.symm)
    · exact ⟨0, fun z hz => (h ⟨z, hz⟩).elim⟩
  choose w hw using hh
  exact ⟨w, fun z => hw _ z rfl⟩

#print axioms RelabelBalanced
#print axioms sym_weight
end Ordinary
