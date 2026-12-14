import SeriesPower

/-! Finite powers, before collecting the weights on coordinate faces.
A is a generating family of ordinary monomials. We allow an arbitrary
starting position for every block, so the cyclic order is a special case. -/
open scoped Classical
open Finset Corner Orthant.Newton Orthant.Series
noncomputable section
namespace Ordinary
variable {s p m : ℕ} {A : Fin s → Fin (p+1) → ℕ}

abbrev Base (p : ℕ) := Fin p → ℕ

def ht (h : PurePowers A) (v : Base p) : ℕ :=
  steps (cofinal_box h) (Finsupp.equivFunOnFinite.symm v)

def pack (v : Base p) (t : ℕ) : Fin (p+1) → ℕ := Fin.cons t v

theorem hit (h : PurePowers A) (v : Base p) :
    pack v (ht h v) ∈ powerExponents A 1 := by
  have he : pack v (ht h v) = column (Finsupp.equivFunOnFinite.symm v) (ht h v) := by
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ i => simp [pack]
  rw [he]
  exact Nat.find_spec (first_hit (cofinal_box h) _)

theorem product_hit (h : PurePowers A) (v : Fin m → Base p) :
    pack (∑ b, v b) (∑ b, ht h (v b)) ∈ powerExponents A m := by
  have hc (b : Fin m) : ∃ c : Fin s → ℕ, (∑ i, c i) = 1 ∧
      ∀ j, ∑ i, c i * A i j ≤ pack (v b) (ht h (v b)) j := hit h (v b)
  choose c hsum hle using hc
  refine ⟨fun i => ∑ b, c b i, ?_, fun j => ?_⟩
  · rw [sum_comm]
    simp [hsum]
  · simp only [sum_mul]
    rw [sum_comm]
    have H := Finset.sum_le_sum (s := univ) (fun b _ => hle b j)
    refine H.trans_eq ?_
    cases j using Fin.cases with
    | zero => rfl
    | succ i => simp [pack]

/-- slot b receives the positions congruent to b modulo m. -/
def slot (hm : 0 < m) (start u : Base p) (b : Fin m) : Base p :=
  fun i => ∑ t ∈ range (u i), if (⟨(start i + t) % m, Nat.mod_lt _ hm⟩ : Fin m) = b then 1 else 0

theorem slot_total (hm : 0 < m) (start u : Base p) :
    ∑ b, slot hm start u b = u := by
  funext i
  change ((∑ b : Fin m, slot hm start u b) : Fin p → ℕ) i = u i
  rw [Finset.sum_apply]
  unfold slot
  rw [sum_comm]
  simp

def cycleStart (u : Base p) (i : Fin p) : ℕ := ∑ j ∈ univ.filter (· < i), u j

def cost (hm : 0 < m) (h : PurePowers A) (u : Base p) : ℕ :=
  ∑ b : Fin m, ht h (slot hm (cycleStart u) u b)

theorem cost_hit (hm : 0 < m) (h : PurePowers A) (u : Base p) :
    pack u (cost hm h u) ∈ powerExponents A m := by
  have H := product_hit h (slot hm (cycleStart u) u)
  rw [slot_total] at H
  exact H

def tailVec (z : Fin (p+1) → ℕ) : Base p := fun i => z i.succ

theorem missing_below (hm : 0 < m) (h : PurePowers A) (z : Fin (p+1) → ℕ)
    (hz : z ∉ powerExponents A m) : z 0 < cost hm h (tailVec z) := by
  refine lt_of_not_ge fun hge => hz (exponents_upper A m ?_ (cost_hit hm h (tailVec z)))
  intro j
  cases j using Fin.cases with
  | zero => exact hge
  | succ i => exact le_rfl

/-- For any finite truncation containing the projections of all standard
monomials the sum dominates the actual composition length of R / I^m. -/
theorem finite_cyclic_bound (K : Type*) [Field K] (hm : 0 < m) (h : PurePowers A)
    (U : Finset (Base p)) (hu : ∀ z ∉ powerExponents A m, tailVec z ∈ U) :
    (Module.length (MvPowerSeries (Fin (p+1)) K)
      (MvPowerSeries (Fin (p+1)) K ⧸ (familyIdeal K A)^m)).toNat ≤
      ∑ u ∈ U, cost hm h u := by
  rw [pow_length_nat K h]
  let M := U.sigma (fun u => range (cost hm h u))
  let f : (Fin (p+1) → ℕ) → (Σ _ : Base p, ℕ) := fun z => ⟨tailVec z, z 0⟩
  have hc : (M : Set (Σ _ : Base p, ℕ)).ncard = ∑ u ∈ U, cost hm h u := by
    rw [Set.ncard_coe_finset]
    simp [M, card_sigma]
  rw [← hc]
  refine Set.ncard_le_ncard_of_injOn f (fun z hz => ?_) ?_ (Finset.finite_toSet _)
  · exact mem_sigma.mpr ⟨hu z hz, mem_range.mpr (missing_below hm h z hz)⟩
  · intro x _ y _ he
    have hx : tailVec x = tailVec y := congrArg Sigma.fst he
    have h0 : x 0 = y 0 := congrArg (fun w : (Σ _ : Base p, ℕ) => w.2) he
    funext i
    cases i using Fin.cases with
    | zero => exact h0
    | succ j => exact congrFun hx j

theorem truncation_exists (hm : 0 < m) (h : PurePowers A) :
    ∃ U : Finset (Base p), ∀ z ∉ powerExponents A m, tailVec z ∈ U := by
  have hf : (powerExponents A m)ᶜ.Finite :=
    (sites_finite A (polyhedron_bounded h) (n := m+s) (by omega)).subset
      (sites_sandwich A hm).2
  refine ⟨(hf.image tailVec).toFinset, fun z hz => ?_⟩
  rw [Set.Finite.mem_toFinset]
  exact ⟨z, hz, rfl⟩

#print axioms finite_cyclic_bound
#print axioms truncation_exists
end Ordinary
