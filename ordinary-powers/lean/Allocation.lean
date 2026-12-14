import Ordinary

/-! A stronger intermediate estimate. For each residue vector, choose any
permutation of slots independently at every coordinate. The resulting
positive weight on a column depends only on its zero set. -/
open Finset Corner Orthant.Newton Orthant.Series
open scoped Classical
noncomputable section
namespace Ordinary
variable {s p m : ℕ} {A : Fin s → Fin (p+1) → ℕ}

abbrev Residues (p m : ℕ) := Fin p → Fin m
abbrev Plan (p m : ℕ) := Residues p m → Fin p → Equiv.Perm (Fin m)

def res (hm : 0 < m) (u : Base p) : Residues p m :=
  fun i => ⟨u i % m, Nat.mod_lt _ hm⟩

def bump (P : Plan p m) (r : Residues p m) (b : Fin m) : Base p :=
  fun i => if (P r i b).val < (r i).val then 1 else 0

def takeSlot (hm : 0 < m) (P : Plan p m) (u : Base p) (b : Fin m) : Base p :=
  fun i => u i / m + bump P (res hm u) b i

theorem count_lt (r : Fin m) :
    (∑ b : Fin m, if b.val < r.val then (1:ℕ) else 0) = r.val := by
  rw [Fin.sum_univ_eq_sum_range (fun t => if t < r.val then (1:ℕ) else 0) m,
      ← sum_filter]
  have e : (range m).filter (fun t => t < r.val) = range r.val := by
    ext i
    simp only [mem_filter, mem_range]
    have := r.isLt
    omega
  rw [e]
  simp

theorem bumps_sum (P : Plan p m) (r : Residues p m) (i : Fin p) :
    ∑ b, bump P r b i = (r i).val := by
  exact (Equiv.sum_comp (P r i) (fun b : Fin m => if b.val < (r i).val then (1:ℕ) else 0)).trans
    (count_lt (r i))

theorem takeSlot_sum (hm : 0 < m) (P : Plan p m) (u : Base p) :
    ∑ b, takeSlot hm P u b = u := by
  funext i
  change ((∑ b : Fin m, takeSlot hm P u b) : Fin p → ℕ) i = u i
  rw [Finset.sum_apply]
  unfold takeSlot
  rw [sum_add_distrib, bumps_sum, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  exact Nat.div_add_mod (u i) m

theorem pair_inj (hm : 0 < m) (P : Plan p m) (b : Fin m) :
    Function.Injective (fun u => (takeSlot hm P u b, res hm u)) := by
  intro u v huv
  have h : takeSlot hm P u b = takeSlot hm P v b := congrArg Prod.fst huv
  have hr : res hm u = res hm v := congrArg Prod.snd huv
  funext i
  have hh := congrFun h i
  unfold takeSlot at hh
  rw [hr] at hh
  have hd := Nat.add_right_cancel hh
  have hrem : u i % m = v i % m := congrArg Fin.val (congrFun hr i)
  exact (Nat.div_add_mod (u i) m).symm.trans (by rw [hd,hrem,Nat.div_add_mod])

def wt (P : Plan p m) (z : Base p) : ℕ :=
  ∑ b, ∑ r, if bump P r b ≤ z then 1 else 0

theorem zeros_only (P : Plan p m) {z w : Base p}
    (hz : ∀ i, z i = 0 ↔ w i = 0) : wt P z = wt P w := by
  refine sum_congr rfl (fun b _ => sum_congr rfl (fun r _ => ?_))
  have H : bump P r b ≤ z ↔ bump P r b ≤ w := by
    change (∀ i, bump P r b i ≤ z i) ↔ ∀ i, bump P r b i ≤ w i
    refine forall_congr' (fun i => ?_)
    have := hz i
    unfold bump
    split <;> omega
  simp only [H]

theorem regroup (hm : 0 < m) (P : Plan p m) (g : Base p → ℕ)
    (U V : Finset (Base p)) (hv : ∀ z ∉ V, g z = 0) :
    ∑ u ∈ U, ∑ b, g (takeSlot hm P u b) ≤ ∑ z ∈ V, wt P z * g z := by
  simp only [wt, sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm, sum_comm (s := V)]
  refine sum_le_sum fun b _ => ?_
  let f := fun u => (takeSlot hm P u b, res hm u)
  let C := fun x : Base p × Residues p m => if bump P x.2 b ≤ x.1 then g x.1 else 0
  have he (u) : C (f u) = g (takeSlot hm P u b) := by
    have hb : bump P (res hm u) b ≤ takeSlot hm P u b :=
      fun i => Nat.le_add_left _ _
    exact ite_eq_left hb
  calc
    _ = ∑ a ∈ U.image f, C a := by
      rw [sum_image (pair_inj hm P b).injOn]
      exact sum_congr rfl fun u _ => (he u).symm
    _ ≤ ∑ a ∈ V ×ˢ (univ : Finset (Residues p m)), C a := by
      refine sum_le_sum_of_ne_zero (fun x _ hx => mem_product.mpr ⟨?_, mem_univ _⟩)
      by_contra h
      simp [C,hv x.1 h] at hx
    _ = _ := by rw [sum_product]

theorem weight_bound (K : Type*) [Field K] (hm : 0 < m) (h : PurePowers A)
    (P : Plan p m) (V : Finset (Base p)) (hv : ∀ z ∉ V, ht h z = 0) :
    (Module.length (MvPowerSeries (Fin (p+1)) K)
      (MvPowerSeries (Fin (p+1)) K ⧸ (familyIdeal K A)^m)).toNat ≤
      ∑ z ∈ V, wt P z * ht h z := by
  obtain ⟨U,hu⟩ := truncation_exists hm h
  refine le_trans ?_ (regroup hm P (ht h) U V hv)
  rw [pow_length_nat K h]
  let F := fun u => ∑ b, ht h (takeSlot hm P u b)
  let M := U.sigma (fun u => range (F u))
  let f : (Fin (p+1) → ℕ) → (Σ _ : Base p, ℕ) := fun z => ⟨tailVec z, z 0⟩
  have hc : (M : Set (Σ _ : Base p, ℕ)).ncard = ∑ u ∈ U, F u := by
    rw [Set.ncard_coe_finset]
    simp [M, card_sigma]
  change colengthSeq A m ≤ ∑ u ∈ U, F u
  rw [← hc]
  refine Set.ncard_le_ncard_of_injOn f (fun z hz => ?_) ?_ (Finset.finite_toSet _)
  · refine mem_sigma.mpr ⟨hu z hz, mem_range.mpr ?_⟩
    have H := product_hit h (takeSlot hm P (tailVec z))
    rw [takeSlot_sum] at H
    refine lt_of_not_ge (fun hge => hz (exponents_upper A m ?_ H))
    intro j
    cases j using Fin.cases with
    | zero => exact hge
    | succ i => exact le_rfl
  · intro x _ y _ he
    have hx : tailVec x = tailVec y := congrArg Sigma.fst he
    have h0 : x 0 = y 0 := congrArg (fun w : (Σ _ : Base p, ℕ) => w.2) he
    funext i
    cases i using Fin.cases with
    | zero => exact h0
    | succ j => exact congrFun hx j

theorem finite_ht (h : PurePowers A) : (Function.support (ht h)).Finite := by
  apply Set.Finite.subset ((steps_finite (cofinal_box h) (exponents_upper A 1)).preimage
    Finsupp.equivFunOnFinite.symm.injective.injOn)
  intro x hx
  exact Nat.cast_ne_zero.mpr hx

#print axioms finite_ht
#print axioms zeros_only
#print axioms weight_bound
end Ordinary
