import Hinges
import PairBridge

/-! Equality for an ordered plan means that every column cost is optimal. -/
open Finset Corner Orthant.Newton Orthant.Series
open scoped Classical
noncomputable section
namespace Ordinary
variable {s p m : ℕ} {A : Fin s → Fin (p+1) → ℕ}

def bill (hm : 0 < m) (h : PurePowers A) (P : Plan p m) (u : Base p) : ℕ :=
  ∑ b, ht h (takeSlot hm P u b)

theorem bill_finite (hm : 0 < m) (h : PurePowers A) (P : Plan p m) :
    (Function.support (bill hm h P)).Finite := by
  have he (b : Fin m) :
      {u | ht h (takeSlot hm P u b) ≠ 0}.Finite := by
    have hf := ((finite_ht h).prod (Set.finite_univ : (Set.univ : Set (Residues p m)).Finite))
    exact (hf.preimage (pair_inj hm P b).injOn).subset fun u hu => ⟨hu,Set.mem_univ _⟩
  refine (Set.finite_iUnion he).subset (fun u hu => ?_)
  obtain ⟨b,_,hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := univ)
    (f := fun b => ht h (takeSlot hm P u b)) hu
  exact Set.mem_iUnion.mpr ⟨b,hb⟩

def underBill (hm : 0 < m) (h : PurePowers A) (P : Plan p m) :
    Set (Fin (p+1) → ℕ) := {z | z 0 < bill hm h P (tailVec z)}

theorem tail_pack (v : Base p) (t : ℕ) : tailVec (pack v t) = v := by
  funext i
  simp [tailVec,pack]

theorem zero_pack (v : Base p) (t : ℕ) : pack v t 0 = t := by simp [pack]

theorem under_card (hm : 0 < m) (h : PurePowers A) (P : Plan p m)
    (V : Finset (Base p)) (hv : ∀ z ∉ V, ht h z = 0) :
    (underBill hm h P).Finite ∧
    (underBill hm h P).ncard = ∑ z ∈ V, wt P z * ht h z := by
  let U := (bill_finite hm h P).toFinset
  have hu (u : Base p) (hnot : u ∉ U) : bill hm h P u = 0 := by
    by_contra hne
    exact hnot (by simp [U, Function.mem_support, hne])
  let M := U.sigma (fun u => range (bill hm h P u))
  let f := fun z : Fin (p+1) → ℕ => (⟨tailVec z, z 0⟩ : Σ _ : Base p, ℕ)
  have hi : Function.Injective f := by
    intro x y he
    have hx : tailVec x = tailVec y := congrArg Sigma.fst he
    have h0 : x 0 = y 0 := congrArg (fun w : (Σ _ : Base p, ℕ) => w.2) he
    funext i
    cases i using Fin.cases with
    | zero => exact h0
    | succ j => exact congrFun hx j
  have hsub : ∀ z ∈ underBill hm h P, f z ∈ M := by
    intro z hz
    change z 0 < bill hm h P (tailVec z) at hz
    refine mem_sigma.mpr ⟨?_,mem_range.mpr hz⟩
    by_contra hnot
    have he := hu (tailVec z) hnot
    omega
  have he : f '' underBill hm h P = (M : Set (Σ _ : Base p, ℕ)) := by
    refine Set.Subset.antisymm (Set.image_subset_iff.mpr hsub) ?_
    rintro ⟨u,t⟩ hx
    have hle := mem_range.mp (mem_sigma.mp hx).2
    exact ⟨pack u t, by simpa only [underBill,Set.mem_ofPred_eq,tail_pack,zero_pack] using hle, by simp [f,tail_pack,zero_pack]⟩
  constructor
  · exact (M.finite_toSet.preimage hi.injOn).subset hsub
  · rw [← Set.ncard_image_of_injective _ hi, he, Set.ncard_coe_finset, card_sigma]
    simp only [card_range]
    exact mass_eq hm P (ht h) U V (fun u hnu b => by
      have e := hu u hnu
      exact Nat.eq_zero_of_le_zero
        ((single_le_sum (f := fun j => ht h (takeSlot hm P u j))
          (fun _ _ => Nat.zero_le _) (mem_univ b)).trans_eq e)) hv

theorem under_subset (hm : 0 < m) (h : PurePowers A) (P : Plan p m) :
    (powerExponents A m)ᶜ ⊆ underBill hm h P := by
  intro z hz
  have H := product_hit h (takeSlot hm P (tailVec z))
  rw [takeSlot_sum] at H
  change z 0 < bill hm h P (tailVec z)
  refine lt_of_not_ge (fun hge => hz (exponents_upper A m ?_ H))
  intro j
  cases j using Fin.cases with
  | zero => exact hge
  | succ i => exact le_rfl

theorem rigidity_of_ordered (hm : 2 ≤ m) (h : PurePowers A) (P : Plan p m)
    (he : colengthSeq A m = (underBill (by omega) h P).ncard)
    (hf : (underBill (by omega) h P).Finite) : Exchange.ConvexProfile (ht h) := by
  have heq := Set.eq_of_subset_of_ncard_le (under_subset (by omega) h P) he.ge hf
  apply pair_bridge hm P (ht h) (finite_ht h)
  intro u y hy
  have hit' := product_hit h y
  rw [hy] at hit'
  by_contra! hh
  have hx : pack u (∑ b, ht h (y b)) ∈ underBill (by omega) h P := by
    simpa only [underBill, Set.mem_ofPred_eq, tail_pack, zero_pack, bill] using hh
  rw [← heq] at hx
  exact hx hit'

theorem plan_balanced (hm : 0 < m) (P : Plan p m) (hp : EvenPlan P) (u : Base p) :
    Exchange.Balanced (takeSlot hm P u) := by
  let t := ∑ i, u i
  refine ⟨t/m, fun b => ?_⟩
  rw [Exchange.degree, degree_slot hm P hp]
  have h1 : t/m ≤ (b.val + t)/m := Nat.div_le_div_right (Nat.le_add_left _ _)
  have h2 : (b.val+t)/m ≤ t/m+1 := by
    have hh : (b.val+t)/m ≤ (t+m*1)/m :=
      Nat.div_le_div_right (by have := b.isLt; omega)
    rw [Nat.add_mul_div_left _ _ hm] at hh
    exact hh
  change (b.val+t)/m = t/m ∨ (b.val+t)/m = t/m+1
  omega

#print axioms under_card
#print axioms rigidity_of_ordered
#print axioms plan_balanced
end Ordinary
