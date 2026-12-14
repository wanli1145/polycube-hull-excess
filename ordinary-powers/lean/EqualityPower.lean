import ExactCost
import Decompose
import FinitePowers

/-! Equality at one power greater than one detects the entire height profile. -/
open Finset Corner Orthant.Newton Orthant.Series Orthant.Calibration
open scoped Classical
noncomputable section
namespace Ordinary
variable {s p m : ℕ} {A : Fin s → Fin (p+1) → ℕ}

theorem under_fin (hm : 0 < m) (h : PurePowers A) (P : Plan p m) :
    (underBill hm h P).Finite :=
  (under_card hm h P (finite_ht h).toFinset (fun z hz => by
    by_contra hn
    exact hz (by simp [Function.mem_support, hn]))).1

theorem exact_under (hm : 0 < m) (h : PurePowers A) (P : Plan p m)
    (hp : EvenPlan P) (hc : Exchange.ConvexProfile (ht h)) :
    underBill hm h P = (powerExponents A m)ᶜ := by
  refine Set.Subset.antisymm ?_ (under_subset hm h P)
  intro z hz hx
  have he : pack (tailVec z) (z 0) = z := by
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ i => simp [pack,tailVec]
  obtain ⟨y,hy,hle⟩ := decompose_hit hm h (tailVec z) (z 0) (by rwa [he])
  have ho := Exchange.balanced_optimal hc (takeSlot hm P (tailVec z)) y
    (plan_balanced hm P hp _) ((takeSlot_sum hm P _).trans hy.symm)
  change z 0 < bill hm h P (tailVec z) at hz
  exact (not_le_of_gt hz) (ho.trans hle)

theorem sum_card (K : Type*) [Field K] (hm : 0 < m) (h : PurePowers A)
    (P : Orders p → Plan p m) (w : ℕ → ℝ) (hw : Agrees P w)
    (hc : ∀ N, 1 ≤ N → N ≤ p+1 → ∀ σ,
      (∑ z ∈ simplex univ N, (wt (P σ) (vec z) : ℝ) * height N z) =
        hingeCount (m*N) p) :
    (∑ σ, ((underBill hm h (P σ)).ncard : ℝ)) =
      (Fintype.card (Orders p) : ℝ) *
      projection m univ (projected (familyIdeal K A)) := by
  have hp : 0 < (Fintype.card (Orders p) : ℝ) := by positivity
  have htest : ∀ N, 1 ≤ N → N ≤ (univ : Finset (Fin p)).card+1 →
      weighted univ w (simplex (univ : Finset (Fin p)) N)
          Finsupp.support (height N) = hingeCount (m*N) (univ : Finset (Fin p)).card := by
    intro N hN hN'
    rw [card_univ, Fintype.card_fin] at hN' ⊢
    apply mul_left_cancel₀ hp.ne'
    rw [← average_identity P w hw, sum_congr rfl (fun σ _ => hc N hN hN' σ),
        sum_const, card_univ, nsmul_eq_mul]
  let V := (steps_finite (cofinal_box h) (exponents_upper A 1)).toFinset
  let g := fun z : Word p => (steps (cofinal_box h) z : ℝ)
  have hv (z : Word p) (hz : z ∉ V) : steps (cofinal_box h) z = 0 := by
    by_contra hn
    exact hz (by simp [V, Function.mem_support, hn])
  have htab : table V Finsupp.support g = projected (familyIdeal K A) := by
    funext S
    rw [familyIdeal, projected_eq K h]
    exact steps_table (cofinal_box h) (exponents_upper A 1) hv S
  rw [← htab, ← weighted_projection htest V Finsupp.support g (fun _ _ => subset_univ _)]
  rw [← average_identity P w hw]
  have hx (z : Base p) (hz : z ∉ V.image vec) : ht h z = 0 := by
    apply hv
    intro hm'
    exact hz (mem_image.mpr ⟨_, hm', Finsupp.equivFunOnFinite.apply_symm_apply z⟩)
  refine sum_congr rfl fun σ _ => ?_
  have he := (under_card hm h (P σ) (V.image vec) hx).2
  rw [sum_image vec_inj.injOn] at he
  have ht' (z : Word p) : ht h (vec z) = steps (cofinal_box h) z := by
    simp [ht, vec]
  simpa only [g, Nat.cast_sum, Nat.cast_mul, ht'] using congrArg (fun n : ℕ => (n : ℝ)) he

theorem equality_family (K : Type*) [Field K] (hm : 2 ≤ m) (h : PurePowers A) :
    ((qLength ((familyIdeal K A)^m) : ℝ) =
      projection m univ (projected (familyIdeal K A))) ↔ Exchange.ConvexProfile (ht h) := by
  have hm' : 0 < m := by omega
  let P : Plan p m := cyclePlan hm'
  have hp (σ : Orders p) : EvenPlan (relabel P σ) :=
    RelabelBalanced P σ (cyclePlan_balanced hm')
  obtain ⟨w,hw⟩ := sym_weight P
  have hsum := sum_card K hm' h (relabel P) w hw
    (fun N _ _ σ => calibrate_plan hm' _ (hp σ) N)
  rw [qLength,pow_length_nat K h]
  constructor
  · intro he
    by_contra hn
    have hlt : (∑ _σ : Orders p, (colengthSeq A m : ℝ)) <
        ∑ σ, ((underBill hm' h (relabel P σ)).ncard : ℝ) := by
      refine sum_lt_sum_of_nonempty univ_nonempty (fun σ _ => Nat.cast_lt.mpr ?_)
      have hf := under_fin hm' h (relabel P σ)
      have hle : colengthSeq A m ≤ (underBill hm' h (relabel P σ)).ncard :=
        Set.ncard_le_ncard (under_subset hm' h (relabel P σ)) hf
      exact lt_of_le_of_ne hle fun e => hn (rigidity_of_ordered hm h (relabel P σ) e hf)
    rw [sum_const, card_univ, nsmul_eq_mul, hsum, he] at hlt
    exact lt_irrefl _ hlt
  · intro hc
    apply mul_left_cancel₀ (show (Fintype.card (Orders p) : ℝ) ≠ 0 by positivity)
    rw [← hsum]
    simp only [fun σ => exact_under hm' h (relabel P σ) (hp σ) hc,
      sum_const, card_univ, nsmul_eq_mul, colengthSeq]

/-- The same generating family and profile work simultaneously at all powers m ≥ 2. -/
theorem ordinary_powers_equality {K : Type*} [Field K] {E : Set (Fin (p+1) →₀ ℕ)}
    (h : (monomialIdeal K E).radical = IsLocalRing.maximalIdeal (PS K (p+1))) :
    ∃ (s : ℕ) (A : Fin s → Fin (p+1) → ℕ) (ha : PurePowers A),
      monomialIdeal K E = familyIdeal K A ∧ ∀ m : ℕ, 2 ≤ m →
        (((Module.length (PS K (p+1)) (PS K (p+1) ⧸ (monomialIdeal K E)^m)).toNat : ℝ) =
          projection m univ (projected (monomialIdeal K E)) ↔
          Exchange.ConvexProfile (ht ha)) := by
  obtain ⟨s,A,ha,heq⟩ := exists_purePowers h
  change monomialIdeal K E = familyIdeal K A at heq
  refine ⟨s,A,ha,heq,fun m hm => ?_⟩
  rw [heq]
  exact equality_family K hm ha

#print axioms exact_under
#print axioms sum_card
#print axioms equality_family
#print axioms ordinary_powers_equality
end Ordinary
