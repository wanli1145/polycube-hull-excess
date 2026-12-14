import Allocation
import Coefficients
import Projections

/-! Collect ordered weights and identify the section table in the power
series ring. The final assembly supplies explicit permutations and hinges. -/
open Finset Corner Orthant.Newton Orthant.Series Orthant.Calibration
open scoped Classical
noncomputable section
namespace Ordinary
variable {s p m : ℕ} {A : Fin s → Fin (p+1) → ℕ}
abbrev Word (p : ℕ) := Fin p →₀ ℕ
abbrev Orders (p : ℕ) := Equiv.Perm (Fin p)
def vec (x : Word p) : Base p := Finsupp.equivFunOnFinite x
theorem vec_inj : Function.Injective (@vec p) := Finsupp.equivFunOnFinite.injective

def Agrees (P : Orders p → Plan p m) (w : ℕ → ℝ) : Prop :=
  ∀ z : Base p, (∑ σ : Orders p, (wt (P σ) z : ℝ)) =
    (Fintype.card (Orders p) : ℝ) * w (p - (univ.filter (fun i => z i ≠ 0)).card)

theorem average_identity (P : Orders p → Plan p m) (w : ℕ → ℝ) (hw : Agrees P w)
    (V : Finset (Word p)) (g : Word p → ℝ) :
    (∑ σ, ∑ z ∈ V, (wt (P σ) (vec z) : ℝ) * g z) =
      (Fintype.card (Orders p) : ℝ) *
        weighted univ w V Finsupp.support g := by
  unfold weighted
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have h : (univ.filter (fun i => vec x i ≠ 0)) = x.support := by
    ext i
    simp [vec]
  rw [← sum_mul, hw (vec x), h, card_univ, Fintype.card_fin, mul_assoc]

theorem total_length (K : Type*) [Field K] (hm : 0 < m) (h : PurePowers A)
    (P : Orders p → Plan p m) (w : ℕ → ℝ) (hw : Agrees P w)
    (hc : ∀ N, 1 ≤ N → N ≤ p+1 → ∀ σ,
      (∑ z ∈ simplex univ N, (wt (P σ) (vec z) : ℝ) * height N z) =
        hingeCount (m*N) p) :
    (qLength ((familyIdeal K A)^m) : ℝ) ≤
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
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [← average_identity P w hw]
  have hx (z : Base p) (hz : z ∉ V.image vec) : ht h z = 0 := by
    apply hv
    intro hm'
    exact hz (mem_image.mpr ⟨_, hm', Finsupp.equivFunOnFinite.apply_symm_apply z⟩)
  have he (σ : Orders p) :
      (qLength ((familyIdeal K A)^m) : ℝ) ≤
        ∑ z ∈ V, (wt (P σ) (vec z) : ℝ) * g z := by
    have hbound := weight_bound K hm h (P σ) (V.image vec) hx
    rw [sum_image vec_inj.injOn] at hbound
    have ht' (z : Word p) : ht h (vec z) = steps (cofinal_box h) z := by
      simp [ht, vec]
    simpa only [qLength, g, Nat.cast_sum, Nat.cast_mul, ht'] using
      (Nat.cast_le (α := ℝ)).mpr hbound
  simpa only [sum_const, card_univ, nsmul_eq_mul] using
    (sum_le_sum (s := univ) (fun σ _ => he σ))
#print axioms total_length
end Ordinary
