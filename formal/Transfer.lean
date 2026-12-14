import FiniteExtension
import Multiplicity
import Scaling

/-!
A sharp bound for polynomial quotients and a transfer through a finite
algebra over the polynomial ring. The proof for polynomial ideals includes
existence of the limit, with no appeal to a Hilbert polynomial.
-/
open Module Filter
noncomputable section
namespace Orthant.Initial
variable {k : Type*} [Field k] {p : ℕ}

def dims {R : Type*} [CommRing R] (k : Type*) [Field k] [Algebra k R]
    (I : Ideal R) (n : ℕ) : ℕ := finrank k (R ⧸ I^n)

theorem polynomial_bound (I : Ideal (Polys k (p+1))) [Module.Finite k (Polys k (p+1) ⧸ I)] :
    (∀ n : ℕ, Module.Finite k (Polys k (p+1) ⧸ I^n)) ∧
    ∃ e : ℝ, Length.HasMultiplicity (p+1) (dims k I) e ∧
      Length.lengthBound (p+1) e ≤ (finrank k (Polys k (p+1) ⧸ I) : ℝ) := by
  have hf := finite_standard I
  obtain ⟨s,A,hA,hfin,hpow,h1⟩ := initial_reduction (I:=I) (.inl hf)
  have hm : Monotone (dims k I) := finrank_pow_mono I hf
  obtain ⟨e,he⟩ := Length.multiplicity_of_scaling (d:=p+1) hm
    (fun n _ _ hq => finrank_pow_mul_le I hf n hq)
  obtain ⟨e',he',hbound⟩ := Newton.monomial_length hA
  have hle : e ≤ e' := by
    have hcomp : ∀ᶠ n : ℕ in atTop, (dims k I n : ℝ) ≤
        (1:ℝ) * (Newton.colengthSeq A n : ℝ) + 0 * (n:ℝ)^((p+1)-1) := by
      filter_upwards with n
      simpa only [dims,zero_mul,add_zero,one_mul] using (Nat.cast_le (α:=ℝ)).mpr (hpow n)
    simpa using Length.rank_comparison (Nat.succ_pos p) he he' hcomp
  have he0 : 0 ≤ e := ge_of_tendsto' he (fun _ => by positivity)
  rw [h1] at hbound
  exact ⟨hfin,e,he,(Length.lengthBound_mono _ he0 hle).trans hbound⟩

end Orthant.Initial
namespace Orthant.Contraction
open Initial

variable (k : Type*) [Field k] (p : ℕ) {R : Type*} [CommRing R] [Algebra k R]
  [Algebra (Polys k (p+1)) R] [IsScalarTower k (Polys k (p+1)) R]
  [Module.Finite (Polys k (p+1)) R]
local notation "S" => Polys k (p+1)

/-- Simultaneous comparison at *every* n. The approximating sequence has a
proved limit with a sharp bound, even if no limit is given for R. -/
theorem uniform_envelope (I : Ideal R) [Module.Finite k (R ⧸ I)] :
    ∃ (c : ℕ) (e : ℝ), 0 ≤ e ∧
      Length.HasMultiplicity (p+1) (dims k (I.comap (algebraMap S R))) e ∧
      Length.lengthBound (p+1) e ≤ (finrank k (R ⧸ I) : ℝ) ∧
      ∀ n : ℕ, Module.Finite k (R ⧸ I^n) ∧
        dims k I n ≤ finrank S R * dims k (I.comap (algebraMap S R)) n + c * n^p := by
  have := contraction_finite k S I
  obtain ⟨_,e,he,hb⟩ := polynomial_bound (I.comap (algebraMap S R))
  obtain ⟨c,hc⟩ := finite_extension_comparison k p I
  exact ⟨c,e,ge_of_tendsto' he (fun _ => by positivity),he,
    hb.trans (Nat.cast_le.mpr (contraction_le k S I)),hc⟩

/-- Tolerates a larger normalization constant and any sequence dominated
by these power quotients. This is useful for associated graded rings. -/
theorem transfer (I : Ideal R) [Module.Finite k (R ⧸ I)]
    {L : ℕ → ℕ} {e r : ℝ} (hr : 1 ≤ r) (hrk : (finrank S R : ℝ) ≤ r)
    (he : Length.HasMultiplicity (p+1) L e)
    (hle : ∀ n : ℕ, 1 ≤ n → L n ≤ dims k I n)
    (hone : finrank k (R ⧸ I) ≤ L 1) :
    Length.lengthBound (p+1) (e/r) ≤ (L 1 : ℝ) ∧
      Length.rising (p+1) (e ^ ((p+1 : ℕ) : ℝ)⁻¹) ≤
        ((p+1).factorial : ℝ) * (L 1 : ℝ) * r := by
  obtain ⟨c,e',he0,he',hb,hc⟩ := uniform_envelope k p I
  have hcomp : ∀ᶠ n : ℕ in atTop, (L n : ℝ) ≤
      (finrank S R : ℝ) * (dims k (I.comap (algebraMap S R)) n : ℝ) +
      (c:ℝ) * (n:ℝ)^((p+1)-1) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.add_sub_cancel] using
      (Nat.cast_le (α:=ℝ)).mpr ((hle n hn).trans (hc n).2)
  have hege : 0 ≤ e := ge_of_tendsto' he (fun _ => by positivity)
  have hrpos : 0 < r := zero_lt_one.trans_le hr
  have hratio : e / r ≤ e' := by
    apply (div_le_iff₀ hrpos).mpr
    rw [mul_comm]
    exact (Length.rank_comparison (Nat.succ_pos p) he he' hcomp).trans
      (mul_le_mul_of_nonneg_right hrk he0)
  have hb' := (Length.lengthBound_mono (p+1) (div_nonneg hege hrpos.le) hratio).trans
    (hb.trans (Nat.cast_le.mpr hone))
  exact ⟨hb', Length.hsv_of_normalized (Nat.succ_pos p) hege hr hb'⟩

theorem finite_algebra_bound (I : Ideal R) [Module.Finite k (R ⧸ I)]
    (hr : 0 < finrank S R) {e : ℝ}
    (he : Length.HasMultiplicity (p+1) (dims k I) e) :
    Length.lengthBound (p+1) (e / (finrank S R : ℝ)) ≤ (finrank k (R ⧸ I) : ℝ) := by
  have hone : dims k I 1 = finrank k (R ⧸ I) := by rw [dims,pow_one]
  have hr' : (1 : ℝ) ≤ (finrank S R : ℝ) := by exact_mod_cast hr
  simpa only [hone] using
    (transfer k p I hr' le_rfl he (fun _ _ => le_rfl) hone.ge).1

end Orthant.Contraction
#print axioms Orthant.Initial.polynomial_bound
#print axioms Orthant.Contraction.uniform_envelope
#print axioms Orthant.Contraction.transfer
#print axioms Orthant.Contraction.finite_algebra_bound
