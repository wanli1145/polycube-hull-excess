import Origin

/-!
# Controlling the generic rank by length growth

The irrelevant ideal has at least the simplex count. A fixed shift and
a lower-order error do not change its leading coefficient. In particular
an excess variable forces a nonzero polynomial relation.
-/
open Module Filter MvPolynomial
open scoped Topology
noncomputable section

namespace Orthant.Length
variable {d : ℕ} {L : ℕ → ℕ} {r : ℝ}

theorem HasMultiplicity.shift (h : HasMultiplicity d L r) (b : ℕ) :
    HasMultiplicity d (fun n => L (n+b)) r := by
  have h' : Tendsto (fun n : ℕ => ((d.factorial * L n : ℕ):ℝ) / (n:ℝ)^d) atTop (𝓝 r) := by
    simpa only [Nat.cast_mul] using (show Tendsto _ _ _ from h)
  simpa only [HasMultiplicity,Nat.cast_mul] using shifted_counts_limit (C:=fun n => d.factorial * L n) h' b

theorem HasMultiplicity.higher (h : HasMultiplicity d L r) {t : ℕ} (hd : d < t) :
    HasMultiplicity t L 0 := by
  have hz := ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).pow (t-d))
  rw [zero_pow (Nat.sub_pos_of_lt hd).ne'] at hz
  have h' := (h.mul hz).const_mul ((t.factorial:ℝ) / d.factorial)
  rw [mul_zero,mul_zero] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have he : (n:ℝ)^t = (n:ℝ)^d * (n:ℝ)^(t-d) := by
    rw [← pow_add, Nat.add_sub_of_le hd.le]
  rw [he,div_pow,one_pow]
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  field_simp
end Orthant.Length

namespace Orthant.Contraction
open Initial
variable (k : Type*) [Field k] (p : ℕ) {G : Type*} [CommRing G] [Algebra k G]
local notation "S" => Polys k (p+1)
variable [Algebra (Polys k (p+1)) G] [IsScalarTower k (Polys k (p+1)) G]
  [Module.Finite (Polys k (p+1)) G]

theorem generic_rank_le (m : Ideal G) [IsNoetherianRing G] [Module.Finite k (G ⧸ m)]
    (hred : ∃ b : ℕ, ∀ n : ℕ, m^(n+b) ≤ ((origin k (p+1)).map (algebraMap S G))^n)
    {r : ℝ} (hm : Length.HasMultiplicity (p+1) (dims k m) r) :
    (finrank S G : ℝ) ≤ r := by
  obtain ⟨b,hb⟩ := hred
  have := finite_quotient _ (finite_origin k (p+1))
  obtain ⟨c,hc⟩ := finite_algebra_lower k p G (origin k (p+1))
  have he := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
    (((p+1).factorial : ℝ) * (c:ℝ))
  have hlim := (hm.shift b).add he
  rw [mul_zero,add_zero] at hlim
  apply ge_of_tendsto hlim
  filter_upwards [eventually_ge_atTop 1] with n hn
  have := finite_pow k m (n+b)
  have hsurj := LinearMap.finrank_le_finrank_of_surjective
    (f:=(Ideal.Quotient.factorₐ k (hb n)).toLinearMap) (Ideal.Quotient.factor_surjective (hb n))
  have h := (hc n).2.trans (Nat.add_le_add_right hsurj _)
  have hu : (finrank S G:ℝ) * (finrank k (S ⧸ (origin k (p+1))^n):ℝ) ≤
      (dims k m (n+b):ℝ) + (c:ℝ) * (n:ℝ)^p := by exact_mod_cast h
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  calc
    _ = (finrank S G:ℝ) * (n:ℝ)^(p+1) / (n:ℝ)^(p+1) := by field_simp
    _ ≤ ((p+1).factorial:ℝ) * ((dims k m (n+b):ℝ) + (c:ℝ)*(n:ℝ)^p) / (n:ℝ)^(p+1) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      have h₁ := mul_le_mul_of_nonneg_left (origin_lower k _ (Nat.succ_pos p) n)
        (Nat.cast_nonneg (α:=ℝ) (finrank S G))
      rw [mul_left_comm] at h₁
      exact h₁.trans (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _))
    _ = _ := by rw [pow_succ]; field_simp

theorem zero_rank_relation (P G : Type*) [CommRing P] [IsDomain P] [CommRing G]
    [Algebra P G] [Module.Finite P G] (hz : finrank P G = 0) :
    ∃ f : P, f ≠ 0 ∧ algebraMap P G f = 0 := by
  obtain ⟨φ,_,f,hf,ha⟩ := full_rank_map P G
  refine ⟨f,hf,?_⟩
  have hs : f • (1:G) ∈ φ.range := by
    apply (Submodule.Quotient.mk_eq_zero φ.range).mp
    rw [Submodule.Quotient.mk_smul, ha]
  obtain ⟨x,hx⟩ := hs
  have hx' : x = 0 := by
    ext i
    exact (Nat.not_lt_zero i.val (hz ▸ i.isLt)).elim
  rw [hx',map_zero,Algebra.smul_def,mul_one] at hx
  exact hx.symm

end Orthant.Contraction

#print axioms Orthant.Contraction.generic_rank_le
#print axioms Orthant.Contraction.zero_rank_relation
