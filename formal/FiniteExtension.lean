import GenericRank
import Torsion
import Hypersurface
import Reduction

/-!
A uniform bound for finite extensions of polynomial rings. All ideals
of finite vector-space colength are allowed, with arbitrary support.
No freeness, reducedness, or graded structure is assumed on the algebra.
-/
open Module MonomialOrder Filter
noncomputable section
namespace Orthant.Initial
variable {k : Type*} [Field k] {d p : ℕ}

theorem leading_box (I : Ideal (Polys k d)) [Module.Finite k (Polys k d ⧸ I)] :
    ∃ B : ℕ, ∀ i : Fin d, Finsupp.single i B ∈ leading I := by
  have hex (i : Fin d) : ∃ b : ℕ, Finsupp.single i b ∈ leading I := by
    obtain ⟨b,hb⟩ := ((finite_standard I).image (fun e => e i)).exists_notMem
    exact ⟨b,Classical.byContradiction fun hn => hb ⟨_,hn,by simp⟩⟩
  choose b h using hex
  refine ⟨∑ j, b j, fun i => leading_upper I (Finsupp.single_le_iff.mpr ?_) (h i)⟩
  rw [Finsupp.single_eq_same]
  exact Finset.single_le_sum (f:=b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem finite_hypersurface (I : Ideal (Polys k (p+1))) [Module.Finite k (Polys k (p+1) ⧸ I)]
    {h : Polys k (p+1)} (hh : h ≠ 0) :
    ∃ c : ℕ, ∀ n : ℕ,
      Module.Finite k (Polys k (p+1) ⧸ (I^n ⊔ Ideal.span {h})) ∧
      finrank k (Polys k (p+1) ⧸ (I^n ⊔ Ideal.span {h})) ≤ c * n^p := by
  obtain ⟨B,hB⟩ := leading_box I
  refine ⟨(∑ i, lex.degree h i) * B^p,fun n => ?_⟩
  let J := I^n ⊔ Ideal.span {h}
  have ha (i : Fin (p+1)) : Finsupp.single i (B*n) ∈ leading J := by
    obtain ⟨f,hf,hn,he⟩ := hB i
    refine ⟨_,Ideal.mem_sup_left (Ideal.pow_mem_pow hf n),pow_ne_zero n hn,?_⟩
    rw [lex.degree_pow,he,Finsupp.smul_single,smul_eq_mul,mul_comm]
  have hb (m) (hm : m ∈ (leading J)ᶜ) (i) : m i < B*n :=
    lt_of_not_ge fun hle => hm (leading_upper J (Finsupp.single_le_iff.mpr hle) (ha i))
  have hl : lex.degree h ∈ leading J :=
    ⟨h,Ideal.mem_sup_right (Ideal.mem_span_singleton_self h),hh,rfl⟩
  obtain ⟨hf,hc⟩ := count_deficient (E:=(leading J)ᶜ) (B*n) (lex.degree h) hb
    (fun _ hm hle => hm (leading_upper J hle hl))
  rw [mul_assoc,← mul_pow]
  exact ⟨finite_quotient J hf,(finrank_quotient J).trans_le hc⟩

end Orthant.Initial
namespace Orthant.Contraction
open Initial

variable (k : Type*) [Field k] (p : ℕ) {R : Type*} [CommRing R] [Algebra k R]
  [Algebra (Polys k (p+1)) R] [IsScalarTower k (Polys k (p+1)) R]
  [Module.Finite (Polys k (p+1)) R]

local notation "S" => Polys k (p+1)

/-- The rank and the lower-order error are deduced from the algebra. -/
theorem finite_extension_comparison (I : Ideal R) [Module.Finite k (R ⧸ I)] :
    ∃ c : ℕ, ∀ n : ℕ,
      Module.Finite k (R ⧸ I^n) ∧
      finrank k (R ⧸ I^n) ≤ finrank S R * finrank k (S ⧸ I.comap (algebraMap S R)^n)
        + c * n^p := by
  let J := I.comap (algebraMap S R)
  have hJ : Module.Finite k (S ⧸ J) := contraction_finite k S I
  obtain ⟨φ,_,h,hh,ha⟩ := full_rank_map S R
  obtain ⟨t,ht⟩ := @torsion_bound k _ S _ _ (R ⧸ φ.range) _ _ _ _ _
  obtain ⟨c,hc⟩ := finite_hypersurface J hh
  refine ⟨t*c,fun n => ?_⟩
  obtain ⟨hf,hb⟩ := ht h ha (J^n) (hc n).1
  have hn : Module.Finite k (S ⧸ J^n) := finite_pow k J n
  refine ⟨quotient_finite k I φ n, (rank_comparison k I φ n).trans (Nat.add_le_add_left ?_ _)⟩
  rw [mul_assoc]
  exact hb.trans (Nat.mul_le_mul_left _ (hc n).2)

end Orthant.Contraction
#print axioms Orthant.Initial.finite_hypersurface
#print axioms Orthant.Contraction.finite_extension_comparison
