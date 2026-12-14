import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.Finiteness.NilpotentKer
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.Basis.VectorSpace

open Module IsLocalRing
noncomputable section
namespace Orthant.Contraction

variable (k : Type*) [Field k] {S R : Type*} [CommRing S] [CommRing R]
  [Algebra k S] [Algebra k R] [Algebra S R] [IsScalarTower k S R]

/-- The contraction quotient embeds over the coefficient field. -/
theorem contraction_embedding (S : Type*) [CommRing S] [Algebra k S] [Algebra S R]
    [IsScalarTower k S R] (I : Ideal R) :
    ∃ f : (S ⧸ I.comap (algebraMap S R)) →ₗ[k] (R ⧸ I), Function.Injective f := by
  refine ⟨(Ideal.quotientMapₐ I (IsScalarTower.toAlgHom k S R) le_rfl).toLinearMap, ?_⟩
  exact Ideal.quotientMap_injective (f := algebraMap S R) (I := I)

theorem contraction_finite (S : Type*) [CommRing S] [Algebra k S] [Algebra S R]
    [IsScalarTower k S R] (I : Ideal R) [Module.Finite k (R ⧸ I)] :
    Module.Finite k (S ⧸ I.comap (algebraMap S R)) := by
  obtain ⟨f, hf⟩ := contraction_embedding k S I
  exact Module.Finite.of_injective f hf

theorem contraction_le (S : Type*) [CommRing S] [Algebra k S] [Algebra S R]
    [IsScalarTower k S R] (I : Ideal R) [Module.Finite k (R ⧸ I)] :
    finrank k (S ⧸ I.comap (algebraMap S R)) ≤ finrank k (R ⧸ I) := by
  obtain ⟨f, hf⟩ := contraction_embedding k S I
  exact LinearMap.finrank_le_finrank_of_injective hf

variable {r : ℕ}

/-- The contribution of the cokernel after reduction modulo J. -/
abbrev ErrorQuot (φ : (Fin r → S) →ₗ[S] R) (J : Ideal S) :=
  (R ⧸ LinearMap.range φ) ⧸ (J • (⊤ : Submodule S (R ⧸ LinearMap.range φ)))

theorem coeff_smul_le {J : Ideal S} {B : Ideal R} (h : J ≤ B.comap (algebraMap S R)) :
    J • (⊤ : Submodule S R) ≤ B.restrictScalars S := by
  apply Submodule.smul_le.mpr
  intro x hx y _
  rw [Algebra.smul_def]
  exact Ideal.mul_mem_right y B (h hx)

theorem vector_mem {J : Ideal S} (x : Fin r → S) (h : ∀ i, x i ∈ J) :
    x ∈ J • (⊤ : Submodule S (Fin r → S)) := by
  have hx : x = ∑ i, x i • Pi.single i (1 : S) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hx]
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem_smul (h i) (Submodule.mem_top))

/-- A k-linear surjection from r copies of S/J and the reduced cokernel
onto R/B. No injectivity or surjectivity of φ is needed. -/
theorem quotient_surjection (φ : (Fin r → S) →ₗ[S] R) {J : Ideal S} {B : Ideal R}
    (h : J ≤ B.comap (algebraMap S R)) :
    ∃ f : ((Fin r → S ⧸ J) × ErrorQuot φ J) →ₗ[k] (R ⧸ B), Function.Surjective f := by
  let P := LinearMap.range φ
  let N := J • (⊤ : Submodule S (R ⧸ P))
  let q : R →ₗ[k] ErrorQuot φ J := (N.mkQ.comp P.mkQ).restrictScalars k
  have hq : Function.Surjective q := N.mkQ_surjective.comp P.mkQ_surjective
  obtain ⟨u, hu⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hq)
  obtain ⟨l, hl⟩ := (J.mkQ.restrictScalars k).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr J.mkQ_surjective)
  let L : (Fin r → S ⧸ J) →ₗ[k] (Fin r → S) :=
    LinearMap.pi (fun i => l.comp (LinearMap.proj i))
  let g := ((φ.restrictScalars k).comp L).coprod u
  refine ⟨(B.mkQ.restrictScalars k).comp g, ?_⟩
  intro b
  obtain ⟨y, rfl⟩ := B.mkQ_surjective b
  have hz : y - u (q y) ∈ N.comap P.mkQ := by
    apply (Submodule.Quotient.mk_eq_zero N).mp
    change q (y - u (q y)) = 0
    rw [map_sub, show q (u (q y)) = q y from LinearMap.congr_fun hu (q y), sub_self]
  unfold N at hz
  rw [Submodule.comap_smul_top_of_surjective _ _ P.mkQ_surjective, Submodule.ker_mkQ] at hz
  obtain ⟨z, hz, _, ⟨x, rfl⟩, hzx⟩ := Submodule.mem_sup.mp hz
  let v := fun i => J.mkQ (x i)
  have hv : x - L v ∈ J • (⊤ : Submodule S (Fin r → S)) := by
    apply vector_mem
    intro i
    apply (Submodule.Quotient.eq J).mp
    exact (show J.mkQ (l (v i)) = v i from LinearMap.congr_fun hl (v i)).symm
  have ht : φ (x - L v) ∈ J • (⊤ : Submodule S R) := by
    have ht := Submodule.mem_map_of_mem (f := φ) hv
    rw [Submodule.map_smul''] at ht
    exact (Submodule.smul_mono le_rfl le_top) ht
  refine ⟨(v, q y), ?_⟩
  change B.mkQ (φ (L v) + u (q y)) = B.mkQ y
  symm
  apply (Submodule.Quotient.eq B).mpr
  have he : y - (φ (L v) + u (q y)) = z + φ (x - L v) := by
    rw [map_sub, ← add_sub_assoc, hzx, sub_add_eq_sub_sub_swap]
  rw [he]
  exact B.add_mem (coeff_smul_le h hz) (coeff_smul_le h ht)

theorem power_comap_le (S : Type*) [CommRing S] [Algebra S R] (I : Ideal R) (n : ℕ) :
    I.comap (algebraMap S R) ^ n ≤ (I ^ n).comap (algebraMap S R) := by
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
  exact Ideal.pow_right_mono Ideal.map_comap_le _

theorem quotient_finite (I : Ideal R) (φ : (Fin r → S) →ₗ[S] R) (n : ℕ)
    [Module.Finite k (S ⧸ (I.comap (algebraMap S R) ^ n))]
    [Module.Finite k (ErrorQuot φ (I.comap (algebraMap S R) ^ n))] :
    Module.Finite k (R ⧸ I ^ n) := by
  obtain ⟨f, hf⟩ := quotient_surjection k φ (power_comap_le S I n)
  exact Module.Finite.of_surjective f hf

theorem rank_comparison (I : Ideal R) (φ : (Fin r → S) →ₗ[S] R) (n : ℕ)
    [Module.Finite k (S ⧸ (I.comap (algebraMap S R) ^ n))]
    [Module.Finite k (ErrorQuot φ (I.comap (algebraMap S R) ^ n))] :
    finrank k (R ⧸ I ^ n) ≤ r * finrank k (S ⧸ I.comap (algebraMap S R) ^ n) +
      finrank k (ErrorQuot φ (I.comap (algebraMap S R) ^ n)) := by
  obtain ⟨f, hf⟩ := quotient_surjection k φ (power_comap_le S I n)
  have h := LinearMap.finrank_le_finrank_of_surjective hf
  rw [Module.finrank_prod, Module.finrank_pi_fintype] at h
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using h

theorem error_finite [Module.Finite S R] (φ : (Fin r → S) →ₗ[S] R) (J : Ideal S)
    [Module.Finite k (S ⧸ J)] : Module.Finite k (ErrorQuot φ J) :=
  Module.Finite.trans (S ⧸ J) _

section Local

variable [IsLocalRing R]

theorem length_quotient (I : Ideal R) [Module.Finite k (R ⧸ I)]
    (hk : Function.Surjective (algebraMap k (ResidueField R))) :
    Module.length R (R ⧸ I) = (finrank k (R ⧸ I) : ℕ∞) := by
  have hs : Function.Surjective (algebraMap (ResidueField k) (ResidueField R)) := by
    intro y
    obtain ⟨x, rfl⟩ := hk y
    refine ⟨residue k x, ?_⟩
    rw [ResidueField.algebraMap_residue,
      IsScalarTower.algebraMap_apply k R (ResidueField R), ResidueField.algebraMap_eq]
  have he : Module.length (ResidueField k) (ResidueField R) = 1 := by
    rw [Module.length_eq_of_surjective (M := ResidueField R) hs]
    exact Module.length_eq_one _ _
  rw [← Module.length_eq_finrank, length_restrictScalars k R (R ⧸ I), he, mul_one]

end Local

/-- Finiteness survives a nilpotent thickening in a Noetherian algebra. -/
theorem finite_thickening [IsNoetherianRing R] {I J : Ideal R}
    (hIJ : I ≤ J) (hJI : J ≤ I.radical) [Module.Finite k (R ⧸ J)] :
    Module.Finite k (R ⧸ I) := by
  refine Module.finite_of_surjective_of_ker_le_nilradical (Ideal.Quotient.factorₐ k hIJ)
    (Ideal.Quotient.factor_surjective hIJ) ?_ (IsNoetherian.noetherian _)
  intro y hy
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [RingHom.mem_ker, Ideal.Quotient.factorₐ_apply, Ideal.Quotient.factor_mk,
    Ideal.Quotient.eq_zero_iff_mem] at hy
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp (hJI hy)
  exact mem_nilradical.mpr ⟨n, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact hn⟩

theorem finite_pow [IsNoetherianRing R] (I : Ideal R) [Module.Finite k (R ⧸ I)] (n : ℕ) :
    Module.Finite k (R ⧸ I ^ n) := by
  by_cases hn : n = 0
  · rw [hn, pow_zero, Ideal.one_eq_top]
    infer_instance
  exact finite_thickening k (Ideal.pow_le_pow_right (Nat.one_le_iff_ne_zero.mpr hn) |>.trans_eq
    (pow_one I)) (by rw [Ideal.radical_pow I hn]; exact Ideal.le_radical)

theorem primary_finite [IsNoetherianRing R] [IsLocalRing R] {I : Ideal R}
    (h : I.radical = maximalIdeal R)
    (hk : Function.Surjective (algebraMap k (ResidueField R))) :
    Module.Finite k (R ⧸ I) := by
  have ht : Module.Finite k (R ⧸ maximalIdeal R) :=
    Module.Finite.of_surjective (Algebra.linearMap k (ResidueField R)) hk
  exact finite_thickening k (Ideal.le_radical.trans_eq h) h.ge

theorem primary_length [IsNoetherianRing R] [IsLocalRing R] {I : Ideal R}
    (h : I.radical = maximalIdeal R)
    (hk : Function.Surjective (algebraMap k (ResidueField R))) (n : ℕ) :
    Module.length R (R ⧸ I ^ n) = (finrank k (R ⧸ I ^ n) : ℕ∞) := by
  have := primary_finite k h hk
  have := finite_pow k I n
  exact length_quotient k _ hk

#print axioms contraction_embedding
#print axioms contraction_le
#print axioms quotient_surjection
#print axioms rank_comparison
#print axioms error_finite
#print axioms length_quotient
#print axioms finite_pow
#print axioms primary_finite
#print axioms primary_length

end Orthant.Contraction
end
