import FiniteExtension

/-! A uniform lower comparison for finite modules of arbitrary rank over
a polynomial ring. Torsion in the module is allowed. -/

open Module
noncomputable section
namespace Orthant.Contraction

variable {S G : Type*} [CommRing S] [AddCommGroup G] [Module S G] {r : ℕ}

/-- Multiplication by a scalar annihilating the cokernel can be pulled
back uniquely through the injection. -/
theorem denominator_map {φ : (Fin r → S) →ₗ[S] G} (hi : Function.Injective φ)
    {h : S} (ha : ∀ u : G ⧸ φ.range, h • u = 0) :
    ∃ ψ : G →ₗ[S] (Fin r → S), ∀ x, ψ (φ x) = h • x := by
  have hm (u : G) : h • u ∈ φ.range := by
    apply (Submodule.Quotient.mk_eq_zero φ.range).mp
    rw [Submodule.Quotient.mk_smul, ha]
  let l : G →ₗ[S] φ.range := LinearMap.codRestrict φ.range (h • LinearMap.id) hm
  refine ⟨(LinearEquiv.ofInjective φ hi).symm.toLinearMap.comp l, fun x => ?_⟩
  apply hi
  change φ ((LinearEquiv.ofInjective φ hi).symm (l (φ x))) = φ (h • x)
  rw [LinearEquiv.ofInjective_symm_apply, map_smul]
  rfl

variable (k : Type*) [Field k] [Algebra k S] [Module k G] [IsScalarTower k S G]

/-- Modulo J, the image of the denominator map contains all multiples of h.
Lifting representatives modulo (J,h) supplies the remaining coordinates. -/
theorem denominator_surjection {φ : (Fin r → S) →ₗ[S] G} (hi : Function.Injective φ)
    {h : S} (ha : ∀ u : G ⧸ φ.range, h • u = 0) (J : Ideal S) :
    ∃ f : ((G ⧸ (J • (⊤ : Submodule S G))) × (Fin r → S ⧸ (J ⊔ Ideal.span {h}))) →ₗ[k]
      (Fin r → S ⧸ J), Function.Surjective f := by
  obtain ⟨ψ,hψ⟩ := denominator_map hi ha
  let N := J • (⊤ : Submodule S G)
  let L := J ⊔ Ideal.span {h}
  let g : G →ₗ[S] (Fin r → S ⧸ J) :=
    LinearMap.pi fun i => J.mkQ.comp ((LinearMap.proj i).comp ψ)
  have hg : N ≤ g.ker := by
    apply Submodule.smul_le.mpr
    intro a ha' u _
    apply LinearMap.mem_ker.mpr
    funext i
    change J.mkQ (ψ (a • u) i) = 0
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
    exact (Submodule.Quotient.mk_eq_zero J).mpr (J.mul_mem_right _ ha')
  obtain ⟨l,hl⟩ := (L.mkQ.restrictScalars k).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr L.mkQ_surjective)
  let t : (Fin r → S ⧸ L) →ₗ[k] (Fin r → S ⧸ J) :=
    LinearMap.pi fun i => (J.mkQ.restrictScalars k).comp (l.comp (LinearMap.proj i))
  refine ⟨((N.liftQ g hg).restrictScalars k).coprod t, fun y => ?_⟩
  choose x hx using fun i => J.mkQ_surjective (y i)
  let v := fun i => L.mkQ (x i)
  have hex (i) : ∃ b : S, J.mkQ (h*b + l (v i)) = y i := by
    have ht : x i - l (v i) ∈ L := by
      apply (Submodule.Quotient.eq L).mp
      exact (show L.mkQ (l (v i)) = v i from LinearMap.congr_fun hl (v i)).symm
    obtain ⟨a,ha',z,hz,he⟩ := Submodule.mem_sup.mp ht
    obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp hz
    refine ⟨b, ?_⟩
    rw [← hx]
    symm
    apply (Submodule.Quotient.eq J).mpr
    rw [add_comm, sub_add_eq_sub_sub, ← he, add_sub_cancel_right]
    exact ha'
  choose b hb using hex
  refine ⟨(N.mkQ (φ b),v), ?_⟩
  funext i
  change J.mkQ (ψ (φ b) i) + J.mkQ (l (v i)) = y i
  rw [hψ, Pi.smul_apply, smul_eq_mul, ← map_add]
  exact hb i

/-- A one-sided comparison at each finite level. -/
theorem denominator_bound [Module.Finite S G] {φ : (Fin r → S) →ₗ[S] G}
    (hi : Function.Injective φ) {h : S} (ha : ∀ u : G ⧸ φ.range, h • u = 0)
    (J : Ideal S) [Module.Finite k (S ⧸ J)] [Module.Finite k (S ⧸ (J ⊔ Ideal.span {h}))] :
    Module.Finite k (G ⧸ (J • (⊤ : Submodule S G))) ∧
    r * finrank k (S ⧸ J) ≤ finrank k (G ⧸ (J • (⊤ : Submodule S G))) +
      r * finrank k (S ⧸ (J ⊔ Ideal.span {h})) := by
  obtain ⟨f,hf⟩ := denominator_surjection k hi ha J
  have hfin : Module.Finite k (G ⧸ (J • (⊤ : Submodule S G))) :=
    Module.Finite.trans (S ⧸ J) _
  refine ⟨hfin, ?_⟩
  have hb := LinearMap.finrank_le_finrank_of_surjective hf
  rw [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi_fintype] at hb
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using hb

open Initial
section Polynomial

variable (p : ℕ)
local notation "P" => Polys k (p+1)

/-- A single constant works for every power of an ideal of finite colength. -/
theorem finite_module_lower (G : Type*) [AddCommGroup G] [Module P G] [Module k G]
    [IsScalarTower k P G] [Module.Finite P G] (J : Ideal P) [Module.Finite k (P ⧸ J)] :
    ∃ c : ℕ, ∀ n : ℕ, Module.Finite k (G ⧸ (J^n • (⊤ : Submodule P G))) ∧
      finrank P G * finrank k (P ⧸ J^n) ≤
        finrank k (G ⧸ (J^n • (⊤ : Submodule P G))) + c*n^p := by
  obtain ⟨φ,hi,h,hh,ha⟩ := full_rank_map P G
  obtain ⟨c,hc⟩ := finite_hypersurface J hh
  refine ⟨finrank P G * c, fun n => ?_⟩
  obtain ⟨hf,hb⟩ := hc n
  have : Module.Finite k (P ⧸ J^n) := finite_pow k J n
  obtain ⟨hfin,hd⟩ := denominator_bound k hi ha (J^n)
  refine ⟨hfin,hd.trans (Nat.add_le_add_left ?_ _)⟩
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ hb

end Polynomial

section Algebra

/-- Extension of an ideal commutes with powers and gives the same quotient
over k as the module-theoretic reduction. -/
def quotient_map_pow_equiv (R : Type*) [CommRing R] [Algebra k R] [Algebra S R]
    [IsScalarTower k S R] (J : Ideal S) (n : ℕ) :
    (R ⧸ (J^n • (⊤ : Submodule S R))) ≃ₗ[k] (R ⧸ (J.map (algebraMap S R))^n) := by
  rw [Ideal.smul_top_eq_map, Ideal.map_pow]
  exact (Submodule.Quotient.restrictScalarsEquiv S _).restrictScalars k

theorem finrank_map_pow (R : Type*) [CommRing R] [Algebra k R] [Algebra S R]
    [IsScalarTower k S R] (J : Ideal S) (n : ℕ) :
    finrank k (R ⧸ (J^n • (⊤ : Submodule S R))) =
      finrank k (R ⧸ (J.map (algebraMap S R))^n) :=
  (quotient_map_pow_equiv k R J n).finrank_eq

variable (p : ℕ)
local notation "P" => Polys k (p+1)

/-- The finite module comparison in the case of an extended ideal. -/
theorem finite_algebra_lower (R : Type*) [CommRing R] [Algebra k R] [Algebra P R]
    [IsScalarTower k P R] [Module.Finite P R] (J : Ideal P) [Module.Finite k (P ⧸ J)] :
    ∃ c : ℕ, ∀ n : ℕ, Module.Finite k (R ⧸ (J.map (algebraMap P R))^n) ∧
      finrank P R * finrank k (P ⧸ J^n) ≤
        finrank k (R ⧸ (J.map (algebraMap P R))^n) + c*n^p := by
  obtain ⟨c,hc⟩ := finite_module_lower k p R J
  refine ⟨c, fun n => ?_⟩
  obtain ⟨hf,hb⟩ := hc n
  rw [finrank_map_pow k R J n] at hb
  let e := quotient_map_pow_equiv k R J n
  exact ⟨Module.Finite.of_surjective e.toLinearMap e.surjective, hb⟩

end Algebra

#print axioms denominator_map
#print axioms denominator_surjection
#print axioms denominator_bound
#print axioms finite_module_lower
#print axioms quotient_map_pow_equiv
#print axioms finrank_map_pow
#print axioms finite_algebra_lower

end Orthant.Contraction
