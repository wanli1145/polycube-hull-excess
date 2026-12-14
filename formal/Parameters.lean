import RankControl
import Normalize
import GrHomogeneous

/-!
# Linear parameters for the associated graded ring

Too many remaining variables would give zero generic rank by comparing
length growth. Extract a homogeneous relation and apply linear elimination.
-/
open Module MvPolynomial IsLocalRing
noncomputable section
namespace Orthant.Parameters
open Initial Contraction Form

variable {k G : Type*} [Field k] [CommRing G] [Algebra k G] {t : ℕ}

theorem aeval_data (z : Fin t → G) (hf : Module.Finite (Algebra.adjoin k (Set.range z)) G) :
    ∃ _ : Algebra (Polys k t) G, IsScalarTower k (Polys k t) G ∧
      Module.Finite (Polys k t) G ∧
      (origin k t).map (algebraMap (Polys k t) G) = Ideal.span (Set.range z) ∧
      ∀ f : Polys k t, algebraMap (Polys k t) G f = aeval z f := by
  let e : Polys k t →ₐ[k] G := aeval z
  let := e.toRingHom.toAlgebra
  have h : ∀ f : Polys k t, algebraMap (Polys k t) G f = aeval z f := fun _ => rfl
  refine ⟨inferInstance, IsScalarTower.of_algebraMap_eq (fun c => (e.commutes c).symm), ?_, ?_, h⟩
  · have hf' : Module.Finite e.range G := by
      dsimp [e]
      rw [aeval_range]
      exact hf
    let := e.rangeRestrict.toRingHom.toAlgebra
    have : Module.Finite (Polys k t) e.range := RingHom.finite_algebraMap.mp
      (RingHom.Finite.of_surjective _ e.rangeRestrict_surjective)
    have : IsScalarTower (Polys k t) e.range G := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    exact Module.Finite.trans e.range G
  · rw [origin, Ideal.map_span, ← Set.range_comp]
    have he : (algebraMap (Polys k t) G) ∘ X = z := funext fun i => aeval_X z i
    rw [he]

theorem relation [IsNoetherianRing G] (m : Ideal G) [Module.Finite k (G ⧸ m)]
    {d : ℕ} {r : ℝ} (hm : Length.HasMultiplicity d (dims k m) r)
    (hd : d < t) (z : Fin t → G)
    (hred : ∃ b : ℕ, ∀ n : ℕ, m^(n+b) ≤ Ideal.span (Set.range z)^n)
    (hf : Module.Finite (Algebra.adjoin k (Set.range z)) G) :
    ∃ f : Polys k t, f ≠ 0 ∧ aeval z f = 0 := by
  cases t with
  | zero => omega
  | succ p =>
    obtain ⟨alg,ht,hfin,hmap,he⟩ := aeval_data z hf
    rw [← hmap] at hred
    have hle := generic_rank_le k p m hred (hm.higher hd)
    have hz : finrank (Polys k (p+1)) G = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast hle)
    obtain ⟨f,hf,hz⟩ := zero_rank_relation _ _ hz
    exact ⟨f,hf,(he f).symm.trans hz⟩

variable (R : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
local notation "K" => ResidueField R
local notation "A" => Gr (maximalIdeal R)
local notation "M" => formIdeal (maximalIdeal R) (maximalIdeal R)

theorem parameters [Infinite (ResidueField R)] (p : ℕ) {r : ℝ}
    (hm : Length.HasMultiplicity (p+1) (dims K M) r) :
    ∃ _ : Algebra (Polys K (p+1)) A, IsScalarTower K (Polys K (p+1)) A ∧
      Module.Finite (Polys K (p+1)) A ∧ (finrank (Polys K (p+1)) A : ℝ) ≤ r := by
  have := finite_degree_zero (R:=R)
  obtain ⟨s,y,hy,ha,hs⟩ := exists_generators R
  have hrel : ∀ t, p+1 < t → ∀ z : Fin t → A,
      Submodule.span K (Set.range z) ≤ Submodule.span K (Set.range y) →
      (∃ b : ℕ, ∀ n : ℕ, M^(n+b) ≤ Ideal.span (Set.range z)^n) →
      Module.Finite (Algebra.adjoin K (Set.range z)) A →
      ∃ q : ℕ, ∃ F : MvPolynomial (Fin t) K,
        F.IsHomogeneous q ∧ F ≠ 0 ∧ aeval z F = 0 := by
    intro t hd z hz hred hf
    rw [hs] at hz
    obtain ⟨f,hf,hzero⟩ := relation _ hm hd z hred hf
    exact homogeneous_relation z (fun i => hz (Submodule.subset_span (Set.mem_range_self i))) hf hzero
  obtain ⟨z,_,hred,hfin⟩ := Elimination.normalize (p+1) y ha hy hrel
  obtain ⟨alg,ht,hf,hmap,_⟩ := aeval_data z hfin
  rw [← hmap] at hred
  exact ⟨alg,ht,hf,generic_rank_le _ p _ hred hm⟩

end Orthant.Parameters
#print axioms Orthant.Parameters.aeval_data
#print axioms Orthant.Parameters.relation
#print axioms Orthant.Parameters.parameters
