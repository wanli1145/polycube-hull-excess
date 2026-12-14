import Contraction

open Module
noncomputable section
namespace Orthant.Contraction

variable (k : Type*) [Field k] {S : Type*} [CommRing S] [Algebra k S]
  {U : Type*} [AddCommGroup U] [Module S U] [Module k U] [IsScalarTower k S U]

/-- Imposing an annihilating scalar changes neither the submodule JU
nor its quotient in U. -/
theorem smul_top_sup_annihilator (J : Ideal S) {h : S} (hh : ∀ u : U, h • u = 0) :
    (J ⊔ Ideal.span {h}) • (⊤ : Submodule S U) = J • (⊤ : Submodule S U) := by
  refine le_antisymm (Submodule.smul_le.mpr ?_) (Submodule.smul_mono le_sup_left le_rfl)
  intro x hx u hu
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hb
  rw [add_smul, mul_smul, hh, smul_zero, add_zero]
  exact Submodule.smul_mem_smul ha hu

/-- A generating family for U descends to a generating family modulo J.
The auxiliary ideal L may contain any extra relations acting trivially. -/
theorem generators_surject {t : ℕ} (φ : (Fin t → S) →ₗ[S] U)
    (hφ : Function.Surjective φ) (L J : Ideal S)
    (h : L • (⊤ : Submodule S U) ≤ J • (⊤ : Submodule S U)) :
    ∃ f : (Fin t → S ⧸ L) →ₗ[k] (U ⧸ (J • (⊤ : Submodule S U))), Function.Surjective f := by
  let N := J • (⊤ : Submodule S U)
  obtain ⟨l, hl⟩ := (L.mkQ.restrictScalars k).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr L.mkQ_surjective)
  let g : (Fin t → S ⧸ L) →ₗ[k] (Fin t → S) :=
    LinearMap.pi (fun i => l.comp (LinearMap.proj i))
  refine ⟨((N.mkQ.comp φ).restrictScalars k).comp g, ?_⟩
  intro b
  obtain ⟨u, rfl⟩ := N.mkQ_surjective b
  obtain ⟨x, rfl⟩ := hφ u
  let v := fun i => L.mkQ (x i)
  have hv : x - g v ∈ L • (⊤ : Submodule S (Fin t → S)) := by
    apply vector_mem
    intro i
    apply (Submodule.Quotient.eq L).mp
    exact (show L.mkQ (l (v i)) = v i from LinearMap.congr_fun hl (v i)).symm
  refine ⟨v, ?_⟩
  change N.mkQ (φ (g v)) = N.mkQ (φ x)
  symm
  apply (Submodule.Quotient.eq N).mpr
  rw [← map_sub]
  have ht := Submodule.mem_map_of_mem (f := φ) hv
  rw [Submodule.map_smul''] at ht
  exact h ((Submodule.smul_mono le_rfl le_top) ht)

/-- The same number of generators works simultaneously for every ideal
and every scalar annihilating U. Nonvanishing of h is needed only for
a later dimension-growth estimate, not for this comparison. -/
theorem torsion_bound (U : Type*) [AddCommGroup U] [Module S U] [Module k U]
    [IsScalarTower k S U] [Module.Finite S U] :
    ∃ t : ℕ, ∀ h : S, (∀ u : U, h • u = 0) → ∀ J : Ideal S,
      Module.Finite k (S ⧸ (J ⊔ Ideal.span {h})) →
      Module.Finite k (U ⧸ (J • (⊤ : Submodule S U))) ∧
      finrank k (U ⧸ (J • (⊤ : Submodule S U))) ≤ t * finrank k (S ⧸ (J ⊔ Ideal.span {h})) := by
  obtain ⟨t, φ, hφ⟩ := Module.Finite.exists_fin' S U
  refine ⟨t, fun h hh J hf => ?_⟩
  obtain ⟨f, hsurj⟩ := generators_surject k φ hφ (J ⊔ Ideal.span {h}) J
    (smul_top_sup_annihilator J hh).le
  refine ⟨Module.Finite.of_surjective f hsurj, ?_⟩
  have hle := LinearMap.finrank_le_finrank_of_surjective hsurj
  rw [Module.finrank_pi_fintype] at hle
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using hle

#print axioms smul_top_sup_annihilator
#print axioms generators_surject
#print axioms torsion_bound

end Orthant.Contraction
end
