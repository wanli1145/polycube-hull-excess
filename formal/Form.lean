import Contraction
import Mathlib.RingTheory.ReesAlgebra
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.LinearAlgebra.Isomorphisms

open Module Polynomial
noncomputable section
namespace Orthant.Form

variable {R : Type*} [CommRing R]

/-- The associated graded ring of the m-adic filtration in its Rees presentation. -/
def Gr (m : Ideal R) := (reesAlgebra m) ⧸ m.map (algebraMap R (reesAlgebra m))


instance (m : Ideal R) : CommRing (Gr m) := by unfold Gr; infer_instance
instance (m : Ideal R) : Algebra R (Gr m) := by unfold Gr; infer_instance

def toGr (m : Ideal R) : reesAlgebra m →ₐ[R] Gr m :=
  Ideal.Quotient.mkₐ R (m.map (algebraMap R (reesAlgebra m)))

theorem toGr_surj (m : Ideal R) : Function.Surjective (toGr m) :=
  Ideal.Quotient.mk_surjective (I := m.map (algebraMap R (reesAlgebra m)))

theorem toGr_eq (m : Ideal R) (f g : reesAlgebra m) :
    toGr m f = toGr m g ↔ ∀ n, (f - g).val.coeff n ∈ m ^ (n+1) :=
  Ideal.Quotient.eq.trans (mem_map_algebraMap_reesAlgebra_iff (f - g))

/-- The nth coefficient of an element here belongs to I ∩ m^n. -/
def coeffIdeal (m I : Ideal R) : Ideal (reesAlgebra m) where
  carrier := {f | ∀ n, f.val.coeff n ∈ I}
  zero_mem' := by intro n; simp
  add_mem' := by
    intro f g hf hg n
    change (f.val + g.val).coeff n ∈ I
    rw [coeff_add]
    exact I.add_mem (hf n) (hg n)
  smul_mem' := by
    intro f g hg n
    change (f.val * g.val).coeff n ∈ I
    rw [coeff_mul]
    exact I.sum_mem fun ij _ => Ideal.mul_mem_left I _ (hg ij.2)

/-- The homogeneous form ideal, defined without choosing orders of elements. -/
def formIdeal (m I : Ideal R) : Ideal (Gr m) :=
  (coeffIdeal m I).map (toGr m)

theorem coeffIdeal_mul (m I J : Ideal R) :
    coeffIdeal m I * coeffIdeal m J ≤ coeffIdeal m (I * J) := by
  apply Ideal.mul_le.mpr
  intro f hf g hg n
  change (f.val * g.val).coeff n ∈ I * J
  rw [coeff_mul]
  exact Ideal.sum_mem _ fun ij _ => Ideal.mul_mem_mul (hf ij.1) (hg ij.2)

theorem coeffIdeal_power (m I : Ideal R) (n : ℕ) :
    coeffIdeal m I ^ n ≤ coeffIdeal m (I ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, Ideal.one_eq_top, Ideal.one_eq_top]
    exact fun f _ _ => Submodule.mem_top
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact le_trans (Ideal.mul_mono ih le_rfl) (coeffIdeal_mul m (I ^ n) I)

theorem power_le (m I : Ideal R) (n : ℕ) :
    formIdeal m I ^ n ≤ formIdeal m (I ^ n) := by
  unfold formIdeal
  rw [← Ideal.map_pow]
  exact Ideal.map_mono (coeffIdeal_power m I n)

/-- The projection between two adjacent quotients in the filtration of R/I. -/
def step (m I : Ideal R) (n : ℕ) :
    (R ⧸ (I ⊔ m ^ (n+1))) →ₗ[R] (R ⧸ (I ⊔ m ^ n)) :=
  (Ideal.Quotient.factorₐ R (sup_le_sup_left (Ideal.pow_le_pow_right n.le_succ) I)).toLinearMap

theorem step_length (m I : Ideal R) (n : ℕ) :
    length R (R ⧸ (I ⊔ m ^ (n+1))) =
      length R (LinearMap.ker (step m I n)) + length R (R ⧸ (I ⊔ m ^ n)) := by
  refine Module.length_eq_add_of_exact _ (step m I n) (Submodule.subtype_injective _) ?_
    (LinearMap.exact_subtype_ker_map _)
  exact Ideal.Quotient.factor_surjective (sup_le_sup_left (Ideal.pow_le_pow_right n.le_succ) I)

theorem sum_layers (m I : Ideal R) (N : ℕ) :
    length R (R ⧸ (I ⊔ m ^ N)) =
      ∑ i ∈ Finset.range N, length R (LinearMap.ker (step m I i)) := by
  induction N with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top, sup_top_eq, Finset.range_zero, Finset.sum_empty]
    exact Module.length_eq_zero
  | succ N ih =>
    rw [step_length, ih, Finset.sum_range_succ, add_comm]

def coeffMap (m I : Ideal R) (n : ℕ) :
    reesAlgebra m →ₗ[R] LinearMap.ker (step m I n) :=
  (((I ⊔ m ^ (n+1) : Ideal R).mkQ.comp (lcoeff R n)).comp
    (reesAlgebra m).val.toLinearMap).codRestrict _ (by
      intro f
      apply LinearMap.mem_ker.mpr
      change Ideal.Quotient.mk (I ⊔ m ^ n) (f.val.coeff n) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ((show m ^ n ≤ I ⊔ m ^ n from le_sup_right) (f.property n)))

def layers (m I : Ideal R) (N : ℕ) :
    reesAlgebra m →ₗ[R] ((i : Fin N) → LinearMap.ker (step m I i)) :=
  LinearMap.pi fun i => coeffMap m I i

theorem lift_layer {m I : Ideal R} {n : ℕ} (x : LinearMap.ker (step m I n)) :
    ∃ b ∈ m ^ n, Ideal.Quotient.mk (I ⊔ m ^ (n+1)) b = x.val := by
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective x.val
  have hx := LinearMap.mem_ker.mp x.property
  rw [← hy] at hx
  change Ideal.Quotient.mk (I ⊔ m ^ n) y = 0 at hx
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx)
  refine ⟨b, hb, ?_⟩
  rw [← hy, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr
    ((show I ≤ I ⊔ m ^ (n+1) from le_sup_left) ha), zero_add]

theorem layers_surjective (m I : Ideal R) (N : ℕ) : Function.Surjective (layers m I N) := by
  intro x
  choose a ha hax using fun i => lift_layer (x i)
  let f : Fin N → reesAlgebra m := fun i =>
    ⟨monomial i (a i), reesAlgebra.monomial_mem.mpr (ha i)⟩
  refine ⟨∑ i, f i, ?_⟩
  funext j
  apply Subtype.ext
  change Ideal.Quotient.mk (I ⊔ m ^ (j.val+1)) (((∑ i, f i) : reesAlgebra m).val.coeff j) =
    (x j).val
  rw [← hax j]
  congr 1
  change ((reesAlgebra m).val (∑ i, f i)).coeff j = _
  rw [map_sum, Polynomial.finsetSum_coeff]
  simp [f, Polynomial.coeff_monomial, Finsupp.single_apply, ← Fin.ext_iff]

theorem ker_layers (m I : Ideal R) {N : ℕ} (h : m ^ N ≤ I) (f : reesAlgebra m) :
    f ∈ LinearMap.ker (layers m I N) ↔ ∀ i : ℕ, f.val.coeff i ∈ I ⊔ m ^ (i+1) := by
  rw [LinearMap.mem_ker]
  constructor
  · intro hf i
    by_cases hi : i < N
    · have he := congrArg Subtype.val (congrFun hf ⟨i, hi⟩)
      exact Ideal.Quotient.eq_zero_iff_mem.mp he
    · exact (show m ^ i ≤ I ⊔ m ^ (i+1) from
        (Ideal.pow_le_pow_right (le_of_not_gt hi)).trans (h.trans le_sup_left)) (f.property i)
  · intro hf
    funext i
    apply Subtype.ext
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hf i)

/-- Quotient of the Rees algebra first by m, then by the form ideal. -/
def project (m I : Ideal R) : reesAlgebra m →ₗ[R] (Gr m ⧸ formIdeal m I) :=
  ((Ideal.Quotient.mkₐ R (formIdeal m I)).toLinearMap).comp
    (toGr m).toLinearMap

theorem project_surjective (m I : Ideal R) : Function.Surjective (project m I) :=
  (Ideal.Quotient.mk_surjective (I := formIdeal m I)).comp (toGr_surj m)

theorem project_zero (m I : Ideal R) (f : reesAlgebra m) :
    project m I f = 0 ↔ ∃ g ∈ coeffIdeal m I,
      ∀ n, (f - g).val.coeff n ∈ m ^ (n+1) := by
  change Ideal.Quotient.mk (formIdeal m I) (toGr m f) = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, formIdeal,
    Ideal.mem_map_iff_of_surjective _ (toGr_surj m)]
  simp only [← toGr_eq, eq_comm]

theorem project_monomial {m I : Ideal R} {i : ℕ} {a : R} (ha : a ∈ m ^ i)
    (hx : a ∈ I ⊔ m ^ (i+1)) :
    project m I ⟨monomial i a, reesAlgebra.monomial_mem.mpr ha⟩ = 0 := by
  obtain ⟨b, hb, c, hc, hbc⟩ := Submodule.mem_sup.mp hx
  have hci : c ∈ m ^ i := Ideal.pow_le_pow_right i.le_succ hc
  have hbi : b ∈ m ^ i := by
    rw [eq_sub_of_add_eq hbc]
    exact (m ^ i).sub_mem ha hci
  rw [project_zero]
  refine ⟨⟨monomial i b, reesAlgebra.monomial_mem.mpr hbi⟩, ?_, ?_⟩
  · intro j
    change (monomial i b).coeff j ∈ I
    rw [Polynomial.coeff_monomial, Finsupp.single_apply]
    split
    · exact hb
    · exact I.zero_mem
  · intro j
    change (monomial i a - monomial i b).coeff j ∈ _
    rw [← map_sub, sub_eq_of_eq_add' hbc.symm, Polynomial.coeff_monomial, Finsupp.single_apply]
    split
    · subst j; exact hc
    · exact Ideal.zero_mem _

theorem ker_project (m I : Ideal R) (f : reesAlgebra m) :
    f ∈ LinearMap.ker (project m I) ↔ ∀ i : ℕ, f.val.coeff i ∈ I ⊔ m ^ (i+1) := by
  rw [LinearMap.mem_ker]
  constructor
  · intro hf i
    obtain ⟨g, hg, hfg⟩ := (project_zero m I f).mp hf
    apply Submodule.mem_sup.mpr
    refine ⟨g.val.coeff i, hg i, (f-g).val.coeff i, hfg i, ?_⟩
    change g.val.coeff i + (f.val - g.val).coeff i = _
    rw [coeff_sub, add_sub_cancel]
  · intro hf
    rw [reesAlgebra.as_sum_support f, map_sum]
    exact Finset.sum_eq_zero fun i _ => project_monomial (f.property i) (hf i)

theorem length_form (m I : Ideal R) {N : ℕ} (h : m ^ N ≤ I) :
    length R (Gr m ⧸ formIdeal m I) = length R (R ⧸ I) := by
  have he : LinearMap.ker (project m I) = LinearMap.ker (layers m I N) := by
    ext f
    rw [ker_project, ker_layers m I h]
  rw [← ((project m I).quotKerEquivOfSurjective (project_surjective m I)).length_eq,
    he, ((layers m I N).quotKerEquivOfSurjective (layers_surjective m I N)).length_eq,
    Module.length_pi_of_fintype, Fin.sum_univ_eq_sum_range (fun i => length R (LinearMap.ker (step m I i))),
    ← sum_layers, sup_eq_left.mpr h]

theorem length_power_le (m I : Ideal R) {N : ℕ} (h : m ^ N ≤ I) (n : ℕ) :
    length R (R ⧸ I ^ n) ≤ length R (Gr m ⧸ formIdeal m I ^ n) := by
  have hn : m ^ (N*n) ≤ I ^ n := by rw [pow_mul]; exact Ideal.pow_right_mono h n
  rw [← length_form m (I ^ n) hn]
  exact Module.length_le_of_surjective
    (Ideal.Quotient.factorₐ R (power_le m I n)).toLinearMap
    (Ideal.Quotient.factor_surjective (power_le m I n))

theorem monomial_power {m : Ideal R} (i : ℕ) {a : R} (ha : a ∈ m ^ i) :
    toGr m ⟨monomial i a, reesAlgebra.monomial_mem.mpr ha⟩ ∈ formIdeal m m ^ i := by
  induction i generalizing a with
  | zero => simp
  | succ i ih =>
    have h' : a ∈ m * m ^ i := by simpa only [pow_succ'] using ha
    induction h' using Submodule.mul_induction_on' with
    | mem_mul_mem b hb c hc =>
      let f : reesAlgebra m := ⟨monomial 1 b, reesAlgebra.monomial_mem.mpr (by simpa using hb)⟩
      let g : reesAlgebra m := ⟨monomial i c, reesAlgebra.monomial_mem.mpr hc⟩
      have hf : f ∈ coeffIdeal m m := by
        intro j
        change (monomial 1 b).coeff j ∈ m
        rw [coeff_monomial, Finsupp.single_apply]
        split
        · exact hb
        · exact m.zero_mem
      have he : (⟨monomial (i+1) (b*c), reesAlgebra.monomial_mem.mpr ha⟩ : reesAlgebra m) = f * g := by
        apply Subtype.ext
        change monomial (i+1) (b*c) = monomial 1 b * monomial i c
        rw [monomial_mul_monomial, add_comm]
      rw [he, map_mul, pow_succ']
      exact Ideal.mul_mem_mul (Ideal.mem_map_of_mem (toGr m) hf) (ih hc)
    | add b hb c hc ib ic =>
      have hb' : b ∈ m ^ (i+1) := by rwa [pow_succ']
      have hc' : c ∈ m ^ (i+1) := by rwa [pow_succ']
      have he : (⟨monomial (i+1) (b+c), reesAlgebra.monomial_mem.mpr ha⟩ : reesAlgebra m) =
          ⟨monomial (i+1) b, reesAlgebra.monomial_mem.mpr hb'⟩ +
          ⟨monomial (i+1) c, reesAlgebra.monomial_mem.mpr hc'⟩ := by
        apply Subtype.ext
        exact map_add _ _ _
      rw [he, map_add]
      exact Ideal.add_mem _ (ib hb') (ic hc')

theorem form_pow (m : Ideal R) (n : ℕ) : formIdeal m (m ^ n) = formIdeal m m ^ n := by
  refine le_antisymm ?_ (power_le m m n)
  intro y hy
  obtain ⟨f, hf, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ (toGr_surj m)).mp hy
  rw [reesAlgebra.as_sum_support f, map_sum]
  apply Ideal.sum_mem
  intro i _
  by_cases hi : n ≤ i
  · exact Ideal.pow_le_pow_right hi (monomial_power i (f.property i))
  · have hc : f.val.coeff i ∈ m ^ (i+1) := Ideal.pow_le_pow_right (by omega : i+1 ≤ n) (hf i)
    have hz : toGr m ⟨monomial i (f.val.coeff i), reesAlgebra.monomial_coeff_mem f i⟩ = 0 := by
      rw [← map_zero (toGr m), toGr_eq, sub_zero]
      intro j
      change (monomial i (f.val.coeff i)).coeff j ∈ _
      rw [coeff_monomial, Finsupp.single_apply]
      split
      · subst j; exact hc
      · exact Ideal.zero_mem _
    rw [hz]
    exact Ideal.zero_mem _

theorem form_mono (m : Ideal R) {I J : Ideal R} (h : I ≤ J) :
    formIdeal m I ≤ formIdeal m J :=
  Ideal.map_mono (show coeffIdeal m I ≤ coeffIdeal m J from fun _ hf i => h (hf i))

instance (m : Ideal R) [IsNoetherianRing R] : IsNoetherianRing (Gr m) := by
  unfold Gr
  infer_instance

open IsLocalRing
variable [IsLocalRing R]

/-- The coefficient action on the associated graded ring factors through
the residue field, even when R itself has no coefficient field. -/
def residueMap : ResidueField R →+* Gr (maximalIdeal R) :=
  Ideal.Quotient.lift (maximalIdeal R) (algebraMap R (Gr (maximalIdeal R))) (by
    intro x hx
    let m := maximalIdeal R
    change Ideal.Quotient.mk (m.map (algebraMap R (reesAlgebra m)))
      (algebraMap R (reesAlgebra m) x) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hx))

instance : Algebra (ResidueField R) (Gr (maximalIdeal R)) := residueMap.toAlgebra

instance : IsScalarTower R (ResidueField R) (Gr (maximalIdeal R)) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

theorem length_residue (D : Ideal (Gr (maximalIdeal R))) :
    length R (Gr (maximalIdeal R) ⧸ D) =
      length (ResidueField R) (Gr (maximalIdeal R) ⧸ D) :=
  Module.length_eq_of_surjective (by rw [ResidueField.algebraMap_eq]; exact residue_surjective)

theorem finite_degree_zero :
    Module.Finite (ResidueField R)
      (Gr (maximalIdeal R) ⧸ formIdeal (maximalIdeal R) (maximalIdeal R)) := by
  have he : length (ResidueField R)
      (Gr (maximalIdeal R) ⧸ formIdeal (maximalIdeal R) (maximalIdeal R)) = 1 := by
    rw [← length_residue, length_form _ _ (N := 1) (pow_one _).le]
    change length R (ResidueField R) = 1
    have hs : Function.Surjective (algebraMap R (ResidueField R)) := residue_surjective
    rw [Module.length_eq_of_surjective (M := ResidueField R) hs]
    exact Module.length_eq_one _ _
  have hfin := Module.length_ne_top_iff.mp (he.trans_ne (by simp))
  have := (isFiniteLength_iff_isNoetherian_isArtinian.mp hfin).1
  infer_instance

variable [IsNoetherianRing R]

theorem finite_form (I : Ideal R) {N : ℕ} (h : maximalIdeal R ^ N ≤ I) :
    Module.Finite (ResidueField R) (Gr (maximalIdeal R) ⧸ formIdeal (maximalIdeal R) I) := by
  let m := maximalIdeal R
  have hle : formIdeal m m ^ N ≤ formIdeal m I := (power_le m m N).trans (form_mono m h)
  have := finite_degree_zero (R := R)
  have := Contraction.finite_pow (ResidueField R) (formIdeal m m) N
  exact Module.Finite.of_surjective
    (Ideal.Quotient.factorₐ (ResidueField R) hle).toLinearMap (Ideal.Quotient.factor_surjective hle)

theorem length_form_finrank (I : Ideal R) {N : ℕ} (h : maximalIdeal R ^ N ≤ I) :
    length R (R ⧸ I) =
      (finrank (ResidueField R) (Gr (maximalIdeal R) ⧸ formIdeal (maximalIdeal R) I) : ℕ∞) := by
  have := finite_form I h
  rw [← length_form _ _ h, length_residue, Module.length_eq_finrank]

theorem length_power_finrank (I : Ideal R) {N : ℕ} (h : maximalIdeal R ^ N ≤ I) (n : ℕ) :
    length R (R ⧸ I ^ n) ≤ (finrank (ResidueField R)
      (Gr (maximalIdeal R) ⧸ formIdeal (maximalIdeal R) I ^ n) : ℕ∞) := by
  have := finite_form I h
  have := Contraction.finite_pow (ResidueField R) (formIdeal (maximalIdeal R) I) n
  rw [← Module.length_eq_finrank, ← length_residue]
  exact length_power_le _ _ h n

theorem length_maximal_finrank (n : ℕ) :
    length R (R ⧸ maximalIdeal R ^ n) = (finrank (ResidueField R)
      (Gr (maximalIdeal R) ⧸ formIdeal (maximalIdeal R) (maximalIdeal R) ^ n) : ℕ∞) := by
  rw [← form_pow]
  exact length_form_finrank _ (N := n) le_rfl

theorem primary_transfer {I : Ideal R} (h : I.radical = maximalIdeal R) :
    Module.Finite (ResidueField R) (Gr (maximalIdeal R) ⧸ formIdeal (maximalIdeal R) I) ∧
    length R (R ⧸ I) =
      (finrank (ResidueField R) (Gr (maximalIdeal R) ⧸ formIdeal (maximalIdeal R) I) : ℕ∞) ∧
    ∀ n : ℕ, length R (R ⧸ I ^ n) ≤ (finrank (ResidueField R)
      (Gr (maximalIdeal R) ⧸ formIdeal (maximalIdeal R) I ^ n) : ℕ∞) := by
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg h.ge (IsNoetherian.noetherian _)
  exact ⟨finite_form I hN, length_form_finrank I hN, length_power_finrank I hN⟩

#print axioms power_le
#print axioms sum_layers
#print axioms layers_surjective
#print axioms ker_project
#print axioms length_form
#print axioms length_power_le
#print axioms form_pow
#print axioms finite_form
#print axioms length_form_finrank
#print axioms length_power_finrank
#print axioms length_maximal_finrank
#print axioms primary_transfer

end Orthant.Form
end
