import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.Filtration
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic.Ring

/-! A lower bound on the growth of lengths from prime chains and Artin–Rees. -/

open IsLocalRing
noncomputable section
namespace Orthant.Growth

variable {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]

private lemma artin (P : Ideal R) [hp : P.IsPrime] {x : R} (hx : x ∉ P) :
    ∃ c : ℕ, ∀ (n : ℕ) (r : R), r*x ∈ P ⊔ maximalIdeal R ^ (n+c) →
      r ∈ P ⊔ maximalIdeal R ^ n := by
  let m := maximalIdeal R
  let N := P ⊔ Ideal.span {x}
  obtain ⟨c,hc⟩ := Ideal.exists_pow_inf_eq_pow_smul m N
  refine ⟨c,fun n r hr => ?_⟩
  obtain ⟨a,ha,b,hb,hab⟩ := Submodule.mem_sup.mp hr
  have hN : b ∈ N := by
    have h : r*x ∈ N := Ideal.mem_sup_right (Ideal.mem_span_singleton'.mpr ⟨r,rfl⟩)
    rw [← hab] at h
    exact (N.add_mem_iff_right (Ideal.mem_sup_left ha)).mp h
  have har : m^(n+c) ⊓ N ≤ m^n * N := by
    have ht := hc (n+c) (Nat.le_add_left _ _)
    change (m^(n+c) * ⊤) ⊓ N = m^(n+c-c) * (m^c * ⊤ ⊓ N) at ht
    rw [Nat.add_sub_cancel,Ideal.mul_top] at ht
    rw [ht]
    exact Ideal.mul_mono le_rfl inf_le_right
  have hd : b ∈ m^n * N := har ⟨hb,hN⟩
  unfold N at hd
  rw [Ideal.mul_sup] at hd
  obtain ⟨u,hu,v,hv,huv⟩ := Submodule.mem_sup.mp hd
  obtain ⟨w,hw,rfl⟩ := Ideal.mem_mul_span_singleton.mp hv
  have hp' : (r-w)*x ∈ P := by
    rw [sub_mul, ← hab, ← huv, ← add_assoc, add_sub_cancel_right]
    exact P.add_mem ha (Ideal.mul_le_right hu)
  exact Submodule.mem_sup.mpr ⟨r-w,(hp.mem_or_mem hp').resolve_right hx,w,hw,sub_add_cancel _ _⟩

theorem finite_length (R : Type*) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] (n : ℕ) :
    Module.length R (R ⧸ maximalIdeal R ^ n) ≠ ⊤ := by
  let m := maximalIdeal R
  by_cases hn : n = 0
  · rw [hn, pow_zero, Ideal.one_eq_top, Module.length_quotient]
    simp
  have h : IsArtinianRing (R ⧸ m^n) := by
    apply quotient_artinian_of_mem_minimalPrimes_of_isLocalRing
    refine ⟨⟨inferInstance,Ideal.pow_le_self hn⟩,?_⟩
    intro p hp _
    have : p.IsPrime := hp.1
    exact Ideal.IsPrime.le_of_pow_le hp.2
  rw [Module.length_eq_of_surjective (R := R ⧸ m^n) (M := R ⧸ m^n)
    (Ideal.Quotient.mk_surjective (I := m^n))]
  exact Module.length_ne_top

def L (P : Ideal R) (n : ℕ) : ℕ :=
  (Module.length R (R ⧸ (P ⊔ maximalIdeal R ^ n))).toNat

private lemma finite_sup (P : Ideal R) (n : ℕ) :
    Module.length R (R ⧸ (P ⊔ maximalIdeal R ^ n)) ≠ ⊤ := by
  apply ne_top_of_le_ne_top (finite_length R n)
  rw [Module.length_quotient, Module.length_quotient]
  exact Order.coheight_anti le_sup_right

private lemma L_mono (P : Ideal R) : Monotone (L P) := by
  intro a b hab
  apply ENat.toNat_le_toNat _ (finite_sup _ _)
  rw [Module.length_quotient, Module.length_quotient]
  exact Order.coheight_anti (sup_le_sup_left (Ideal.pow_le_pow_right hab) _)

private lemma L_pos (P : Ideal R) [P.IsPrime] {n : ℕ} (hn : 1 ≤ n) : 1 ≤ L P n := by
  have hne : P ⊔ maximalIdeal R ^ n ≠ ⊤ :=
    ne_top_of_le_ne_top (Ideal.IsPrime.ne_top' (I := maximalIdeal R))
      (sup_le (le_maximalIdeal Ideal.IsPrime.ne_top') (Ideal.pow_le_self (by omega)))
  have : Nontrivial (R ⧸ (P ⊔ maximalIdeal R ^ n)) := Ideal.Quotient.nontrivial_iff.mpr hne
  exact ENat.toNat_pos Module.length_pos.ne' (finite_sup P n)

/-- Along a strict inclusion of primes, the next length sequence gives
a lower bound for a fixed forward difference of the current one. -/
theorem step {P Q : Ideal R} [P.IsPrime] (h : P < Q) :
    ∃ c : ℕ, ∀ n : ℕ, L P n + L Q n ≤ L P (n+c) := by
  obtain ⟨x,hx,hx'⟩ := Set.exists_of_ssubset (show (↑P : Set R) ⊂ ↑Q from h)
  obtain ⟨c,hc⟩ := artin P hx'
  refine ⟨c,fun n => ?_⟩
  let A := P ⊔ maximalIdeal R ^ (n+c)
  let B := Q ⊔ maximalIdeal R ^ n
  have hab : A ≤ B := sup_le_sup h.le (Ideal.pow_le_pow_right (Nat.le_add_right _ _))
  let g := Submodule.factor hab
  let f : R →ₗ[R] (R ⧸ A) := A.mkQ.comp (LinearMap.mul R R x)
  have hker : f.ker ≤ P ⊔ maximalIdeal R ^ n := by
    intro r hr
    apply hc n r
    rw [mul_comm]
    exact (Submodule.Quotient.mk_eq_zero A).mp (LinearMap.mem_ker.mp hr)
  have hrange : f.range ≤ g.ker := by
    rintro _ ⟨r,rfl⟩
    apply LinearMap.mem_ker.mpr
    change Submodule.factor hab (A.mkQ (x*r)) = 0
    rw [Submodule.factor_mk]
    exact (Submodule.Quotient.mk_eq_zero B).mpr (Ideal.mem_sup_left (Q.mul_mem_right _ hx))
  have hlen : Module.length R (R ⧸ (P ⊔ maximalIdeal R ^ n)) ≤ Module.length R g.ker := by
    calc
      _ ≤ Module.length R (R ⧸ f.ker) := by
        rw [Module.length_quotient, Module.length_quotient]
        exact Order.coheight_anti hker
      _ = Module.length R f.range := f.quotKerEquivRange.length_eq
      _ ≤ _ := by
        rw [Module.length_submodule, Module.length_submodule]
        exact Order.height_mono hrange
  have hs : Module.length R (R ⧸ A) = Module.length R g.ker + Module.length R (R ⧸ B) :=
    Module.length_eq_add_of_exact g.ker.subtype g (Submodule.subtype_injective _)
      (Submodule.factor_surjective hab) (LinearMap.exact_subtype_ker_map g)
  unfold L
  rw [← ENat.toNat_add (finite_sup P n) (finite_sup Q n)]
  exact ENat.toNat_le_toNat ((add_le_add_left hlen _).trans_eq hs.symm) (finite_sup _ _)

/-- It is convenient to allow a fixed dilation of the argument during
induction. At each link of the prime chain we sum n forward differences. -/
private theorem chain {d : ℕ} (p : Fin (d+1) → PrimeSpectrum R) (hp : StrictMono p) :
    ∃ b : ℕ, 1 ≤ b ∧ ∀ n : ℕ, 1 ≤ n → n^d ≤ L (p 0).asIdeal (b*n) := by
  induction d with
  | zero =>
    refine ⟨1,le_rfl,fun n hn => ?_⟩
    rw [one_mul,pow_zero]
    exact L_pos _ hn
  | succ d ih =>
    let P := (p 0).asIdeal
    let Q := (p (Fin.succ 0)).asIdeal
    have h : P < Q := hp (Fin.succ_pos 0)
    obtain ⟨c,hc⟩ := step h
    obtain ⟨b,hb,hb'⟩ := ih (fun i => p i.succ) fun _ _ hij => hp (Fin.succ_lt_succ_iff.mpr hij)
    refine ⟨b+c,by omega,fun n hn => ?_⟩
    have hi (j : ℕ) : n^d * j ≤ L P (b*n+c*j) := by
      induction j with
      | zero => simp
      | succ j ih =>
        have hQ : n^d ≤ L Q (b*n+c*j) :=
          (hb' n hn).trans (L_mono Q (Nat.le_add_right _ _))
        rw [Nat.mul_succ,Nat.mul_succ,← Nat.add_assoc]
        exact (Nat.add_le_add ih hQ).trans (hc _)
    rw [pow_succ,add_mul]
    exact hi n

theorem growth_lower (R : Type*) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    {d : ℕ} (hd : (d : WithBot ℕ∞) ≤ ringKrullDim R) :
    ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → n^d ≤ C * (Module.length R (R ⧸ maximalIdeal R ^ n)).toNat := by
  obtain ⟨l,hl⟩ := Order.le_krullDim_iff.mp (show (d : WithBot ℕ∞) ≤
    Order.krullDim (PrimeSpectrum R) from hd)
  subst d
  obtain ⟨b,hb,hb'⟩ := chain l.toFun l.strictMono
  let P := (l.toFun 0).asIdeal
  refine ⟨(b*2)^l.length,fun n hn => ?_⟩
  have hle : L P n ≤ (Module.length R (R ⧸ maximalIdeal R ^ n)).toNat := by
    apply ENat.toNat_le_toNat _ (finite_length R n)
    rw [Module.length_quotient,Module.length_quotient]
    exact Order.coheight_anti le_sup_right
  apply le_trans _ (Nat.mul_le_mul_left _ hle)
  by_cases h : b ≤ n
  · have hj := Nat.div_pos h hb
    have hn' : n ≤ b * 2 * (n / b) := by
      rw [Nat.mul_assoc]
      exact (Nat.lt_mul_div_succ n hb).le.trans (Nat.mul_le_mul_left b (by omega))
    have hpow := Nat.pow_le_pow_left hn' l.length
    rw [mul_pow] at hpow
    exact hpow.trans (Nat.mul_le_mul_left _
      ((hb' (n / b) hj).trans (L_mono P (Nat.mul_div_le n b))))
  · exact (Nat.pow_le_pow_left (show n ≤ b*2 by omega) _).trans
      (Nat.le_mul_of_pos_right _ (L_pos P hn))

#print axioms finite_length
#print axioms step
#print axioms growth_lower

end Orthant.Growth
