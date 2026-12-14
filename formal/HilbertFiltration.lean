import HilbertDifferences
import Form
import Mathlib.RingTheory.Filtration

open Module Filter IsLocalRing
noncomputable section
namespace Orthant.Hilbert

variable {R : Type*} [CommRing R] {I : Ideal R}

/-- For two submodules A and B, use multiplication by x to pair the two
quotients. The kernel and cokernel of the resulting two-term complex
have colengths balancing those of A and B. -/
theorem graph_length (A B : Submodule R R) (x : R) :
    length R (R ⧸ A) + length R (R ⧸ B) =
      length R (R ⧸ (A ⊓ B.comap (LinearMap.mulLeft R x))) +
      length R (R ⧸ (B ⊔ A.map (LinearMap.mulLeft R x))) := by
  let u := LinearMap.mulLeft R x
  let H := B ⊔ A.map u
  let f := A.mkQ.prod (B.mkQ.comp u)
  let l := A.liftQ (H.mkQ.comp u) (by
    intro a ha
    apply LinearMap.mem_ker.mpr
    apply (Submodule.Quotient.mk_eq_zero H).mpr
    exact (show A.map u ≤ H from le_sup_right) (Submodule.mem_map_of_mem ha))
  let g := (-l).coprod (Submodule.factor (show B ≤ H from le_sup_left))
  have hg (a b : R) : g (A.mkQ a, B.mkQ b) = H.mkQ (b - u a) := by
    change -H.mkQ (u a) + H.mkQ b = H.mkQ (b - u a)
    rw [map_sub, sub_eq_neg_add]
  have hs : Function.Surjective g := by
    intro z
    obtain ⟨b, rfl⟩ := H.mkQ_surjective z
    exact ⟨(A.mkQ 0, B.mkQ b), by rw [hg, map_zero, sub_zero]⟩
  have he : Function.Exact f g := by
    rintro ⟨a', b'⟩
    obtain ⟨a, rfl⟩ := A.mkQ_surjective a'
    obtain ⟨b, rfl⟩ := B.mkQ_surjective b'
    constructor
    · rw [hg, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      intro h
      obtain ⟨c, hc, _, ⟨v, hv, rfl⟩, heq⟩ := Submodule.mem_sup.mp h
      refine ⟨a + v, Prod.ext ?_ ?_⟩
      · change A.mkQ (a + v) = A.mkQ a
        rw [map_add, show A.mkQ v = 0 from (Submodule.Quotient.mk_eq_zero A).mpr hv, add_zero]
      · change B.mkQ (u (a+v)) = B.mkQ b
        symm
        apply (Submodule.Quotient.eq B).mpr
        rw [map_add, ← sub_sub, ← heq, add_sub_cancel_right]
        exact hc
    · rintro ⟨y, hy⟩
      rw [← hy]
      change g (A.mkQ y, B.mkQ (u y)) = 0
      rw [hg, sub_self, map_zero]
  have hk : LinearMap.ker f = A ⊓ B.comap u := by
    ext y
    change (A.mkQ y, B.mkQ (u y)) = (0,0) ↔ y ∈ A ∧ u y ∈ B
    rw [Prod.mk.injEq, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Submodule.Quotient.mk_eq_zero]
  have hl := Module.length_eq_add_of_exact g.ker.subtype g (Submodule.subtype_injective _)
    hs (LinearMap.exact_subtype_ker_map _)
  rw [Module.length_prod, LinearMap.exact_iff.mp he, ← f.quotKerEquivRange.length_eq, hk] at hl
  exact hl

def colen (A : Submodule R R) : ℝ := (length R (R ⧸ A)).toNat

theorem graph_colen (A B : Submodule R R) (x : R)
    (ha : length R (R ⧸ A) ≠ ⊤) (hb : length R (R ⧸ B) ≠ ⊤) :
    colen A + colen B = colen (A ⊓ B.comap (LinearMap.mulLeft R x)) +
      colen (B ⊔ A.map (LinearMap.mulLeft R x)) := by
  have h := graph_length A B x
  have hk := ne_top_of_le_ne_top (show length R (R ⧸ A) + length R (R ⧸ B) ≠ ⊤ by simp [ha, hb])
    (le_self_add.trans h.symm.le)
  have hh := ne_top_of_le_ne_top (show length R (R ⧸ A) + length R (R ⧸ B) ≠ ⊤ by simp [ha, hb])
    (le_add_self.trans h.symm.le)
  unfold colen
  rw [← Nat.cast_add, ← Nat.cast_add, ← ENat.toNat_add ha hb, ← ENat.toNat_add hk hh, h]

def shift (F : I.Filtration R) : I.Filtration R where
  N n := F.N (n+1)
  mono n := F.mono (n+1)
  smul_le n := F.smul_le (n+1)

def pull (F : I.Filtration R) (x : R) : I.Filtration R where
  N n := (F.N n).comap (LinearMap.mulLeft R x)
  mono n := Submodule.comap_mono (F.mono n)
  smul_le n := (Submodule.smul_comap_le_comap_smul _ _ _).trans
    (Submodule.comap_mono (F.smul_le n))

def push (F : I.Filtration R) (x : R) : I.Filtration R where
  N n := (F.N n).map (LinearMap.mulLeft R x)
  mono n := Submodule.map_mono (F.mono n)
  smul_le n := by
    rw [← Submodule.map_smul'']
    exact Submodule.map_mono (F.smul_le _)

def upperKernel (F G : I.Filtration R) (x : R) := F ⊓ pull (shift G) x
def lowerCoker (F G : I.Filtration R) (x : R) := shift G ⊔ push F x

/-- Length of the layer F_n / G_n, written as a difference of colengths. -/
def layer (F G : I.Filtration R) (n : ℕ) := colen (G.N n) - colen (F.N n)

/-- A generator already eliminated in the induction acts by zero on every
graded piece of the pair. -/
def Killed (F G : I.Filtration R) (x : R) : Prop :=
  ∀ n a, a ∈ F.N n → x * a ∈ G.N (n+1)

theorem shift_stable {F : I.Filtration R} (hF : F.Stable) : (shift F).Stable := by
  obtain ⟨N, h⟩ := hF
  exact ⟨N, fun n hn => h (n+1) (Nat.le_succ_of_le hn)⟩

theorem lower_le_kernel {F G : I.Filtration R} (hGF : G ≤ F) {x : R} (hx : x ∈ I) :
    G ≤ upperKernel F G x := by
  exact le_inf hGF (show G ≤ pull (shift G) x from
    fun n _ ha => G.smul_le n (Submodule.smul_mem_smul hx ha))

theorem coker_le_upper {F G : I.Filtration R} (hGF : G ≤ F) {x : R} (hx : x ∈ I) :
    lowerCoker F G x ≤ shift F := by
  apply sup_le
  · exact fun n => hGF (n+1)
  · intro n
    apply Submodule.map_le_iff_le_comap.mpr
    exact fun _ ha => F.smul_le n (Submodule.smul_mem_smul hx ha)

theorem finite_of_le {A B : Submodule R R} (h : A ≤ B)
    (ha : length R (R ⧸ A) ≠ ⊤) : length R (R ⧸ B) ≠ ⊤ :=
  ne_top_of_le_ne_top ha
    (Module.length_le_of_surjective (Submodule.factor h) (Submodule.factor_surjective h))

theorem layer_diff (F G : I.Filtration R) (hGF : G ≤ F)
    (hfin : ∀ n, length R (R ⧸ G.N n) ≠ ⊤) (x : R) (n : ℕ) :
    layer F G (n+1) - layer F G n =
      layer (shift F) (lowerCoker F G x) n - layer (upperKernel F G x) G n := by
  have he := graph_colen (F.N n) (G.N (n+1)) x (finite_of_le (hGF n) (hfin n)) (hfin _)
  change colen (F.N n) + colen (G.N (n+1)) =
    colen ((upperKernel F G x).N n) + colen ((lowerCoker F G x).N n) at he
  unfold layer
  change _ = colen ((lowerCoker F G x).N n) - colen (F.N (n+1)) - _
  linear_combination he

theorem killed_top {T : Set R} (hT : Submodule.span R T = I)
    {F G : I.Filtration R} (hF : F.Stable) (hGF : G ≤ F)
    (hk : ∀ x ∈ T, Killed F G x) : EventualPolynomial (layer F G) := by
  obtain ⟨N, hN⟩ := hF
  refine ⟨0, eventually_atTop.mpr ⟨N+1, fun n hn => ?_⟩⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have he : F.N (n+1) = G.N (n+1) := by
    refine le_antisymm ?_ (hGF _)
    rw [← hN n (by omega)]
    apply Submodule.smul_le.mpr
    intro x hx a ha
    change x * a ∈ G.N (n+1)
    have hmem : x ∈ Submodule.span R T := hT.symm ▸ hx
    clear hx
    induction hmem using Submodule.span_induction with
    | mem x hx => exact hk x hx n a ha
    | zero => simp
    | add x y _ _ hx hy =>
      rw [add_mul]
      exact (G.N _).add_mem hx hy
    | smul r x _ hx =>
      rw [smul_mul_assoc]
      exact (G.N _).smul_mem _ hx
  rw [layer, he, sub_self, Polynomial.eval_zero]

/-- The module of a pair of stable filtrations has an eventual Hilbert
polynomial. T generates I, while s records the generators not yet known
to act by zero on the associated graded module. -/
theorem polynomial_induction [IsNoetherianRing R] {T : Set R}
    (hT : Submodule.span R T = I) (s : Set R) (hs : s.Finite) (hsT : s ⊆ T)
    (F G : I.Filtration R) (hF : F.Stable) (hGF : G ≤ F)
    (hfin : ∀ n, length R (R ⧸ G.N n) ≠ ⊤)
    (hk : ∀ x ∈ T, x ∈ s ∨ Killed F G x) : EventualPolynomial (layer F G) := by
  classical
  induction s, hs using Set.Finite.induction_on generalizing F G with
  | empty =>
    exact killed_top hT hF hGF fun x hx => (hk x hx).resolve_left (Set.notMem_empty x)
  | @insert x s _ _ ih =>
    have hs' : s ⊆ T := (Set.subset_insert x s).trans hsT
    have hx : x ∈ I := hT ▸ Submodule.subset_span (hsT (Set.mem_insert x s))
    have hkg := lower_le_kernel hGF hx
    have hfc := coker_le_upper hGF hx
    have hker : EventualPolynomial (layer (upperKernel F G x) G) := by
      apply ih hs' _ _ (hF.of_le inf_le_left) hkg hfin
      intro y hy
      rcases hk y hy with hs | hyk
      · rcases Set.mem_insert_iff.mp hs with rfl | hys
        · exact Or.inr (fun _ _ ha => ha.2)
        · exact Or.inl hys
      · exact Or.inr (fun n a ha => hyk n a ha.1)
    have hcok : EventualPolynomial (layer (shift F) (lowerCoker F G x)) := by
      apply ih hs' _ _ (shift_stable hF) hfc
      · intro n
        exact finite_of_le (show G.N (n+1) ≤ (lowerCoker F G x).N n from le_sup_left) (hfin _)
      intro y hy
      rcases hk y hy with hs | hyk
      · rcases Set.mem_insert_iff.mp hs with rfl | hys
        · right
          intro n a ha
          exact Submodule.mem_sup_right (Submodule.mem_map_of_mem (f := LinearMap.mulLeft R _) ha)
        · exact Or.inl hys
      · exact Or.inr (fun n a ha => Submodule.mem_sup_left (hyk (n+1) a ha))
    apply of_difference
    simp_rw [layer_diff F G hGF hfin x]
    exact hcok.sub hker

def adic (I : Ideal R) : I.Filtration R where
  N n := I ^ n
  mono n := Ideal.pow_le_pow_right n.le_succ
  smul_le n := by
    change I * I ^ n ≤ I ^ (n+1)
    rw [pow_succ']

theorem adic_stable (I : Ideal R) : (adic I).Stable := by
  refine ⟨0, fun n _ => ?_⟩
  change I * I ^ n = I ^ (n+1)
  rw [pow_succ']

theorem eventual_of_finite [IsNoetherianRing R] (I : Ideal R)
    (hfin : ∀ n : ℕ, length R (R ⧸ I ^ n) ≠ ⊤) :
    EventualPolynomial (fun n : ℕ => (length R (R ⧸ I ^ n)).toNat) := by
  obtain ⟨T, hT, he⟩ := Submodule.fg_def.mp (IsNoetherian.noetherian I)
  apply of_difference
  exact polynomial_induction (I := I) he T hT Set.Subset.rfl (adic I) (shift (adic I))
    (adic_stable I) (fun n => (adic I).mono n) (fun n => hfin (n+1)) (fun _ hx => Or.inl hx)

/-- The Hilbert--Samuel function of an m-primary ideal, without a separate
assumption of existence of the polynomial. -/
theorem eventual_length [IsNoetherianRing R] [IsLocalRing R] (h : I.radical = maximalIdeal R) :
    EventualPolynomial (fun n : ℕ => (length R (R ⧸ I ^ n)).toNat) := by
  apply eventual_of_finite
  obtain ⟨_, _, hp⟩ := Form.primary_transfer h
  exact fun n => ne_top_of_le_ne_top (ENat.natCast_ne_top _) (hp n)

#print axioms graph_length
#print axioms graph_colen
#print axioms layer_diff
#print axioms polynomial_induction
#print axioms eventual_of_finite
#print axioms eventual_length

end Orthant.Hilbert
end
