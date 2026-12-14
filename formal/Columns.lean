import Sharp

/-!
A discrete upper set may leave extra lattice holes inside the convex upper set.
We use its first occupied exponent as majorant before expanding Stirling weights.
The height axis is always 0 and never belongs to the set of suppressed variables.
-/

open OrthantSlabs OrthantTiling Orthant.Stirling Finset MeasureTheory
open scoped Classical
noncomputable section
namespace Corner
variable {d p : ℕ}

def CofinalBox (E : Set (Fin d → ℕ)) : Prop :=
  ∃ B : ℕ, ∀ z, (∃ j, B ≤ z j) → z ∈ E

def column (m : Lattice p) (t : ℕ) : Fin (p+1) → ℕ :=
  Fin.cons t (fun j => m j)

@[simp] lemma column_zero (m : Lattice p) (t : ℕ) : column m t 0 = t := rfl
@[simp] lemma column_succ (m : Lattice p) (t : ℕ) (j : Fin p) : column m t j.succ = m j := rfl

theorem column_cast (m : Lattice p) (t : ℕ) :
    (fun j => (column m t j : ℝ)) = col 0 t (embed m) := by
  funext j
  cases j using Fin.succAboveCases (0 : Fin (p+1)) with
  | x => rw [col_i]; rfl
  | p j => rw [col_j]; rfl

variable {E : Set (Fin (p+1) → ℕ)} (hE : CofinalBox E)

theorem first_hit (hE : CofinalBox E) (m : Lattice p) : ∃ t, column m t ∈ E := by
  obtain ⟨B,hB⟩ := hE
  exact ⟨B,hB _ ⟨0,le_rfl⟩⟩

def steps (hE : CofinalBox E) (m : Lattice p) : ℕ := Nat.find (first_hit hE m)

theorem below_steps (hs : IsUpperSet E) (m : Lattice p) (t : ℕ) :
    column m t ∉ E ↔ t < steps hE m := by
  constructor
  · intro h
    refine lt_of_not_ge fun hge => h (hs ?_ (Nat.find_spec (first_hit hE m)))
    intro j
    cases j using Fin.cases with
    | zero => exact hge
    | succ k => exact le_rfl
  · intro h hmem
    exact h.not_ge (Nat.find_min' (first_hit hE m) hmem)

def lengthTable (E : Set (Fin (p+1) → ℕ)) (S : Finset (Fin p)) : ℝ :=
  ({m : Fin (p+1) → ℕ | m ∉ E ∧ ∀ i : Fin p, i ∉ S → m i.succ = 0}.ncard : ℝ)

theorem steps_table (hs : IsUpperSet E) {A : Finset (Lattice p)}
    (hz : ∀ m ∉ A, steps hE m = 0) (S : Finset (Fin p)) :
    Orthant.Calibration.table A Finsupp.support (fun m => (steps hE m : ℝ)) S =
      lengthTable E S := by
  let D : Finset (Key p) := A.sigma
    (fun m => range (if m.support ⊆ S then steps hE m else 0))
  let B := {m : Fin (p+1) → ℕ | m ∉ E ∧ ∀ i : Fin p, i ∉ S → m i.succ = 0}
  let f := fun w : Key p => column w.1 w.2
  have he (w : Key p) : w ∈ D ↔ f w ∈ B := by
    have hsupp : (∀ i : Fin p, i ∉ S → column w.1 w.2 i.succ = 0) ↔ w.1.support ⊆ S := by
      simp only [column_succ,subset_iff,Finsupp.mem_support_iff]
      exact forall_congr' fun _ => by tauto
    change w ∈ A.sigma _ ↔ column w.1 w.2 ∉ E ∧ _
    rw [mem_sigma,mem_range,below_steps hE hs,hsupp]
    by_cases h : w.1.support ⊆ S
    · rw [ite_eq_left h,and_iff_left h]
      refine ⟨fun h => h.2,fun ht => ⟨?_,ht⟩⟩
      by_contra hn
      rw [hz w.1 hn] at ht
      omega
    · simp [h]
  have hcard : (D : Set (Key p)).ncard = B.ncard := by
    refine Set.ncard_congr (fun w _ => f w) (fun w hw => (he w).mp hw) ?_ ?_
    · rintro ⟨m,t⟩ ⟨n,u⟩ _ _ h
      have hm : m = n := by ext j; exact congrFun h j.succ
      have ht : t = u := congrFun h 0
      rw [hm,ht]
    · intro z hz'
      let m : Lattice p := Finsupp.equivFunOnFinite.symm (fun j => z j.succ)
      have hf : f ⟨m,z 0⟩ = z := by
        funext j
        cases j using Fin.cases with
        | zero => rfl
        | succ j => exact congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (fun k => z k.succ)) j
      exact ⟨_, (he _).mpr (hf.symm ▸ hz'),hf⟩
  change _ = (B.ncard : ℝ)
  rw [← hcard,Set.ncard_coe_finset]
  simp [D,card_sigma,Orthant.Calibration.table,apply_ite Nat.cast]


theorem steps_finite (hE : CofinalBox E) (hs : IsUpperSet E) :
    (Function.support (fun m => (steps hE m : ℝ))).Finite := by
  obtain ⟨B,hB⟩ := (show CofinalBox E from hE)
  refine (Orthant.Calibration.simplex (univ : Finset (Fin p)) (p*B+1)).finite_toSet.subset ?_
  intro m hm
  have h : column m 0 ∉ E := (below_steps hE hs m 0).mpr (Nat.pos_of_ne_zero
    (fun h => hm (by simp [h])))
  have hb (j : Fin p) : m j ≤ B := le_of_not_gt (fun h' => h (hB _ ⟨j.succ,h'.le⟩))
  apply Orthant.Calibration.mem_simplex.mpr
  refine ⟨?_,subset_univ _⟩
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  exact Nat.lt_succ_of_le ((sum_le_sum (s:=univ) (fun j _ => hb j)).trans_eq (by simp))

theorem projection_rule (hE : CofinalBox E) (hs : IsUpperSet E)
    {K : Set (Vec (p+1))} (hK : Convex ℝ K) (hc : IsClosed K)
    (hu : IsUpperSet K) (hb : Bornology.IsBounded (cut K))
    (hinc : ∀ m ∈ E, (fun j => (m j : ℝ)) ∈ K) :
    volume.real (cut K) ≤ rule (lengthTable E) univ := by
  let i : Fin (p+1) := 0
  let g := fun m => (steps hE m : ℝ)
  have hfg (m : Lattice p) : height i K (embed m) ≤ g m := by
    have hy : 0 ≤ embed m := fun _ => Nat.cast_nonneg _
    refine (height_min i hc hu hb hy).2 ⟨Nat.cast_nonneg _,?_⟩
    have hm := hinc _ (show column m (steps hE m) ∈ E from Nat.find_spec (first_hit hE m))
    rw [column_cast] at hm
    exact hm
  have hbound : Bornology.IsBounded (Set.Ici (0 : Vec p) ∩ Function.support (height i K)) := by
    apply (sectionZero_bounded hb i).subset
    intro y hy
    exact (below_height i hc hu hb hy.1 le_rfl).mpr
      (lt_of_le_of_ne (height_nn _ _ _) (Ne.symm hy.2))
  obtain ⟨n,hx,hz⟩ := Orthant.Rule.support_cutoff hbound (steps_finite hE hs)
  obtain ⟨hint,he⟩ := height_integral i hc hb
  have h := Orthant.Rule.quadrature n (height_convex i hc hu hK hb) hint.integrableOn hx hfg hz
  rw [he] at h
  have hz' : ∀ m ∉ Orthant.Calibration.simplex univ n, steps hE m = 0 := by
    intro m hm
    exact Nat.cast_eq_zero.mp (hz m hm)
  exact h.trans_eq (congrArg (fun f => rule f univ) (funext (steps_table hE hs hz')))

end Corner
#print axioms Corner.steps_table
#print axioms Corner.steps_finite
#print axioms Corner.projection_rule
