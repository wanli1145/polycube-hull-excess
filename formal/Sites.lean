import Heights
import Tiling

/-!
For any chosen height axis, this is a bijection between the finite column
table and the actual natural lattice of each retained coordinate section.
The ambient tuples have zeros off the section, so the same counting
function can be used for every choice of height in the averaging argument.
-/

open OrthantSlabs OrthantTiling Orthant.Stirling Finset MeasureTheory
noncomputable section
namespace Corner
variable {d p : ℕ}

def sites (K : Set (Vec d)) (S : Finset (Fin d)) : Set (Fin d → ℕ) :=
  {m | (fun j => (m j : ℝ)) ∈ cut K ∧ ∀ j, j ∉ S → m j = 0}

def counts (K : Set (Vec d)) (S : Finset (Fin d)) : ℝ := (sites K S).ncard

theorem counts_univ (K : Set (Vec d)) :
    counts K univ = ({m : Fin d → ℕ | (fun j => (m j : ℝ)) ∈ cut K}.ncard : ℝ) := by
  simp [counts,sites]

lemma closed_face {K : Set (Vec d)} {r : ℕ} (e : Fin r ↪o Fin d)
    (hc : IsClosed K) : IsClosed (face K e) := by
  apply hc.preimage
  apply continuous_pi
  intro i
  unfold extend
  by_cases h : ∃ j, e j = i
  · simpa only [dite_eq_left h] using (continuous_apply h.choose : Continuous fun x : Vec r => x h.choose)
  · simp only [dite_eq_right h]; exact continuous_const

lemma rule_map {α β : Type} (g : Finset β → ℝ) (S : Finset α) (b : α ↪ β) :
    rule g (S.map b) = rule (fun T => g (T.map b)) S := by
  have h : row (S.map b) g = row S (fun T => g (T.map b)) := by
    funext k
    rw [row,row,mean,mean,powersetCard_map,sum_map,card_map]
    rfl
  rw [rule,rule,h,card_map]

variable (e : Fin (p+1) ↪o Fin d) (i : Fin (p+1))

def axes : Fin p ↪ Fin d := i.succAboveEmb.trans e.toEmbedding

lemma axes_ne (j : Fin p) : axes e i j ≠ e i :=
  fun h => i.succAbove_ne j (e.injective h)

lemma axes_mem (T : Finset (Fin p)) (j : Fin p) :
    axes e i j ∈ insert (e i) (T.map (axes e i)) ↔ j ∈ T := by
  rw [mem_insert, or_iff_right (axes_ne _ _ _),mem_map]
  exact ⟨fun ⟨k,hk,h⟩ => (axes e i).injective h ▸ hk,fun h => ⟨j,h,rfl⟩⟩

lemma extend_zero {r : ℕ} (b : Fin r ↪o Fin d) (x : Vec r)
    {j : Fin d} (hj : ¬∃ k, b k = j) : extend b x j = 0 := dite_eq_right hj

lemma extend_nn {r : ℕ} (b : Fin r ↪o Fin d) (x : Vec r) :
    0 ≤ extend b x ↔ 0 ≤ x := by
  constructor
  · intro h k
    simpa only [extend_apply,Pi.zero_apply] using h (b k)
  · intro h j
    unfold extend
    split
    · exact h _
    · exact le_rfl

lemma extend_cut {r : ℕ} (b : Fin r ↪o Fin d) (K : Set (Vec d)) (x : Vec r) :
    extend b x ∈ cut K ↔ x ∈ cut (face K b) := by
  simp only [cut, Set.mem_ofPred_eq,extend_nn,face,Set.mem_preimage]

abbrev Key (p : ℕ) := Σ _ : Lattice p, ℕ

def encode (w : Key p) (j : Fin d) : ℕ :=
  if h : ∃ k, e k = j then
    i.insertNth (α := fun _ => ℕ) w.2 (fun k => w.1 k) h.choose
  else 0

@[simp] lemma encode_e (w : Key p) (j : Fin (p+1)) :
    encode e i w (e j) = i.insertNth (α := fun _ => ℕ) w.2 (fun k => w.1 k) j := by
  have h : ∃ k, e k = e j := ⟨j,rfl⟩
  rw [encode,dite_eq_left h,e.injective h.choose_spec]

@[simp] lemma encode_i (w : Key p) : encode e i w (e i) = w.2 := by
  rw [encode_e, Fin.insertNth_apply_same]

@[simp] lemma encode_j (w : Key p) (j : Fin p) : encode e i w (axes e i j) = w.1 j := by
  change encode e i w (e (i.succAbove j)) = _
  rw [encode_e, Fin.insertNth_apply_succAbove]

lemma inj_encode : Function.Injective (encode e i) := by
  rintro ⟨m,t⟩ ⟨n,s⟩ h
  have hm : m = n := by
    ext j
    simpa only [encode_j] using congrFun h (axes e i j)
  have ht : t = s := by simpa only [encode_i] using congrFun h (e i)
  rw [hm,ht]

lemma encode_cast (w : Key p) :
    (fun j => (encode e i w j : ℝ)) = extend e (col i w.2 (embed w.1)) := by
  funext j
  by_cases hj : ∃ k, e k = j
  · obtain ⟨k,rfl⟩ := hj
    rw [extend_apply]
    cases k using Fin.succAboveCases i with
    | x => rw [encode_i,col_i]
    | p k => rw [encode_e,Fin.insertNth_apply_succAbove,col_j]; rfl
  · simp [encode,hj,extend_zero e _ hj]

lemma encode_supp (w : Key p) (T : Finset (Fin p)) :
    (∀ j, j ∉ insert (e i) (T.map (axes e i)) → encode e i w j = 0) ↔
    w.1.support ⊆ T := by
  constructor
  · intro h j hj
    by_contra hn
    have ha := h (axes e i j) (mt (axes_mem e i T j).mp hn)
    rw [encode_j] at ha
    exact (Finsupp.mem_support_iff.mp hj) ha
  · intro h j hj
    by_cases ha : ∃ k, e k = j
    · obtain ⟨k,rfl⟩ := ha
      cases k using Fin.succAboveCases i with
      | x => exact (hj (mem_insert_self _ _)).elim
      | p k =>
        change encode e i w (axes e i k) = 0
        rw [encode_j]
        exact not_ne_iff.mp (fun hk => hj ((axes_mem e i T k).mpr (h (Finsupp.mem_support_iff.mpr hk))))
    · exact dite_eq_right ha


theorem encode_surj (T : Finset (Fin p)) (m : Fin d → ℕ)
    (hm : ∀ j, j ∉ insert (e i) (T.map (axes e i)) → m j = 0) :
    ∃ w, encode e i w = m := by
  let b : Lattice p := Finsupp.equivFunOnFinite.symm (fun j => m (axes e i j))
  let w : Key p := ⟨b,m (e i)⟩
  refine ⟨w, ?_⟩
  funext j
  by_cases hj : ∃ k, e k = j
  · obtain ⟨k,rfl⟩ := hj
    cases k using Fin.succAboveCases i with
    | x => rw [encode_i]
    | p k =>
      change encode e i w (axes e i k) = m (axes e i k)
      rw [encode_j]
      exact congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (fun j => m (axes e i j))) k
  · rw [encode,dite_eq_right hj,hm j ?_]
    intro h
    rcases mem_insert.mp h with h|h
    · exact hj ⟨i,h.symm⟩
    · obtain ⟨k,_,hk⟩ := mem_map.mp h
      exact hj ⟨i.succAbove k,hk⟩

def levels (L : Set (Vec (p+1))) (m : Lattice p) : ℕ := ⌈height i L (embed m)⌉₊

theorem levels_out {L : Set (Vec (p+1))} {n : ℕ}
    (hs : ∀ x ∈ Set.Ici (0 : Vec p), height i L x ≠ 0 → ∑ j, x j < (n:ℝ)) :
    ∀ m ∉ Orthant.Calibration.simplex univ n, levels i L m = 0 := by
  intro m hm
  by_contra h
  have hp := Nat.ceil_pos.mp (Nat.pos_of_ne_zero h)
  have hx : embed m ∈ Set.Ici 0 := fun j => Nat.cast_nonneg _
  have he : base (embed m) = m := by ext j; simp [embed]
  apply hm
  exact he ▸ base_mem_simplex hx (hs _ hx hp.ne')

def stack (L : Set (Vec (p+1))) (n : ℕ) (T : Finset (Fin p)) : Finset (Key p) :=
  (Orthant.Calibration.simplex univ n).sigma
    (fun m => range (if m.support ⊆ T then levels i L m else 0))

theorem sites_table {K : Set (Vec d)} (hc : IsClosed K) (hu : IsUpperSet K)
    (hb : Bornology.IsBounded (cut K)) {n : ℕ}
    (hs : ∀ x ∈ Set.Ici (0 : Vec p), height i (face K e) x ≠ 0 → ∑ j, x j < (n:ℝ))
    (T : Finset (Fin p)) :
    Orthant.Calibration.table (Orthant.Calibration.simplex univ n)
      Finsupp.support (fun m => (levels i (face K e) m : ℝ)) T =
      counts K (insert (e i) (T.map (axes e i))) := by
  let L := face K e
  let A := stack i L n T
  let S := insert (e i) (T.map (axes e i))
  have iff' (w : Key p) : w ∈ A ↔ encode e i w ∈ sites K S := by
    have hy : 0 ≤ embed w.1 := fun j => Nat.cast_nonneg _
    have hbelow := below_height i (closed_face e hc) (upper_face e hu)
      (bounded_face e hb) hy (Nat.cast_nonneg (α:=ℝ) w.2)
    change w ∈ stack i L n T ↔ (fun j => (encode e i w j : ℝ)) ∈ cut K ∧
      (∀ j, j ∉ insert (e i) (T.map (axes e i)) → encode e i w j = 0)
    rw [encode_supp,encode_cast,extend_cut,hbelow,← Nat.lt_ceil,stack,mem_sigma,mem_range]
    by_cases ht : w.1.support ⊆ T
    · rw [ite_eq_left ht, and_iff_left ht]
      refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
      by_contra h'
      exact (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) h)) (levels_out i hs w.1 h')
    · simp [ht]
  have hcard : (A : Set (Key p)).ncard = (sites K S).ncard := by
    refine Set.ncard_congr (fun w _ => encode e i w)
      (fun w hw => (iff' w).mp hw) (fun _ _ _ _ he => inj_encode e i he) ?_
    intro m hm
    obtain ⟨w,rfl⟩ := encode_surj e i T m hm.2
    exact ⟨w,(iff' w).mpr hm,rfl⟩
  change _ = ((sites K S).ncard : ℝ)
  rw [← hcard,Set.ncard_coe_finset]
  simp [A,L,stack,card_sigma,Orthant.Calibration.table,apply_ite Nat.cast]

lemma axes_univ {U : Finset (Fin d)} {a : Fin d} (ha : a ∉ U)
    (h : (insert a U).card = p+1) (hi : (insert a U).orderEmbOfFin h i = a) :
    univ.map (axes ((insert a U).orderEmbOfFin h) i) = U := by
  let b := (insert a U).orderEmbOfFin h
  ext j
  constructor
  · intro hj
    obtain ⟨k,_,rfl⟩ := mem_map.mp hj
    have hm : axes b i k ∈ insert a U := orderEmbOfFin_mem (insert a U) h (i.succAbove k)
    exact (mem_insert.mp hm).resolve_left (fun he => axes_ne b i k (he.trans hi.symm))
  · intro hj
    obtain ⟨k,hk⟩ := index_in_face h (mem_insert_of_mem hj)
    cases k using Fin.succAboveCases i with
    | x => exact (ha ((hi.symm.trans hk).symm ▸ hj)).elim
    | p k => exact mem_map.mpr ⟨k,mem_univ _,hk⟩

end Corner
#print axioms Corner.rule_map
#print axioms Corner.sites_table
#print axioms Corner.axes_univ
