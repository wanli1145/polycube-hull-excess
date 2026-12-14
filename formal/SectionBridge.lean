import CornerBound
import Sections
import Mathlib.Data.Finset.Sort

/-!
Every coordinate section is taken along a sorted injection, with the other
coordinates set to zero. Erasing one coordinate agrees exactly with the
section operation in the slab lemma. All volumes have their actual dimensions.
-/

open Finset MeasureTheory OrthantSlabs Orthant.Sections
noncomputable section
namespace Corner
variable {d r p : ℕ}

def extend (e : Fin r ↪o Fin d) (x : Vec r) (j : Fin d) : ℝ :=
  if h : ∃ i, e i = j then x h.choose else 0

@[simp] lemma extend_apply (e : Fin r ↪o Fin d) (x : Vec r) (i : Fin r) :
    extend e x (e i) = x i := by
  have h : ∃ j, e j = e i := ⟨i,rfl⟩
  rw [extend, dite_eq_left h, e.injective h.choose_spec]

def face (K : Set (Vec d)) (e : Fin r ↪o Fin d) : Set (Vec r) :=
  extend e ⁻¹' K

lemma convex_face {K : Set (Vec d)} (e : Fin r ↪o Fin d) (hK : Convex ℝ K) :
    Convex ℝ (face K e) := by
  intro x hx y hy a b ha hb hab
  have eq : extend e (a • x + b • y) = a • extend e x + b • extend e y := by
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, extend]
    split <;> simp
  change extend e _ ∈ K
  rw [eq]
  exact hK hx hy ha hb hab

lemma upper_face {K : Set (Vec d)} (e : Fin r ↪o Fin d) (hu : IsUpperSet K) :
    IsUpperSet (face K e) := by
  intro x y hxy hx
  refine hu (a := extend e x) (b := extend e y) ?_ hx
  intro j
  unfold extend
  split
  · exact hxy _
  · exact le_rfl

lemma bounded_face {K : Set (Vec d)} (e : Fin r ↪o Fin d)
    (hb : Bornology.IsBounded (cut K)) : Bornology.IsBounded (cut (face K e)) := by
  let f := fun (x : Vec d) (i : Fin r) => x (e i)
  have hf : Continuous f := continuous_pi (fun i => continuous_apply _)
  apply (hb.isCompact_closure.image hf).isBounded.subset
  intro x hx
  refine ⟨extend e x, subset_closure (show extend e x ∈ cut K from ⟨?_,hx.2⟩),?_⟩
  · intro j
    unfold extend
    split
    · exact hx.1 _
    · exact le_rfl
  · ext i
    exact extend_apply e x i

def volumes (K : Set (Vec d)) (S : Finset (Fin d)) : ℝ :=
  volume.real (cut (face K (S.orderEmbOfFin rfl)))

lemma volumes_eq (K : Set (Vec d)) (S : Finset (Fin d)) (h : S.card = r) :
    volumes K S = volume.real (cut (face K (S.orderEmbOfFin h))) := by
  subst r
  rfl

@[simp] lemma volumes_univ (K : Set (Vec d)) : volumes K univ = volume.real (cut K) := by
  rw [volumes_eq K _ (show (univ : Finset (Fin d)).card = d by simp)]
  have he : (univ : Finset (Fin d)).orderEmbOfFin (by simp : _ = d) =
      (OrderIso.refl (Fin d)).toOrderEmbedding :=
    (orderEmbOfFin_unique' _ (fun _ => mem_univ _)).symm
  rw [he]
  have he' : extend ((OrderIso.refl (Fin d)).toOrderEmbedding) = id := by
    funext x i
    exact extend_apply _ x i
  simp [face, he']

lemma extend_delete (e : Fin (p+1) ↪o Fin d) (i : Fin (p+1)) (x : Vec p) :
    extend e (i.insertNth (α := fun _ => ℝ) 0 x) =
      extend ((Fin.succAboveOrderEmb i).trans e) x := by
  ext j
  by_cases h : ∃ u, e u = j
  · obtain ⟨u, rfl⟩ := h
    rw [extend_apply]
    cases u using Fin.succAboveCases i with
    | x =>
      rw [Fin.insertNth_apply_same]
      have hn : ¬ ∃ l, ((Fin.succAboveOrderEmb i).trans e) l = e i :=
        fun ⟨l, hl⟩ => Fin.succAbove_ne i l (e.injective hl)
      rw [extend, dite_eq_right hn]
    | p k =>
      rw [Fin.insertNth_apply_succAbove]
      exact (extend_apply ((Fin.succAboveOrderEmb i).trans e) x k).symm
  · have hn : ¬ ∃ l, ((Fin.succAboveOrderEmb i).trans e) l = j :=
      fun ⟨l,hl⟩ => h ⟨_,hl⟩
    rw [extend, dite_eq_right h, extend, dite_eq_right hn]

lemma volumes_erase (K : Set (Vec d)) {S : Finset (Fin d)} (h : S.card = p+1)
    (i : Fin (p+1)) :
    volumes K (S.erase (S.orderEmbOfFin h i)) = area (face K (S.orderEmbOfFin h)) i := by
  let e := S.orderEmbOfFin h
  have hm (j : Fin (p+1)) : e j ∈ S := orderEmbOfFin_mem _ _ _
  have hc : (S.erase (e i)).card = p := by rw [card_erase_of_mem (hm i), h]; simp
  have he : (Fin.succAboveOrderEmb i).trans e = (S.erase (e i)).orderEmbOfFin hc := by
    apply orderEmbOfFin_unique'
    intro j
    exact mem_erase.mpr ⟨fun ht => Fin.succAbove_ne i j (e.injective ht), hm _⟩
  change volumes K (S.erase (e i)) = area (face K e) i
  rw [volumes_eq _ _ hc, ← he]
  unfold area
  congr 1
  ext x
  change (0 ≤ x ∧ extend ((Fin.succAboveOrderEmb i).trans e) x ∉ K) ↔
    0 ≤ i.insertNth (α := fun _ => ℝ) 0 x ∧ extend e (i.insertNth (α := fun _ => ℝ) 0 x) ∉ K
  rw [extend_delete]
  apply and_congr_left
  intro _
  constructor
  · intro hx j
    cases j using Fin.succAboveCases i with
    | x => simp
    | p k => simpa using hx k
  · intro hx j
    simpa using hx (i.succAbove j)
lemma index_in_face {S : Finset (Fin d)} (h : S.card = r) {i : Fin d} (hi : i ∈ S) :
    ∃ j, S.orderEmbOfFin h j = i := by
  change i ∈ Set.range (S.orderEmbOfFin h)
  rw [range_orderEmbOfFin]
  exact hi

theorem face_pos {K : Set (Vec d)} (hK : Convex ℝ K) (hu : IsUpperSet K)
    (hb : Bornology.IsBounded (cut K)) (hv : 0 < volume.real (cut K))
    (S : Finset (Fin d)) : 0 < volumes K S := by
  have hcard (T : Finset (Fin d)) : T.card ≤ d := by simpa using card_le_univ T
  refine strongDownwardInduction (n := d) (p := fun T => 0 < volumes K T)
    ?_ S (hcard S)
  intro T ih _
  by_cases ht : T = univ
  · simpa [ht] using hv
  obtain ⟨i, hi⟩ : ∃ i, i ∉ T := by
    by_contra! h
    exact ht (eq_univ_of_forall h)
  let U := insert i T
  have h : U.card = T.card+1 := card_insert_of_notMem hi
  let e := U.orderEmbOfFin h
  have hp := ih (hcard U) (ssubset_insert hi)
  rw [volumes_eq _ _ h] at hp
  obtain ⟨j,hj⟩ := index_in_face h (mem_insert_self i T)
  have he := volumes_erase K h j
  rw [hj, show U.erase i = T from erase_insert hi] at he
  rw [he]
  exact area_pos (convex_face e hK) (upper_face e hu) (bounded_face e hb) hp j

lemma face_product_aux {K : Set (Vec d)} (hK : Convex ℝ K) (hu : IsUpperSet K)
    (hb : Bornology.IsBounded (cut K)) (hv : 0 < volume.real (cut K))
    (S : Finset (Fin d)) (h : S.card = p+1) :
    normalized (volumes K) S ^ (S.card-1) ≤
      ∏ i ∈ S, normalized (volumes K) (S.erase i) := by
  let e := S.orderEmbOfFin h
  have hp : 0 < normalized (volumes K) S :=
    mul_pos (by positivity) (face_pos hK hu hb hv S)
  let T := (normalized (volumes K) S)^(((p+1:ℕ):ℝ)⁻¹)
  have hT : 0 < T := Real.rpow_pos_of_pos hp _
  have hnorm : T^(p+1) = normalized (volumes K) S :=
    Real.rpow_inv_natCast_pow hp.le (Nat.succ_ne_zero _)
  have he : T^(p+1) = ((p+1).factorial:ℝ) * volume.real (cut (face K e)) := by
    rw [hnorm, normalized, h, volumes_eq _ _ h]
  have hg := section_product (convex_face e hK) (upper_face e hu) (bounded_face e hb) hT he
  rw [pow_mul, hnorm] at hg
  rw [h, Nat.add_sub_cancel]
  refine hg.trans_eq ?_
  apply prod_bij (fun j _ => e j)
  · exact fun _ _ => orderEmbOfFin_mem _ _ _
  · exact fun _ _ _ _ hij => e.injective hij
  · intro i hi
    obtain ⟨j,hj⟩ := index_in_face h hi
    exact ⟨j, mem_univ j, hj⟩
  · intro j _
    have hc : (S.erase (e j)).card = p := by
      rw [card_erase_of_mem (orderEmbOfFin_mem _ _ _), h]; simp
    rw [normalized, hc, volumes_erase K h j]

theorem face_product {K : Set (Vec d)} (hK : Convex ℝ K) (hu : IsUpperSet K)
    (hb : Bornology.IsBounded (cut K)) (hv : 0 < volume.real (cut K))
    (S : Finset (Fin d)) (hs : 2 ≤ S.card) :
    normalized (volumes K) S ^ (S.card-1) ≤
      ∏ i ∈ S, normalized (volumes K) (S.erase i) := by
  exact face_product_aux (p := S.card - 1) hK hu hb hv S (by omega)

/-- All dimensions of the section estimate, without an assumed family of product bounds. -/
theorem all_section_means {K : Set (Vec (p+1))} (hK : Convex ℝ K) (hu : IsUpperSet K)
    (hb : Bornology.IsBounded (cut K)) {T : ℝ} (ht : 0 < T)
    (he : T^(p+1) = ((p+1).factorial:ℝ) * volume.real (cut K))
    (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ p+1) :
    T^k ≤ (k.factorial:ℝ) * Orthant.Stirling.mean univ k (volumes K) := by
  have hv : 0 < volume.real (cut K) :=
    pos_of_mul_pos_right (he ▸ pow_pos ht (p+1)) (by positivity)
  refine section_bound (by simp : (univ : Finset (Fin (p+1))).card = p+1)
    (fun U _ _ => mul_pos (by positivity) (face_pos hK hu hb hv U))
    (fun U _ hU => face_product hK hu hb hv U hU) ?_ k hk hk'
  simpa [normalized] using he
end Corner
#print axioms Corner.volumes_erase
#print axioms Corner.face_pos
#print axioms Corner.face_product
#print axioms Corner.all_section_means
