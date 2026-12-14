import Heights
import Weights
import Quadrature
import Calibration
import Simplex

/-!
# Orthant tiling and exact calibration on integer hinges

The half-open cells have unique nonnegative integral anchors. A finite
family of anchors suffices if it contains the anchors of the support.
The shifted-cell rule uses the same permutation-invariant weights on every cell.
-/

open Set MeasureTheory OrthantQuadrature
open scoped Classical
noncomputable section

namespace OrthantTiling

variable {p : ℕ}

abbrev Lattice (p : ℕ) := Fin p →₀ ℕ

def embed (a : Lattice p) : Vec p := fun i => (a i : ℝ)

def base (x : Vec p) : Lattice p :=
  Finsupp.equivFunOnFinite.symm (fun i => ⌊x i⌋₊)

@[simp] theorem base_apply (x : Vec p) (i : Fin p) : base x i = ⌊x i⌋₊ := by
  exact congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (fun i => ⌊x i⌋₊)) i

def tile (a : Lattice p) : Set (Vec p) :=
  Set.pi univ (fun i => Ico (a i : ℝ) ((a i : ℝ) + 1))

theorem tile_measurable (a : Lattice p) : MeasurableSet (tile a) :=
  MeasurableSet.pi (countable_univ) (fun _ _ => measurableSet_Ico)

theorem mem_tile {a : Lattice p} {x : Vec p} :
    x ∈ tile a ↔ ∀ i, (a i : ℝ) ≤ x i ∧ x i < (a i : ℝ) + 1 := by
  simp [tile, Set.mem_pi]

theorem tile_orthant (a : Lattice p) : tile a ⊆ Ici 0 := by
  intro x hx i
  exact (Nat.cast_nonneg (a i)).trans ((mem_tile.mp hx i).1)

theorem mem_tile_iff {a : Lattice p} {x : Vec p} :
    x ∈ tile a ↔ x ∈ Ici 0 ∧ base x = a := by
  constructor
  · intro hx
    refine ⟨tile_orthant a hx, ?_⟩
    ext i
    rw [base_apply]
    exact (Nat.floor_eq_iff (tile_orthant a hx i)).mpr (mem_tile.mp hx i)
  · rintro ⟨hx, rfl⟩
    apply mem_tile.mpr
    intro i
    rw [base_apply]
    exact ⟨Nat.floor_le (hx i), Nat.lt_floor_add_one (x i)⟩

theorem tile_preimage (a : Lattice p) :
    (fun z => embed a + z) ⁻¹' tile a = cell p := by
  ext x
  simp only [Set.mem_preimage, mem_tile, Pi.add_apply, embed, cell, Set.mem_pi,
    mem_Ico, Set.mem_univ, forall_true_left]
  exact forall_congr' fun i => by constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

theorem tile_integral (a : Lattice p) (f : Vec p → ℝ) :
    (∫ x in tile a, f x) = ∫ z in cell p, f (embed a + z) := by
  let e := MeasurableEquiv.addLeft (embed a)
  have he : MeasurePreserving e := measurePreserving_add_left volume (embed a)
  have hpre : e ⁻¹' tile a = cell p := tile_preimage a
  have h := setIntegral_map_equiv (μ := volume) e f (tile a)
  rw [he.map_eq, hpre] at h
  exact h

theorem tile_indicator (A : Finset (Lattice p)) {f : Vec p → ℝ}
    (hs : ∀ x ∈ Ici (0 : Vec p), f x ≠ 0 → base x ∈ A) (x : Vec p) :
    (Ici (0 : Vec p)).indicator f x = ∑ a ∈ A, (tile a).indicator f x := by
  by_cases hx : x ∈ Ici (0 : Vec p)
  · rw [Set.indicator_of_mem hx]
    by_cases h0 : f x = 0
    · rw [h0]
      symm
      apply Finset.sum_eq_zero
      intro a _
      simp [Set.indicator, h0]
    rw [Finset.sum_eq_single_of_mem (base x) (hs x hx h0)]
    · rw [Set.indicator_of_mem (mem_tile_iff.mpr ⟨hx, rfl⟩)]
    · intro a _ ha
      exact Set.indicator_of_notMem (fun hm => ha (mem_tile_iff.mp hm).2.symm) _
  · rw [Set.indicator_of_notMem hx]
    symm
    exact Finset.sum_eq_zero fun a _ =>
      Set.indicator_of_notMem (fun hm => hx (tile_orthant a hm)) _

theorem tiling (A : Finset (Lattice p)) {f : Vec p → ℝ}
    (hint : ∀ a ∈ A, IntegrableOn f (tile a))
    (hs : ∀ x ∈ Ici (0 : Vec p), f x ≠ 0 → base x ∈ A) :
    (∫ x in Ici (0 : Vec p), f x) =
      ∑ a ∈ A, ∫ z in cell p, f (embed a + z) := by
  have hi : ∀ a ∈ A, Integrable ((tile a).indicator f) volume :=
    fun a ha => (integrable_indicator_iff (tile_measurable a)).mpr (hint a ha)
  rw [← integral_indicator measurableSet_Ici, funext (tile_indicator A hs),
    integral_finsetSum _ hi]
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_indicator (tile_measurable a), tile_integral]

theorem translated_convex {f : Vec p → ℝ} (hf : ConvexOn ℝ (Ici 0) f) (a : Lattice p) :
    ConvexOn ℝ (cube p) (fun z => f (embed a + z)) := by
  have h0 : 0 ≤ embed a := fun i => Nat.cast_nonneg (a i)
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy r s hr hs hrs
  have he : embed a + (r • x + s • y) = r • (embed a + x) + s • (embed a + y) := by
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hrs, one_smul]
  change f (embed a + (r • x + s • y)) ≤ _
  rw [he]
  exact hf.2 (add_nonneg h0 hx.1) (add_nonneg h0 hy.1) hr hs hrs

theorem translated_integrable {f : Vec p → ℝ} (hint : IntegrableOn f (Ici 0))
    (a : Lattice p) : IntegrableOn (fun z => f (embed a + z)) (cube p) := by
  let e := MeasurableEquiv.addLeft (embed a)
  have he : MeasurePreserving e := measurePreserving_add_left volume (embed a)
  have hi := (he.integrableOn_comp_preimage e.measurableEmbedding).mpr hint
  have h0 : 0 ≤ embed a := fun i => Nat.cast_nonneg (a i)
  exact hi.mono_set (show cube p ⊆ e ⁻¹' Ici 0 from fun _ hx => add_nonneg h0 hx.1)

/-- The full orthant bound before grouping repeated vertices. -/
theorem quadrature (A : Finset (Lattice p)) {f g : Vec p → ℝ}
    (hcv : ConvexOn ℝ (Ici 0) f) (hint : IntegrableOn f (Ici 0))
    (hs : ∀ x ∈ Ici (0 : Vec p), f x ≠ 0 → base x ∈ A)
    (hfg : ∀ a ∈ A, ∀ v ∈ vertices p, f (embed a + v) ≤ g (embed a + v)) :
    (∫ x in Ici (0 : Vec p), f x) ≤
      ∑ a ∈ A, ∑ v ∈ vertices p, symmetricWeight v * g (embed a + v) := by
  rw [tiling A (fun a _ => hint.mono_set (tile_orthant a)) hs]
  apply Finset.sum_le_sum
  intro a ha
  rw [cell_integral]
  exact symmetric_quadrature_majorant (g := fun v => g (embed a + v))
    (translated_convex hcv a) (translated_integrable hint a) (hfg a ha)

theorem base_mem_simplex {n : ℕ} {x : Vec p} (hx : x ∈ Ici 0)
    (hs : ∑ i, x i < (n : ℝ)) :
    base x ∈ Orthant.Calibration.simplex Finset.univ n := by
  apply Orthant.Calibration.mem_simplex.mpr
  refine ⟨?_, Finset.subset_univ _⟩
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  have h : ∑ i, (base x i : ℝ) < (n : ℝ) :=
    lt_of_le_of_lt (Finset.sum_le_sum (fun i _ => by rw [base_apply]; exact Nat.floor_le (hx i))) hs
  exact_mod_cast h

theorem simplex_quadrature (n : ℕ) {f g : Vec p → ℝ}
    (hcv : ConvexOn ℝ (Ici 0) f) (hint : IntegrableOn f (Ici 0))
    (hs : ∀ x ∈ Ici (0 : Vec p), f x ≠ 0 → ∑ i, x i < (n : ℝ))
    (hfg : ∀ a : Lattice p, ∀ v ∈ vertices p, f (embed a + v) ≤ g (embed a + v)) :
    (∫ x in Ici (0 : Vec p), f x) ≤
      ∑ a ∈ Orthant.Calibration.simplex (Finset.univ : Finset (Fin p)) n,
        ∑ v ∈ vertices p, symmetricWeight v * g (embed a + v) :=
  quadrature _ hcv hint (fun x hx hn => base_mem_simplex hx (hs x hx hn))
    (fun a _ => hfg a)

/-! ## The graph of a hinge bounds a simplex one dimension higher. -/

def roof (d n : ℕ) : Set (Vec d) := {x | (n : ℝ) ≤ ∑ i, x i}

theorem roof_closed (d n : ℕ) : IsClosed (roof d n) :=
  isClosed_le continuous_const (continuous_finsetSum _ fun i _ => continuous_apply i)

theorem roof_cut (d n : ℕ) (hn : 1 ≤ n) :
    OrthantSlabs.cut (roof d n) = Corner.simplex (fun _ : Fin d => (n : ℝ)⁻¹) := by
  have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  ext x
  change (0 ≤ x ∧ ¬ (n : ℝ) ≤ ∑ i, x i) ↔
    (0 ≤ x ∧ ∑ i, (n : ℝ)⁻¹ * x i < 1)
  rw [not_le, ← Finset.mul_sum, inv_mul_lt_iff₀ hpos, mul_one]

theorem roof_height (n : ℕ) (i : Fin (p+1)) :
    EqOn (Corner.height i (roof (p+1) n)) (hinge (n : ℤ)) (Ici 0) := by
  intro x hx
  have hcol (t : ℝ) : ∑ j, Corner.col i t x j = t + ∑ j, x j := by
    rw [Fin.sum_univ_succAbove _ i]
    simp
  have heq : {t | Corner.col i t x ∈ OrthantSlabs.cut (roof (p+1) n)} =
      Ico 0 ((n : ℝ) - ∑ j, x j) := by
    ext t
    change (0 ≤ Corner.col i t x ∧ ¬ (n : ℝ) ≤ ∑ j, Corner.col i t x j) ↔
      (0 ≤ t ∧ t < (n : ℝ) - ∑ j, x j)
    rw [Corner.col_nn, hcol, not_le, lt_sub_iff_add_lt]
    simp [show 0 ≤ x from hx]
  rw [Corner.height, heq, Real.volume_real_Ico, sub_zero, hinge, Int.cast_natCast]

theorem hinge_integral (p n : ℕ) (hn : 1 ≤ n) :
    IntegrableOn (hinge (n : ℤ)) (Ici (0 : Vec p)) ∧
    (∫ x in Ici (0 : Vec p), hinge (n : ℤ) x) = (n : ℝ)^(p+1) / (p+1).factorial := by
  have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hf : ∀ _ : Fin (p+1), 0 < (n : ℝ)⁻¹ := fun _ => inv_pos.mpr hpos
  have hb : Bornology.IsBounded (OrthantSlabs.cut (roof (p+1) n)) := by
    rw [roof_cut _ _ hn]
    exact isCompact_Icc.isBounded.subset (Corner.simplex_subset_Icc hf)
  let i : Fin (p+1) := 0
  obtain ⟨hint, he⟩ := Corner.height_integral i (roof_closed _ _) hb
  refine ⟨hint.integrableOn.congr_fun (roof_height n i) measurableSet_Ici, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ici (roof_height n i), he,
      roof_cut _ _ hn, Corner.volumeReal_simplex hf, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, inv_pow, ← div_eq_mul_inv, one_div, inv_div]

theorem shifted_hinge (a : Lattice p) (n : ℕ) (z : Vec p) :
    hinge (n : ℤ) (embed a + z) = hinge ((n : ℤ) - ∑ i, (a i : ℤ)) z := by
  simp only [hinge, Pi.add_apply, embed, Finset.sum_add_distrib, Int.cast_sub,
    Int.cast_sum, Int.cast_natCast, sub_add_eq_sub_sub]

theorem shifted_hinge_rule (a : Lattice p) (n : ℕ) :
    (∫ z in cell p, hinge (n : ℤ) (embed a + z)) =
      ∑ v ∈ vertices p, symmetricWeight v * hinge (n : ℤ) (embed a + v) := by
  simp_rw [shifted_hinge]
  exact cell_hinge _ _

theorem hinge_test (p n : ℕ) (hn : 1 ≤ n) :
    (∑ a ∈ Orthant.Calibration.simplex (Finset.univ : Finset (Fin p)) n,
      ∑ v ∈ vertices p, symmetricWeight v * hinge (n : ℤ) (embed a + v)) =
      (n : ℝ)^(p+1) / (p+1).factorial := by
  let A := Orthant.Calibration.simplex (Finset.univ : Finset (Fin p)) n
  have hs : ∀ x ∈ Ici (0 : Vec p), hinge (n : ℤ) x ≠ 0 → base x ∈ A := by
    intro x hx hne
    apply base_mem_simplex hx
    by_contra! h
    apply hne
    rw [hinge, Int.cast_natCast, max_eq_right (sub_nonpos.mpr h)]
  obtain ⟨hint, he⟩ := hinge_integral p n hn
  rw [← he, tiling A (fun a _ => hint.mono_set (tile_orthant a)) hs]
  exact Finset.sum_congr rfl fun a _ => (shifted_hinge_rule a n).symm

theorem htests (p : ℕ) : Orthant.Weights.HingeTests p :=
  fun n hn _ => hinge_test p n hn

end OrthantTiling
end

#print axioms OrthantTiling.tiling
#print axioms OrthantTiling.quadrature
#print axioms OrthantTiling.simplex_quadrature
#print axioms OrthantTiling.hinge_integral
#print axioms OrthantTiling.hinge_test
#print axioms OrthantTiling.htests
