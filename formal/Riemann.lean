import Slabs
import Mathlib.Data.Set.Card
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Mesh counts for bounded lower sets in the positive orthant

Half-open mesh boxes anchored at counted lattice points cover the set.
Away from the coordinate faces, translating this cover back by one mesh
in every coordinate puts it inside the set. The exceptional boundary
strip has an explicit volume tending to zero. The comparison uses outer
volume, without any boundary-null assumption.
-/

open OrthantSlabs Set MeasureTheory Filter Topology
open scoped Pointwise ENNReal

noncomputable section
namespace Orthant.Riemann
variable {d : ℕ}

def anchor (n : ℕ) (m : Fin d → ℕ) : Vec d := fun i => (m i : ℝ) / n

def grid (C : Set (Vec d)) (n : ℕ) : Set (Fin d → ℕ) :=
  {m | anchor n m ∈ C}

def tile (n : ℕ) (m : Fin d → ℕ) : Set (Vec d) :=
  Set.pi univ fun i => Ico (anchor n m i) (anchor n m i + 1/(n : ℝ))

def cover (C : Set (Vec d)) (n : ℕ) : Set (Vec d) :=
  ⋃ m ∈ grid C n, tile n m

theorem grid_finite {C : Set (Vec d)} (hb : Bornology.IsBounded C)
    {n : ℕ} (hn : 0 < n) : (grid C n).Finite := by
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  apply (Set.Finite.pi (fun _ : Fin d => finite_Iic ⌊R * n⌋₊)).subset
  intro m hm i _
  apply Nat.le_floor
  apply (div_le_iff₀ (Nat.cast_pos.mpr hn : (0 : ℝ) < n)).mp
  change anchor n m i ≤ R
  exact (le_abs_self _).trans (by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ i).trans (hR (anchor n m) hm))

theorem tile_measurable (n : ℕ) (m : Fin d → ℕ) : MeasurableSet (tile n m) :=
  MeasurableSet.pi (countable_univ) (fun _ _ => measurableSet_Ico)

theorem mem_tile {n : ℕ} {m : Fin d → ℕ} {x : Vec d} :
    x ∈ tile n m ↔ ∀ i, anchor n m i ≤ x i ∧ x i < anchor n m i + 1/(n : ℝ) := by
  simp [tile, Set.mem_pi]

theorem tile_index {n : ℕ} (hn : 0 < n) {m : Fin d → ℕ} {x : Vec d}
    (hx : x ∈ tile n m) : (fun i => ⌊x i * n⌋₊) = m := by
  funext i
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨h1,h2⟩ := mem_tile.mp hx i
  unfold anchor at h1 h2
  rw [← add_div] at h2
  have h := (div_le_iff₀ hp).mp h1
  exact (Nat.floor_eq_iff ((Nat.cast_nonneg _).trans h)).mpr ⟨h, (lt_div_iff₀ hp).mp h2⟩

theorem tile_measure (n : ℕ) (m : Fin d → ℕ) :
    volume (tile n m) = (ENNReal.ofReal (1/(n : ℝ)))^d := by
  rw [tile, Real.volume_pi_Ico]
  simp only [add_sub_cancel_left, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem cover_volume {C : Set (Vec d)} (hb : Bornology.IsBounded C)
    {n : ℕ} (hn : 0 < n) :
    volume.real (cover C n) = ((grid C n).ncard : ℝ) / (n : ℝ)^d := by
  have hfin := grid_finite hb hn
  let F := hfin.toFinset
  have hd : (↑F : Set (Fin d → ℕ)).PairwiseDisjoint (tile n) := by
    intro a _ b _ hab
    apply Set.disjoint_left.mpr
    intro x ha hbb
    exact hab ((tile_index hn ha).symm.trans (tile_index hn hbb))
  have he : cover C n = ⋃ m ∈ F, tile n m := by simp [F, cover]
  have ht (m : Fin d → ℕ) : volume (tile n m) ≠ ∞ := by
    rw [tile_measure]
    exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hv (m : Fin d → ℕ) : volume.real (tile n m) = 1/(n : ℝ)^d := by
    rw [measureReal_def, tile_measure, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by positivity), div_pow, one_pow]
  rw [he, measureReal_biUnion_finset hd (fun m _ => tile_measurable n m) (fun m _ => ht m),
    Set.ncard_eq_toFinset_card _ hfin]
  simp only [hv, Finset.sum_const, nsmul_eq_mul, F, mul_one_div]

/-- Downward closure is relative to the positive orthant. -/
def Down (C : Set (Vec d)) : Prop :=
  ∀ ⦃x y⦄, x ∈ C → 0 ≤ y → y ≤ x → y ∈ C

theorem lower_cover {C : Set (Vec d)} (ho : C ⊆ Ici 0) (hl : Down C)
    {n : ℕ} (hn : 0 < n) : C ⊆ cover C n := by
  intro x hx
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let m : Fin d → ℕ := fun i => ⌊x i * n⌋₊
  have h0 : 0 ≤ anchor n m := fun i => div_nonneg (Nat.cast_nonneg _) hp.le
  have hx' : anchor n m ≤ x := fun i =>
    (div_le_iff₀ hp).mpr (Nat.floor_le (mul_nonneg (ho hx i) hp.le))
  have hm : m ∈ grid C n := hl hx h0 hx'
  refine Set.mem_biUnion hm (mem_tile.mpr (fun i => ⟨hx' i, ?_⟩))
  rw [anchor, ← add_div]
  exact (lt_div_iff₀ hp).mpr (Nat.lt_floor_add_one _)

def vec (d : ℕ) (a : ℝ) : Vec d := fun _ => a

/-- Upper cover, consisting of one translation and a boundary strip. -/
theorem upper_cover {C : Set (Vec d)} (ho : C ⊆ Ici 0) (hl : Down C)
    {R : ℝ} (hb : ∀ x ∈ C, ∀ i, x i ≤ R) (n : ℕ) :
    cover C n ⊆
      (fun y => vec d (1/(n:ℝ)) + y) '' C ∪
      (Icc 0 (vec d (R + 1/(n:ℝ))) \ Icc (vec d (1/(n:ℝ))) (vec d (R + 1/(n:ℝ)))) := by
  intro x hx
  obtain ⟨m, hm, hmx⟩ := Set.mem_iUnion₂.mp hx
  have hlow : anchor n m ≤ x := fun i => (mem_tile.mp hmx i).1
  have hu (i : Fin d) := (mem_tile.mp hmx i).2
  by_cases he : vec d (1/(n:ℝ)) ≤ x
  · left
    refine ⟨x - vec d (1/(n:ℝ)), hl (x := anchor n m) hm (sub_nonneg.mpr he) ?_, add_sub_cancel _ _⟩
    intro i
    exact sub_le_iff_le_add.mpr (hu i).le
  · right
    refine ⟨⟨(ho hm).trans hlow, fun i => ?_⟩, fun h => he h.1⟩
    exact (hu i).le.trans (add_le_add_left (hb (anchor n m) hm i) _)

theorem box_volume {a b : ℝ} (d : ℕ) (hab : a ≤ b) :
    volume.real (Icc (vec d a) (vec d b)) = (b-a)^d := by
  rw [measureReal_def, Real.volume_Icc_pi]
  simp only [vec, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

theorem strip_volume (d : ℕ) {R t : ℝ} (hr : 0 ≤ R) (ht : 0 ≤ t) :
    volume.real (Icc 0 (vec d (R+t)) \ Icc (vec d t) (vec d (R+t))) =
    (R+t)^d - R^d := by
  have hsub : Icc (vec d t) (vec d (R+t)) ⊆ Icc 0 (vec d (R+t)) :=
    Icc_subset_Icc (fun _ => ht) le_rfl
  rw [measureReal_sdiff hsub measurableSet_Icc measure_Icc_lt_top.ne,
    show (0 : Vec d) = vec d 0 by rfl, box_volume _ (add_nonneg hr ht),
    box_volume _ (le_add_of_nonneg_left hr), sub_zero, add_sub_cancel_right]

/-- Explicit error for any enclosing box; no smoothness assumption on C. -/
theorem count_bounds {C : Set (Vec d)} (ho : C ⊆ Ici 0) (hl : Down C)
    {R : ℝ} (hr : 0 ≤ R) (hb : ∀ x ∈ C, ∀ i, x i ≤ R)
    {n : ℕ} (hn : 0 < n) :
    volume.real C ≤ ((grid C n).ncard : ℝ) / (n : ℝ)^d ∧
    ((grid C n).ncard : ℝ) / (n : ℝ)^d ≤
      volume.real C + ((R + 1/(n : ℝ))^d - R^d) := by
  let t := 1/(n : ℝ)
  let D := (fun y => vec d t + y) '' C
  let B := Icc 0 (vec d (R+t)) \ Icc (vec d t) (vec d (R+t))
  have hbound : Bornology.IsBounded C :=
    (isCompact_Icc (a := 0) (b := vec d R)).isBounded.subset (fun x hx => ⟨ho hx, hb x hx⟩)
  have hD : volume D = volume C := by
    unfold D
    rw [Set.image_add_left, measure_preimage_add]
  have hB : volume B < ∞ := measure_lt_top_mono sdiff_subset measure_Icc_lt_top
  have hDB : volume (D ∪ B) < ∞ := measure_union_lt_top (hD ▸ hbound.measure_lt_top) hB
  have hsub : cover C n ⊆ D ∪ B := upper_cover ho hl hb n
  rw [← cover_volume hbound hn]
  refine ⟨measureReal_mono (lower_cover ho hl hn) (measure_lt_top_mono hsub hDB).ne, ?_⟩
  calc
    _ ≤ volume.real (D ∪ B) := measureReal_mono hsub hDB.ne
    _ ≤ volume.real D + volume.real B := measureReal_union_le D B
    _ = _ := by
      have he : volume.real D = volume.real C := congrArg ENNReal.toReal hD
      rw [he, show volume.real B = (R+t)^d - R^d from strip_volume d hr (by unfold t; positivity)]

theorem tendsto_grid {C : Set (Vec d)} (ho : C ⊆ Ici 0) (hl : Down C)
    (hb : Bornology.IsBounded C) :
    Tendsto (fun n : ℕ => ((grid C n).ncard : ℝ) / (n : ℝ)^d)
      atTop (𝓝 (volume.real C)) := by
  obtain ⟨M, hM⟩ := hb.exists_norm_le
  let R := |M|
  have hr : 0 ≤ R := abs_nonneg M
  have hbox (x : Vec d) (hx : x ∈ C) (i : Fin d) : x i ≤ R := by
    calc
      _ ≤ |x i| := le_abs_self _
      _ = ‖x i‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖x‖ := norm_le_pi_norm _ _
      _ ≤ M := hM x hx
      _ ≤ R := le_abs_self M
  have ht : Tendsto (fun n : ℕ => volume.real C + ((R + 1/(n : ℝ))^d - R^d))
      atTop (𝓝 (volume.real C)) := by
    have h : Tendsto (fun n : ℕ => R + 1/(n : ℝ)) atTop (𝓝 R) := by
      simpa only [add_zero] using
        (tendsto_const_nhds (x := R)).add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa only [sub_self, add_zero] using (tendsto_const_nhds (x := volume.real C)).add
      ((h.pow d).sub (tendsto_const_nhds (x := R^d)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn using
      (count_bounds ho hl hr hbox hn).1
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn using
      (count_bounds ho hl hr hbox hn).2

/-- The site convention for a dilated Newton complement. Boundary points
of K are excluded whenever K contains them. -/
def normalizedSites (K : Set (Vec d)) (n : ℕ) : Set (Fin d → ℕ) :=
  {m | (fun j => (m j : ℝ) / (n : ℝ)) ∈ cut K}

theorem sites_finite {K : Set (Vec d)} (hb : Bornology.IsBounded (cut K))
    {n : ℕ} (hn : 0 < n) : (normalizedSites K n).Finite :=
  grid_finite hb hn

theorem tendsto_count {K : Set (Vec d)} (hu : IsUpperSet K)
    (hb : Bornology.IsBounded (cut K)) :
    Tendsto (fun n : ℕ => ((normalizedSites K n).ncard : ℝ) / (n : ℝ)^d)
      atTop (𝓝 (volume.real (cut K))) := by
  apply tendsto_grid (C := cut K) (fun _ hx => hx.1) _ hb
  intro x y hx hy hyx
  exact ⟨hy, fun h => hx.2 (hu hyx h)⟩

#print axioms grid_finite
#print axioms cover_volume
#print axioms lower_cover
#print axioms upper_cover
#print axioms strip_volume
#print axioms count_bounds
#print axioms tendsto_grid
#print axioms sites_finite
#print axioms tendsto_count

end Orthant.Riemann
