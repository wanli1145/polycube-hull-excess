import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rounding in a unit-cube band

Given a real vector with all entries in [0,1], add a common shift to its
prefix sums, take integer floors, and difference successive results.
This gives Boolean vectors with the original vector as their barycenter.
-/

open Set MeasureTheory
open scoped BigOperators

namespace OrthantRounding

noncomputable section

def floorReal (s : ℝ) : ℝ := (⌊s⌋ : ℤ)

theorem floorReal_mono : Monotone floorReal := by
  intro a b h
  exact Int.cast_le.mpr (Int.floor_le_floor h)

theorem floorReal_integrable (a b : ℝ) : IntervalIntegrable floorReal volume a b :=
  floorReal_mono.intervalIntegrable

/-- The expected floor of a uniformly shifted real is the original real.
The proof uses translation of an interval integral and the unit increment. -/
theorem floorReal_mean (a : ℝ) :
    (∫ u in (0 : ℝ)..1, floorReal (a + u)) = a := by
  have h₀ : (∫ u in (0 : ℝ)..1, floorReal u) = 0 := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Ico_eq_integral_Ioc]
    calc
      _ = ∫ _ in Ico (0 : ℝ) 1, (0 : ℝ) := by
          apply setIntegral_congr_fun measurableSet_Ico
          intro u hu
          simp [floorReal, Int.floor_eq_zero_iff.mpr hu]
      _ = 0 := by simp
  have h₁ : (∫ u in (1 : ℝ)..a+1, floorReal u) = (∫ u in (0 : ℝ)..a, floorReal u) + a := by
    have hshift := intervalIntegral.integral_comp_add_right (a := 0) (b := a) floorReal 1
    rw [zero_add] at hshift
    have hstep : (fun u => floorReal (u + 1)) = (fun u => floorReal u + 1) := by
      ext u
      simp [floorReal, Int.floor_add_one]
    rw [← hshift, hstep, intervalIntegral.integral_add (floorReal_integrable 0 a)
      intervalIntegrable_const, intervalIntegral.integral_const]
    simp
  rw [intervalIntegral.integral_comp_add_left, add_zero]
  have h₂ := intervalIntegral.integral_add_adjacent_intervals (floorReal_integrable 0 1)
    (floorReal_integrable 1 (a+1))
  have h₃ := intervalIntegral.integral_add_adjacent_intervals (floorReal_integrable 0 a)
    (floorReal_integrable a (a+1))
  linarith

variable {p : ℕ}

/-- Prefix of length k, with the input extended by zero. -/
def pref (x : Fin p → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, if h : j < p then x ⟨j, h⟩ else 0

theorem pref_step (x : Fin p → ℝ) (i : Fin p) :
    pref x (i.val + 1) = pref x i.val + x i := by
  simp [pref, Finset.sum_range_succ, i.isLt]

theorem pref_total (x : Fin p → ℝ) : pref x p = ∑ i, x i :=
  (Finset.sum_fin_eq_sum_range x).symm

/-- Integer-valued rounding. -/
def bit (x : Fin p → ℝ) (u : ℝ) (i : Fin p) : ℤ :=
  ⌊pref x (i.val + 1) + u⌋ - ⌊pref x i.val + u⌋

/-- Vector in the real coordinate space associated to the integer rounding. -/
def vertex (x : Fin p → ℝ) (u : ℝ) (i : Fin p) : ℝ := bit x u i

theorem bit_boolean (x : Fin p → ℝ) (hx : ∀ i, x i ∈ Icc (0 : ℝ) 1)
    (u : ℝ) (i : Fin p) : bit x u i = 0 ∨ bit x u i = 1 := by
  have hlo : ⌊pref x i.val + u⌋ ≤ ⌊pref x (i.val + 1) + u⌋ := by
    apply Int.floor_le_floor
    rw [pref_step]
    linarith [(hx i).1]
  have hhi : ⌊pref x (i.val + 1) + u⌋ ≤ ⌊pref x i.val + u⌋ + 1 := by
    rw [← Int.floor_add_one]
    apply Int.floor_le_floor
    rw [pref_step]
    linarith [(hx i).2]
  unfold bit
  omega

theorem bit_total (x : Fin p → ℝ) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    ∑ i, bit x u i = ⌊(∑ i, x i) + u⌋ := by
  let F : ℕ → ℤ := fun k => ⌊pref x k + u⌋
  change ∑ i : Fin p, (F (i.val + 1) - F i.val) = _
  rw [Fin.sum_univ_eq_sum_range (fun i => F (i + 1) - F i) p, Finset.sum_range_sub]
  have hz : pref x 0 = 0 := by simp [pref]
  simp [F, hz, pref_total, Int.floor_eq_zero_iff.mpr hu]

theorem bit_adjacent (x : Fin p → ℝ) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    (∑ i, bit x u i) = ⌊∑ i, x i⌋ ∨ (∑ i, bit x u i) = ⌈∑ i, x i⌉ := by
  rw [bit_total x hu]
  let a := ∑ i, x i
  have hlo : ⌊a⌋ ≤ ⌊a + u⌋ := Int.floor_le_floor (le_add_of_nonneg_right hu.1)
  have hhi : ⌊a + u⌋ ≤ ⌈a⌉ := Int.floor_le_iff.mpr (by linarith [Int.le_ceil a, hu.2])
  have hgap := Int.ceil_le_floor_add_one a
  change ⌊a + u⌋ = ⌊a⌋ ∨ ⌊a + u⌋ = ⌈a⌉
  omega

theorem vertex_as_sub (x : Fin p → ℝ) (i : Fin p) :
    (fun u => vertex x u i) =
    (fun u => floorReal (pref x (i.val + 1) + u) - floorReal (pref x i.val + u)) := by
  ext u
  simp [vertex, bit, floorReal]

theorem floorReal_shift_integrable (a : ℝ) :
    IntervalIntegrable (fun u => floorReal (a + u)) volume 0 1 :=
  (show Monotone (fun u => floorReal (a + u)) from
    fun _ _ h => floorReal_mono (add_le_add_right h a)).intervalIntegrable

theorem vertex_mean (x : Fin p → ℝ) (i : Fin p) :
    (∫ u in Ico (0 : ℝ) 1, vertex x u i) = x i := by
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    vertex_as_sub, intervalIntegral.integral_sub (floorReal_shift_integrable _)
      (floorReal_shift_integrable _), floorReal_mean, floorReal_mean, pref_step]
  ring

theorem vertex_integrable (x : Fin p → ℝ) :
    Integrable (vertex x) (volume.restrict (Ico 0 1)) := by
  apply integrable_pi_iff.mpr
  intro i
  rw [vertex_as_sub]
  have h := ((floorReal_shift_integrable (pref x (i.val + 1))).sub
      (floorReal_shift_integrable (pref x i.val))).1
  exact (integrableOn_Icc_iff_integrableOn_Ico).mp
    ((integrableOn_Icc_iff_integrableOn_Ioc).mpr h)

theorem vertex_barycenter (x : Fin p → ℝ) :
    (∫ u in Ico (0 : ℝ) 1, vertex x u) = x := by
  ext i
  rw [eval_integral (integrable_pi_iff.mp (vertex_integrable x))]
  exact vertex_mean x i

/-- Boolean vertices of a closed unit-width band of the unit cube. -/
def bandVertices (p : ℕ) (q : ℤ) : Set (Fin p → ℝ) :=
  {v | (∀ i, v i ∈ ({0, 1} : Set ℝ)) ∧ (∑ i, v i) ∈ Icc (q : ℝ) ((q : ℝ) + 1)}

theorem bandVertices_finite (p : ℕ) (q : ℤ) : (bandVertices p q).Finite := by
  have h : {v : Fin p → ℝ | ∀ i, v i ∈ ({0, 1} : Set ℝ)}.Finite :=
    Set.Finite.pi' (t := fun _ : Fin p => ({0, 1} : Set ℝ)) (fun _ => by simp)
  exact h.subset fun _ hv => hv.1

theorem vertex_mem_band (x : Fin p → ℝ) (hx : ∀ i, x i ∈ Icc (0 : ℝ) 1)
    {q : ℤ} (hq : (∑ i, x i) ∈ Icc (q : ℝ) ((q : ℝ) + 1))
    {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) : vertex x u ∈ bandVertices p q := by
  constructor
  · intro i
    rcases bit_boolean x hx u i with hi | hi <;> simp [vertex, hi]
  · have hlo : q ≤ ⌊(∑ i, x i) + u⌋ := Int.le_floor.mpr (by linarith [hq.1, hu.1])
    have hhi : ⌊(∑ i, x i) + u⌋ ≤ q + 1 := by
      apply Int.floor_le_iff.mpr
      push_cast
      linarith [hq.2, hu.2]
    unfold vertex
    rw [← Int.cast_sum, bit_total x hu]
    constructor
    · exact_mod_cast hlo
    · exact_mod_cast hhi

theorem uniform_probability :
    IsProbabilityMeasure (volume.restrict (Ico (0 : ℝ) 1)) := by
  constructor
  simp [Real.volume_Ico]

/-- Every point of a closed band is in the convex hull of Boolean vertices
in the same band. The dimension can be zero and either boundary is allowed. -/
theorem mem_band_convexHull (x : Fin p → ℝ) (hx : ∀ i, x i ∈ Icc (0 : ℝ) 1)
    {q : ℤ} (hq : (∑ i, x i) ∈ Icc (q : ℝ) ((q : ℝ) + 1)) :
    x ∈ convexHull ℝ (bandVertices p q) := by
  let _ := uniform_probability
  have hm : ∀ᵐ u ∂(volume.restrict (Ico (0 : ℝ) 1)),
      vertex x u ∈ convexHull ℝ (bandVertices p q) := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with u hu
    exact subset_convexHull ℝ _ (vertex_mem_band x hx hq hu)
  have h := (convex_convexHull ℝ (bandVertices p q)).integral_mem
    ((bandVertices_finite p q).isClosed_convexHull ℝ) hm (vertex_integrable x)
  rwa [vertex_barycenter] at h

/-- Finite Jensen form with a common choice of weights for all convex
functions on any domain containing the Boolean vertices of the band. -/
theorem band_jensen (x : Fin p → ℝ) (hx : ∀ i, x i ∈ Icc (0 : ℝ) 1)
    {q : ℤ} (hq : (∑ i, x i) ∈ Icc (q : ℝ) ((q : ℝ) + 1)) :
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (v : ι → Fin p → ℝ),
      (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧ (∀ j, v j ∈ bandVertices p q) ∧
      (∑ j, w j • v j) = x ∧
      ∀ (s : Set (Fin p → ℝ)) (f : (Fin p → ℝ) → ℝ),
        bandVertices p q ⊆ s → ConvexOn ℝ s f →
        f x ≤ ∑ j, w j * f (v j) := by
  obtain ⟨ι, hι, w, v, hw, hw1, hv, heq⟩ :=
    mem_convexHull_iff_exists_fintype.mp (mem_band_convexHull x hx hq)
  refine ⟨ι, hι, w, v, hw, hw1, hv, heq, ?_⟩
  intro s f hs hf
  have h := hf.map_sum_le (t := Finset.univ) (w := w) (p := v)
    (fun j _ => hw j) hw1 (fun j _ => hs (hv j))
  simpa only [heq, smul_eq_mul] using h

end

end OrthantRounding

#print axioms OrthantRounding.bit_boolean
#print axioms OrthantRounding.bit_adjacent
#print axioms OrthantRounding.vertex_mean
#print axioms OrthantRounding.vertex_barycenter
#print axioms OrthantRounding.mem_band_convexHull
#print axioms OrthantRounding.band_jensen
