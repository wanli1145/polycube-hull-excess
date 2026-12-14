import SeriesPower
open Finset
namespace Exchange

abbrev Vec (p : ℕ) := Fin p → ℕ
variable {p : ℕ}
def e (i : Fin p) : Vec p := fun j => if i = j then 1 else 0
def degree (v : Vec p) := ∑ i, v i
variable {g : Vec p → ℕ}

@[simp] theorem degree_zero : degree (0 : Vec p) = 0 := by simp [degree]
@[simp] theorem degree_e (i : Fin p) : degree (e i) = 1 := by simp [degree, e]
@[simp] theorem degree_add (x y : Vec p) : degree (x + y) = degree x + degree y := by
  simp [degree, sum_add_distrib]
@[simp] theorem degree_ray (n : ℕ) (i : Fin p) : degree (n • e i) = n := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, degree_add, ih, degree_e]

def AxisConvex (g : Vec p → ℕ) : Prop :=
  ∀ (q : Vec p) (i : Fin p), g (q + e i) + g (q + e i) ≤ g q + g (q + e i + e i)
def Mixed (g : Vec p → ℕ) : Prop :=
  ∀ (q : Vec p) (i j : Fin p), i ≠ j →
    g (q + e i) + g (q + e i + e j) ≤ g (q + e i + e i) + g (q + e j)
def diff (g : Vec p → ℕ) (i j : Fin p) (q : Vec p) : ℤ :=
  (g (q + e i) : ℤ) - g (q + e j)

theorem ray_le (hm : Mixed g) (q : Vec p) (i j : Fin p) (n : ℕ) :
    diff g i j q ≤ diff g i j (q + n • e i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, ← add_assoc]
    refine ih.trans ?_
    by_cases hij : i = j
    · simp [diff, hij]
    have hx := hm (q + n • e i) i j hij
    unfold diff
    omega

theorem cutoff (hf : (Function.support g).Finite) :
    ∃ N : ℕ, ∀ q, N ≤ degree q → g q = 0 := by
  obtain ⟨n, hn⟩ := (hf.image degree).bddAbove
  refine ⟨n+1, fun q hq => ?_⟩
  by_contra he
  have hx : degree q ≤ n := hn ⟨q, he, rfl⟩
  omega

theorem diff_nonpos (hf : (Function.support g).Finite) (hm : Mixed g)
    (q : Vec p) (i j : Fin p) : diff g i j q ≤ 0 := by
  obtain ⟨N, hN⟩ := cutoff hf
  refine (ray_le hm q i j N).trans ?_
  have hz (k : Fin p) : g (q + N • e i + e k) = 0 := hN _ (by rw [degree_add, degree_add, degree_ray]; omega)
  unfold diff
  rw [hz, hz]
  omega

theorem unit_transfer (hf : (Function.support g).Finite) (hm : Mixed g)
    (q : Vec p) (i j : Fin p) : g (q + e i) = g (q + e j) := by
  have hi := diff_nonpos hf hm q i j
  have hj := diff_nonpos hf hm q j i
  unfold diff at hi hj
  omega

theorem degree_eq_zero {z : Vec p} (hz : degree z = 0) : z = 0 := by
  funext i
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hz i (mem_univ i)

theorem peel {z : Vec p} (hz : degree z ≠ 0) :
    ∃ (w : Vec p) (j : Fin p), z = w + e j := by
  obtain ⟨j, hj⟩ : ∃ j, z j ≠ 0 := by
    by_contra! h
    exact hz (by simp [degree, h])
  refine ⟨z - e j, j, ?_⟩
  funext k
  by_cases hk : j = k
  · subst k
    simp [e]
    omega
  · simp [e, hk]

theorem move_all (hf : (Function.support g).Finite) (hm : Mixed g) (i : Fin p)
    (q z : Vec p) : g (q + z) = g (q + degree z • e i) := by
  generalize hz : degree z = n
  induction n generalizing q z with
  | zero => simp [degree_eq_zero hz]
  | succ n ih =>
    obtain ⟨w, j, rfl⟩ := peel (z := z) (by omega)
    simp only [degree_add, degree_e, Nat.add_right_cancel_iff] at hz
    rw [← add_assoc, unit_transfer hf hm (q + w) j i, add_right_comm q w (e i),
      ih (q + e i) w hz, succ_nsmul, add_right_comm q (e i), add_assoc]


/-- A discrete convex sequence, expressed with signed forward differences. -/
def ConvexProfile (g : Vec p → ℕ) : Prop :=
  ∃ h : ℕ → ℕ, (∀ z, g z = h (degree z)) ∧
    Monotone (fun n => (h (n+1) : ℤ) - h n)

theorem convex_of_exchanges (hf : (Function.support g).Finite)
    (ha : AxisConvex g) (hm : Mixed g) : ConvexProfile g := by
  cases isEmpty_or_nonempty (Fin p) with
  | inl h =>
    refine ⟨fun _ => g 0, fun z => ?_, fun _ _ _ => le_rfl⟩
    exact congrArg g (Subsingleton.elim z 0)
  | inr h =>
    obtain ⟨i⟩ := h
    refine ⟨fun n => g (n • e i), fun z => ?_, ?_⟩
    · simpa only [zero_add] using move_all hf hm i 0 z
    · apply monotone_nat_of_le_succ
      intro n
      dsimp only
      rw [succ_nsmul, succ_nsmul, succ_nsmul]
      have hx := ha (n • e i) i
      omega

theorem exchanges_of_convex (h : ConvexProfile g) : AxisConvex g ∧ Mixed g := by
  obtain ⟨f, hf, hc⟩ := h
  constructor
  · intro q i
    simp only [hf, degree_add, degree_e]
    have hx := hc (show degree q ≤ degree q + 1 by omega)
    dsimp only at hx
    omega
  · intro q i j _
    simp only [hf, degree_add, degree_e]
    omega

theorem convex_iff_exchanges (hf : (Function.support g).Finite) :
    ConvexProfile g ↔ AxisConvex g ∧ Mixed g :=
  ⟨exchanges_of_convex, fun h => convex_of_exchanges hf h.1 h.2⟩

/-- Failure of the criterion saves at least one unit at an explicit pair. -/
theorem saving (hf : (Function.support g).Finite) (h : ¬ ConvexProfile g) :
    (∃ (q : Vec p) (i : Fin p),
      g q + g (q + e i + e i) + 1 ≤ g (q + e i) + g (q + e i)) ∨
    (∃ (q : Vec p) (i j : Fin p), i ≠ j ∧
      g (q + e i + e i) + g (q + e j) + 1 ≤ g (q + e i) + g (q + e i + e j)) := by
  by_cases ha : AxisConvex g
  · have hm : ¬ Mixed g := fun hm => h (convex_of_exchanges hf ha hm)
    unfold Mixed at hm
    push Not at hm
    obtain ⟨q, i, j, hij, he⟩ := hm
    exact Or.inr ⟨q, i, j, hij, he⟩
  · unfold AxisConvex at ha
    push Not at ha
    obtain ⟨q, i, he⟩ := ha
    exact Or.inl ⟨q, i, he⟩

/-- For p ≥ 1 the same sequence is eventually zero. -/
theorem eventually_zero (hp : 0 < p) (hf : (Function.support g).Finite)
    (ha : AxisConvex g) (hm : Mixed g) :
    ∃ h : ℕ → ℕ, (∀ z, g z = h (degree z)) ∧
      Monotone (fun n => (h (n+1) : ℤ) - h n) ∧ (∃ N, ∀ n ≥ N, h n = 0) := by
  obtain ⟨h, he, hc⟩ := convex_of_exchanges hf ha hm
  obtain ⟨N, hN⟩ := cutoff hf
  refine ⟨h, he, hc, N, fun n hn => ?_⟩
  let i : Fin p := ⟨0, hp⟩
  have hz := hN (n • e i) (by rw [degree_ray]; exact hn)
  rwa [he, degree_ray] at hz

/-- Subtracting the line with slope h(k+1) - h(k) leaves a function
minimized at both k and k+1. -/
theorem supporting_line (f : ℕ → ℕ)
    (hc : Monotone (fun n => (f (n+1) : ℤ) - f n)) (k : ℕ) :
    ∃ c : ℤ, ∀ a n : ℕ, a = k ∨ a = k+1 →
      (f a : ℤ) - a*c ≤ (f n : ℤ) - n*c := by
  let c := (f (k+1) : ℤ) - f k
  let F (n : ℕ) := (f n : ℤ) - n*c
  have step (n : ℕ) : F (n+1) - F n = ((f (n+1) : ℤ) - f n) - c := by
    unfold F
    push_cast
    ring
  have hmin (n : ℕ) : F k ≤ F n := by
    rcases le_total k n with hkn | hnk
    · induction n, hkn using Nat.le_induction with
      | base => exact le_rfl
      | succ j hj ih =>
        have hh : c ≤ (f (j+1) : ℤ) - f j := hc hj
        have he := step j
        omega
    · have aux (j : ℕ) (hj : n ≤ j) (hjk : j ≤ k) : F j ≤ F n := by
        induction j, hj using Nat.le_induction with
        | base => exact le_rfl
        | succ j _ ih =>
          have hj' : j ≤ k := by omega
          have hh : (f (j+1) : ℤ) - f j ≤ c := hc hj'
          have he := step j
          have hu := ih hj'
          omega
      exact aux k hnk le_rfl
  have heq : F (k+1) = F k := by
    have he : F (k+1) - F k = c - c := step k
    omega
  refine ⟨c, fun a n ha => ?_⟩
  change F a ≤ F n
  rcases ha with rfl | rfl
  · exact hmin n
  · rw [heq]
    exact hmin n

def Balanced {m : ℕ} (x : Fin m → Vec p) : Prop :=
  ∃ k : ℕ, ∀ b, degree (x b) = k ∨ degree (x b) = k + 1

theorem degree_sum {m : ℕ} (x : Fin m → Vec p) :
    degree (∑ b, x b) = ∑ b, degree (x b) := by
  unfold degree
  simp only [Finset.sum_apply]
  rw [sum_comm]

/-- Every allocation with balanced totals minimizes the cost over its fiber. -/
theorem balanced_optimal (h : ConvexProfile g) {m : ℕ} (x y : Fin m → Vec p)
    (hb : Balanced x) (he : ∑ b, x b = ∑ b, y b) :
    ∑ b, g (x b) ≤ ∑ b, g (y b) := by
  obtain ⟨f, hf, hc⟩ := h
  obtain ⟨k, hk⟩ := hb
  obtain ⟨c, hline⟩ := supporting_line f hc k
  have hd : (∑ b, (degree (x b) : ℤ)) = ∑ b, (degree (y b) : ℤ) := by
    norm_cast
    rw [← degree_sum, ← degree_sum, he]
  have hl := Finset.sum_le_sum (s := univ) (fun b _ => hline _ (degree (y b)) (hk b))
  rw [sum_sub_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, hd] at hl
  simp only [hf]
  exact_mod_cast (sub_le_sub_iff_right _).mp hl

/-- Two explicitly named slots and n unchanged slots. -/
def pair (n : ℕ) (x y z : Vec p) : Fin (n+2) → Vec p :=
  Fin.cons x (Fin.cons y (fun _ => z))

theorem sum_pair (n : ℕ) (x y z : Vec p) :
    ∑ b, pair n x y z b = x + y + n • z := by
  simp only [pair, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, sum_const,
    card_univ, Fintype.card_fin, add_assoc]

theorem cost_pair (n : ℕ) (x y z : Vec p) :
    ∑ b, g (pair n x y z b) = g x + g y + n * g z := by
  simp only [pair, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, sum_const,
    card_univ, Fintype.card_fin, smul_eq_mul, add_assoc]

/-- Test only the allocations at mz and mz+eⱼ, with m = n+2. -/
def PairTests (g : Vec p → ℕ) (n : ℕ) : Prop :=
  ∀ (z y : Vec p), (y = z ∨ ∃ j, y = z + e j) →
    ∀ w : Fin (n+2) → Vec p, ∑ b, pair n z y z b = ∑ b, w b →
      ∑ b, g (pair n z y z b) ≤ ∑ b, g (w b)

theorem convex_of_pair_tests (hf : (Function.support g).Finite) {n : ℕ}
    (h : PairTests g n) : ConvexProfile g := by
  apply convex_of_exchanges hf
  · intro q i
    let z := q + e i
    have he : z + z = q + (q + e i + e i) := by unfold z; ac_rfl
    have hh := h z z (Or.inl rfl) (pair n q (q + e i + e i) z)
      (by rw [sum_pair, sum_pair, he])
    rw [cost_pair, cost_pair] at hh
    exact Nat.le_of_add_le_add_right hh
  · intro q i j _
    let z := q + e i
    have he : z + (z + e j) = (q + e i + e i) + (q + e j) := by unfold z; ac_rfl
    have hh := h z (z + e j) (Or.inr ⟨j, rfl⟩) (pair n (q + e i + e i) (q + e j) z)
      (by rw [sum_pair, sum_pair, he])
    rw [cost_pair, cost_pair] at hh
    exact Nat.le_of_add_le_add_right hh

theorem pair_tests_iff (hf : (Function.support g).Finite) (n : ℕ) :
    PairTests g n ↔ ConvexProfile g := by
  refine ⟨convex_of_pair_tests hf, fun h z y hy w hw => balanced_optimal h _ w ?_ hw⟩
  refine ⟨degree z, fun b => ?_⟩
  cases b using Fin.cases with
  | zero => simp [pair]
  | succ b =>
    cases b using Fin.cases with
    | zero =>
      rcases hy with rfl | ⟨j, rfl⟩ <;> simp [pair]
    | succ b => simp [pair]

#print axioms pair_tests_iff
#print axioms balanced_optimal
#print axioms unit_transfer
#print axioms move_all
#print axioms convex_iff_exchanges
#print axioms saving
#print axioms eventually_zero
end Exchange

