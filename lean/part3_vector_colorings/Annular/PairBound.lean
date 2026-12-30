-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Statement

/-!
# Uniform local bounds for finite pair measures

Sites are counted with their labels, including when positions coincide.
-/

@[expose] public section
noncomputable section

namespace Annular
open FourierGaps Real MeasureTheory Filter
open scoped Classical Topology ENNReal

/-- The edges selected by `P` are charged to the first endpoint. If any edge
at `i` is charged there, its other endpoint has at least as many neighbors
as `i`, and all those neighbors are close to `i`. -/
private theorem charged_le {ι : Type*} (s : Finset ι) (R D P : ι → ι → Prop)
    (hclose : ∀ i j k, R i j → R k j → D i k)
    (hdeg : ∀ i j, P i j →
      (s.filter (R i)).card ≤ (s.filter fun k => R k j).card) :
    (∑ i ∈ s, ∑ j ∈ s, if R i j ∧ P i j then 1 else 0) ≤
      ∑ i ∈ s, (s.filter (D i)).card := by
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.card_filter]
  by_cases h : (s.filter fun j => R i j ∧ P i j).Nonempty
  · obtain ⟨j, hj⟩ := h
    obtain ⟨_, hij, hp⟩ := Finset.mem_filter.mp hj
    calc
      _ ≤ (s.filter (R i)).card := by
        apply Finset.card_le_card
        intro k hk
        obtain ⟨hk, hik, _⟩ := Finset.mem_filter.mp hk
        exact Finset.mem_filter.mpr ⟨hk, hik⟩
      _ ≤ (s.filter fun k => R k j).card := hdeg i j hp
      _ ≤ _ := by
        apply Finset.card_le_card
        intro k hk
        obtain ⟨hk, hkj⟩ := Finset.mem_filter.mp hk
        exact Finset.mem_filter.mpr ⟨hk, hclose i j k hij hkj⟩
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

/-- Count ordered differences in a translated ball by charging each edge
to the endpoint of smaller degree in the bipartite graph. Ties go to the
first endpoint. The positions need not be distinct. -/
theorem ball_pair_count_le {ι : Type*} (s : Finset ι) (p : ι → V) (y : V) (b : ℝ) :
    (∑ i ∈ s, (s.filter fun j => p j - p i ∈ Metric.ball y b).card) ≤
      2 * ∑ i ∈ s, (s.filter fun j => dist (p j) (p i) < b + b).card := by
  let R (i j : ι) := p j - p i ∈ Metric.ball y b
  let D (i k : ι) := dist (p k) (p i) < b + b
  let P (i j : ι) := (s.filter (R i)).card ≤ (s.filter fun k => R k j).card
  have hleft : ∀ i j k, R i j → R k j → D i k := by
    intro i j k hij hkj
    unfold D
    rw [← dist_sub_left (p j) (p k) (p i)]
    exact lt_of_le_of_lt (dist_triangle_right _ _ y)
      (add_lt_add (Metric.mem_ball.mp hkj) (Metric.mem_ball.mp hij))
  have hright : ∀ i j k, R j i → R j k → D i k := by
    intro i j k hji hjk
    unfold D
    rw [← dist_sub_right (p k) (p i) (p j)]
    exact lt_of_le_of_lt (dist_triangle_right _ _ y)
      (add_lt_add (Metric.mem_ball.mp hjk) (Metric.mem_ball.mp hji))
  have hl := charged_le s R D P hleft (fun _ _ h => h)
  have hr := charged_le s (fun i j => R j i) D (fun i j => ¬P j i) hright
    (fun _ _ h => le_of_not_ge h)
  rw [Finset.sum_comm] at hr
  rw [two_mul]
  refine le_trans ?_ (add_le_add hl hr)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  change (if R i j then 1 else 0) ≤ _
  by_cases h : P i j <;> simp [h]

/-- The normalized count formula also holds for an empty window, when
both sides are zero. -/
theorem framePairs_apply (X : Config) (r : ℝ) (s : Set V) :
    framePairs X r s = ENNReal.ofReal (((X.window r).card : ℝ)⁻¹ *
      ∑ i ∈ X.window r, (((X.window r).filter fun j => X.pos j - X.pos i ∈ s).card : ℝ)) := by
  by_cases h : (X.window r).Nonempty
  · have hpos : 0 < ((X.window r).card : ℝ) := by exact_mod_cast h.card_pos
    rw [framePairs, smul_apply, smul_eq_mul, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => Nat.cast_nonneg _)]
    simp only [sum_apply, Measure.dirac_apply, Set.indicator, Pi.one_apply,
      Finset.sum_boole, ENNReal.ofReal_natCast]
  · simp [framePairs, Finset.not_nonempty_iff_eq_empty.mp h]

/-- Every label contributes a self-pair. Coincident distinct labels can
increase the mass at zero. -/
theorem dirac_le_framePairs {X : Config} {r : ℝ} (h : (X.window r).Nonempty) :
    Measure.dirac (0 : V) ≤ framePairs X r := by
  refine Measure.le_iff'.mpr fun s => ?_
  rw [Measure.dirac_apply, framePairs_apply]
  by_cases hs : (0 : V) ∈ s
  · rw [Set.indicator_of_mem hs, Pi.one_apply, ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    have hpos : 0 < ((X.window r).card : ℝ) := by exact_mod_cast h.card_pos
    rw [le_inv_mul_iff₀ hpos, mul_one]
    calc
      _ = ∑ _i ∈ X.window r, (1 : ℝ) := by simp
      _ ≤ _ := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hmem : i ∈ (X.window r).filter (fun j => X.pos j - X.pos i ∈ s) :=
          Finset.mem_filter.mpr ⟨hi, by simpa using hs⟩
        exact_mod_cast Finset.one_le_card.mpr ⟨i, hmem⟩
  · simp [hs]

/-- A bound for unit-ball counts of the configuration works for every
window, with the same constant after averaging over the first index. -/
theorem framePairs_ball_le_of_translationBounded {X : Config} (hX : X.TranslationBounded) :
    ∃ C : ℝ, ∀ r : ℝ, ∀ y : V, framePairs X r (Metric.ball y 1) ≤ ENNReal.ofReal C := by
  obtain ⟨N, hN⟩ := hX
  refine ⟨N, fun r y => ?_⟩
  rw [framePairs_apply]
  apply ENNReal.ofReal_le_ofReal
  by_cases h : (X.window r).Nonempty
  · have hpos : 0 < ((X.window r).card : ℝ) := by exact_mod_cast h.card_pos
    rw [inv_mul_le_iff₀ hpos]
    calc
      _ ≤ ∑ _i ∈ X.window r, (N : ℝ) := by
        refine Finset.sum_le_sum fun i _ => Nat.cast_le.mpr ?_
        refine le_trans (Finset.card_le_card ?_) (hN (-(X.pos i + y)))
        intro j hj
        have hj' := Metric.mem_ball.mp (Finset.mem_filter.mp hj).2
        rw [dist_eq_norm_sub] at hj'
        apply (Config.mem_window (X := X.translate (-(X.pos i + y))) (i := j) (r := 1)).mpr
        change ‖X.pos j + -(X.pos i + y)‖ < 1
        rwa [← sub_eq_add_neg, sub_add_eq_sub_sub]
      _ = _ := by simp
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

/-- Each pair at distance less than two has Gaussian weight at least
`exp (-4 * a)`. The sum here includes all pairs, including the diagonal. -/
theorem ball_pair_count_le_gaussian {ι : Type*} (s : Finset ι) (p : ι → V)
    {a : ℝ} (ha : 0 < a) (y : V) :
    (∑ i ∈ s, ((s.filter fun j => p j - p i ∈ Metric.ball y 1).card : ℝ)) ≤
      2 * exp (4 * a) * ∑ i ∈ s, ∑ j ∈ s, exp (-a * ‖p j - p i‖ ^ 2) := by
  have hcount := (Nat.cast_le (α := ℝ)).mpr (ball_pair_count_le s p y 1)
  push_cast at hcount
  refine hcount.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with hj
  · rw [Nat.cast_one, ← exp_add, one_le_exp_iff]
    rw [dist_eq_norm_sub] at hj
    have hs : ‖p j - p i‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (p j - p i)]
    nlinarith [mul_le_mul_of_nonneg_left hs ha.le]
  · rw [Nat.cast_zero]
    positivity

/-- Normalizing the Gaussian sum including self adds exactly one to the
finite energy in a nonempty window. -/
theorem gaussian_sum_eq_one_add_finiteEnergy {X : Config} {r : ℝ}
    (h : (X.window r).Nonempty) (a : ℝ) :
    ((X.window r).card : ℝ)⁻¹ *
      (∑ i ∈ X.window r, ∑ j ∈ X.window r, exp (-a * ‖X.pos j - X.pos i‖ ^ 2)) =
      1 + X.finiteEnergy a r := by
  have hrow (i : X.Site) (hi : i ∈ X.window r) :
      (∑ j ∈ X.window r, exp (-a * ‖X.pos j - X.pos i‖ ^ 2)) =
        1 + ∑ j ∈ (X.window r).erase i, exp (-a * ‖X.pos j - X.pos i‖ ^ 2) := by
    rw [← Finset.add_sum_erase _ _ hi]
    simp
  have hpos : 0 < ((X.window r).card : ℝ) := by exact_mod_cast h.card_pos
  rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib, mul_add, Finset.sum_const,
    nsmul_eq_mul, mul_one, inv_mul_cancel₀ hpos.ne', Config.finiteEnergy]

/-- A pointwise estimate independent of the center of the unit ball.
It applies even to an empty window. -/
theorem framePairs_ball_le (X : Config) {a : ℝ} (ha : 0 < a) (r : ℝ) (y : V) :
    framePairs X r (Metric.ball y 1) ≤
      ENNReal.ofReal (2 * exp (4 * a) * (1 + X.finiteEnergy a r)) := by
  rw [framePairs_apply]
  by_cases h : (X.window r).Nonempty
  · apply ENNReal.ofReal_le_ofReal
    rw [← gaussian_sum_eq_one_add_finiteEnergy h, mul_left_comm (2 * exp (4 * a))]
    exact mul_le_mul_of_nonneg_left (ball_pair_count_le_gaussian _ _ ha y) (by positivity)
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

/-- Convergence of the finite energies to any finite value suffices for
a common bound, including the initial windows of the sequence. -/
theorem framePairs_ball_le_of_tendsto {X : Config} {a : ℝ} (ha : 0 < a)
    {r : ℕ → ℝ} {E : ℝ≥0∞}
    (hlim : Tendsto (fun j => ENNReal.ofReal (X.finiteEnergy a (r j))) atTop (𝓝 E))
    (hE : E ≠ ∞) :
    ∃ C : ℝ, ∀ j : ℕ, ∀ y : V, framePairs X (r j) (Metric.ball y 1) ≤ ENNReal.ofReal C := by
  have hreal : Tendsto (fun j => X.finiteEnergy a (r j)) atTop (𝓝 E.toReal) := by
    refine ((ENNReal.tendsto_toReal hE).comp hlim).congr' ?_
    refine Eventually.of_forall fun j => ENNReal.toReal_ofReal ?_
    unfold Config.finiteEnergy
    positivity
  obtain ⟨M, hM⟩ := hreal.bddAbove_range
  refine ⟨2 * exp (4 * a) * (1 + M), fun j y => (framePairs_ball_le X ha (r j) y).trans ?_⟩
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_left (add_le_add_right (hM (Set.mem_range_self j)) 1) (by positivity)

/-- Uniform physical bound along growing windows realizing the finite lower
energy. The estimate itself uses neither density nor growth of the radii. -/
theorem framePairs_uniform_bound {a : ℝ} (ha : 0 < a) {X : Config} (_hX : X.HalfDensity)
    {r : ℕ → ℝ} (_hr : Tendsto r atTop atTop)
    (hlim : Tendsto (fun j => ENNReal.ofReal (X.finiteEnergy a (r j))) atTop (𝓝 (X.energy a)))
    (hE : X.energy a ≠ ∞) :
    ∃ C : ℝ, ∀ j : ℕ, ∀ y : V, framePairs X (r j) (Metric.ball y 1) ≤ ENNReal.ofReal C :=
  framePairs_ball_le_of_tendsto ha hlim hE

end Annular
