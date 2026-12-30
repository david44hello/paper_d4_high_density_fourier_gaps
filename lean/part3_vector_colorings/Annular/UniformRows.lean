-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Annular.Packing

/-!
# Local bounds for periodic pair measures

Counting ordered differences in centered windows controls translated balls
in the full row measure. For a padded packing, a short indicator test then
bounds the centered mass by the pair measure of the original window.
-/

@[expose] public section
noncomputable section
namespace Annular

open FourierGaps MeasureTheory Filter
open scoped Classical Topology ENNReal

private theorem summable_ball_indicator (X : Config) (p y : V) (R : ℝ) :
    Summable fun j : X.Site =>
      (Metric.ball y R).indicator (1 : V → ℝ) (X.pos j - p) := by
  refine summable_of_ne_finset_zero (s := (X.translate (-(p + y))).window R) fun j hj => ?_
  apply Set.indicator_of_notMem
  intro h
  apply hj
  apply Config.mem_window.mpr
  change ‖X.pos j + -(p + y)‖ < R
  rwa [← sub_eq_add_neg, sub_add_eq_sub_sub, ← dist_eq_norm_sub]

/-- Ball masses converge by averaging the indicator directly, even when the
boundary sphere contains differences of sites. -/
theorem periodic_framePairs_ball_tendsto {X : Config} (P : Presentation X) (y : V) (R : ℝ) :
    Tendsto (fun r : ℝ => (framePairs X r).real (Metric.ball y R)) atTop
      (𝓝 ((rows P).real (Metric.ball y R))) := by
  have h := Periodic.pair_average_tendsto P
    (f := (Metric.ball y R).indicator (1 : V → ℝ))
    (Set.indicator_nonneg fun _ _ => zero_le_one)
    (fun k => summable_ball_indicator X (P.motif k) y R)
  rw [integral_indicator_one measurableSet_ball] at h
  refine h.congr' (Eventually.of_forall fun r => ?_)
  dsimp only
  rw [← integral_indicator_one measurableSet_ball, FiniteFourier.integral_framePairs, smul_eq_mul]

/-- A translated unit ball has at most twice the mass of the centered ball
of radius two. Both counts include the diagonal. -/
theorem periodic_rows_ball_le {X : Config} (P : Presentation X) (hd : X.HalfDensity) (y : V) :
    (rows P).real (Metric.ball y 1) ≤ 2 * (rows P).real (Metric.ball (0 : V) 2) := by
  refine le_of_tendsto_of_tendsto (periodic_framePairs_ball_tendsto P y 1)
    ((periodic_framePairs_ball_tendsto P 0 2).const_mul 2) ?_
  filter_upwards [hd.eventually_window_card_ge_25] with r hr
  have hpos : 0 < ((X.window r).card : ℝ) := by
    exact_mod_cast (show 0 < (X.window r).card by omega)
  simp only [measureReal_def, framePairs_apply]
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
    mul_left_comm (2 : ℝ), mul_le_mul_iff_right₀ (inv_pos.mpr hpos)]
  have h := (Nat.cast_le (α := ℝ)).mpr (ball_pair_count_le (X.window r) X.pos y 1)
  push_cast at h
  simpa only [Metric.mem_ball, dist_eq_norm_sub, sub_zero, one_add_one_eq_two] using h

theorem periodic_rows_ball_le_ennreal {X : Config} (P : Presentation X) (hd : X.HalfDensity)
    (y : V) : rows P (Metric.ball y 1) ≤ 2 * rows P (Metric.ball (0 : V) 2) := by
  let := (rows_bounded P).isLocallyFiniteMeasure
  have h := ENNReal.ofReal_le_ofReal (periodic_rows_ball_le P hd y)
  rwa [ofReal_measureReal measure_ball_lt_top.ne, ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_ofNat, ofReal_measureReal measure_ball_lt_top.ne] at h

namespace Grid

/-- At dilation at least one half, a kept difference of norm less than two
comes from a difference of norm less than four in the original window. -/
theorem rows_ball_le_framePairs {X Y : Config} (P : Presentation Y)
    {r : ℝ} {L s : ℕ} {b d : ℝ} (hd : 1 / 2 ≤ d) (hdb : 2 ≤ d * b)
    (hpack : ∀ f : V → ℝ, (∀ x, d * b ≤ ‖x‖ → f x = 0) →
      Integrable f (rows P) ∧ (∫ x, f x ∂rows P) = kept X r L s d f) :
    (rows P).real (Metric.ball (0 : V) 2) ≤ (framePairs X r).real (Metric.ball (0 : V) 4) := by
  have hshort : ∀ x : V, d * b ≤ ‖x‖ →
      (Metric.ball (0 : V) 2).indicator (1 : V → ℝ) x = 0 := by
    intro x hx
    apply Set.indicator_of_notMem
    rw [Metric.mem_ball, dist_zero_right]
    exact not_lt.mpr (hdb.trans hx)
  rw [← integral_indicator_one measurableSet_ball, (hpack _ hshort).2,
    ← integral_indicator_one measurableSet_ball, FiniteFourier.integral_framePairs,
    smul_eq_mul, kept]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun j _ => ?_) (by positivity)
  have hnonneg : 0 ≤ (Metric.ball (0 : V) 4).indicator (1 : V → ℝ) (X.pos j - X.pos i) :=
    Set.indicator_nonneg (fun _ _ => zero_le_one) _
  split
  · by_cases h : d • (X.pos j - X.pos i) ∈ Metric.ball (0 : V) 2
    · have hmem : X.pos j - X.pos i ∈ Metric.ball (0 : V) 4 := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ d)]
          at h
        rw [Metric.mem_ball, dist_zero_right]
        linarith only [h, mul_le_mul_of_nonneg_right hd (norm_nonneg (X.pos j - X.pos i))]
      rw [Set.indicator_of_mem h, Set.indicator_of_mem hmem, Pi.one_apply, Pi.one_apply]
    · rw [Set.indicator_of_notMem h]
      exact hnonneg
  · exact hnonneg

end Grid
end Annular
