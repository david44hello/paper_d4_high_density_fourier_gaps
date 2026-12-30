-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Statement
public import Annular.Foundation.Reference
public import Annular.Probes
public import Annular.GapDensityBounds
public import Mathlib.MeasureTheory.Integral.Average

/-!
# Summability and integrability for probe averages

Polynomial growth of the counts in translated unit windows suffices for
absolute summability of each translated Schwartz test. A uniform count bound
also gives a uniform bound on the discrepancy, so its weighted square is
integrable in the translation variable.
-/

@[expose] public section
noncomputable section

namespace Annular

open FourierGaps FourierTransform MeasureTheory Metric Filter
open scoped SchwartzMap ENNReal

variable {Y : Config}

/-- Translation preserves the degree of a polynomial bound on local counts. -/
theorem translatedOccurrences_ball_le_of_polynomial {C : ℝ} {k : ℕ}
    (h : ∀ v : V, (((Y.translate v).window 1).card : ℝ) ≤ C * (1 + ‖v‖) ^ k)
    (x y : V) :
    translatedOccurrences Y x (ball y 1) ≤
      ENNReal.ofReal (C * (1 + ‖x‖) ^ k * (1 + ‖y‖) ^ k) := by
  have hC : 0 ≤ C := by
    simpa using (Nat.cast_nonneg _).trans (h 0)
  rw [translatedOccurrences_ball, ← ENNReal.ofReal_natCast]
  apply ENNReal.ofReal_mono
  refine (h (x - y)).trans ?_
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (by nlinarith [norm_sub_le x y, mul_nonneg (norm_nonneg x) (norm_nonneg y)]) _) hC

/-- Absolute convergence at every shift, with multiplicities retained. -/
theorem summable_norm_schwartz_of_polynomial {C : ℝ} {k : ℕ}
    (h : ∀ v : V, (((Y.translate v).window 1).card : ℝ) ≤ C * (1 + ‖v‖) ^ k)
    (f : 𝓢(V, ℂ)) (x : V) :
    Summable (fun i : Y.Site => ‖f (Y.pos i + x)‖) := by
  obtain ⟨A, hA⟩ := schwartz_pow_mul_norm_le f (8 + k)
  obtain ⟨_, _, hb⟩ := uniform_tail_bound_of_polynomial ℂ (C * (1 + ‖x‖) ^ k) A k
  have hi := (hb (translatedOccurrences Y x) (translatedOccurrences_ball_le_of_polynomial h x)
    f f.continuous.aestronglyMeasurable hA).1
  unfold translatedOccurrences at hi
  simpa only [integral_dirac] using (hasSum_integral_measure hi.norm).summable

namespace Probe

theorem summable_of_polynomial (p : Probe) {C : ℝ} {k : ℕ}
    (h : ∀ v : V, (((Y.translate v).window 1).card : ℝ) ≤ C * (1 + ‖v‖) ^ k) (x : V) :
    Summable (fun i : Y.Site => (𝓕 p.test) (Y.pos i + x)) :=
  Summable.of_norm (summable_norm_schwartz_of_polynomial h (𝓕 p.test) x)

theorem summable_of_translationBounded (p : Probe) (hY : Y.TranslationBounded) (x : V) :
    Summable (fun i : Y.Site => (𝓕 p.test) (Y.pos i + x)) := by
  obtain ⟨_, _, hb⟩ := (rapid_schwartz (𝓕 p.test)).translated_sum_bound hY
  exact Summable.of_norm (hb x).1

theorem measurable_value (p : Probe) (Y : Config) : Measurable (p.value Y) := by
  let : Countable Y.Site := Y.countable
  have hm : Measurable (fun x => ∑' i : Y.Site, (𝓕 p.test) (Y.pos i + x)) :=
    Measurable.tsum fun _ =>
      (𝓕 p.test).continuous.measurable.comp (measurable_const.add measurable_id)
  exact hm.sub measurable_const

theorem value_bounded (p : Probe) (hY : Y.TranslationBounded) :
    ∃ B : ℝ, ∀ x : V, ‖p.value Y x‖ ≤ B := by
  obtain ⟨B, _, hb⟩ := (rapid_schwartz (𝓕 p.test)).translated_sum_bound hY
  refine ⟨B + ‖(1 / 2 : ℂ) * p.test 0‖, fun x => ?_⟩
  unfold value
  exact (norm_sub_le _ _).trans (add_le_add_left
    ((norm_tsum_le_tsum_norm (hb x).1).trans (hb x).2) _)

/-- The averaging weight has exponent eight in dimension four. -/
theorem integrable_weight : Integrable (fun x : V => (1 + ‖x‖)⁻¹ ^ 8) := by
  have hd : (Module.finrank ℝ V : ℝ) < ((8 : ℕ) : ℝ) := by
    rw [finrank_euclideanSpace_fin]
    norm_num
  convert integrable_one_add_norm (μ := volume) hd using 1
  funext x
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, inv_pow]

/-- In particular the integral defining `Probe.average` is a finite integral. -/
theorem integrable_average (p : Probe) (hY : Y.TranslationBounded) :
    Integrable (fun x : V => (1 + ‖x‖)⁻¹ ^ 8 * ‖p.value Y x‖ ^ 2) := by
  obtain ⟨B, hb⟩ := p.value_bounded hY
  have hm := p.measurable_value Y
  refine (integrable_weight.mul_const (B ^ 2)).mono' (by fun_prop) ?_
  refine Eventually.of_forall fun x => ?_
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hb x) _) (by positivity)

theorem average_nonneg (p : Probe) (Y : Config) : 0 ≤ p.average Y :=
  integral_nonneg fun _ => by positivity

/-- Every unit ball contains a shift at which the weighted square is at most
its mean on that ball. There the reciprocal weight is at most
`(2 * (1 + ‖v‖)) ^ 8`. -/
theorem exists_near_le_average (p : Probe) (hY : Y.TranslationBounded) (v : V) :
    ∃ x ∈ ball v 1, ‖p.value Y x‖ ^ 2 ≤
      (2 ^ 8 * (volume.real (ball (0 : V) 1))⁻¹) * (1 + ‖v‖) ^ 8 * p.average Y := by
  have hi := p.integrable_average hY
  obtain ⟨x, hx, h⟩ := exists_le_setAverage (measure_ball_pos volume v zero_lt_one).ne'
    measure_ball_ne_top hi.integrableOn
  refine ⟨x, hx, ?_⟩
  rw [setAverage_eq, smul_eq_mul, volume.addHaar_real_ball_center] at h
  have hnear := h.trans (mul_le_mul_of_nonneg_left
    (setIntegral_le_integral hi (Eventually.of_forall fun _ => by positivity)) (by positivity))
  rw [inv_pow, inv_mul_le_iff₀ (by positivity)] at hnear
  have hd := dist_triangle x v 0
  rw [dist_zero_right, dist_zero_right] at hd
  rw [mem_ball] at hx
  have hpow : (1 + ‖x‖) ^ 8 ≤ 2 ^ 8 * (1 + ‖v‖) ^ 8 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith [norm_nonneg v]) _
  have hav := p.average_nonneg Y
  calc
    _ ≤ (1 + ‖x‖) ^ 8 * ((volume.real (ball (0 : V) 1))⁻¹ * p.average Y) := hnear
    _ ≤ 2 ^ 8 * (1 + ‖v‖) ^ 8 * ((volume.real (ball (0 : V) 1))⁻¹ * p.average Y) :=
      mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = _ := by ring

end Probe
end Annular
