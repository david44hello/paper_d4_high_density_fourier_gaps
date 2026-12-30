-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Statement
public import Annular.Foundation.Reference
public import Annular.ProbeMeanSeries

/-!
# Periodic means of probe observations

The half-density subtraction removes the zero mode. Parseval expresses the
remaining mean square as a finite sum against diffraction. Averaging in the
spatial variable multiplies this mean by the integral of the fixed weight.
-/

@[expose] public section
noncomputable section
namespace Annular

open D4GaussianOptimality FourierGaps MeasureTheory
open scoped Classical

variable (p : Probe) {X : Config} (P : Presentation X)

namespace ProbeMean

theorem integrable_observation :
    IntegrableOn (fun t => p.observation (X.translate t)) (latticeFundDomain P.basis) volume := by
  apply (Cell.integrable_law_iff P).mp
  simpa only [Probe.observation, value_translate, add_zero, id_eq, one_mul] using
    integrable_weighted p (Periodic.translationBounded P)
      (integrable_const (μ := Cell.law P) (1 : ℝ)) measurable_id

theorem integrable_average :
    IntegrableOn (fun t => p.average (X.translate t)) (latticeFundDomain P.basis) volume :=
  (Cell.integrable_law_iff P).mp
    (integrable_product p (Periodic.translationBounded P) (Cell.law P)).integral_prod_left

/-- The diffraction weights are squared motif amplitudes. The factor of one
quarter is the square of the density. -/
theorem mean_observation_eq (hd : X.HalfDensity) {r : ℝ} (hr : tsupport p.test ⊆ lowSet r) :
    P.mean p.observation =
      ∑ ξ ∈ band P r, (‖p.test ξ‖ ^ 2 / 4) * ‖amplitude P ξ‖ ^ 2 := by
  rw [Cell.mean_eq_integral]
  exact integral_value_sq p P hd hr 0

/-- Translation averaging makes the inner mean square independent of the
spatial argument. The remaining integral is independent of the presentation. -/
theorem mean_average_eq (hd : X.HalfDensity) :
    P.mean p.average = (∫ y : V, (1 + ‖y‖)⁻¹ ^ 8) * P.mean p.observation := by
  obtain ⟨r, _, _, hr⟩ := exists_radius p
  let f (t y : V) := (1 + ‖y‖)⁻¹ ^ 8 * ‖p.value (X.translate t) y‖ ^ 2
  have hi : Integrable (Function.uncurry f) ((Cell.law P).prod volume) :=
    integrable_product p (Periodic.translationBounded P) (Cell.law P)
  rw [Cell.mean_eq_integral, mean_observation_eq p P hd hr]
  change (∫ t, ∫ y, f t y ∂volume ∂Cell.law P) = _
  rw [integral_integral_swap hi, ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only [f]
  rw [integral_const_mul, integral_value_sq p P hd hr]

theorem weight_integral_pos : 0 < ∫ y : V, (1 + ‖y‖)⁻¹ ^ 8 := by
  refine integral_pos_of_integrable_nonneg_ne_zero (x := (0 : V)) ?_ weight_integrable
    (fun y => by positivity) (by simp)
  fun_prop (disch := intro y; positivity)

end ProbeMean

open ProbeMean

/-- A single squared radius strictly below one and a single constant work
for every periodic competitor of half density and every presentation. -/
theorem observation_mean : ObservationMean p.observation := by
  obtain ⟨r, _, hr, hs⟩ := exists_radius p
  obtain ⟨B, hB⟩ := schwartz_pow_mul_norm_le p.test 0
  simp only [pow_zero, one_mul] at hB
  refine ⟨r, B ^ 2 / 4 + 1, hr, by positivity, fun X P hd => ⟨integrable_observation p P, ?_⟩⟩
  rw [mean_observation_eq p P hd hs, lowMass_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun ξ _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hB ξ) 2)
    (by norm_num : (0 : ℝ) ≤ 4)).trans (le_add_of_nonneg_right zero_le_one)

/-- The spatially weighted observation obeys the same low-frequency bound
with the constant multiplied by the total spatial weight. -/
theorem average_mean : ObservationMean p.average := by
  obtain ⟨r, M, hr, hM, h⟩ := observation_mean p
  refine ⟨r, (∫ y : V, (1 + ‖y‖)⁻¹ ^ 8) * M, hr, mul_pos weight_integral_pos hM,
    fun X P hd => ⟨integrable_average p P, ?_⟩⟩
  rw [mean_average_eq p P hd, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h X P hd).2 weight_integral_pos.le

end Annular
