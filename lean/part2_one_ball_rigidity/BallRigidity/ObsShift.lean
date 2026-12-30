-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Detecting
public import FourierGaps.ProbeCount

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real MeasureTheory
open scoped Topology Classical

private theorem spatial_weight_shift_le (x t : E4) :
    (1 + ‖x + t‖)⁻¹ ^ 8 ≤ (1 + ‖t‖) ^ 8 * (1 + ‖x‖)⁻¹ ^ 8 := by
  have h := norm_sub_le (x + t) t
  rw [add_sub_cancel_right] at h
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ 8
  rw [← div_eq_mul_inv, inv_eq_one_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [h, mul_nonneg (norm_nonneg t) (norm_nonneg (x + t))]

private theorem discrepancy_shift (ψ : Probe) (Y : Config) (t x : E4) :
    discrepancy ψ (Y.translate t) x = discrepancy ψ Y (x - t) := by
  have hsub (p : E4) : x - (p + t) = x - t - p := by
    rw [add_comm p t, sub_add_eq_sub_sub]
  dsimp only [discrepancy, Config.translate]
  simp only [hsub]

theorem observed_shift (φ : ℕ → Probe) (m : ℕ) {Y : Config}
    (hp : Y.Periodic) (hd : Y.HalfDensity) (t : E4) :
    observed φ m (Y.translate t) ≤ (1 + ‖t‖) ^ 8 * observed φ m Y := by
  obtain ⟨P⟩ := (periodic_iff Y).mp hp
  obtain ⟨hm, hv⟩ := cellNormalization P hd
  unfold observed
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  let F (Z : Config) (x : E4) : ℝ :=
    (1 + ‖x‖)⁻¹ ^ 8 * ‖discrepancy (φ i) Z x‖ ^ 2
  have hF0 (Z : Config) (x : E4) : 0 ≤ F Z x := by
    dsimp only [F]
    positivity
  have hi : Integrable (F Y) volume :=
    error_integrable P (φ i) hm hv
  change (∫ x : E4, F (Y.translate t) x) ≤
    (1 + ‖t‖) ^ 8 * (∫ x : E4, F Y x)
  rw [← integral_add_right_eq_self (μ := (volume : Measure E4))
    (F (Y.translate t)) t, ← integral_const_mul]
  refine integral_mono_of_nonneg
    (Eventually.of_forall fun x => hF0 (Y.translate t) (x + t))
    (hi.const_mul ((1 + ‖t‖) ^ 8)) ?_
  refine Eventually.of_forall fun x => ?_
  dsimp only [F]
  rw [discrepancy_shift, add_sub_cancel_right, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (spatial_weight_shift_le x t) (sq_nonneg _)

end BallRigidity
