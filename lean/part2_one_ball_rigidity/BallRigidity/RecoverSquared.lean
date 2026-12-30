-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.WindowSquare
public import BallRigidity.WindowStrain
public import BallRigidity.WindowMass
public import BallRigidity.WindowPowers
public import BallRigidity.SmoothScale

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical

theorem recover_squared {φ : Probe4} (hp : ProbeAt 1 φ)
    (h : WindowRecovery φ) : SquaredControl := by
  obtain ⟨A, hA, hrec⟩ := h
  obtain ⟨C, hC, hbound⟩ := MatchedWindow.bounded_exists
  obtain ⟨D, hD, hdecay⟩ := smooth_scale φ
  refine ⟨4*A + 24*1001*(1 + 10^7*C*D) + 4, by positivity, ?_⟩
  filter_upwards [hrec, spatial_top.eventually (eventually_ge_atTop 32),
    eventually_ge_atTop 1] with k hk hR hk1
  intro X c W hu a b ha hb
  have he : tolerance k ≤ 1 := by
    unfold tolerance
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hS : 10 ≤ (2 : ℝ)^(13*k) := by
    calc
      (10 : ℝ) ≤ (2 : ℝ)^4 := by norm_num
      _ ≤ (2 : ℝ)^(13*k) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
  have hS1 : 1 ≤ (2 : ℝ)^(13*k) := one_le_pow₀ (by norm_num)
  obtain ⟨θ, ht, hθ⟩ := scale_probe hp hS1
  have hw := hbound W hu (by linarith only [hR])
  have hseg := W.segment_bound hu hC hw (tolerance_pos k).le he hR hS hD
    ht hθ (hdecay _ hS1 θ ht)
  refine (W.distance_error hR he θ (hk W hu θ ht) hseg a b ha hb).trans ?_
  have hstrain := mul_le_mul_of_nonneg_left (window_powers k).2
    (show 0 ≤ 8*1001*(1 + 10^7*C*D) by positivity)
  have h1 : 1 ≤ (2 : ℝ)^(11*k) := one_le_pow₀ (by norm_num)
  linear_combination hstrain + 4 * h1

end BallRigidity

end

end
