-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.MatchedWindow

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

def spatialWeight (s : ℝ) (x : E4) := (s^4)⁻¹ * decay s x 12

theorem weight_nonneg {s : ℝ} (hs : 0 < s) (x : E4) :
    0 ≤ spatialWeight s x := by unfold spatialWeight decay; positivity

theorem outside_weight {R s : ℝ} (hs : 0 < s) (hr : 0 < R) {x : E4} (hx : R/32 ≤ ‖x‖) :
    spatialWeight s x ≤ 33^12 * (s/R)^8 * spatialWeight R x := by
  have h : R + ‖x‖ ≤ 33 * (s + ‖x‖) := by linarith
  have hb := pow_le_pow_left₀ (by positivity) h 12
  rw [mul_pow] at hb
  have he (t : ℝ) (ht : 0 < t) :
      spatialWeight t x = t^8/(t+‖x‖)^12 := by
    unfold spatialWeight decay
    rw [one_add_div ht.ne', div_pow, inv_div]
    field_simp
  rw [he s hs, he R hr, div_pow]
  field_simp
  linarith only [hb]

theorem weight_compare {s : ℝ} (hs : 1 ≤ s) {x y : E4} (h : ‖y‖ ≤ ‖x‖+1) :
    spatialWeight s x ≤ 4096 * spatialWeight s y := by
  have hpos : 0 < s := by linarith
  have hb : s + ‖y‖ ≤ 2*(s+‖x‖) := by
    linarith [norm_nonneg x]
  have hp := pow_le_pow_left₀ (by positivity) hb 12
  rw [mul_pow] at hp
  unfold spatialWeight decay
  field_simp
  norm_num at hp ⊢
  linarith only [hp]

end BallRigidity
