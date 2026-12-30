-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.WindowData

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical InnerProductSpace

namespace MatchedWindow

variable {X : Config} {c : E4} {R η C S D : ℝ}

set_option maxHeartbeats 600000 in
theorem strain_step (W : MatchedWindow X c R η) (hc : 0 < C) (hw : W.Bounded C) (he : η ≤ 1)
    (hs : 10 ≤ S) (hd : 0 < D) {φ θ : Probe4}
    (ht : scaledTest φ θ S) (hK : SmoothDecay S D (kernel θ))
    (p y w : E4) (hy : dist p y ≤ 1) (hw' : ‖w‖ ≤ 1) :
    |W.field θ (p+w) w - W.field θ p w - W.strain θ y w| ≤ (10^7 * C * D) / S^2 := by
  have hS : 0 < S := by linarith only [hs]
  have hp : ‖p-y‖ ≤ 1 := by
    rw [← dist_eq_norm]
    exact hy
  have hadd : p+w-y = p-y+w := by abel
  have hpw : ‖p+w-y‖ ≤ 2 := by
    rw [hadd]
    exact (norm_add_le _ _).trans (by linarith only [hp, hw'])
  have hdiff (z : E4) :
      |kernel θ (z-(p+w)) - kernel θ (z-p) + grad θ (z-y) w| ≤
        2 * (10^6 * D / S^6 * decay S (z-y) 12) := by
    have ha := delta_gradient hs hd ht hK
      (show ‖p-y‖ ≤ 2 by linarith only [hp]) (z-y)
    have hb := delta_gradient hs hd ht hK hpw (z-y)
    rw [deltaAt_eq_kernel_sub hS ht, show z-y-(p-y) = z-p by abel] at ha
    rw [deltaAt_eq_kernel_sub hS ht, show z-y-(p+w-y) = z-(p+w) by abel,
      hadd, map_add] at hb
    rw [abs_le] at ha hb ⊢
    constructor
    · linarith only [hb.1, ha.2]
    · linarith only [hb.2, ha.1]
  let f (x : D4) : ℝ := ⟪w, W.u x⟫_ℝ *
    (kernel θ (W.z x-(p+w)) - kernel θ (W.z x-p) + grad θ (W.z x-y) w)
  have hf (x : D4) (hx : x ∈ W.labels) :
      ‖f x‖ ≤ (2 * 10^6 * D / S^2) * spatialWeight S (W.z x-y) := by
    have hi : |⟪w, W.u x⟫_ℝ| ≤ 1 := by
      refine (abs_real_inner_le_norm w (W.u x)).trans ?_
      simpa only [one_mul] using
        mul_le_mul hw' ((W.u_le x hx).trans he) (norm_nonneg _) zero_le_one
    unfold f
    rw [Real.norm_eq_abs, abs_mul]
    refine (mul_le_mul hi (hdiff (W.z x)) (abs_nonneg _) zero_le_one).trans_eq ?_
    unfold spatialWeight
    field_simp [hS.ne'] <;> ring
  have hsum : |∑ x ∈ W.labels, f x| ≤ (2 * 10^6 * D / S^2) * C := by
    rw [← Real.norm_eq_abs]
    refine (norm_sum_le W.labels f).trans ((Finset.sum_le_sum hf).trans ?_)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hw.mass y S (by linarith only [hs]))
      (by positivity)
  have heq : W.field θ (p+w) w - W.field θ p w - W.strain θ y w =
      2 * ∑ x ∈ W.labels, f x := by
    simp only [field, strain, f, mul_add, mul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    ring
  rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    _ ≤ 2 * ((2 * 10^6 * D / S^2) * C) :=
      mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = (4 * 10^6) * (C * D / S^2) := by ring
    _ ≤ 10^7 * (C * D / S^2) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := by ring

end MatchedWindow

end BallRigidity

end

end
