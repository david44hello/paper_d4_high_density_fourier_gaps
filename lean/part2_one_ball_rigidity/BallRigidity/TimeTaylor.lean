-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.FluxData
public import BallRigidity.TimeDerivative

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ContDiff

theorem time_remainder {A : ℝ → ℂ} (h : rapid A) (h' : rapid (amplDeriv A))
    (h'' : rapid (amplDeriv (amplDeriv A))) :
    ∃ C : ℝ, 0 < C ∧ ∀ t r : ℝ, ‖superpose A (t-r) - superpose A t +
      (r:ℂ)*superpose (amplDeriv A) t‖ ≤ C*r^2 := by
  let B : ℝ := ∫ s in Set.Ioi (0 : ℝ), ‖amplDeriv (amplDeriv A) s‖
  let C : ℝ := max 1 B
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left 1 B)
  have hbound (u : ℝ) : ‖superpose (amplDeriv (amplDeriv A)) u‖ ≤ C :=
    (superpose_bound h'' u).trans (le_max_right 1 B)
  refine ⟨C, hC, ?_⟩
  intro t r
  have hstep : t - r - t = -r := by ring
  have ht : t ∈ Metric.closedBall t ‖r‖ :=
    Metric.mem_closedBall_self (norm_nonneg r)
  have htr : t - r ∈ Metric.closedBall t ‖r‖ := by
    simp only [Metric.mem_closedBall, dist_eq_norm, hstep, norm_neg, le_refl]
  -- Bound the variation of the first derivative on the whole ball.
  have hinc : ∀ u ∈ Metric.closedBall t ‖r‖,
      ‖superpose (amplDeriv A) u - superpose (amplDeriv A) t‖ ≤ C * ‖r‖ := by
    intro u hu
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := superpose (amplDeriv A))
      (f' := superpose (amplDeriv (amplDeriv A)))
      (s := Metric.closedBall t ‖r‖) (x := t) (y := u) (C := C)
      (fun v _ => (superpose_deriv h' h'' v).hasDerivWithinAt)
      (fun v _ => hbound v) (convex_closedBall t ‖r‖) ht hu
    rw [Metric.mem_closedBall, dist_eq_norm] at hu
    exact hm.trans (mul_le_mul_of_nonneg_left hu hC.le)
  -- Subtract the tangent linear term before applying the estimate again.
  have hlin (u : ℝ) :
      HasDerivAt (fun v : ℝ => (v : ℂ) * superpose (amplDeriv A) t)
        (superpose (amplDeriv A) t) u := by
    simpa only [Complex.ofReal_one, one_mul] using
      (hasDerivAt_id' u).ofReal_comp.mul_const (superpose (amplDeriv A) t)
  have hrem := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u : ℝ => superpose A u - (u : ℂ) * superpose (amplDeriv A) t)
    (f' := fun u : ℝ => superpose (amplDeriv A) u - superpose (amplDeriv A) t)
    (s := Metric.closedBall t ‖r‖) (x := t) (y := t - r) (C := C * ‖r‖)
    (fun u _ => ((superpose_deriv h h' u).fun_sub (hlin u)).hasDerivWithinAt)
    hinc (convex_closedBall t ‖r‖) ht htr
  rw [sub_sub_sub_comm, ← sub_mul, ← Complex.ofReal_sub, hstep,
    Complex.ofReal_neg, neg_mul, sub_neg_eq_add, norm_neg,
    mul_assoc C, ← pow_two, Real.norm_eq_abs, sq_abs] at hrem
  exact hrem

end BallRigidity

end

end
