-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.FluxData

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ContDiff

/-- Two mean value estimates on the ball containing the displacement. -/
private theorem screen_taylor {K : E4 → ℝ} (hk : ContDiff ℝ 2 K)
    (x y : E4) {B : ℝ} (hB : 0 ≤ B)
    (hh : ∀ z ∈ Metric.closedBall x ‖y-x‖,
      ‖fderiv ℝ (fderiv ℝ K) z‖ ≤ B) :
    |K y - K x - fderiv ℝ K x (y-x)| ≤ B * ‖y-x‖^2 := by
  have hx : x ∈ Metric.closedBall x ‖y-x‖ := by
    rw [Metric.mem_closedBall, dist_self]
    exact norm_nonneg _
  have hy : y ∈ Metric.closedBall x ‖y-x‖ := by
    simp [Metric.mem_closedBall, dist_eq_norm]
  have hdiff : Differentiable ℝ (fderiv ℝ K) := by
    intro z
    have hz : ContDiffAt ℝ 2 K z := hk.contDiffAt
    have h₁ : ContDiffAt ℝ 1 (fderiv ℝ K) z :=
      hz.fderiv_right (m := 1) le_rfl
    exact h₁.differentiableAt one_ne_zero
  have hgrad (z : E4) (hz : z ∈ Metric.closedBall x ‖y-x‖) :
      ‖fderiv ℝ K z - fderiv ℝ K x‖ ≤ B * ‖y-x‖ := by
    have h := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fderiv ℝ K) (f' := fderiv ℝ (fderiv ℝ K))
      (s := Metric.closedBall x ‖y-x‖)
      (fun u _ => (hdiff u).hasFDerivAt.hasFDerivWithinAt)
      hh (convex_closedBall x ‖y-x‖) hx hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    exact h.trans (mul_le_mul_of_nonneg_left hz hB)
  let L := fderiv ℝ K x
  have hK : Differentiable ℝ K := hk.differentiable (by decide)
  have hsub (z : E4) :
      HasFDerivAt (fun u => K u - L u) (fderiv ℝ K z - L) z :=
    (hK z).hasFDerivAt.sub (L.hasFDerivAt (x := z))
  rw [map_sub, sub_sub_sub_comm, ← Real.norm_eq_abs, sq, ← mul_assoc]
  exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun u => K u - L u) (f' := fun u => fderiv ℝ K u - L)
    (s := Metric.closedBall x ‖y-x‖)
    (fun u _ => (hsub u).hasFDerivWithinAt)
    hgrad (convex_closedBall x ‖y-x‖) hx hy

theorem Screen.remainder (Q : Screen) {x h : E4} (hh : ‖h‖ ≤ 1) :
    |Q.K (x-h) - Q.K x + fderiv ℝ Q.K x h| ≤ 4096 * Q.D * BallRigidity.decay 1 x 12 * ‖h‖^2 := by
  have hstep : x - h - x = -h := by abel
  have hB : 0 ≤ 4096 * Q.D * BallRigidity.decay 1 x 12 := by
    have hD := Q.pos
    unfold BallRigidity.decay
    positivity
  have hess (z : E4) (hz : z ∈ Metric.closedBall x ‖x-h-x‖) :
      ‖fderiv ℝ (fderiv ℝ Q.K) z‖ ≤ 4096 * Q.D * BallRigidity.decay 1 x 12 := by
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm, hstep, norm_neg] at hz
    have hcmp : ‖x‖ ≤ ‖z‖ + 1 := by
      linarith only [norm_sub_norm_le x z, hz, hh]
    have hw : BallRigidity.decay 1 z 12 ≤ 4096 * BallRigidity.decay 1 x 12 := by
      simpa only [spatialWeight, one_pow, inv_one, one_mul] using
        (weight_compare (s := 1) le_rfl hcmp)
    refine (Q.decay.2 z).2.2.trans ?_
    rw [one_pow, div_one, mul_comm (4096 : ℝ) Q.D, mul_assoc Q.D]
    exact mul_le_mul_of_nonneg_left hw Q.pos.le
  have ht := screen_taylor Q.decay.1 x (x-h) hB hess
  rw [hstep, map_neg, sub_neg_eq_add, norm_neg] at ht
  exact ht

end BallRigidity

end

end
