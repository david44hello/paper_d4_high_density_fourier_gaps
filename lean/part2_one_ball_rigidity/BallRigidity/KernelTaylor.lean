-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.KernelData

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical

private theorem taylor_decay_le {S : ℝ} (hS : 0 < S) {x z : E4}
    (hz : ‖x‖ ≤ S + 2 * ‖z‖) :
    decay S z 12 ≤ 4096 * decay S x 12 := by
  have hr := div_le_div_of_nonneg_right hz hS.le
  rw [add_div, div_self hS.ne', mul_div_assoc] at hr
  have h : 1 + ‖x‖ / S ≤ 2 * (1 + ‖z‖ / S) := by
    linarith only [hr]
  have hp := pow_le_pow_left₀ (by positivity) h 12
  rw [mul_pow, show (2 : ℝ)^12 = 4096 by norm_num] at hp
  unfold decay
  rw [← div_eq_mul_inv, inv_eq_one_div,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact hp

private theorem taylor_on_ball {K : E4 → ℝ} (hk : ContDiff ℝ 2 K)
    (x y : E4) {B : ℝ} (hB : 0 ≤ B)
    (hh : ∀ z ∈ Metric.closedBall x ‖y-x‖,
      ‖fderiv ℝ (fderiv ℝ K) z‖ ≤ B) :
    |K y - K x - fderiv ℝ K x (y-x)| ≤ B * ‖y-x‖^2 ∧
    ‖fderiv ℝ K y - fderiv ℝ K x‖ ≤ B * ‖y-x‖ := by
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
  -- Apply the mean value estimate to the derivative on the whole ball.
  have hgrad (z : E4) (hz : z ∈ Metric.closedBall x ‖y-x‖) :
      ‖fderiv ℝ K z - fderiv ℝ K x‖ ≤ B * ‖y-x‖ := by
    have h := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fderiv ℝ K) (f' := fderiv ℝ (fderiv ℝ K))
      (s := Metric.closedBall x ‖y-x‖)
      (fun u _ => (hdiff u).hasFDerivAt.hasFDerivWithinAt)
      hh (convex_closedBall x ‖y-x‖) hx hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    exact h.trans (mul_le_mul_of_nonneg_left hz hB)
  refine ⟨?_, hgrad y hy⟩
  -- Subtract the tangent linear map before the second application.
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

set_option maxHeartbeats 600000 in
theorem weighted_taylor {S C : ℝ} {K : E4 → ℝ} (hs : 1 ≤ S) (hc : 0 < C)
    (hd : SmoothDecay S C K) (x y : E4) (hy : ‖x‖ ≤ 2*‖y‖) :
    |K y - K x - fderiv ℝ K x (y-x)| ≤
      100000 * C / S^6 * (‖y-x‖^2 * decay S x 12) ∧
    ‖fderiv ℝ K y - fderiv ℝ K x‖ ≤
      100000 * C / S^6 * ‖y-x‖ * decay S x 12 := by
  have hS : 0 < S := zero_lt_one.trans_le hs
  let A := C / S^6 * decay S x 12
  have hA : 0 ≤ A := by
    unfold A decay
    positivity
  have hweight (z : E4) (hz : ‖x‖ ≤ S + 2 * ‖z‖) :
      C / S^6 * decay S z 12 ≤ 4096 * A := by
    unfold A
    rw [mul_left_comm (4096 : ℝ)]
    exact mul_le_mul_of_nonneg_left (taylor_decay_le hS hz) (by positivity)
  suffices h :
      |K y - K x - fderiv ℝ K x (y-x)| ≤ 100000 * A * ‖y-x‖^2 ∧
      ‖fderiv ℝ K y - fderiv ℝ K x‖ ≤ 100000 * A * ‖y-x‖ by
    constructor
    · exact h.1.trans_eq (by unfold A; ring)
    · exact h.2.trans_eq (by unfold A; ring)
  by_cases hnear : ‖y-x‖ ≤ max S ‖x‖ / 2
  · -- The closed ball containing the segment has comparable decay throughout.
    refine taylor_on_ball hd.1 x y (B := 100000 * A) (by positivity) ?_
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have hm : max S ‖x‖ ≤ S + ‖x‖ :=
      max_le (le_add_of_nonneg_right (norm_nonneg x))
        (le_add_of_nonneg_left hS.le)
    have hzx := norm_sub_norm_le x z
    rw [norm_sub_rev x z] at hzx
    have hcmp : ‖x‖ ≤ S + 2 * ‖z‖ := by
      linarith only [hz, hnear, hm, hzx]
    exact (hd.2 z).2.2.trans ((hweight z hcmp).trans
      (mul_le_mul_of_nonneg_right (by norm_num) hA))
  · -- The displacement absorbs the missing powers of S at both endpoints.
    have hfar : S ≤ 2 * ‖y-x‖ := by
      linarith only [le_max_left S ‖x‖, not_le.mp hnear]
    have h4 : C / S^4 = C / S^6 * S^2 := by
      field_simp [hS.ne'] <;> ring
    have h5 : C / S^5 = C / S^6 * S := by
      field_simp [hS.ne'] <;> ring
    have hend (z : E4) (hz : ‖x‖ ≤ S + 2 * ‖z‖) :
        |K z| ≤ 16384 * A * ‖y-x‖^2 ∧
        ‖fderiv ℝ K z‖ ≤ 8192 * A * ‖y-x‖ := by
      obtain ⟨hv, hg, _⟩ := hd.2 z
      have hw := hweight z hz
      rw [h4, mul_right_comm] at hv
      rw [h5, mul_right_comm] at hg
      constructor
      · refine hv.trans ((mul_le_mul hw (pow_le_pow_left₀ hS.le hfar 2)
          (sq_nonneg S) (by positivity)).trans_eq ?_)
        ring
      · refine hg.trans ((mul_le_mul hw hfar hS.le
          (by positivity)).trans_eq ?_)
        ring
    have hx' := hend x (by linarith only [hS, norm_nonneg x])
    have hy' := hend y (by linarith only [hS, hy])
    constructor
    · have hop : |fderiv ℝ K x (y-x)| ≤ 8192 * A * ‖y-x‖^2 := by
        rw [← Real.norm_eq_abs, sq, ← mul_assoc]
        exact ((fderiv ℝ K x).le_opNorm (y-x)).trans
          (mul_le_mul_of_nonneg_right hx'.2 (norm_nonneg _))
      refine (abs_sub _ _).trans ((add_le_add
        ((abs_sub _ _).trans (add_le_add hy'.1 hx'.1)) hop).trans ?_)
      linarith only [mul_nonneg hA (sq_nonneg ‖y-x‖)]
    · refine (norm_sub_le _ _).trans ((add_le_add hy'.2 hx'.2).trans ?_)
      linarith only [mul_nonneg hA (norm_nonneg (y-x))]

end BallRigidity
