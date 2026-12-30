-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.BandData
public import BallRigidity.TaylorPhase

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical InnerProductSpace

private theorem band_decay_le {S : ℝ} (hS : 0 < S) {x z : E4}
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

set_option maxHeartbeats 600000 in
private theorem band_increment {S C : ℝ} (hs : 1 ≤ S) (hc : 0 < C)
    {F : E4 → ℂ} (hd : Differentiable ℝ F)
    (hF : ∀ x, ‖F x‖ ≤ C / S^5 * decay S x 12 ∧
      ‖fderiv ℝ F x‖ ≤ C / S^6 * decay S x 12)
    (x y : E4) (hxy : ‖x‖ ≤ 2 * ‖y‖) :
    ‖F y - F x‖ ≤ 10000 * (C / S^5 * decay S x 12) * ‖y-x‖ := by
  have hS : 0 < S := zero_lt_one.trans_le hs
  let A := C / S^5 * decay S x 12
  have hA : 0 ≤ A := by
    unfold A decay
    positivity
  have hweight (z : E4) (hz : ‖x‖ ≤ S + 2 * ‖z‖) :
      C / S^5 * decay S z 12 ≤ 4096 * A := by
    unfold A
    rw [mul_left_comm (4096 : ℝ)]
    exact mul_le_mul_of_nonneg_left (band_decay_le hS hz) (by positivity)
  change ‖F y - F x‖ ≤ 10000 * A * ‖y-x‖
  by_cases hnear : ‖y-x‖ ≤ max S ‖x‖ / 2
  · -- The decay is comparable throughout the ball containing the segment.
    have hx : x ∈ Metric.closedBall x ‖y-x‖ :=
      Metric.mem_closedBall_self (norm_nonneg _)
    have hy : y ∈ Metric.closedBall x ‖y-x‖ := by
      simp [Metric.mem_closedBall, dist_eq_norm]
    have hcoef : C / S^6 ≤ C / S^5 :=
      div_le_div_of_nonneg_left hc.le (by positivity)
        (pow_le_pow_right₀ hs (by norm_num))
    have hgrad (z : E4) (hz : z ∈ Metric.closedBall x ‖y-x‖) :
        ‖fderiv ℝ F z‖ ≤ 10000 * A := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      have hm : max S ‖x‖ ≤ S + ‖x‖ :=
        max_le (le_add_of_nonneg_right (norm_nonneg x))
          (le_add_of_nonneg_left hS.le)
      have hzx := norm_sub_norm_le x z
      rw [norm_sub_rev x z] at hzx
      have hcmp : ‖x‖ ≤ S + 2 * ‖z‖ := by
        linarith only [hz, hnear, hm, hzx]
      have hwz : 0 ≤ decay S z 12 := by
        unfold decay
        positivity
      calc
        ‖fderiv ℝ F z‖ ≤ C / S^6 * decay S z 12 := (hF z).2
        _ ≤ C / S^5 * decay S z 12 :=
          mul_le_mul_of_nonneg_right hcoef hwz
        _ ≤ 4096 * A := hweight z hcmp
        _ ≤ 10000 * A :=
          mul_le_mul_of_nonneg_right (by norm_num) hA
    exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := F) (f' := fderiv ℝ F)
      (s := Metric.closedBall x ‖y-x‖)
      (fun z _ => (hd z).hasFDerivAt.hasFDerivWithinAt)
      hgrad (convex_closedBall x ‖y-x‖) hx hy
  · -- For large displacements the endpoint bounds suffice.
    have hfar : S ≤ 2 * ‖y-x‖ := by
      linarith only [le_max_left S ‖x‖, not_le.mp hnear]
    have hx : ‖F x‖ ≤ A := (hF x).1
    have hy : ‖F y‖ ≤ 4096 * A :=
      (hF y).1.trans (hweight y (by linarith only [hS, hxy]))
    refine (norm_sub_le _ _).trans ((add_le_add hy hx).trans ?_)
    linarith only [hA, mul_le_mul_of_nonneg_left (hs.trans hfar) hA]

private theorem paired_abs_le (p z w : ℂ) (a : ℝ) :
    |-(((p - 1) * z).im) / (2 * Real.pi) - a * w.re| ≤
      |a| * ‖z - w‖ +
        (|1 - p.re| + |p.im + 2 * Real.pi * a|) * ‖z‖ := by
  have hπ : 1 ≤ 2 * Real.pi := by
    linarith only [Real.two_le_pi]
  have hsplit :
      -(((p - 1) * z).im) / (2 * Real.pi) - a * w.re =
        a * (z - w).re +
          ((1 - p.re) * z.im - (p.im + 2 * Real.pi * a) * z.re) /
            (2 * Real.pi) := by
    simp only [Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im]
    field_simp [Real.pi_ne_zero] <;> ring
  rw [hsplit]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg _)
  · rw [abs_div, abs_of_pos (zero_lt_one.trans_le hπ)]
    refine (div_le_self (abs_nonneg _) hπ).trans ((abs_sub _ _).trans ?_)
    rw [abs_mul, abs_mul, add_mul]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg _))

set_option maxHeartbeats 600000 in
theorem paired_remainder {e δ f : ℝ} {N : ℕ} (D : Normalized e δ f N)
    (he : e ≤ 1/1000) {S C : ℝ} (hs : 1 ≤ S) (hc : 0 < C)
    {v : E4} (hv : frequency v) {F : E4 → ℂ} (hd : Differentiable ℝ F)
    (hF : ∀ x, ‖F x‖ ≤ C / S^5 * decay S x 12 ∧
      ‖fderiv ℝ F x‖ ≤ C / S^6 * decay S x 12) (x : D4) :
    let y := D.X.pos (D.label x)
    |-(((phase v y - 1) * F y).im) / (2*Real.pi) - ⟪v,D.u x⟫_ℝ * (F x.val).re| ≤
      10^10*C / S^5 * pointError D S x := by
  intro y
  have hS : 0 < S := zero_lt_one.trans_le hs
  let A := C / S^5 * decay S x.val 12
  have hA : 0 ≤ A := by
    unfold A decay
    positivity
  have hy : ‖F y‖ ≤ 4096 * A := by
    unfold A
    rw [mul_left_comm (4096 : ℝ)]
    exact (hF y).1.trans (mul_le_mul_of_nonneg_left
      (decay_at_image D he hs x) (by positivity))
  have hdiff : ‖F y - F x.val‖ ≤ 10000 * A * ‖D.u x‖ :=
    band_increment hs hc hd hF x.val y (norm_at_image D he x)
  have hvu : |⟪v,D.u x⟫_ℝ| ≤ ‖D.u x‖ := by
    simpa only [hv.1, one_mul] using abs_real_inner_le_norm v (D.u x)
  obtain ⟨hre, him⟩ := phase_error D hv x
  refine (paired_abs_le (phase v y) (F y) (F x.val) ⟪v,D.u x⟫_ℝ).trans ?_
  refine (add_le_add
    (mul_le_mul hvu hdiff (norm_nonneg _) (norm_nonneg _))
    (mul_le_mul (add_le_add hre him) hy (norm_nonneg _) (by positivity))).trans ?_
  calc
    _ = (10000 + (1000 + 1000) * 4096) * (A * ‖D.u x‖^2) := by
      ring
    _ ≤ (10 : ℝ)^10 * (A * ‖D.u x‖^2) :=
      mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hA (sq_nonneg _))
    _ = 10^10*C / S^5 * pointError D S x := by
      unfold A pointError
      ring

end BallRigidity

end

end
