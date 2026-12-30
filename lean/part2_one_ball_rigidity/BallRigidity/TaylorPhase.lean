-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Directions

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical InnerProductSpace

-- Two applications of the mean value inequality on the imaginary axis
-- give a quadratic remainder valid at every scale.
private theorem phase_exp_remainder (z : ℂ) (hz : z.re = 0) :
    ‖Complex.exp z - z - 1‖ ≤ ‖z‖ ^ 2 := by
  let S : Set ℂ :=
    {w : ℂ | w.re = 0} ∩ Metric.closedBall (0 : ℂ) ‖z‖
  have haxis : Convex ℝ {w : ℂ | w.re = 0} :=
    convex_hyperplane Complex.reLm.isLinear 0
  have hS : Convex ℝ S :=
    haxis.inter (convex_closedBall (0 : ℂ) ‖z‖)
  have h0 : (0 : ℂ) ∈ S :=
    ⟨Complex.zero_re, Metric.mem_closedBall_self (norm_nonneg z)⟩
  have hzS : z ∈ S :=
    ⟨hz, Metric.mem_closedBall.mpr (dist_zero_right z).le⟩
  have hnorm : ∀ w ∈ S, ‖Complex.exp w‖ ≤ 1 := by
    intro w hw
    have hw0 : w.re = 0 := hw.1
    exact le_of_eq (by rw [Complex.norm_exp, hw0, Real.exp_zero])
  have hinc : ∀ w ∈ S, ‖Complex.exp w - 1‖ ≤ ‖z‖ := by
    intro w hw
    have hwz : w ∈ Metric.closedBall (0 : ℂ) ‖z‖ := hw.2
    rw [Metric.mem_closedBall, dist_zero_right] at hwz
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := Complex.exp) (f' := Complex.exp)
      (s := S) (x := 0) (y := w) (C := 1)
      (fun u _ => (Complex.hasDerivAt_exp u).hasDerivWithinAt)
      hnorm hS h0 hw
    rw [Complex.exp_zero, sub_zero, one_mul] at h
    exact h.trans hwz
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun w : ℂ => Complex.exp w - w)
    (f' := fun w : ℂ => Complex.exp w - 1)
    (s := S) (x := 0) (y := z) (C := ‖z‖)
    (fun w _ =>
      ((Complex.hasDerivAt_exp w).fun_sub (hasDerivAt_id' w)).hasDerivWithinAt)
    hinc hS h0 hzS
  simpa only [Complex.exp_zero, sub_zero, pow_two] using h

theorem phase_error {e δ f : ℝ} {N : ℕ} (D : Normalized e δ f N) {v : E4}
    (hv : frequency v) (x : D4) :
    |1 - (phase v (D.X.pos (D.label x))).re| ≤ 1000 * ‖D.u x‖^2 ∧
      |(phase v (D.X.pos (D.label x))).im + 2 * Real.pi * ⟪v,D.u x⟫_ℝ| ≤
        1000 * ‖D.u x‖^2 := by
  obtain ⟨n, hn⟩ := hv.2 x
  let z : ℂ := ((-(2 * π * ⟪v, D.u x⟫_ℝ) : ℝ) : ℂ) * Complex.I
  have hp : phase v (D.X.pos (D.label x)) = Complex.exp z := by
    have harg :
        ((-2 * π * ⟪v, D.X.pos (D.label x)⟫_ℝ : ℝ) : ℂ) * Complex.I =
          z - (n : ℂ) * (2 * π * Complex.I) := by
      dsimp only [z, Normalized.u]
      rw [inner_sub_right, hn]
      push_cast
      ring
    rw [phase, waveFactor, harg, Complex.exp_sub,
      Complex.exp_int_mul_two_pi_mul_I, div_one]
  have hz : z.re = 0 := by
    simp only [z, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
  have hi : z.im = -(2 * π * ⟪v, D.u x⟫_ℝ) := by
    simp only [z, Complex.mul_I_im, Complex.ofReal_re]
  have hvu : |⟪v, D.u x⟫_ℝ| ≤ ‖D.u x‖ := by
    simpa only [hv.1, one_mul] using abs_real_inner_le_norm v (D.u x)
  have hnorm : ‖z‖ ≤ 8 * ‖D.u x‖ := by
    have hpi : 2 * π ≤ 8 := by linarith only [Real.pi_lt_d4]
    dsimp only [z]
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_neg, abs_mul,
      abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos)]
    exact mul_le_mul hpi hvu (abs_nonneg _) (by norm_num)
  have hsq : ‖z‖ ^ 2 ≤ 1000 * ‖D.u x‖ ^ 2 := by
    calc
      ‖z‖ ^ 2 ≤ (8 * ‖D.u x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ ≤ 1000 * ‖D.u x‖ ^ 2 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
  have herr : ‖phase v (D.X.pos (D.label x)) - z - 1‖ ≤
      1000 * ‖D.u x‖ ^ 2 := by
    rw [hp]
    exact (phase_exp_remainder z hz).trans hsq
  constructor
  · rw [abs_sub_comm]
    simpa only [Complex.sub_re, hz, sub_zero, Complex.one_re] using
      (Complex.abs_re_le_norm _).trans herr
  · simpa only [Complex.sub_im, hi, sub_neg_eq_add, Complex.one_im, sub_zero] using
      (Complex.abs_im_le_norm _).trans herr

end BallRigidity

end

end
