-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.WindowData
public import BallRigidity.GapBands
public import BallRigidity.MomentBound

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

-- Two applications of the mean value inequality on the imaginary axis
-- give a quadratic remainder valid at every scale.
private theorem imag_exp_remainder (z : ℂ) (hz : z.re = 0) :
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


theorem phase_small {v : E4} (hv : frequency v) (u : E4) :
    |1 - (phase v u).re| ≤ 1000 * ‖u‖^2 ∧
      |(phase v u).im + 2 * Real.pi * ⟪v,u⟫_ℝ| ≤ 1000 * ‖u‖^2 := by
  let z : ℂ := ((-(2 * π * ⟪v, u⟫_ℝ) : ℝ) : ℂ) * Complex.I
  have hp : phase v u = Complex.exp z := by
    simp only [phase, waveFactor, z, neg_mul]
  have hz : z.re = 0 := by
    simp only [z, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
  have hi : z.im = -(2 * π * ⟪v, u⟫_ℝ) := by
    simp only [z, Complex.mul_I_im, Complex.ofReal_re]
  have hvu : |⟪v, u⟫_ℝ| ≤ ‖u‖ := by
    simpa only [hv.1, one_mul] using abs_real_inner_le_norm v (u)
  have hnorm : ‖z‖ ≤ 8 * ‖u‖ := by
    have hpi : 2 * π ≤ 8 := by linarith only [Real.pi_lt_d4]
    dsimp only [z]
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_neg, abs_mul,
      abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos)]
    exact mul_le_mul hpi hvu (abs_nonneg _) (by norm_num)
  have hsq : ‖z‖ ^ 2 ≤ 1000 * ‖u‖ ^ 2 := by
    calc
      ‖z‖ ^ 2 ≤ (8 * ‖u‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ ≤ 1000 * ‖u‖ ^ 2 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
  have herr : ‖phase v u - z - 1‖ ≤
      1000 * ‖u‖ ^ 2 := by
    rw [hp]
    exact (imag_exp_remainder z hz).trans hsq
  constructor
  · rw [abs_sub_comm]
    simpa only [Complex.sub_re, hz, sub_zero, Complex.one_re] using
      (Complex.abs_re_le_norm _).trans herr
  · simpa only [Complex.sub_im, hi, sub_neg_eq_add, Complex.one_im, sub_zero] using
      (Complex.abs_im_le_norm _).trans herr

theorem phase_label {v : E4} (hv : frequency v) (x : D4) (p : E4) :
    phase v (p - x.val) = phase v p := by
  have h := phase_add v (p - x.val) x.val
  rw [sub_add_cancel, phase_integral hv, mul_one] at h
  exact h.symm

theorem MatchedWindow.phase_eq {X : Config} {c : E4} {R η : ℝ}
    (W : MatchedWindow X c R η) {v : E4} (hv : frequency v) (a x : D4) :
    phase v (W.z x - a.val) = phase v (W.u x) :=
  (phase_label hv a _).trans (phase_label hv x _).symm

end BallRigidity
