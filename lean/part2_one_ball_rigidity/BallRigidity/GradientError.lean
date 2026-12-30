-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.KernelData
public import BallRigidity.KernelSlope
public import BallRigidity.KernelTaylor
public import BallRigidity.TaylorPhase

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical InnerProductSpace

private theorem slope_decay_le {S : ℝ} (hS : 0 < S) {x y : E4}
    (hxy : ‖x‖ ≤ 2 * ‖y‖) :
    decay S y 12 ≤ 4096 * decay S x 12 := by
  have hb : 1 + ‖x‖ / S ≤ 2 * (1 + ‖y‖ / S) := by
    have h := div_le_div_of_nonneg_right hxy hS.le
    rw [mul_div_assoc] at h
    linarith only [h]
  have hp := pow_le_pow_left₀ (by positivity) hb 12
  rw [mul_pow, show (2 : ℝ) ^ 12 = 4096 by norm_num] at hp
  unfold decay
  rw [← div_eq_mul_inv, inv_eq_one_div,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact hp

theorem slope_error {S C e δ f : ℝ} {N : ℕ} (D : Normalized e δ f N)
    (he : e ≤ 1/1000) (hs : 1 ≤ S) (hc : 0 < C) {θ : Probe4} (hp : ProbeAt S⁻¹ θ)
    (hd : SmoothDecay S C (kernel θ)) {v : E4} (hv : frequency v) (x : D4) :
    |(phase v (D.X.pos (D.label x)) * probeMoment v θ (D.X.pos (D.label x))).re -
      ⟪v,D.u x⟫_ℝ * grad θ x.val v| ≤ 10^10*C / S^5 * pointError D S x := by
  let y : E4 := D.X.pos (D.label x)
  have hS : 0 < S := zero_lt_one.trans_le hs
  have hxy : ‖x.val‖ ≤ 2 * ‖y‖ := by
    let o : D4 := ⟨0, d4_zero_mem⟩
    have ho : o.val = 0 := rfl
    have hm := D.metric x o
    rw [D.base o ho, ho, sub_zero, sub_zero] at hm
    change |‖y‖ - ‖x.val‖| ≤ 336 * e * ‖x.val‖ at hm
    have hsmall : 336 * e ≤ (1 : ℝ) / 2 := by
      linarith only [he]
    have h := hm.trans (mul_le_mul_of_nonneg_right hsmall (norm_nonneg x.val))
    linarith only [(abs_le.mp h).1]
  have hw : 0 ≤ decay S x.val 12 := by
    unfold decay
    positivity
  have hdec := slope_decay_le hS hxy
  have heval (L : E4 →L[ℝ] ℝ) : |L v| ≤ ‖L‖ := by
    simpa only [Real.norm_eq_abs, hv.1, mul_one] using L.le_opNorm v
  have hvu : |⟪v, D.u x⟫_ℝ| ≤ ‖D.u x‖ := by
    simpa only [hv.1, one_mul] using abs_real_inner_le_norm v (D.u x)
  obtain ⟨hre, him⟩ := probe_gradient_real θ hp.1 hp.2.2.2 v y
  have hπ : 1 ≤ 2 * Real.pi := by
    linarith only [Real.two_le_pi]
  have hmoment : |(probeMoment v θ y).im| ≤
      C / S^5 * (4096 * decay S x.val 12) := by
    calc
      |(probeMoment v θ y).im| ≤ 2 * Real.pi * |(probeMoment v θ y).im| :=
        le_mul_of_one_le_left (abs_nonneg _) hπ
      _ = |grad θ y v| := by
        rw [← him, abs_mul, abs_of_pos (zero_lt_one.trans_le hπ)]
      _ ≤ ‖grad θ y‖ := heval (grad θ y)
      _ ≤ C / S^5 * decay S y 12 := (hd.2 y).2.1
      _ ≤ _ := mul_le_mul_of_nonneg_left hdec (by positivity)
  have hgrad : |grad θ y v - grad θ x.val v| ≤
      100000 * C / S^5 * ‖D.u x‖ * decay S x.val 12 := by
    have hcoef : 100000 * C / S^6 ≤ 100000 * C / S^5 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ hs (by norm_num))
    calc
      |grad θ y v - grad θ x.val v| ≤ ‖grad θ y - grad θ x.val‖ :=
        heval (grad θ y - grad θ x.val)
      _ ≤ 100000 * C / S^6 * ‖D.u x‖ * decay S x.val 12 :=
        (weighted_taylor hs hc hd x.val y hxy).2
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)) hw
  have hphase : |(phase v y).im + 2 * Real.pi * ⟪v, D.u x⟫_ℝ| ≤
      1000 * ‖D.u x‖^2 :=
    (phase_error D hv x).2
  have hsplit :
      (phase v y * probeMoment v θ y).re - ⟪v, D.u x⟫_ℝ * grad θ x.val v =
        ⟪v, D.u x⟫_ℝ * (grad θ y v - grad θ x.val v) -
          ((phase v y).im + 2 * Real.pi * ⟪v, D.u x⟫_ℝ) *
            (probeMoment v θ y).im := by
    rw [Complex.mul_re, hre, ← him]
    ring
  change |(phase v y * probeMoment v θ y).re -
    ⟪v, D.u x⟫_ℝ * grad θ x.val v| ≤ _
  rw [hsplit]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  refine (add_le_add
    (mul_le_mul hvu hgrad (abs_nonneg _) (norm_nonneg _))
    (mul_le_mul hphase hmoment (abs_nonneg _) (by positivity))).trans ?_
  calc
    _ = (100000 + 1000 * 4096) * C / S^5 * pointError D S x := by
      unfold pointError
      ring
    _ ≤ _ := by
      have hpoint : 0 ≤ pointError D S x := mul_nonneg (sq_nonneg _) hw
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by norm_num) hc.le) (by positivity)) hpoint

end BallRigidity

end

end
