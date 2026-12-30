-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.SignalData
public import BallRigidity.SignalGradient

@[expose] public section
noncomputable section

namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ContDiff

namespace Frame

variable {n : E4} (V : Frame n) (T : TimeProfile) (Q : Screen)

private theorem cone_mul_error {C : ℝ} {w u : E4} {b : ℂ}
    (h : |b.re| ≤ C * ‖u‖^2 ∧
      |b.im + 2*π*⟪w,u⟫_ℝ| ≤ C * ‖u‖^2) (f : ℂ) :
    |(b * f).re - 2*π*(⟪w,u⟫_ℝ * f.im)| ≤
      2*C*‖u‖^2*‖f‖ := by
  have hc : 0 ≤ C * ‖u‖^2 := (abs_nonneg _).trans h.1
  have hsplit :
      (b * f).re - 2*π*(⟪w,u⟫_ℝ * f.im) =
        b.re * f.re - (b.im + 2*π*⟪w,u⟫_ℝ) * f.im := by
    rw [Complex.mul_re]
    ring
  rw [hsplit]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  refine (add_le_add
    (mul_le_mul h.1 (Complex.abs_re_le_norm f) (abs_nonneg _) hc)
    (mul_le_mul h.2 (Complex.abs_im_le_norm f) (abs_nonneg _) hc)).trans_eq ?_
  ring

private theorem cone_packet_error {w : E4} {B : E4 → ℂ}
    {A : ℝ → ℂ} {K : E4 → ℝ}
    (hB : ConeForm n w B) (hA : ∀ t, ‖superpose A t‖ ≤ T.C)
    (hK : Decays K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P R : ℝ) (x u : E4),
      |(B u * packet n A K P R x).re -
        2*π*(⟪w,u⟫_ℝ * (packet n A K P R x).im)| ≤
      C*‖u‖^2*atten P R x := by
  obtain ⟨C, hC, hrem⟩ := hB.taylor
  obtain ⟨D, hD, hd⟩ := hK
  have ht := T.pos
  refine ⟨2*C*(T.C*D), by positivity, fun P R x u => ?_⟩
  have hp : ‖packet n A K P R x‖ ≤ T.C * D * atten P R x := by
    rw [packet, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_assoc T.C D, atten]
    exact mul_le_mul (hA _) (hd _) (abs_nonneg _) ht.le
  refine (cone_mul_error (hrem u) (packet n A K P R x)).trans ?_
  refine (mul_le_mul_of_nonneg_left hp
    (by positivity : 0 ≤ 2*C*‖u‖^2)).trans_eq ?_
  ring

/-- The imaginary part of the gradient cancels the linear term of
the real signal, leaving a weighted quadratic error. -/
theorem signal_shift :
    ∃ C : ℝ, 0 < C ∧ ∀ {P R : ℝ}, 1 ≤ P → 1 ≤ R → ∀ x u : E4,
      |(V.signal T Q P R x u).re - 2*π*(packetGrad n T.A Q.K P R x u).im| ≤
        C*‖u‖^2*atten P R x := by
  obtain ⟨C, hC, hn⟩ :=
    cone_packet_error T V.normal_form T.slope Q.kernel_decay
  choose D hD hb using fun j : Fin 4 =>
    cone_packet_error (K := Q.partialK j) T (V.basis_form j) T.value
      (Q.grad_decay (gridBasis j))
  have hsum : 0 ≤ ∑ j, D j :=
    Finset.sum_nonneg (fun j _ => (hD j).le)
  refine ⟨C + ∑ j, D j, hC.trans_le (le_add_of_nonneg_right hsum), ?_⟩
  intro P R hP _hR x u
  have hp : 0 ≤ P⁻¹ := inv_nonneg.mpr (zero_le_one.trans hP)
  have hre (f : Fin 4 → ℂ) :
      (∑ j, f j).re = ∑ j, (f j).re :=
    map_sum Complex.reCLM f Finset.univ
  rw [signal, Complex.add_re, hre, packet_gradient,
    mul_add, Finset.mul_sum, add_sub_add_comm,
    ← Finset.sum_sub_distrib, add_mul, add_mul]
  refine (abs_add_le _ _).trans (add_le_add (hn P R x u) ?_)
  rw [Finset.sum_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, mul_left_comm (2*π) (P⁻¹),
    ← mul_sub, abs_mul, abs_of_nonneg hp]
  exact (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ hP)).trans
    (hb j P R x u)

end Frame

end BallRigidity

end

end
