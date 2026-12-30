-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.SignalData

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ContDiff

namespace Frame

variable {n : E4} (V : Frame n) (T : TimeProfile) (Q : Screen)

theorem packet_gradient (P R : ℝ) (x u : E4) :
    (packetGrad n T.A Q.K P R x u).im =
      ⟪n,u⟫_ℝ * (packet n (amplDeriv T.A) Q.K P R x).im +
      ∑ j, P⁻¹ * (⟪gridBasis j,u⟫_ℝ * (packet n T.A (Q.partialK j) P R x).im) := by
  have hd : fderiv ℝ Q.K (loc P R x) u =
      ∑ j, u j * Q.partialK j (loc P R x) := by
    simpa only [map_sum, map_smul, smul_eq_mul, Screen.partialK] using
      congrArg (fun w : E4 => fderiv ℝ Q.K (loc P R x) w) (gridBasis_sum u).symm
  rw [packetGrad, Complex.add_im]
  congr 1
  · rw [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add,
      mul_comm]
  · simp only [packet, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
      mul_zero, zero_add, hd, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(grid_axes j).2.2 u]
    ring

theorem signal_real (P R : ℝ) (x u : E4) (h : coord n R x ≤ 1) :
    (V.signal T Q P R x u).re =
      (V.normal u).re * (superpose (amplDeriv T.A) (coord n R x)).re * Q.K (loc P R x) +
      ∑ j, P⁻¹ * ((V.basis j u).re * (superpose T.A (coord n R x)).re *
        Q.partialK j (loc P R x)) := by
  obtain ⟨hA, hD⟩ := T.late (coord n R x) (by linarith only [h])
  have hsum (f : Fin 4 → ℂ) : (∑ j, f j).re = ∑ j, (f j).re :=
    map_sum Complex.reCLM f Finset.univ
  rw [signal, Complex.add_re, hsum]
  simp only [packet, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, hA, hD, mul_zero, zero_mul, add_zero, sub_zero, mul_assoc]

theorem effect_real (hn : ‖n‖ = 1) {P R : ℝ} (hr : 2 ≤ R) (x u : E4)
    (hu : ‖u‖ ≤ 1) (h : coord n R x ≤ 1) :
    V.effect T Q P R x u = (V.signal T Q P R x u).re := by
  have hR : 0 < R := by linarith only [hr]
  have hi := abs_real_inner_le_norm n u
  rw [hn, one_mul] at hi
  have hx : coord n R (x-u) ≤ 3/2 := by
    unfold coord at h ⊢
    rw [inner_sub_right, div_le_iff₀ hR]
    linarith only [(div_le_iff₀ hR).mp h, (abs_le.mp hi).1, hu, hr]
  have h₁ := (T.late (coord n R x) (by linarith only [h])).1
  have h₂ := (T.late (coord n R (x-u)) hx).1
  simp only [effect, packet, Complex.mul_im, Complex.ofReal_im, h₁, h₂,
    mul_zero, zero_mul, add_zero, sub_zero]

end Frame

end BallRigidity
