-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.SampleData

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

namespace Sample

open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace

theorem decay_bound {ψ : Probe4} {D s : ℝ} (hs : 1 ≤ s) (h : ScaledDecay ψ D) (x : E4) :
    ‖(((s^4 : ℝ)⁻¹ : ℂ) * (𝓕 ψ) (s⁻¹ • x))‖ ≤ D * spatialWeight s x := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have ha : 0 ≤ (s^4)⁻¹ := by positivity
  have hw : decay 1 (s⁻¹ • x) 12 = decay s x 12 := by
    unfold decay
    rw [div_one, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs0.le),
      ← div_eq_inv_mul]
  have h0 := h (s⁻¹ • x) 0 (Nat.zero_le _)
  rw [norm_iteratedFDeriv_zero, hw] at h0
  simp only [← Complex.ofReal_inv, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg ha]
  rw [spatialWeight, mul_left_comm D]
  exact mul_le_mul_of_nonneg_left h0 ha

theorem terminal_bound {ι : Type} (P : Sample ι) {ψ : Probe4} {D s : ℝ}
    (hs : 1 ≤ s) (hD : 0 < D) (h : ScaledDecay ψ D) {v : E4} (hv : ‖v‖ ≤ 1) :
    |P.eval ψ s v| ≤ D * P.firstMoment s := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  unfold eval firstMoment
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun x _ => ?_
  have hi : |⟪v, P.u x⟫_ℝ| ≤ ‖P.u x‖ :=
    (abs_real_inner_le_norm v (P.u x)).trans
      (mul_le_of_le_one_left (norm_nonneg _) hv)
  have hk : |(s^4)⁻¹ * kernel ψ (s⁻¹ • P.z x)| ≤ D * spatialWeight s (P.z x) := by
    simpa only [kernel, ← Complex.ofReal_inv, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using
      (Complex.abs_re_le_norm _).trans (decay_bound hs h (P.z x))
  rw [abs_mul]
  calc
    _ ≤ |⟪v, P.u x⟫_ℝ| * (D * spatialWeight s (P.z x)) :=
      mul_le_mul_of_nonneg_left hk (abs_nonneg _)
    _ ≤ ‖P.u x‖ * (D * spatialWeight s (P.z x)) :=
      mul_le_mul_of_nonneg_right hi (mul_nonneg hD.le (weight_nonneg hs0 _))
    _ = D * (‖P.u x‖ * spatialWeight s (P.z x)) := mul_left_comm _ _ _

end Sample

end BallRigidity

end

end
