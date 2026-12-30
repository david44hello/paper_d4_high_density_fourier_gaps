-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.SampleDecay

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

namespace Sample

open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace

private theorem carrier_error {ι : Type} (P : Sample ι) {v : E4}
    (hv : frequency v) (x : ι) (w : ℂ) :
    |((phase v (P.z x) - 1) * w).im +
      2 * Real.pi * (⟪v, P.u x⟫_ℝ * w.re)| ≤
      2000 * ‖P.u x‖^2 * ‖w‖ := by
  have hp : phase v (P.u x) = phase v (P.z x) :=
    phase_label hv (P.l x) (P.z x)
  obtain ⟨hre, him⟩ := phase_small hv (P.u x)
  rw [hp, abs_sub_comm] at hre
  rw [hp] at him
  have hsplit :
      ((phase v (P.z x) - 1) * w).im +
        2 * Real.pi * (⟪v, P.u x⟫_ℝ * w.re) =
      ((phase v (P.z x)).re - 1) * w.im +
        ((phase v (P.z x)).im + 2 * Real.pi * ⟪v, P.u x⟫_ℝ) * w.re := by
    simp only [Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, sub_zero]
    ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  refine (add_le_add
    (mul_le_mul hre (Complex.abs_im_le_norm w) (abs_nonneg _) (by positivity))
    (mul_le_mul him (Complex.abs_re_le_norm w) (abs_nonneg _) (by positivity))).trans_eq ?_
  ring

set_option maxHeartbeats 600000 in
theorem carrier {a : ℝ} (ha : 0 < a) {φ θ : Probe4} (h0 : φ 0 = 1) {v : E4}
    (hb : InBand a v θ) : Controlled φ θ v := by
  obtain ⟨C, hC, hdecay⟩ := modified_decay (θ := θ) h0
  refine ⟨2002 * C, by positivity, ?_⟩
  intro ι P s E t ψ hs hE hg ht ht1 hm
  have hψc : HasCompactSupport ψ :=
    IsCompact.of_isClosed_subset hb.2.1.1.isCompact
      (isClosed_tsupport _) hm.subset
  have hψ : InBand a v ψ :=
    ⟨hb.1, ⟨hψc, fun k hk => hb.2.1.2 k (hm.subset hk)⟩,
      fun k hk => hb.2.2 k (hm.subset hk)⟩
  have hd := hdecay ψ t ht ht1 hm
  let w (x : ι) : ℂ := ((s^4 : ℝ)⁻¹ : ℂ) * (𝓕 ψ) (s⁻¹ • P.z x)
  let r (x : ι) : ℂ := (phase v (P.z x) - 1) * w x
  let R : ℝ := (∑ x ∈ P.F, r x).im
  have hR : |R| ≤ 2 * (C*t) * E :=
    (Complex.abs_im_le_norm (∑ x ∈ P.F, r x)).trans
      (hg.residual ha hψ (mul_pos hC ht) hd)
  -- Sum the quadratic errors in the imaginary part of the residual.
  have herr : |R + 2 * Real.pi * P.eval ψ s v| ≤ 2000 * (C*t) * E := by
    have hsum : R = ∑ x ∈ P.F, (r x).im :=
      map_sum Complex.imCLM r P.F
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hg.energy_le
      (by positivity : 0 ≤ 2000 * (C*t)))
    rw [hsum, eval, energy, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum fun x _ => ?_
    have hw : (w x).re = (s^4)⁻¹ * kernel ψ (s⁻¹ • P.z x) := by
      simp only [w, kernel, ← Complex.ofReal_inv, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [← hw]
    calc
      _ ≤ 2000 * ‖P.u x‖^2 * ‖w x‖ :=
        carrier_error P hb.1 x (w x)
      _ ≤ 2000 * ‖P.u x‖^2 * ((C*t) * spatialWeight s (P.z x)) :=
        mul_le_mul_of_nonneg_left (decay_bound hs hd (P.z x)) (by positivity)
      _ = 2000 * (C*t) * (‖P.u x‖^2 * spatialWeight s (P.z x)) := by
        ring
  have hπ : 1 ≤ 2 * Real.pi := by
    linarith only [Real.two_le_pi]
  have h := (abs_sub (R + 2 * Real.pi * P.eval ψ s v) R).trans
    (add_le_add herr hR)
  rw [add_sub_cancel_left, abs_mul, abs_of_pos (zero_lt_one.trans_le hπ)] at h
  calc
    |P.eval ψ s v| ≤ 2 * Real.pi * |P.eval ψ s v| :=
      le_mul_of_one_le_left (abs_nonneg _) hπ
    _ ≤ 2000 * (C*t) * E + 2 * (C*t) * E := h
    _ = 2002 * (C*t) * E := by ring
    _ ≤ 2002 * C * E :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hC.le ht1)
          (by norm_num)) hE

end Sample

end BallRigidity

end

end
