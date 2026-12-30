-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.PhaseAt

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical InnerProductSpace

namespace MatchedWindow

variable {X : Config} {c : E4} {R η C S D : ℝ}

private theorem window_moment_norm {θ : Probe4} (hp : ProbeAt S⁻¹ θ)
    (hK : SmoothDecay S D (kernel θ)) {v : E4} (hv : frequency v) (t : E4) :
    ‖probeMoment v θ t‖ ≤ D / S * spatialWeight S t := by
  obtain ⟨hre, him⟩ := probe_gradient_real θ hp.1 hp.2.2.2 v t
  have hπ : 1 ≤ 2 * Real.pi := by
    linarith only [Real.two_le_pi]
  calc
    ‖probeMoment v θ t‖ ≤ |(probeMoment v θ t).im| := by
      simpa only [hre, abs_zero, zero_add] using
        Complex.norm_le_abs_re_add_abs_im (probeMoment v θ t)
    _ ≤ 2 * Real.pi * |(probeMoment v θ t).im| :=
      le_mul_of_one_le_left (abs_nonneg _) hπ
    _ = |grad θ t v| := by
      rw [← him, abs_mul, abs_of_pos (zero_lt_one.trans_le hπ)]
    _ ≤ ‖grad θ t‖ := by
      simpa only [Real.norm_eq_abs, hv.1, mul_one] using
        (grad θ t).le_opNorm v
    _ ≤ D / S^5 * decay S t 12 := (hK.2 t).2.1
    _ = D / S * spatialWeight S t := by
      simp only [spatialWeight, div_eq_mul_inv, ← inv_pow]
      ring

set_option maxHeartbeats 600000 in
theorem moment_bound (W : MatchedWindow X c R η)
    (hc : 0 < C) (hw : W.Bounded C) (he : 0 ≤ η) (hr : 1 ≤ R)
    (hs : 10 ≤ S) (hd : 0 < D) {θ : Probe4}
    (hp : ProbeAt S⁻¹ θ) (hK : SmoothDecay S D (kernel θ))
    (y : D4) (hy : dist y.val c ≤ 5*R/8) (v : E4) (hv : frequency v) :
    W.strain θ y.val v ≤ 2*moment (X.translate (-y.val)) v θ +
      4000*C*D*strainScale R η S := by
  have hs1 : 1 ≤ S := by linarith only [hs]
  have hS : 0 < S := zero_lt_one.trans_le hs1
  let f (i : X.Site) : ℂ :=
    phase v (X.pos i - y.val) * probeMoment v θ (X.pos i - y.val)
  let p (x : D4) : ℝ :=
    ⟪v, W.u x⟫_ℝ * grad θ (W.z x - y.val) v
  have hm : moment (X.translate (-y.val)) v θ = -(∑' i, f i).re := by
    simp only [moment, Config.translate, f, sub_eq_add_neg]
  -- Control the omitted occurrences before taking real parts.
  have hf (i : X.Site) :
      ‖f i‖ ≤ D * spatialWeight S (X.pos i - y.val) := by
    dsimp only [f]
    rw [norm_mul, BallRigidity.phase_norm, one_mul]
    exact (window_moment_norm hp hK hv _).trans
      (mul_le_mul_of_nonneg_right (div_le_self hd.le hs1) (weight_nonneg hS _))
  have htail := (Complex.re_le_norm _).trans
    (hw.tail y.val hy S hs1 f D hd.le hf).2
  have hreal : (∑ x ∈ W.labels, f (W.site x)).re =
      ∑ x ∈ W.labels, (f (W.site x)).re :=
    map_sum Complex.reCLM (fun x => f (W.site x)) W.labels
  rw [Complex.sub_re, hreal] at htail
  -- Integral lattice phases leave only the quadratic displacement error.
  have hpoint (x : D4) (hx : x ∈ W.labels) :
      (f (W.site x)).re - p x ≤
        1000 * η^2 * (D / S) * spatialWeight S (W.z x - y.val) := by
    obtain ⟨hre, him⟩ :=
      probe_gradient_real θ hp.1 hp.2.2.2 v (W.z x - y.val)
    have hid : (f (W.site x)).re - p x =
        -(((phase v (W.u x)).im + 2 * Real.pi * ⟪v, W.u x⟫_ℝ) *
          (probeMoment v θ (W.z x - y.val)).im) := by
      change (phase v (W.z x - y.val) * probeMoment v θ (W.z x - y.val)).re -
        ⟪v, W.u x⟫_ℝ * grad θ (W.z x - y.val) v = _
      rw [W.phase_eq hv y x, Complex.mul_re, hre, ← him]
      ring
    have hphase :
        |(phase v (W.u x)).im + 2 * Real.pi * ⟪v, W.u x⟫_ℝ| ≤
          1000 * η^2 :=
      (phase_small hv (W.u x)).2.trans
        (mul_le_mul_of_nonneg_left
          ((sq_le_sq₀ (norm_nonneg (W.u x)) he).mpr (W.u_le x hx))
          (by norm_num))
    have hprobe := (Complex.abs_im_le_norm _).trans
      (window_moment_norm hp hK hv (W.z x - y.val))
    rw [hid]
    refine (le_abs_self _).trans ?_
    rw [abs_neg, abs_mul, mul_assoc (1000 * η^2)]
    exact mul_le_mul hphase hprobe (abs_nonneg _) (by positivity)
  have hsum :
      (∑ x ∈ W.labels, (f (W.site x)).re) - (∑ x ∈ W.labels, p x) ≤
        1000 * C * D * (η^2 / S) := by
    calc
      _ ≤ 1000 * η^2 * (D / S) *
          (∑ x ∈ W.labels, spatialWeight S (W.z x - y.val)) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_le_sum hpoint
      _ ≤ 1000 * η^2 * (D / S) * C :=
        mul_le_mul_of_nonneg_left (hw.mass y.val S hs1) (by positivity)
      _ = _ := by
        simp only [div_eq_mul_inv]
        ring
  have h₀ : 0 ≤ C * D * (1 / S^2) := by positivity
  have h₁ : 0 ≤ C * D * (η^2 / S) := by positivity
  have h₂ : 0 ≤ C * D * (S/R)^8 :=
    mul_nonneg (mul_nonneg hc.le hd.le)
      (pow_nonneg (div_nonneg hS.le (zero_le_one.trans hr)) 8)
  rw [hm, strainScale]
  change -2 * (∑ x ∈ W.labels, p x) ≤ _
  linarith only [htail, hsum, h₀, h₁, h₂]

end MatchedWindow

end BallRigidity

end

end
