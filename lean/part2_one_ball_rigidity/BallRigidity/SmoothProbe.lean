-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.GapShift

@[expose] public section
noncomputable section

namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace

private theorem smoothProbe_hasSum_re {ι : Type} {u : ι → ℂ} {z : ℂ}
    (h : HasSum u z) :
    HasSum (fun i => (u i).re) z.re := by
  have ht : Tendsto (fun s : Finset ι => ∑ i ∈ s, u i)
      atTop (𝓝 z) := h
  have hfin (s : Finset ι) :
      (∑ i ∈ s, u i).re = ∑ i ∈ s, (u i).re :=
    map_sum Complex.reCLM u s
  change Tendsto (fun s : Finset ι => ∑ i ∈ s, (u i).re)
    atTop (𝓝 z.re)
  simpa only [Function.comp_def, hfin] using
    (Complex.continuous_re.tendsto z).comp ht

theorem smooth_probe {X : Config} (hu : X.UnitGap) :
    ∃ F : E4 → ℝ, Continuous F ∧ Integrable F volume ∧ (∀ x, 0 ≤ F x) ∧
      (∫ x, F x) = 1 ∧ ∀ t : E4, HasSum (fun i : X.Site => F (X.pos i + t)) (1/2) := by
  obtain ⟨f, c, hk, hs, hc, hp, hb⟩ := GapShiftAux.positive_probe_small
  let g : 𝓢(E4, ℂ) := 𝓕 f
  let P : E4 → ℝ := fun x => (g x).re
  have hg : Integrable g volume := g.integrable (μ := volume)
  have hcont : Continuous P := Complex.continuous_re.comp g.continuous
  have hint : Integrable P volume := hg.re
  let m : ℝ := ∫ x : E4, P x
  have hm : 0 < m := by
    refine integral_pos_of_integrable_nonneg_ne_zero
      (x := (0 : E4)) hcont hint hp ?_
    exact (lt_of_lt_of_le hc (hb 0 (by norm_num))).ne'
  have hinv : f 0 = ∫ x : E4, g x := by
    have he : 𝓕⁻ g = f := FourierTransform.fourierInv_fourier_eq f
    have h := congrArg (fun φ : 𝓢(E4, ℂ) => φ 0) he
    change (𝓕 g) (-(0 : E4)) = f 0 at h
    rw [neg_zero, SchwartzMap.fourier_coe g, Real.fourier_eq'] at h
    simpa using h.symm
  have hmass : (f 0).re = m := by
    rw [hinv]
    exact (ContinuousLinearMap.integral_comp_comm Complex.reCLM hg).symm
  have hvalue : ((1 / 2 : ℂ) * f 0).re = (1 / 2 : ℝ) * m := by
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hhalf, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, hmass]
  refine ⟨fun x => m⁻¹ * P x, continuous_const.mul hcont,
    hint.const_mul m⁻¹, fun x => mul_nonneg (inv_nonneg.mpr hm.le) (hp x),
    ?_, ?_⟩
  · rw [integral_const_mul]
    exact inv_mul_cancel₀ hm.ne'
  · intro t
    have hgap : Gap X 0 := (gap_zero X).mpr hu
    have hs' : tsupport f ⊆ Metric.ball (0 : E4) (1 - 0) :=
      hs.trans (Metric.closedBall_subset_ball (by norm_num))
    have hsum : HasSum (fun i : X.Site => g (X.pos i + t))
        ((1 / 2 : ℂ) * f 0) :=
      (hgap.translate t) f hk hs'
    have hr := (smoothProbe_hasSum_re hsum).mul_left m⁻¹
    rw [hvalue, mul_left_comm m⁻¹, inv_mul_cancel₀ hm.ne', mul_one] at hr
    exact hr

end BallRigidity

end

end
