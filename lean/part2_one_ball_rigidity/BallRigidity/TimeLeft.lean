-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.FluxData
public import BallRigidity.TimeDivide

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ContDiff

theorem left_bounds {g : Probe1} (hg : Source g) (m : ℕ) {t : ℝ} (ht : t < 2) :
    (leftKernel g m t).im = 0 ∧
    (∫ x : ℝ, (g x).re)/(3-t)^(m+1) ≤ (leftKernel g m t).re ∧
    (leftKernel g m t).re ≤ (∫ x : ℝ, (g x).re)/(2-t)^(m+1) := by
  let f : ℝ → ℂ := fun x => g x / ((x-t : ℝ) : ℂ)^(m+1)
  have hf : Integrable f := left_integrable hg.late ht m
  have hval (x : ℝ) : f x = (((g x).re / (x-t)^(m+1) : ℝ) : ℂ) := by
    simp only [f, Complex.ofReal_div, Complex.ofReal_pow, hg.real x]
  have him : (∫ x : ℝ, (f x).im) = (leftKernel g m t).im :=
    integral_im hf
  have hre : (∫ x : ℝ, (f x).re) = (leftKernel g m t).re :=
    integral_re hf
  have hi : Integrable (fun x : ℝ => (g x).re) volume :=
    (g.integrable (μ := volume)).re
  have hd (c : ℝ) : Integrable (fun x : ℝ => (g x).re / c) volume := by
    simpa only [div_eq_mul_inv] using hi.mul_const c⁻¹
  have hpoint (x : ℝ) :
      (g x).re / (3-t)^(m+1) ≤ (f x).re ∧
      (f x).re ≤ (g x).re / (2-t)^(m+1) := by
    rw [hval x, Complex.ofReal_re]
    by_cases hx : g x = 0
    · simp [hx]
    have hs : x ∈ Set.Icc (2 : ℝ) 3 := hg.late (subset_tsupport g hx)
    have h₂ : 0 < 2-t := sub_pos.mpr ht
    have hl : 2-t ≤ x-t := sub_le_sub hs.1 le_rfl
    have hu : x-t ≤ 3-t := sub_le_sub hs.2 le_rfl
    have hxt : 0 < x-t := h₂.trans_le hl
    constructor
    · exact div_le_div_of_nonneg_left (hg.nonneg x) (pow_pos hxt (m+1))
        (pow_le_pow_left₀ hxt.le hu (m+1))
    · exact div_le_div_of_nonneg_left (hg.nonneg x) (pow_pos h₂ (m+1))
        (pow_le_pow_left₀ h₂.le hl (m+1))
  rw [← him, ← hre]
  refine ⟨?_, ?_, ?_⟩
  · simp only [hval, Complex.ofReal_im, integral_zero]
  · rw [← integral_div]
    exact integral_mono (hd ((3-t)^(m+1))) hf.re (fun x => (hpoint x).1)
  · rw [← integral_div]
    exact integral_mono hf.re (hd ((2-t)^(m+1))) (fun x => (hpoint x).2)

end BallRigidity

end

end
