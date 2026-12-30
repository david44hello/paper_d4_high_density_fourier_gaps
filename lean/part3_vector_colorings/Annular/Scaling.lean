-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Radial
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Dilation of radial Schwartz pairs

Scaling squared lengths by `s` scales vectors by `√s`. In dimension eight
the corresponding change of variables in the Fourier integral gives `s⁻⁴`.
-/

@[expose] public section
noncomputable section
namespace Annular
open FourierTransform MeasureTheory Real
open scoped SchwartzMap

@[simp] theorem dilate_one (g : Profiles) : dilate g 1 = g := by
  simp [dilate]

/-- Successive changes of the squared-length variable multiply their scales. -/
theorem dilate_dilate (g : Profiles) (s t : ℝ) :
    dilate (dilate g s) t = dilate g (s * t) := by
  simp only [dilate, div_mul_eq_div_div_swap, mul_zpow, mul_assoc, mul_left_comm]

/-- Pullback of Schwartz functions by dilation of squared lengths. -/
def dilateSchwartz {s : ℝ} (hs : 0 < s) : 𝓢(W, ℂ) →L[ℂ] 𝓢(W, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (LinearEquiv.smulOfNeZero ℝ W (√s) (Real.sqrt_pos.mpr hs).ne').toContinuousLinearEquiv

@[simp] theorem dilateSchwartz_apply {s : ℝ} (hs : 0 < s) (f : 𝓢(W, ℂ)) (x : W) :
    dilateSchwartz hs f x = f (√s • x) := rfl

/-- The Fourier transform picks up the inverse volume factor and the
reciprocal dilation in frequency. -/
theorem fourier_dilateSchwartz {s : ℝ} (hs : 0 < s) (f : 𝓢(W, ℂ)) (ξ : W) :
    𝓕 (dilateSchwartz hs f) ξ = s ^ (-4 : ℤ) • 𝓕 f ((√s)⁻¹ • ξ) := by
  have hvol : (√s ^ Module.finrank ℝ W)⁻¹ = s ^ (-4 : ℤ) := by
    rw [finrank_euclideanSpace_fin, show 8 = 2 * 4 by rfl, pow_mul, Real.sq_sqrt hs.le,
      zpow_neg]
    norm_num
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq,
    ← hvol, ← Measure.integral_comp_smul_of_nonneg _ _ _ (hR := Real.sqrt_nonneg s)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [real_inner_smul_left, real_inner_smul_right, mul_inv_cancel_left₀ (Real.sqrt_pos.mpr hs).ne',
    dilateSchwartz_apply]

/-- Positive dilation preserves the direct and dual squared-length profiles
as a Fourier pair, with the normalization in `dilate`. -/
theorem RadialPair.dilate_pair {g : Profiles} (hg : RadialPair g) {s : ℝ} (hs : 0 < s) :
    RadialPair (dilate g s) := by
  obtain ⟨f, hf, hdual⟩ := hg.schwartz
  refine ⟨dilateSchwartz hs f, fun x => ?_, fun ξ => ?_⟩
  · rw [dilateSchwartz_apply, hf, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg s),
      mul_pow, Real.sq_sqrt hs.le]
    rfl
  · rw [fourier_dilateSchwartz, hdual, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg s)), mul_pow, inv_pow,
      Real.sq_sqrt hs.le, ← div_eq_inv_mul, Complex.real_smul, ← Complex.ofReal_mul]
    rfl

end Annular
