-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Spectrum
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Fourier.Convolution

/-!
# A narrow test with nonnegative Fourier transform
Version 1.00. Normalize the autocorrelation of a real even bump by its value at zero.
-/

@[expose] public section
noncomputable section
namespace Projected
open FourierTransform MeasureTheory
open scoped ComplexConjugate

set_option autoImplicit false

variable (b : ContDiffBump (0 : ℝ))

private def realBumpTest : Test :=
  (b.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp b.contDiff)

private theorem realBumpTest_apply (x : ℝ) : realBumpTest b x = (b x : ℂ) := rfl

private theorem realBumpTest_conj (x : ℝ) :
    conj ((𝓕 (realBumpTest b)) x) = (𝓕 (realBumpTest b)) x := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq', ← integral_conj]
  conv_rhs => rw [← integral_neg_eq_self]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [smul_eq_mul, realBumpTest_apply, b.neg, inner_neg_left,
    map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I]
  simp only [mul_neg, neg_mul, Complex.ofReal_neg, neg_neg]

-- Evenness and real values make the reflected conjugate the same bump.
private def bumpCorrelation : Test :=
  SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (realBumpTest b) (realBumpTest b)

private theorem bumpCorrelation_support :
    tsupport (bumpCorrelation b) ⊆ Metric.closedBall 0 (b.rOut + b.rOut) := by
  have hb : tsupport (realBumpTest b) ⊆ Metric.closedBall 0 b.rOut :=
    (tsupport_comp_subset Complex.ofReal_zero b).trans b.tsupport_eq.subset
  have bound (x : ℝ) (hx : x ∈ Function.support (realBumpTest b)) : ‖x‖ ≤ b.rOut := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hb (subset_tsupport _ hx)
  refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
  change bumpCorrelation b x ≠ 0 at hx
  rw [bumpCorrelation, SchwartzMap.convolution_apply] at hx
  obtain ⟨y, hy, z, hz, rfl⟩ := Set.mem_add.mp
    (support_convolution_subset (ContinuousLinearMap.mul ℂ ℂ) hx)
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_add_le y z).trans (add_le_add (bound y hy) (bound z hz))

private theorem bumpCorrelation_zero :
    bumpCorrelation b 0 = ((∫ y, b y ^ 2 : ℝ) : ℂ) := by
  rw [bumpCorrelation, SchwartzMap.convolution_apply, ← integral_complex_ofReal]
  change (∫ y, (b y : ℂ) * (b (0 - y) : ℂ)) = _
  simp only [zero_sub, b.neg, sq, Complex.ofReal_mul]

private theorem bumpCorrelation_fourier (x : ℝ) :
    (𝓕 (bumpCorrelation b)) x = ((‖(𝓕 (realBumpTest b)) x‖ ^ 2 : ℝ) : ℂ) := by
  rw [bumpCorrelation, SchwartzMap.fourier_convolution, SchwartzMap.pairing_apply_apply,
    Complex.ofReal_pow, ← Complex.mul_conj', realBumpTest_conj]
  rfl

/-- A compactly supported test of value one at zero. Its Fourier transform
is nonnegative everywhere and strictly positive at zero. -/
theorem exists_positive_test {r : ℝ} (hr : 0 < r) :
    ∃ g : Test, HasCompactSupport g ∧ tsupport g ⊆ Set.Ioo (-r) r ∧ g 0 = 1 ∧
      (∀ x, ∃ w : ℝ, 0 ≤ w ∧ (𝓕 g) x = (w : ℂ)) ∧ (𝓕 g) 0 ≠ 0 := by
  let b : ContDiffBump (0 : ℝ) := ⟨r / 8, r / 4, by positivity, by linarith⟩
  let m : ℝ := ∫ y, b y ^ 2
  have hm : 0 < m := by
    have hc : Continuous (fun y => b y ^ 2) := b.continuous.pow 2
    have hk := b.hasCompactSupport.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
    refine integral_pos_of_integrable_nonneg_ne_zero (x := (0 : ℝ)) hc
      (hc.integrable_of_hasCompactSupport hk) (fun y => sq_nonneg _) ?_
    simp [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)]
  let g : Test := (m : ℂ)⁻¹ • bumpCorrelation b
  have hs : tsupport g ⊆ Metric.closedBall 0 (b.rOut + b.rOut) :=
    (tsupport_smul_subset_right (fun _ : ℝ => (m : ℂ)⁻¹) (bumpCorrelation b)).trans
      (bumpCorrelation_support b)
  have hf (x : ℝ) : (𝓕 g) x = ((m⁻¹ * ‖(𝓕 (realBumpTest b)) x‖ ^ 2 : ℝ) : ℂ) := by
    dsimp only [g]
    rw [fourier_smul, smul_apply, smul_eq_mul, bumpCorrelation_fourier,
      Complex.ofReal_mul, Complex.ofReal_inv]
  refine ⟨g, (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hs,
    ?_, ?_, fun x => ⟨_, mul_nonneg (inv_nonneg.mpr hm.le) (sq_nonneg _), hf x⟩, ?_⟩
  · have hlt : b.rOut + b.rOut < r := by
      change r / 4 + r / 4 < r
      linarith
    simpa only [Real.ball_eq_Ioo, zero_sub, zero_add] using
      hs.trans (Metric.closedBall_subset_ball hlt)
  · change (m : ℂ)⁻¹ * bumpCorrelation b 0 = 1
    rw [bumpCorrelation_zero]
    exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hm.ne')
  · have hzero : (𝓕 (realBumpTest b)) 0 = ((∫ y, b y : ℝ) : ℂ) := by
      rw [SchwartzMap.fourier_coe, Real.fourier_eq']
      simp [realBumpTest_apply, integral_complex_ofReal]
    rw [hf, hzero, Ne, Complex.ofReal_eq_zero]
    exact mul_ne_zero (inv_ne_zero hm.ne') (pow_ne_zero _ (norm_ne_zero_iff.mpr
      (Complex.ofReal_ne_zero.mpr b.integral_pos.ne')))

end Projected
