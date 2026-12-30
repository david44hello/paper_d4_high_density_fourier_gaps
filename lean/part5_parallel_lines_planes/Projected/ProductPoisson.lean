-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Spectrum
public import Mathlib.Analysis.Fourier.PoissonSummation
public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Projected frequencies of a product test
Version 1.00. Apply shifted Poisson summation in one coordinate, keeping
the second Fourier integral as the source of the twist.
-/

@[expose] public section
noncomputable section
namespace Projected
open MeasureTheory FourierTransform
open scoped InnerProductSpace

set_option autoImplicit false

-- Translation contributes only a phase. The absolute Jacobian works for either sign of s.
private theorem inverse_sample_zero {g f : Test} {x s z : ℝ} (hs : s ≠ 0)
    (hf : ∀ u : ℝ, f u = (𝓕 g) (x + u * s)) (hz : g (z / s) = 0) :
    (𝓕⁻ f) z = 0 := by
  let g' : Test := 𝓕 g
  let G : ℝ → ℂ := fun u => g' (u + x)
  have hi : 𝓕⁻ (g' : ℝ → ℂ) (z / s) = 0 := by
    simp only [← SchwartzMap.fourierInv_coe, g', fourierInv_fourier_eq, hz]
  have hG : 𝓕⁻ G (z / s) = 0 := by
    have ht : 𝓕⁻ G (z / s) = Real.fourierChar ((-innerₗ ℝ) x (z / s)) •
        𝓕⁻ (g' : ℝ → ℂ) (z / s) :=
      congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume
        (-innerₗ ℝ) (g' : ℝ → ℂ) x) (z / s)
    rw [ht, hi, smul_zero]
  calc
    (𝓕⁻ f) z = |s⁻¹| • 𝓕⁻ G (z / s) := by
      rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq, Real.fourierInv_eq,
        ← Measure.integral_comp_mul_right]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      simp only [hf, G, g', Real.inner_apply, add_comm x, mul_assoc, mul_div_cancel₀ _ hs]
    _ = 0 := by rw [hG, smul_zero]

private theorem product_phase (n : ℤ) (w y t : ℝ) :
    (Real.fourierChar (-⟪w, y + (n : ℝ) * t⟫_ℝ) : ℂ) =
      AddCircle.fourier n ((-(t * w) : ℝ) : UnitAddCircle) *
        (Real.fourierChar (-⟪w, y⟫_ℝ) : ℂ) := by
  rw [AddCircle.fourier_coe_apply, Real.fourierChar_apply, Real.fourierChar_apply,
    ← Complex.exp_add, Real.inner_apply, Real.inner_apply]
  congr 1
  push_cast
  ring

-- The absolute integral of each term is exactly ‖f n‖ times the L¹ norm of h.
private theorem product_poisson_integral (f h : Test) (y t : ℝ) :
    HasSum (fun n : ℤ => f (n : ℝ) * (𝓕 h) (y + (n : ℝ) * t))
      (∫ w : ℝ, (∑' j : ℤ, (𝓕⁻ f) (-(t * w) + (j : ℝ))) *
        (Real.fourierChar (-⟪w, y⟫_ℝ) • h w)) := by
  let F (n : ℤ) (w : ℝ) :=
    f (n : ℝ) * (Real.fourierChar (-⟪w, y + (n : ℝ) * t⟫_ℝ) • h w)
  have hi (n : ℤ) : Integrable (F n) :=
    ((Real.fourierIntegral_convergent_iff (y + (n : ℝ) * t)).mpr
      h.integrable).const_mul (f (n : ℝ))
  have hf : Summable (fun n : ℤ => f (n : ℝ)) :=
    summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
      ((f.isBigO_cocompact_rpow (-2)).comp_tendsto Int.tendsto_coe_cofinite)
  have hs : Summable (fun n : ℤ => ∫ w, ‖F n w‖) := by
    simp only [F, norm_mul, Circle.norm_smul, integral_const_mul]
    exact hf.norm.mul_right _
  have hp (w : ℝ) : (∑' n : ℤ, F n w) =
      (∑' j : ℤ, (𝓕⁻ f) (-(t * w) + (j : ℝ))) *
        (Real.fourierChar (-⟪w, y⟫_ℝ) • h w) := by
    rw [SchwartzMap.tsum_eq_tsum_fourier, fourier_fourierInv_eq, ← tsum_mul_right]
    refine tsum_congr fun n => ?_
    simp only [F, Circle.smul_def, smul_eq_mul, product_phase, mul_assoc]
  have hsum := hasSum_integral_of_summable_integral_norm hi hs
  simp_rw [hp] at hsum
  refine hsum.congr_fun fun n => ?_
  rw [SchwartzMap.fourier_coe, Real.fourier_eq, ← integral_const_mul]

private theorem product_poisson_support_left {g h : Test} {s t x y : ℝ} {A : ℂ}
    (hs : s ≠ 0)
    (H : HasSum (fun n : ℤ => (𝓕 g) (x + (n : ℝ) * s) * (𝓕 h) (y + (n : ℝ) * t)) A)
    (hA : A ≠ 0) :
    ∃ r ∈ tsupport g, ∃ w ∈ tsupport h, ∃ j : ℤ, s * r + t * w = (j : ℝ) := by
  let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.smulLeft (Units.mk0 s hs)
  let f := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e
    (SchwartzMap.compSubConstCLM ℂ (-x) (𝓕 g))
  have hf (u : ℝ) : f u = (𝓕 g) (x + u * s) := by
    change (𝓕 g) (s * u - -x) = _
    rw [sub_neg_eq_add, add_comm, mul_comm]
  have hsum := product_poisson_integral f h y t
  simp_rw [hf] at hsum
  by_contra hn
  apply hA
  rw [H.unique hsum]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun w => ?_)
  rw [Pi.zero_apply]
  by_cases hw : w ∈ tsupport h
  · have hj (j : ℤ) : (𝓕⁻ f) (-(t * w) + (j : ℝ)) = 0 := by
      apply inverse_sample_zero hs hf
      apply image_eq_zero_of_notMem_tsupport
      intro hr
      exact hn ⟨_, hr, w, hw, j, by rw [mul_div_cancel₀ _ hs]; ring⟩
    simp only [hj, tsum_zero, zero_mul]
  · simp only [image_eq_zero_of_notMem_tsupport hw, smul_zero, mul_zero]

/-- A nonzero sum of product Fourier samples forces the projection of the two
supports along the sampling direction to meet the integers. We retain the
compact support hypotheses of the box tests, although Schwartz decay suffices. -/
theorem product_poisson_support {g h : Test} {s t x y : ℝ} {A : ℂ}
    (_hg : HasCompactSupport g) (_hh : HasCompactSupport h) (hst : s ≠ 0 ∨ t ≠ 0)
    (H : HasSum (fun n : ℤ => (𝓕 g) (x + (n : ℝ) * s) * (𝓕 h) (y + (n : ℝ) * t)) A)
    (hA : A ≠ 0) :
    ∃ r ∈ tsupport g, ∃ w ∈ tsupport h, ∃ j : ℤ, s * r + t * w = (j : ℝ) := by
  rcases hst with hs | ht
  · exact product_poisson_support_left hs H hA
  · have H' : HasSum (fun n : ℤ =>
        (𝓕 h) (y + (n : ℝ) * t) * (𝓕 g) (x + (n : ℝ) * s)) A :=
      H.congr_fun fun _ => mul_comm _ _
    obtain ⟨w, hw, r, hr, j, hj⟩ := product_poisson_support_left ht H' hA
    exact ⟨r, hr, w, hw, j, (add_comm _ _).trans hj⟩

end Projected
