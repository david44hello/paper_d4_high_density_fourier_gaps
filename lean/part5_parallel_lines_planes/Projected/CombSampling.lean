-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Fourier.PoissonSummation
public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Sampling a single harmonic of a shifted line comb
Version 1.00. Part I, §3 and Part V, §4. The Fourier transform of the
rescaled transform samples the reflected test, so the Poisson index is `-k`.
-/

@[expose] public section
noncomputable section
namespace Projected
open MeasureTheory FourierTransform
open scoped SchwartzMap

set_option autoImplicit false

private theorem hasSum_poisson (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    HasSum (fun j : ℤ => f (x + (j : ℝ)))
      (∑' n : ℤ, (𝓕 f) (n : ℝ) * AddCircle.fourier n (x : UnitAddCircle)) := by
  rw [← SchwartzMap.tsum_eq_tsum_fourier]
  apply Summable.hasSum
  let g := SchwartzMap.compSubConstCLM ℂ (-x) f
  have hs : Summable (fun j : ℤ => g (j : ℝ)) :=
    summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
      ((g.isBigO_cocompact_rpow (-2)).comp_tendsto Int.tendsto_coe_cofinite)
  simpa only [g, SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add, add_comm] using hs

private theorem fourier_scaled_transform {q : ℝ} (hq : 0 < q) (φ f : 𝓢(ℝ, ℂ))
    (hf : ∀ x : ℝ, f x = (𝓕 φ) (x / q)) (ξ : ℝ) :
    (𝓕 f) ξ = (q : ℂ) * φ (-ξ * q) := by
  have h : 𝓕⁻ (𝓕 φ) = φ := fourierInv_fourier_eq φ
  have hinv := congrArg (fun ψ : 𝓢(ℝ, ℂ) => ψ (-ξ * q)) h
  change (𝓕 (𝓕 φ)) (-(-ξ * q)) = φ (-ξ * q) at hinv
  rw [← neg_mul, neg_neg] at hinv
  have hscale (g : ℝ → ℂ) : (∫ x : ℝ, g (x / q)) = (q : ℂ) * ∫ y : ℝ, g y := by
    simpa only [abs_of_pos hq, Complex.real_smul] using Measure.integral_comp_div g q
  rw [← hinv, SchwartzMap.fourier_coe f, SchwartzMap.fourier_coe (𝓕 φ),
    Real.fourier_eq', Real.fourier_eq', ← hscale]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [hf, Real.inner_apply, show x / q * (ξ * q) = x * ξ by field_simp]

/-- Poisson sampling at spacing `1/q` when only the sample at `k*q` may be nonzero. -/
theorem comb_sampling {q : ℝ} (hq : 0 < q) (k : ℤ) (φ : 𝓢(ℝ, ℂ))
    (hφ : ∀ n : ℤ, n ≠ k → φ ((n : ℝ) * q) = 0) (t : ℝ) :
    HasSum (fun j : ℤ => (𝓕 φ) (t + (j : ℝ) / q))
      ((q : ℂ) * φ ((k : ℝ) * q) *
        Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (k : ℂ) * (q : ℂ))) := by
  let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.smulLeft (Units.mk0 q⁻¹ (inv_ne_zero hq.ne'))
  let f := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e (𝓕 φ)
  have hf (x : ℝ) : f x = (𝓕 φ) (x / q) := by
    change (𝓕 φ) (q⁻¹ * x) = _
    rw [mul_comm, ← div_eq_mul_inv]
  have hF := fourier_scaled_transform hq φ f hf
  have hz (n : ℤ) (hn : n ≠ -k) :
      (𝓕 f) (n : ℝ) * AddCircle.fourier n ((t * q : ℝ) : UnitAddCircle) = 0 := by
    rw [hF, ← Int.cast_neg, hφ (-n) (mt neg_eq_iff_eq_neg.mp hn), mul_zero, zero_mul]
  have hphase : AddCircle.fourier (-k) ((t * q : ℝ) : UnitAddCircle) =
      Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (k : ℂ) * (q : ℂ)) := by
    rw [AddCircle.fourier_coe_apply, Complex.ofReal_one, div_one, Int.cast_neg, Complex.ofReal_mul]
    congr 1
    ring
  have hp := hasSum_poisson f (t * q)
  rw [tsum_eq_single (-k) hz, hF, Int.cast_neg, neg_neg, hphase] at hp
  refine hp.congr_fun fun j => ?_
  rw [hf, add_div, mul_div_cancel_right₀ _ hq.ne']

/-- Use the occurrence labels of a comb with a specified shift and enumeration. -/
theorem comb_sampling_equiv {ι : Type*} {p : ι → ℝ} {q t : ℝ} (hq : 0 < q)
    (e : ℤ ≃ ι) (he : ∀ j : ℤ, p (e j) = t + (j : ℝ) / q)
    (k : ℤ) (φ : 𝓢(ℝ, ℂ)) (hφ : ∀ n : ℤ, n ≠ k → φ ((n : ℝ) * q) = 0) :
    HasSum (fun i => (𝓕 φ) (p i))
      ((q : ℂ) * φ ((k : ℝ) * q) *
        Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (k : ℂ) * (q : ℂ))) := by
  apply e.hasSum_iff.mp
  simpa only [Function.comp_def, he] using comb_sampling hq k φ hφ t

end Projected
