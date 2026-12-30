-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Statement
public import Annular.Foundation.Reference
public import Annular.Charts
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Pressure of the origin correction

Near unit scale the reciprocal sum for the correction contains only the origin.
The pressure is the derivative of the physical sum, which therefore comes
entirely from the change in covolume.
-/

@[expose] public section
noncomputable section

namespace Annular

open D4GaussianOptimality FourierGaps FourierTransform MeasureTheory Filter
open scoped SchwartzMap Topology

/-- One power of decay absorbs the direction vector in the derivative.
The remaining eight powers give a common summable bound for all scales above
one half. -/
private lemma dilation_majorant (f : 𝓢(V, ℂ)) :
    ∃ b : D4 → ℝ, Summable b ∧ ∀ (v : D4) (s : ℝ), 1 / 2 < s →
      ‖(fderiv ℝ f (s • v.val) v.val).re‖ ≤ b v := by
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ x : V, (1 + ‖x‖) ^ 9 * ‖fderiv ℝ f x‖ ≤ C := by
    have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
      (m := (9, 1)) le_rfl le_rfl f
    simp only [norm_iteratedFDeriv_one] at h
    exact ⟨_, h⟩
  refine ⟨_, SumSchwartz.summable_weight_D4.mul_left (2 ^ 9 * C), fun v s hs => ?_⟩
  have hv : 1 + ‖v.val‖ ≤ 2 * (1 + ‖s • v.val‖) := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ s)]
    nlinarith [norm_nonneg v.val]
  have hd : ‖(fderiv ℝ f (s • v.val) v.val).re‖ ≤
      (1 + ‖v.val‖) * ‖fderiv ℝ f (s • v.val)‖ := by
    rw [Real.norm_eq_abs, mul_comm]
    exact (Complex.abs_re_le_norm _).trans (((fderiv ℝ f (s • v.val)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)))
  rw [← div_eq_mul_inv, le_div_iff₀' (by positivity)]
  calc
    _ ≤ (1 + ‖v.val‖) ^ 9 * ‖fderiv ℝ f (s • v.val)‖ := by
      rw [pow_succ _ 8, mul_assoc]
      exact mul_le_mul_of_nonneg_left hd (by positivity)
    _ ≤ (2 * (1 + ‖s • v.val‖)) ^ 9 * ‖fderiv ℝ f (s • v.val)‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hv _) (norm_nonneg _)
    _ ≤ 2 ^ 9 * C := by
      rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hC _) (by positivity)

/-- Differentiation of the checkerboard sum at unit scale gives the pressure. -/
theorem hasDerivAt_dilation_sum (f : 𝓢(V, ℂ)) :
    HasDerivAt (fun s : ℝ => ∑' v : D4, (f (s • v.val)).re) (pressure f) 1 := by
  obtain ⟨b, hb, hbound⟩ := dilation_majorant f
  have hd (v : D4) (s : ℝ) : HasDerivAt (fun t : ℝ => (f (t • v.val)).re)
      (fderiv ℝ f (s • v.val) v.val).re s := by
    have hv : HasDerivAt (fun t : ℝ => t • v.val) v.val s := by
      simpa using (hasDerivAt_id' s).smul_const v.val
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
      ((f.differentiable _).hasFDerivAt.comp_hasDerivAt s hv)
  have h1 : (1 : ℝ) ∈ Set.Ioi (1 / 2 : ℝ) := by norm_num
  have hs := (Complex.hasSum_re (summable_D4_norm_schwartz f).of_norm.hasSum).summable
  simpa only [one_smul, pressure, dilationTerm] using
    hasDerivAt_tsum_of_isPreconnected
      (g := fun (v : D4) (s : ℝ) => (f (s • v.val)).re)
      (g' := fun v s => (fderiv ℝ f (s • v.val) v.val).re)
      hb isOpen_Ioi isPreconnected_Ioi (fun v s _ => hd v s) hbound h1
      (by simpa only [one_smul] using hs) h1

/-- Change of variables in the Fourier integral for a positive dilation. -/
private lemma fourier_dilation (g : V → ℂ) {s : ℝ} (hs : 0 < s) (x : V) :
    𝓕 (fun y : V => g (s • y)) x = (s ^ 4)⁻¹ • 𝓕 g (s⁻¹ • x) := by
  have hdim : Module.finrank ℝ V = 4 := finrank_euclideanSpace_fin
  rw [Real.fourier_eq, Real.fourier_eq, ← congrArg (fun n : ℕ => s ^ n) hdim,
    ← Measure.integral_comp_smul_of_nonneg volume _ s (hR := hs.le)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hs.ne',
    one_mul]

/-- Only the zero mode contributes when the squared length of every nonzero
scaled reciprocal vector is at least the threshold where the test vanishes.
No symmetry of the test is needed. -/
theorem origin_dilation_sum (f : 𝓢(V, ℂ)) (h : f 0 = 1) {r : ℝ}
    (hs : ∀ x : V, r ≤ ‖x‖ ^ 2 → f x = 0) {s : ℝ} (hpos : 0 < s)
    (hr : r ≤ (s⁻¹) ^ 2) :
    HasSum (fun v : D4 => ((𝓕 f) (s • v.val)).re) (1 / 2 * (s ^ 4)⁻¹) := by
  let A : V ≃L[ℝ] V := ContinuousLinearEquiv.smulLeft (Units.mk0 s hpos.ne')
  let g := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A (𝓕 f)
  have hg (x : V) : (𝓕 g) x = (s ^ 4)⁻¹ • f (-(s⁻¹ • x)) := by
    have hinv : 𝓕⁻ (𝓕 f) = f := fourierInv_fourier_eq f
    have hi := congrArg (fun k : 𝓢(V, ℂ) => k (-(s⁻¹ • x))) hinv
    change (𝓕 (𝓕 f)) (- -(s⁻¹ • x)) = _ at hi
    rw [neg_neg] at hi
    rw [← hi]
    exact fourier_dilation (𝓕 f : 𝓢(V, ℂ)) hpos x
  have hzero (v : D4) (hv : v ≠ ⟨0, d4_zero_mem⟩) :
      (𝓕 g) (Vertical.reciprocal v).val = 0 := by
    have hmin : 1 ≤ ‖(Vertical.reciprocal v).val‖ :=
      dual_minimum v (fun he => hv (Subtype.ext he))
    rw [hg, hs, smul_zero]
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ s⁻¹)]
    exact hr.trans (pow_le_pow_left₀ (by positivity)
      (le_mul_of_one_le_right (by positivity) hmin) _)
  have hp := poisson_D4_schwartz g
  simp only [Vertical.reciprocal_apply] at hzero
  rw [tsum_eq_single (⟨0, d4_zero_mem⟩ : D4) hzero] at hp
  simp only [map_zero, smul_zero, hg, neg_zero, h] at hp
  have hsum := (summable_D4_norm_schwartz g).of_norm.hasSum
  rw [hp] at hsum
  change HasSum (fun v : D4 => (g v.val).re) _
  simpa only [Complex.real_smul, mul_one, one_div, ← Complex.ofReal_ofNat,
    ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re] using Complex.hasSum_re hsum

/-- The reference pressure of the normalized origin correction. The radius
parameter bounds the squared norm on the support. -/
theorem origin_pressure (f : 𝓢(V, ℂ)) (h : f 0 = 1) {r : ℝ} (hr : r < 1)
    (hs : ∀ x : V, r ≤ ‖x‖ ^ 2 → f x = 0) : pressure (𝓕 f) = -2 := by
  have hd : HasDerivAt (fun s : ℝ => 1 / 2 * (s ^ 4)⁻¹) (-2) 1 := by
    convert (((hasDerivAt_id' (1 : ℝ)).pow 4).inv (by norm_num)).const_mul (1 / 2) using 1
    norm_num
  refine (hasDerivAt_dilation_sum (𝓕 f)).unique (hd.congr_of_eventuallyEq ?_)
  have hc : ContinuousAt (fun s : ℝ => (s⁻¹) ^ 2) 1 := by fun_prop (disch := norm_num)
  have hnear : ∀ᶠ s : ℝ in 𝓝 1, r < (s⁻¹) ^ 2 :=
    hc.eventually (lt_mem_nhds (by simpa using hr))
  filter_upwards [lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1), hnear] with s hpos hscale
  exact (origin_dilation_sum f h hs hpos hscale.le).tsum_eq

end Annular
