-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.TimeData

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ContDiff

private theorem superpose_eq_fourier (A : ℝ → ℂ) :
    superpose A = 𝓕 ((Set.Ioi (0 : ℝ)).indicator A) := by
  funext t
  rw [superpose, ← integral_indicator measurableSet_Ioi, Real.fourier_eq']
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  by_cases hs : s ∈ Set.Ioi (0 : ℝ)
  · simp only [Set.indicator_of_mem hs, smul_eq_mul, Real.inner_apply,
      waveFactor, mul_comm]
  · simp only [Set.indicator_of_notMem hs, smul_zero]

theorem superpose_deriv {A : ℝ → ℂ} (h : rapid A) (h' : rapid (amplDeriv A))
    (t : ℝ) :
    HasDerivAt (superpose A) (superpose (amplDeriv A) t) t := by
  let f : ℝ → ℂ := (Set.Ioi (0 : ℝ)).indicator A
  have hf : Integrable f :=
    (integrable_indicator_iff measurableSet_Ioi).mpr h.2.1
  have hfreq : lineFreq ≠ 0 := by
    unfold lineFreq
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne_zero)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hm : (Set.Ioi (0 : ℝ)).indicator (amplDeriv A) =
      (fun s : ℝ => (lineFreq * (s : ℂ)) * f s) := by
    funext s
    by_cases hs : s ∈ Set.Ioi (0 : ℝ)
    · simp only [f, Set.indicator_of_mem hs, amplDeriv]
    · simp only [f, Set.indicator_of_notMem hs, mul_zero]
  have hd : Integrable ((Set.Ioi (0 : ℝ)).indicator (amplDeriv A)) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr h'.2.1
  rw [hm] at hd
  have hxf : Integrable (fun s : ℝ => s • f s) := by
    refine (hd.const_mul lineFreq⁻¹).congr (Eventually.of_forall fun s => ?_)
    dsimp only
    rw [Complex.real_smul, mul_assoc lineFreq, inv_mul_cancel_left₀ hfreq]
  rw [superpose_eq_fourier A, superpose_eq_fourier (amplDeriv A), hm]
  simpa [f, lineFreq, smul_eq_mul, Complex.ofReal_mul] using
    Real.hasDerivAt_fourier hf hxf t

theorem superpose_bound {A : ℝ → ℂ} (h : rapid A) (t : ℝ) :
    ‖superpose A t‖ ≤ ∫ s in Set.Ioi (0 : ℝ), ‖A s‖ := by
  have hA : Integrable A (volume.restrict (Set.Ioi 0)) := h.2.1
  unfold superpose
  refine norm_integral_le_of_norm_le hA.norm (Eventually.of_forall fun s => ?_)
  simp only [norm_mul, waveFactor_norm, mul_one, le_refl]

end BallRigidity

end

end
