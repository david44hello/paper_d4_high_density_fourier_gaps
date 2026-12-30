-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.BandWindow
public import FourierGaps.CardinalWindow
public import FourierGaps.BandSamples

/-!
# Cardinal tests for individual fibers
Version 1.00. The sum of two windows selects zero on both integer grids.
Modulation moves the selected Fourier sample to the desired integer.
-/

@[expose] public section
noncomputable section
namespace Projected
open FourierGaps.Line FourierTransform MeasureTheory Filter
open scoped SchwartzMap ContDiff

set_option autoImplicit false

private theorem cardinal_zero :
    ∃ f : 𝓢(ℝ, ℂ), HasCompactSupport f ∧
      (∀ n : ℤ, f (n : ℝ) = if n = 0 then 1 else 0) ∧
      (∀ n : ℤ, (𝓕 f) (n : ℝ) = if n = 0 then 1 else 0) := by
  have hr : (1 : ℝ) / 4 < 1 / 2 := by norm_num
  obtain ⟨φ, ψ, hφ, hcψ, hψ, hw⟩ := arc_window (d := 0) le_rfl (by norm_num) hr
  have hcφ : HasCompactSupport φ :=
    IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport φ) hφ
  have hψn (n : ℤ) : ψ (n : ℝ) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hn
    obtain ⟨hl, hu⟩ := hψ hn
    rw [sub_zero] at hu
    norm_cast at hl hu
    omega
  have hφout (x : ℝ) (hx : 1 ≤ |x|) : φ x = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro h
    exact (by norm_num : ¬ (1 : ℝ) ≤ 1 / 4) (hx.trans (abs_le.mpr (hφ h)))
  -- At the endpoint zero, the window identity determines the central value.
  have hφ0 : φ 0 = 1 := by
    have hz := hψn 0
    rw [Int.cast_zero, hw, ite_eq_left ⟨le_rfl, zero_le_one⟩,
      hφout (0 - 1) (by norm_num), sub_zero] at hz
    exact (sub_eq_zero.mp hz).symm
  refine ⟨φ + ψ, hcφ.add hcψ, ?_, ?_⟩
  · intro n
    change φ (n : ℝ) + ψ (n : ℝ) = _
    rw [hψn, add_zero]
    by_cases hn : n = 0
    · simp [hn, hφ0]
    · rw [ite_eq_right hn]
      exact hφout _ (by exact_mod_cast Int.one_le_abs hn)
  · intro n
    rw [FourierTransform.fourier_add]
    exact window_cardinal hr hφ hw n

/-- A compact test selecting zero in space and the integer m in frequency. -/
theorem cardinal (m : ℤ) :
    ∃ g : 𝓢(ℝ, ℂ), HasCompactSupport g ∧
      (∀ n : ℤ, g (n : ℝ) = if n = 0 then 1 else 0) ∧
      (∀ n : ℤ, (𝓕 g) (n : ℝ) = if n = m then 1 else 0) := by
  obtain ⟨f, hc, hf, hF⟩ := cardinal_zero
  let χ (t : ℝ) := freq t (m : ℂ)
  have hχ : ContDiff ℝ ∞ χ := by
    have ht : ContDiff ℝ ∞ (fun t : ℝ => (t : ℂ)) := Complex.ofRealCLM.contDiff
    exact ((contDiff_const.mul ht).mul contDiff_const).cexp
  have hk : HasCompactSupport ((f : ℝ → ℂ) * χ) := hc.mul_right
  let g : 𝓢(ℝ, ℂ) := hk.toSchwartzMap ((f.smooth ⊤).mul hχ)
  have hg (t : ℝ) : g t = f t * freq t (m : ℂ) := rfl
  refine ⟨g, hk, ?_, ?_⟩
  · intro n
    rw [hg, hf]
    by_cases hn : n = 0 <;> simp [hn, freq]
  · intro n
    have hshift : (𝓕 g) (n : ℝ) = bandKernel f ((m : ℂ) - n) := by
      rw [SchwartzMap.fourier_coe, Real.fourier_eq', bandKernel]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only [hg, freq, smul_eq_mul, Real.inner_apply]
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    simp only [hshift, band_shift, hF, sub_eq_zero]

end Projected
