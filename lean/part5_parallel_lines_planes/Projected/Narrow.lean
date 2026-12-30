-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Spectrum
public import FourierGaps.BandWindow
public import FourierGaps.CardinalWindow
public import FourierGaps.BandSamples
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Cardinal tests with support of width arbitrarily close to one
Version 1.00. Choose the two windows inside the prescribed interval,
then modulate to select a sample and dilate to change the grid spacing.
-/

@[expose] public section
noncomputable section
namespace Projected
open FourierGaps.Line FourierTransform MeasureTheory Filter
open scoped SchwartzMap ContDiff

set_option autoImplicit false

private theorem narrow_zero {r : ℝ} (hr : 1 / 2 < r) :
    ∃ f : Test, HasCompactSupport f ∧ tsupport f ⊆ Set.Ioo (-r) r ∧ f 0 = 1 ∧
      ∀ n : ℤ, (𝓕 f) (n : ℝ) = if n = 0 then 1 else 0 := by
  obtain ⟨d, hd, hd'⟩ := exists_between
    (show max 0 (1 - r) < 1 / 2 from max_lt (by norm_num) (by linarith))
  obtain ⟨hd₀, hdr⟩ := max_lt_iff.mp hd
  obtain ⟨s, hds, hs⟩ := exists_between hd'
  obtain ⟨φ, ψ, hφ, hcψ, hψ, hw⟩ := arc_window hd₀.le hds hs
  have hcφ : HasCompactSupport φ :=
    IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport φ) hφ
  refine ⟨φ + ψ, hcφ.add hcψ, ?_, ?_, ?_⟩
  · refine (tsupport_add φ ψ).trans (Set.union_subset ?_ ?_)
    · exact hφ.trans (Set.Icc_subset_Ioo (neg_lt_neg (hs.trans hr)) (hs.trans hr))
    · exact hψ.trans (Set.Ioo_subset_Ioo (by linarith) (by linarith))
  · have hout : φ (0 - 1) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro h
      linarith only [hs, (hφ h).1]
    change φ 0 + ψ 0 = 1
    rw [hw, ite_eq_left ⟨le_rfl, zero_le_one⟩, hout, sub_zero, add_sub_cancel]
  · intro n
    rw [FourierTransform.fourier_add]
    exact window_cardinal hs hφ hw n

/-- Select an integer Fourier sample inside any symmetric interval of width greater than one. -/
theorem narrow_cardinal (m : ℤ) {r : ℝ} (hr : 1 / 2 < r) :
    ∃ g : Test, HasCompactSupport g ∧ tsupport g ⊆ Set.Ioo (-r) r ∧ g 0 = 1 ∧
      ∀ n : ℤ, (𝓕 g) (n : ℝ) = if n = m then 1 else 0 := by
  obtain ⟨f, hc, hs, hf, hF⟩ := narrow_zero hr
  let χ (t : ℝ) := freq t (m : ℂ)
  have hχ : ContDiff ℝ ∞ χ := by
    have ht : ContDiff ℝ ∞ (fun t : ℝ => (t : ℂ)) := Complex.ofRealCLM.contDiff
    exact ((contDiff_const.mul ht).mul contDiff_const).cexp
  have hk : HasCompactSupport ((f : ℝ → ℂ) * χ) := hc.mul_right
  let g : Test := hk.toSchwartzMap ((f.smooth ⊤).mul hχ)
  have hg (t : ℝ) : g t = f t * freq t (m : ℂ) := rfl
  refine ⟨g, hk, (tsupport_mul_subset_left (f := f) (g := χ)).trans hs, ?_, ?_⟩
  · simp [hg, hf, freq]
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

/-- Dilation by a positive factor selects the sample at `m / k` with Fourier value `k`. -/
theorem scaled_narrow_cardinal (m : ℤ) {r k : ℝ} (hr : 1 / 2 < r) (hk : 0 < k) :
    ∃ g : Test, HasCompactSupport g ∧ tsupport g ⊆ Set.Ioo (-k * r) (k * r) ∧ g 0 = 1 ∧
      ∀ n : ℤ, (𝓕 g) ((n : ℝ) / k) = (k : ℂ) * (if n = m then 1 else 0) := by
  obtain ⟨f, _, hs, hf, hF⟩ := narrow_cardinal m hr
  let u : ℝ → ℝ := fun x => x / k
  have hu : ContDiff ℝ ∞ u := contDiff_id.div_const k
  have hsub : tsupport (f ∘ u) ⊆ Set.Ioo (-k * r) (k * r) := by
    intro x hx
    have h : -r < x / k ∧ x / k < r := hs (tsupport_comp_subset_preimage f hu.continuous hx)
    simpa only [Set.mem_Ioo, neg_mul, mul_comm r k] using
      And.intro ((lt_div_iff₀ hk).mp h.1) ((div_lt_iff₀ hk).mp h.2)
  have hc : HasCompactSupport (f ∘ u) :=
    IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport _)
      (hsub.trans Set.Ioo_subset_Icc_self)
  let g : Test := hc.toSchwartzMap ((f.smooth ⊤).comp hu)
  have hg (x : ℝ) : g x = f (x / k) := rfl
  refine ⟨g, hc, hsub, by rw [hg, zero_div, hf], fun n => ?_⟩
  have hscale (p : ℝ → ℂ) : (∫ x : ℝ, p (x / k)) = (k : ℂ) * ∫ t : ℝ, p t := by
    simpa only [abs_of_pos hk, Complex.real_smul] using Measure.integral_comp_div p k
  rw [← hF n, SchwartzMap.fourier_coe g, SchwartzMap.fourier_coe f,
    Real.fourier_eq', Real.fourier_eq', ← hscale]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [hg, Real.inner_apply, div_mul_eq_mul_div, mul_div_assoc]

end Projected
