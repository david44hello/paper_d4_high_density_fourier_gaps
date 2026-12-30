-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.RestoreRows

/-!
# Fourier testing after endpoint restoration

Modulation translates the Fourier transform by a row center and leaves the
value at zero unchanged. This gives the same sum at every center, both off
the spectrum and inside the unit gap.
-/

@[expose] public section
noncomputable section
namespace Annular
open FourierGaps MeasureTheory Filter FourierTransform
open scoped Classical SchwartzMap Topology ENNReal InnerProductSpace ContDiff

variable {X : Config} {a : ℝ} {σ η : Measure V}

/-- Restoring a full row of the Fourier pairing. -/
theorem PairLimit.integral_fourier_eq_of_rows (hl : PairLimit X a σ η)
    (hb : X.TranslationBounded) (hd : X.HalfDensity) (f : 𝓢(V, ℂ)) {c : ℂ}
    (hrow : ∀ i : X.Site, HasSum (fun j => (𝓕 f) (X.pos j - X.pos i)) c) :
    (∫ x, (𝓕 f) x ∂σ) = c := by
  obtain ⟨r, hr, _, hv⟩ := hl.realization
  let _ := hl.localMass
  exact Restoration.integral_eq_of_rows hr hv hb hd (rapid_schwartz (𝓕 f)) hrow

/-- The positive phase shifts the argument of the transform from `x` to
`x - z` in the negative-exponent convention. -/
theorem Restoration.modulate (f : 𝓢(V, ℂ)) (hf : HasCompactSupport f) (z : V) :
    ∃ g : 𝓢(V, ℂ), HasCompactSupport g ∧ tsupport g ⊆ tsupport f ∧
      g 0 = f 0 ∧ ∀ x, (𝓕 g) x = (𝓕 f) (x - z) := by
  let p (v : V) := Complex.exp (Complex.ofReal (2 * Real.pi * ⟪v, z⟫_ℝ) * Complex.I)
  have hp : ContDiff ℝ ∞ p := by
    unfold p
    apply ContDiff.cexp
    refine ContDiff.mul (Complex.ofRealCLM.contDiff.comp ?_) contDiff_const
    exact contDiff_const.mul (contDiff_id.inner ℝ contDiff_const)
  have hk : HasCompactSupport (fun v => p v * f v) := hf.mul_left
  let g := hk.toSchwartzMap (hp.mul (f.smooth ⊤))
  refine ⟨g, hk, tsupport_mul_subset_right, ?_, fun x => ?_⟩
  · change p 0 * f 0 = f 0
    simp [p]
  · rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq', Real.fourier_eq']
    apply integral_congr_ae
    refine Eventually.of_forall fun v => ?_
    change _ • (p v * f v) = _
    simp only [p, smul_eq_mul, ← mul_assoc, ← Complex.exp_add, inner_sub_right]
    congr 2
    push_cast
    ring

/-- Test a pair limit when the distributional sum is fixed on all tests
supported in the same region with the same value at zero. -/
theorem PairLimit.integral_eq_of_hasSum (hl : PairLimit X a σ η)
    (hb : X.TranslationBounded) (hd : X.HalfDensity) {U : Set V} {c : ℂ}
    (f : 𝓢(V, ℂ)) (hf : HasCompactSupport f) (hs : tsupport f ⊆ U)
    (h : ∀ g : 𝓢(V, ℂ), HasCompactSupport g → tsupport g ⊆ U → g 0 = f 0 →
      HasSum (fun j : X.Site => (𝓕 g) (X.pos j)) ((1 / 2 : ℂ) * c)) :
    (∫ x, f x ∂η) = c := by
  apply mul_left_cancel₀ (by norm_num : (1 / 2 : ℂ) ≠ 0)
  rw [← (hl.fourier f).2.2]
  refine hl.integral_fourier_eq_of_rows hb hd f fun i => ?_
  obtain ⟨g, hg, hgs, he, ht⟩ := Restoration.modulate f hf (X.pos i)
  simpa only [ht] using h g hg (hgs.trans hs) he

/-- The unit gap passes to the frequency measure on all compact smooth
tests inside the open ball. -/
theorem PairLimit.integral_unitGap (hl : PairLimit X a σ η)
    (hb : X.TranslationBounded) (hd : X.HalfDensity) (hu : X.UnitGap)
    (f : 𝓢(V, ℂ)) (hf : HasCompactSupport f) (hs : tsupport f ⊆ Metric.ball 0 1) :
    (∫ x, f x ∂η) = f 0 := by
  refine hl.integral_eq_of_hasSum hb hd f hf hs fun g hg hgs he => ?_
  rw [← he]
  exact hu g hg hgs

end Annular
