-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.FluxData

@[expose] public section
noncomputable section

namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ContDiff ComplexConjugate

/-- Averaging a probe with its conjugate reflection realizes the real
part of its Fourier transform as a bandlimited function. -/
theorem kernel_band (θ : Probe4) (hc : HasCompactSupport θ) :
    realBand (kernel θ) := by
  have hsum (z : ℂ) : z + conj z = 2 * (z.re : ℂ) := by
    rw [two_mul]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.conj_re, Complex.ofReal_re]
    · simp only [Complex.add_im, Complex.conj_im, Complex.ofReal_im,
        add_neg_cancel, add_zero]
  let g : E4 → ℂ := fun y => conj (θ (-y))
  have hgc : HasCompactSupport g := by
    refine HasCompactSupport.intro (hc.isCompact.image continuous_neg) ?_
    intro y hy
    have h : -y ∉ tsupport θ := fun h => hy ⟨-y, h, neg_neg y⟩
    simp only [g, image_eq_zero_of_notMem_tsupport h, map_zero]
  have hgs : ContDiff ℝ ∞ g := by
    have hn : ContDiff ℝ ∞ (fun y : E4 => -y) := contDiff_id.neg
    have ht : ContDiff ℝ ∞ (fun y : E4 => θ (-y)) :=
      (θ.smooth ⊤).comp hn
    have hr : ContDiff ℝ ∞ (fun y : E4 => ((θ (-y)).re : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.comp ht)
    have he : g = fun y => 2 * ((θ (-y)).re : ℂ) - θ (-y) := by
      funext y
      simp only [g, ← hsum, add_sub_cancel_left]
    rw [he]
    exact (contDiff_const.mul hr).sub ht
  let ψ : Probe4 := HasCompactSupport.toSchwartzMap (f := g) hgc hgs
  have hψ (y : E4) : ψ y = conj (θ (-y)) := rfl
  have hF (x : E4) : (𝓕 ψ) x = conj ((𝓕 θ) x) := by
    rw [SchwartzMap.fourier_coe ψ, SchwartzMap.fourier_coe θ,
      Real.fourier_eq', Real.fourier_eq', ← integral_conj]
    conv_lhs => rw [← integral_neg_eq_self]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [smul_eq_mul, hψ, neg_neg, inner_neg_left,
      map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I]
    simp only [mul_neg, neg_mul, Complex.ofReal_neg, neg_neg]
  refine ⟨(2 : ℂ)⁻¹ • (θ + ψ), ?_, ?_⟩
  · change HasCompactSupport
      ((fun _ : E4 => (2 : ℂ)⁻¹) * ((θ : E4 → ℂ) + g))
    exact (hc.add hgc).mul_left
  · intro x
    rw [FourierTransform.fourier_smul, FourierTransform.fourier_add]
    change (2 : ℂ)⁻¹ * ((𝓕 θ) x + (𝓕 ψ) x) = (((𝓕 θ) x).re : ℂ)
    rw [hF x, hsum, inv_mul_cancel_left₀ (by norm_num : (2 : ℂ) ≠ 0)]

/-- A nonnegative real bandlimited function uniformly positive on the
closed unit ball. -/
theorem real_band_exists :
    ∃ (q : E4 → ℝ) (c : ℝ), realBand q ∧ 0 < c ∧
      (∀ x, 0 ≤ q x) ∧ (∀ x, ‖x‖ ≤ 1 → c ≤ q x) := by
  obtain ⟨θ, c, hc, _, hpos, hnonneg, hlower⟩ :=
    GapShiftAux.positive_probe_small
  refine ⟨kernel θ, c, kernel_band θ hc, hpos, hnonneg, ?_⟩
  intro x hx
  exact hlower x (hx.trans (by norm_num))

end BallRigidity

end

end
