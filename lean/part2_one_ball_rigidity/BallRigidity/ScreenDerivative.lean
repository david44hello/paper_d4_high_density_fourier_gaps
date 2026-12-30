-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.FluxData
public import BallRigidity.KernelSlope

@[expose] public section
noncomputable section

namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ContDiff

/-- Directional differentiation preserves real bandlimitedness. -/
theorem realBand.deriv {K : E4 → ℝ} (h : realBand K) (v : E4) :
    realBand (fun x => fderiv ℝ K x v) := by
  obtain ⟨θ, hθ, hF⟩ := h
  let m : E4 → ℂ := fun k =>
    -(2 * Real.pi * Complex.I) * (⟪k, v⟫_ℝ : ℂ)
  have hi : ContDiff ℝ ∞ (fun k : E4 => ⟪k, v⟫_ℝ) :=
    (Function.hasTemperateGrowth_inner_left v).1
  have hz : ContDiff ℝ ∞ (fun k : E4 => (⟪k, v⟫_ℝ : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hi
  have hm : ContDiff ℝ ∞ m := contDiff_const.mul hz
  have hc : HasCompactSupport (m * (θ : E4 → ℂ)) := hθ.mul_left
  let ψ : Probe4 :=
    HasCompactSupport.toSchwartzMap hc (hm.mul (θ.smooth ⊤))
  have hψ (k : E4) : ψ k =
      -(2 * Real.pi * Complex.I) * (⟪k, v⟫_ℝ : ℂ) * θ k := rfl
  have hK : K = kernel θ := by
    funext y
    exact (congrArg Complex.re (hF y)).symm
  have hs : ContDiff ℝ 1 K := by
    rw [hK]
    exact Complex.reCLM.contDiff.comp ((𝓕 θ).smooth 1)
  have he : (fun y : E4 => (𝓕 θ) y) = Complex.ofRealCLM ∘ K := by
    funext y
    exact hF y
  refine ⟨ψ, hc, ?_⟩
  intro x
  have hd : HasFDerivAt K (fderiv ℝ K x) x :=
    (hs.differentiable one_ne_zero x).hasFDerivAt
  have hg := probe_gradient θ hθ v x
  rw [he, (Complex.ofRealCLM.hasFDerivAt.comp x hd).fderiv] at hg
  change (fderiv ℝ K x v : ℂ) = _ at hg
  change (𝓕 ψ) x = (fderiv ℝ K x v : ℂ)
  rw [hg, SchwartzMap.fourier_coe ψ, Real.fourier_eq', probeMoment,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  simp only [smul_eq_mul, hψ, waveFactor]
  ring

end BallRigidity

end

end
