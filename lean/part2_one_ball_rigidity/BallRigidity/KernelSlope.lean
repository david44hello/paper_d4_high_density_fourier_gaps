-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.KernelData

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace LineDeriv

theorem probe_gradient (θ : Probe4) (hθ : HasCompactSupport θ) (v x : E4) :
    fderiv ℝ (fun y : E4 => (𝓕 θ) y) x v =
      -(2 * Real.pi * Complex.I) * probeMoment v θ x := by
  let m : Fin 1 → E4 := fun _ => v
  have hd : (∂^{m} (𝓕 θ)) x =
      fderiv ℝ (fun y : E4 => (𝓕 θ) y) x v := by
    simp only [SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv,
      iteratedFDeriv_one_apply, m]
  rw [LineDeriv.iteratedLineDerivOp_succ_left] at hd
  change (∂_{v} (𝓕 θ)) x = _ at hd
  have htg : Function.HasTemperateGrowth (fun k : E4 => ⟪k,v⟫_ℝ) :=
    Function.hasTemperateGrowth_inner_left v
  have hF (f : Probe4) :
      (𝓕 f) x = ∫ k : E4, waveFactor ⟪k,x⟫_ℝ * f k := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq']
    simp only [waveFactor, smul_eq_mul]
  rw [← hd, SchwartzMap.lineDerivOp_fourier_eq, hF, probeMoment,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  simp only [smul_apply, SchwartzMap.smulLeftCLM_apply_apply htg,
    smul_eq_mul, Complex.real_smul]
  ring

theorem probe_gradient_real (θ : Probe4) (hθ : HasCompactSupport θ)
    (hp : ∀ x, ‖(𝓕 θ) x‖ = ((𝓕 θ) x).re) (v x : E4) :
    (probeMoment v θ x).re = 0 ∧ 2*Real.pi*(probeMoment v θ x).im = grad θ x v := by
  have hF : (fun y : E4 => (𝓕 θ) y) = Complex.ofRealCLM ∘ kernel θ := by
    funext y
    apply Complex.ext
    · rfl
    · change ((𝓕 θ) y).im = 0
      have hs : ‖(𝓕 θ) y‖ ^ 2 = ((𝓕 θ) y).re ^ 2 := by
        rw [hp y]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hs
      apply sq_eq_zero_iff.mp
      linarith only [hs]
  have hk : ContDiff ℝ 1 (kernel θ) :=
    Complex.reCLM.contDiff.comp ((𝓕 θ).smooth 1)
  have hd : HasFDerivAt (kernel θ) (grad θ x) x :=
    (hk.differentiable one_ne_zero x).hasFDerivAt
  have he : (grad θ x v : ℂ) =
      -(((2 * Real.pi : ℝ) : ℂ) * Complex.I) * probeMoment v θ x := by
    have h := probe_gradient θ hθ v x
    rw [hF, (Complex.ofRealCLM.hasFDerivAt.comp x hd).fderiv] at h
    change (grad θ x v : ℂ) = _ at h
    simpa [Complex.ofReal_mul] using h
  have hr := congrArg Complex.re he
  have hi := congrArg Complex.im he
  simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] at hr hi
  have hz : 2 * Real.pi * (probeMoment v θ x).re = 0 := by
    linarith only [hi]
  constructor
  · exact (mul_eq_zero.mp hz).resolve_left (by positivity)
  · linarith only [hr]

end BallRigidity

end

end
