-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.TimeData

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ContDiff

theorem lineWave_deriv (f g : Probe1) (t : ℝ)
    (he : ∀ x : ℝ, g x = ((x-t:ℝ):ℂ) * f x) (s : ℝ) :
    HasDerivAt (lineWave f t) (-lineFreq * lineWave g t s) s := by
  have hxf : Integrable (fun x : ℝ => x • f x) := by
    have hc : Continuous (fun x : ℝ => x • f x) :=
      continuous_id.smul f.continuous
    refine (SchwartzMap.integrable_pow_mul volume f 1).mono'
      hc.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    simp [norm_smul, mul_comm]
  let m : ℝ → ℂ := fun x => (-2 * π * Complex.I * x) • f x
  have hd : HasDerivAt (fun u : ℝ => (𝓕 f) (-u)) (-(𝓕 m) (-s)) s := by
    have h := Real.hasDerivAt_fourier (f := (f : ℝ → ℂ))
      (f.integrable (μ := volume)) hxf (-s)
    simpa [SchwartzMap.fourier_coe f, Function.comp_def, m, neg_one_smul] using
      h.scomp s (hasDerivAt_neg s)
  have hm : (𝓕 m) (-s) =
      lineFreq * ((𝓕 g) (-s) + (t : ℂ) * (𝓕 f) (-s)) := by
    let K : ℝ → ℂ := fun x => waveFactor ⟪x, -s⟫_ℝ
    have hK : Continuous K := by
      unfold K waveFactor
      fun_prop
    have hi (p : Probe1) : Integrable (fun x : ℝ => K x * p x) := by
      refine (p.integrable (μ := volume)).norm.mono'
        (hK.mul p.continuous).aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)
      simp only [K, norm_mul, waveFactor_norm, one_mul, le_refl]
    have hrepr (p : ℝ → ℂ) :
        (𝓕 p) (-s) = ∫ x : ℝ, K x * p x := by
      rw [Real.fourier_eq']
      simp only [K, waveFactor, smul_eq_mul]
    rw [SchwartzMap.fourier_coe g, SchwartzMap.fourier_coe f,
      hrepr m, hrepr g, hrepr f, ← integral_const_mul (t : ℂ),
      ← integral_add (hi g) ((hi f).const_mul (t : ℂ)),
      ← integral_const_mul lineFreq]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [m, smul_eq_mul, he, lineFreq]
    push_cast
    ring
  have hp : HasDerivAt (fun u : ℝ => waveFactor (u * t))
      (waveFactor (s * t) * (lineFreq * (t : ℂ))) s := by
    have h : HasDerivAt (fun u : ℝ => -2 * π * (u * t))
        (-2 * π * t) s := by
      simpa only [one_mul] using
        ((hasDerivAt_id' s).mul_const t).const_mul (-2 * π)
    refine (h.ofReal_comp.mul_const Complex.I).cexp.congr_deriv ?_
    unfold waveFactor lineFreq
    push_cast
    ring
  refine (hd.fun_mul hp).congr_deriv ?_
  rw [hm, lineWave]
  ring

theorem lineWave_zero (g : Probe1) (t : ℝ) :
    lineWave g t 0 = ∫ x, g x := by
  rw [lineWave, neg_zero, SchwartzMap.fourier_coe g, Real.fourier_eq']
  simp [waveFactor]

end BallRigidity

end

end
