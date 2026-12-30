-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Ramp

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace

theorem ramp_identity (A β : ℝ) (v : E4) (g : 𝓢(ℝ, ℂ)) (θ ψ : 𝓢(E4, ℂ))
    (hc : HasCompactSupport θ)
    (he : ∀ k : E4, ψ (v+k) = (((A-β-⟪k,v⟫_ℝ : ℝ) : ℂ) - g (β+⟪k,v⟫_ℝ)) * θ k)
    (x : E4) :
    (𝓕 ψ) x = waveFactor ⟪v,x⟫_ℝ *
      (((A-β : ℝ) : ℂ) * (𝓕 θ) x - probeMoment v θ x - filtered v β g θ x) := by
  have hF (f : 𝓢(E4, ℂ)) :
      (𝓕 f) x = ∫ k : E4, waveFactor ⟪k,x⟫_ℝ * f k := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq']
    simp only [waveFactor, smul_eq_mul]
  have hphase (k : E4) :
      waveFactor ⟪v+k,x⟫_ℝ =
        waveFactor ⟪v,x⟫_ℝ * waveFactor ⟪k,x⟫_ℝ := by
    unfold waveFactor
    rw [inner_add_left, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]
  have hi (m : E4 → ℂ) (hm : Continuous m) :
      Integrable (fun k : E4 => m k * θ k) := by
    have hk : HasCompactSupport (m * (θ : E4 → ℂ)) := hc.mul_left
    exact (hm.mul θ.continuous).integrable_of_hasCompactSupport hk
  have hw : Continuous (fun k : E4 => waveFactor ⟪k,x⟫_ℝ) := by
    unfold waveFactor
    fun_prop
  have hv : Continuous (fun k : E4 => (⟪k,v⟫_ℝ : ℂ)) := by
    fun_prop
  have hg : Continuous (fun k : E4 => g (β + ⟪k,v⟫_ℝ)) :=
    g.continuous.comp (show Continuous (fun k : E4 => β + ⟪k,v⟫_ℝ) by fun_prop)
  have hA := (hi _ hw).const_mul ((A - β : ℝ) : ℂ)
  have hm := hi _ (hw.mul hv)
  have hf := hi _ (hw.mul hg)
  simp only [Pi.mul_apply] at hm hf
  have hd : Integrable (fun k : E4 =>
      ((A - β : ℝ) : ℂ) * (waveFactor ⟪k,x⟫_ℝ * θ k) -
        waveFactor ⟪k,x⟫_ℝ * (⟪k,v⟫_ℝ : ℂ) * θ k) :=
    hA.sub hm
  have hshift := integral_add_left_eq_self (μ := (volume : Measure E4))
    (fun k : E4 => waveFactor ⟪k,x⟫_ℝ * ψ k) v
  rw [hF ψ, hF θ, ← hshift, probeMoment, filtered,
    ← integral_const_mul ((A - β : ℝ) : ℂ),
    ← integral_sub hA hm, ← integral_sub hd hf, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  dsimp only
  rw [hphase k, he k]
  simp only [Complex.ofReal_sub]
  ring

end BallRigidity

end

end
