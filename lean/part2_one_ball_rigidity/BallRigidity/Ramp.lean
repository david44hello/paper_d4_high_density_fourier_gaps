-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Definitions

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

/-- Real phase in cycles with negative Fourier exponent. -/
def waveFactor (s : ℝ) : ℂ := Complex.exp (((-2 * π * s : ℝ) : ℂ) * Complex.I)

theorem waveFactor_norm (s : ℝ) : ‖waveFactor s‖ = 1 := Complex.norm_exp_ofReal_mul_I _

/-- A smooth positive definite cutoff that agrees with an affine function
on the prescribed interval of positive frequencies. -/
def Ramp (h : ℝ) (A : ℝ) (g : 𝓢(ℝ, ℂ)) : Prop :=
  0 ≤ A ∧ A ≤ 10*h ∧
  (∀ t, ‖(𝓕 g) t‖ = ((𝓕 g) t).re) ∧
  (∫ t : ℝ, ‖(𝓕 g) t‖) ≤ A ∧
  (∀ z : ℝ, h^2/4 ≤ z → z ≤ 3*h → g z = ((A - z : ℝ) : ℂ))

def probeMoment (v : E4) (θ : 𝓢(E4, ℂ)) (x : E4) : ℂ :=
  ∫ k : E4, waveFactor ⟪k,x⟫_ℝ * (⟪k,v⟫_ℝ : ℂ) * θ k

def filtered (v : E4) (β : ℝ) (g : 𝓢(ℝ, ℂ)) (θ : 𝓢(E4, ℂ)) (x : E4) : ℂ :=
  ∫ k : E4, waveFactor ⟪k,x⟫_ℝ * g (β + ⟪k,v⟫_ℝ) * θ k

end BallRigidity
