-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Normalized
public import BallRigidity.Inward
public import BallRigidity.StrainBound

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

abbrev Tensor := Matrix (Fin 4) (Fin 4) ℝ

def quad (A : Tensor) (v : E4) : ℝ := ∑ i, ∑ j, v i * A i j * v j

def frequency (v : E4) : Prop := ‖v‖ = 1 ∧ ∀ x : D4, ∃ n : ℤ, ⟪v,x.val⟫_ℝ = n

def loss (X : Config) (v : E4) (θ : 𝓢(E4, ℂ)) : ℝ :=
  1/2 - (∑' i : X.Site, phase v (X.pos i) * (𝓕 θ) (X.pos i)).re

def moment (X : Config) (v : E4) (θ : 𝓢(E4, ℂ)) : ℝ :=
  -(∑' i : X.Site, phase v (X.pos i) * probeMoment v θ (X.pos i)).re

def ProbeAt (h : ℝ) (θ : 𝓢(E4, ℂ)) : Prop :=
  HasCompactSupport θ ∧ tsupport θ ⊆ Metric.closedBall (0:E4) h ∧
    θ 0 = 1 ∧ ∀ x, ‖(𝓕 θ) x‖ = ((𝓕 θ) x).re

def Normalized.u {e δ f : ℝ} {N : ℕ} (D : Normalized e δ f N) (x : D4) : E4 :=
  D.X.pos (D.label x) - x.val

/-- Errors in the trace, at the dual shell, and on the selected edge. -/
structure StrainEstimate {e δ f : ℝ} {N : ℕ} (D : Normalized e δ f N)
    (h b : ℝ) (θ : 𝓢(E4, ℂ)) (A : Tensor) : Prop where
  symm : A.IsSymm
  trace : |A.trace| ≤ b
  phaseLoss : ∀ v : E4, frequency v → 20*h*loss D.X v θ ≤ b
  direction : ∀ v : E4, frequency v → quad A v ≤ 2 * moment D.X v θ + b
  edge : |⟪D.u D.vertex, D.root.val⟫_ℝ - quad A D.root.val| ≤ b
  square : ‖D.u D.vertex‖^2 ≤ b

end BallRigidity
