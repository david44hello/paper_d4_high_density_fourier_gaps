-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.KernelData

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

/-- The reciprocal lattice is used only through its integral characters. -/
def Dual (v : E4) : Prop := ∀ x : D4, ∃ n : ℤ, ⟪v,x.val⟫_ℝ = n

def reciprocal (v : E4) : Prop :=
  (∀ i, ∃ n : ℤ, v i = (n : ℝ)) ∨ (∀ i, ∃ n : ℤ, v i = (n : ℝ) + 1/2)

def dirs (y : E4) : Set E4 :=
  {v | frequency v ∧ ⟪y,v⟫_ℝ < -(37/100)*‖y‖}

/-- A smooth frequency profile with all lattice samples except zero killed. -/
def CardinalCut (χ : Probe4) : Prop :=
  HasCompactSupport χ ∧ tsupport χ ⊆ Metric.closedBall (0:E4) (73/100) ∧
  (∀ᶠ x in 𝓝 (0:E4), χ x = 2) ∧ ∀ x : D4, (𝓕 χ) x.val = if x.val = 0 then 1 else 0

def Band (a : ℝ) (θ : Probe4) : Prop :=
  HasCompactSupport θ ∧ ∀ x ∈ tsupport θ, a ≤ ‖x‖ ∧ ‖x‖ ≤ 73/100

def InBand (a : ℝ) (v : E4) (θ : Probe4) : Prop :=
  frequency v ∧ Band a θ ∧ ∀ x ∈ tsupport θ, v ∈ dirs x

def scaledDiff (θ : Probe4) (S : ℝ) (r x : E4) : ℂ :=
  ((S^4 : ℝ)⁻¹ : ℂ) * ((𝓕 θ) (S⁻¹ • (x-r)) - (𝓕 θ) (S⁻¹ • x))

end BallRigidity
