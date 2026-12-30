-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Spread

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

/-- Dyadic scales with enough integer powers between the scales used
for local matching, smoothing and the terminal estimate. -/
def spatial (k : ℕ) : ℝ := (2:ℝ)^(16*k)

def tolerance (k : ℕ) : ℝ := ((2:ℝ)^(4*k))⁻¹

/-- Uniform improvement on a smaller ball. Neighbors are measured
in the full configuration. -/
def Improves : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ᶠ k : ℕ in atTop,
    ∀ (X : Config) (x : E4) (g : E4 ≃ᵢ E4),
    X.UnitGap → Window X 1 (spatial k) x → Fits X g x (spatial k) (tolerance k) →
    ∃ h, Fits X h x (spatial k / 8) (B / (2:ℝ)^(5*k))

def DeepMatch (X : Config) (n : E4) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ᶠ k : ℕ in atTop,
    MatchesFrom X n (A * spatial k) (spatial k) (tolerance k)

def Aligned (X : Config) (n : E4) (g : E4 ≃ᵢ E4) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ᶠ k : ℕ in atTop,
    ∀ x : E4, A * spatial k ≤ ⟪x,n⟫_ℝ → Fits X g x (spatial k / 8) (A * tolerance k)

end BallRigidity
