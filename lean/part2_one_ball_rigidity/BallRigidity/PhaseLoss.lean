-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Comb
public import BallRigidity.Interior

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

/-- Distance of a point to the checkerboard. -/
def latticeDist (x : E4) := Metric.infDist x D4

/-- Squared positional loss, with the orientation fixed, in a centered window. -/
def totalLoss (X : Config) (O : E4 ≃ₗᵢ[ℝ] E4) (a : E4) (R : ℝ) : ℝ :=
  ∑ i ∈ X.window R, latticeDist (O (X.pos i) - a)^2

def bestLoss (X : Config) (O : E4 ≃ₗᵢ[ℝ] E4) (R : ℝ) : ℝ :=
  sInf (Set.range (fun a : E4 => totalLoss X O a R))

/-- Growth on the dyadic scales beyond R. Squaring the loss comparison
keeps the half-integer 9/2 exact. -/
def GrowthScale (X : Config) (O : E4 ≃ₗᵢ[ℝ] E4) (R : ℝ) : Prop :=
  0 < R ∧ 0 < bestLoss X O R ∧
    ∀ n : ℕ, bestLoss X O ((2:ℝ)^n * R)^2 ≤ ((2:ℝ)^n)^9 * bestLoss X O R ^ 2

end BallRigidity
