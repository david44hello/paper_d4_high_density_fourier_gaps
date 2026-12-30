-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Bands
public import FourierGaps.Reference

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

def dualPt (v : D4) : E4 :=
  (1 / Real.sqrt 2 : ℝ) • Q0Mat.toEuclideanLin v.val

def shiftedSum (b : E4 → ℝ) (x : E4) : ℝ := ∑' v : D4, b (x - dualPt v)

def phaseSum (u : D4 → ℂ) (q : E4) : ℂ :=
  ∑' x : D4, Complex.exp (2 * Real.pi * Complex.I * (⟪q,x.val⟫_ℝ : ℂ)) * u x

end BallRigidity
