-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.SmoothCount
public import BallRigidity.SmoothProbe
public import BallRigidity.SmoothSqueeze

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

/-- The normalization of the exact Fourier gap determines the density.
The smoothing identity counts occurrences with their multiplicities. -/
theorem gap_density {X : Config} (hu : X.UnitGap) : X.HalfDensity := by
  obtain ⟨F, hc, hi, hn, hm, hs⟩ := smooth_probe hu
  exact density_squeeze hi hn hm (smooth_count hc hi hn hs)

end BallRigidity
