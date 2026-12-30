-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Definitions

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

/-- The change of units used with GoelComparison. -/
def scaled (X : Config) : Config where
  Site := X.Site
  pos i := √2 • X.pos i
  finite r := by
    refine (X.finite (r/√2)).subset ?_
    intro i hi
    change ‖√2 • X.pos i‖ < r at hi
    rw [norm_smul, Real.norm_of_nonneg (by positivity)] at hi
    exact (lt_div_iff₀' (by positivity)).mpr hi

theorem scaled_window (X : Config) (r : ℝ) :
    ((scaled X).window r : Finset X.Site) = X.window (r/√2) := by
  refine Finset.ext (fun i => (Config.mem_window (X := scaled X) (i := i)).trans ?_)
  refine Iff.trans ?_ (Config.mem_window (X := X) (i := i)).symm
  change ‖√2 • X.pos i‖ < r ↔ ‖X.pos i‖ < r/√2
  rw [norm_smul, Real.norm_of_nonneg (by positivity), lt_div_iff₀' (by positivity)]

end BallRigidity
