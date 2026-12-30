-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Reconstruct
public import BallRigidity.Joint

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

/-!
# Main statements

The local theorem is sharp_local in Reconstruct. These implications separate
the applications from the half-space theorem proved in FixedProof.
-/

/-- All six statements with the finite-scale edge estimate replacing the
sequential limit assumption. The half-space step is unchanged. -/
theorem joint_from_edge (hk : DLMK_Kissing24) (h : EdgeRecovery)
    (hhalf : ∃ e : ℝ, 0 < e ∧ HalfSpace e) :
    ∃ e r : ℝ, 0 < e ∧ e ≤ 1 ∧ 0 < r ∧ LocalLaw e ∧ OneBall e r ∧ RecurringLaw e r ∧
      (GoelComparison → ∃ b R : ℝ, 0 < b ∧ b < 1 ∧ 0 < R ∧ SeparationLaw b R ∧
        ExponentialLaw e r b R ∧ NearLaw e r b R) :=
  joint_reduction hk (ratio_from_edge hk h) hhalf

theorem joint_from_halfspace (hk : DLMK_Kissing24)
    (hhalf : ∃ e : ℝ, 0 < e ∧ HalfSpace e) :
    ∃ e r : ℝ, 0 < e ∧ e ≤ 1 ∧ 0 < r ∧ LocalLaw e ∧ OneBall e r ∧ RecurringLaw e r ∧
      (GoelComparison → ∃ b R : ℝ, 0 < b ∧ b < 1 ∧ 0 < R ∧ SeparationLaw b R ∧
        ExponentialLaw e r b R ∧ NearLaw e r b R) :=
  joint_reduction hk (sharp_ratio hk) hhalf

end BallRigidity
