-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Exact
public import BallRigidity.Consequences

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

/-- Theorems 1 to 3. The same radius works for all fixed recurrence lengths. -/
theorem recurring_balls (hk : DLMK_Kissing24) :
    ∃ e r : ℝ, 0 < e ∧ e ≤ 1 ∧ 0 < r ∧ LocalLaw e ∧ OneBall e r ∧ RecurringLaw e r := by
  obtain ⟨e,r,he,he1,hr,hl,hb⟩ := one_regular_ball hk
  exact ⟨e,r,he,he1,hr,hl,hb,recurring_of_one_ball he he1 hb⟩

/-- The four theorems, Corollary 4, and the single-window near-unit result.
The first three conclusions precede the steep Gaussian hypothesis.
The constants in the near-unit and exponential results are shared. -/
theorem all_results (hk : DLMK_Kissing24) :
    ∃ e r : ℝ, 0 < e ∧ e ≤ 1 ∧ 0 < r ∧ LocalLaw e ∧ OneBall e r ∧ RecurringLaw e r ∧
      (GoelComparison → ∃ b R : ℝ, 0 < b ∧ b < 1 ∧ 0 < R ∧ SeparationLaw b R ∧
        ExponentialLaw e r b R ∧ NearLaw e r b R) :=
  joint_from_halfspace hk (half_space hk)

end BallRigidity
