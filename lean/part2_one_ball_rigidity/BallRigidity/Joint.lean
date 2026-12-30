-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Main
public import BallRigidity.ScaleBridge
public import BallRigidity.KissingBridge

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

/-- Joint statement from two explicit analytic premises of the present
paper, with the published inputs in unit-sphere and density-1/8 coordinates.
The steep comparison is used only from Part IV onwards. -/
theorem joint_reduction (hk : DLMK_Kissing24) (h : RatioBound)
    (hhalf : ∃ e : ℝ, 0 < e ∧ HalfSpace e) :
    ∃ e r : ℝ, 0 < e ∧ e ≤ 1 ∧ 0 < r ∧ LocalLaw e ∧ OneBall e r ∧ RecurringLaw e r ∧
      (GoelComparison → ∃ b R : ℝ, 0 < b ∧ b < 1 ∧ 0 < R ∧ SeparationLaw b R ∧
        ExponentialLaw e r b R ∧ NearLaw e r b R) := by
  obtain ⟨e, r, he, he1, hr, hl, hb, hs, hf⟩ :=
    from_analytic_steps (kissing_from_unit hk) h hhalf
  exact ⟨e, r, he, he1, hr, hl, hb, hs, fun hG => hf (steep_rescale hG)⟩

end BallRigidity
