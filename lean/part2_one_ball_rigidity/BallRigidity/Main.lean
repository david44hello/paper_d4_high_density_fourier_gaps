-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Applications
public import BallRigidity.Local
public import BallRigidity.HalfReduction
public import BallRigidity.ZeroChart
public import BallRigidity.StrainBound

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

/-- Joint dependence of the constants. The use of the steep comparison
starts in Part IV. The local estimate is supplied by sharp_ratio. -/
theorem from_analytic_steps (hk : Kissing) (h : RatioBound)
    (hhalf : ∃ e : ℝ, 0 < e ∧ HalfSpace e) :
    ∃ e r : ℝ, 0 < e ∧ e ≤ 1 ∧ 0 < r ∧ LocalLaw e ∧ OneBall e r ∧ RecurringLaw e r ∧
      (Steep → ∃ b R : ℝ, 0 < b ∧ b < 1 ∧ 0 < R ∧ SeparationLaw b R ∧
        ExponentialLaw e r b R ∧ NearLaw e r b R) := by
  obtain ⟨a, ha, ha1, hloc⟩ := local_of_ratio hk h
  obtain ⟨u, hu, hhs⟩ := hhalf
  let e := min a u
  have he : 0 < e := lt_min ha hu
  have he1 : e ≤ 1 := (min_le_left a u).trans ha1
  have hl := hloc e he (min_le_left _ _)
  have ht : HalfSpace e := fun X hb hg v hv hw =>
    hhs X hb hg v hv (fun i hi => (hw i hi).mono (min_le_right _ _))
  obtain ⟨r, hr, hb⟩ := one_ball_of_half he he1 hl.1 ht
  exact ⟨e, r, he, he1, hr, hl, hb, recurring_of_one_ball he he1 hb,
    consequences he he1 hr hl hb hk⟩

end BallRigidity
