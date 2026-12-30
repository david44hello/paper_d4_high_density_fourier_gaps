-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.SteepRigidity
public import BallRigidity.GapDensity
public import BallRigidity.Separation
public import BallRigidity.Exponential

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

/-- The last three assertions for the same constants as Parts I–III. -/
theorem consequences {e r : ℝ} (he : 0 < e) (he1 : e ≤ 1) (hr : 0 < r)
    (hl : LocalLaw e) (hball : OneBall e r) (hk : Kissing) (hm : Steep) :
    ∃ b R : ℝ, 0 < b ∧ b < 1 ∧ 0 < R ∧ SeparationLaw b R ∧
      ExponentialLaw e r b R ∧ NearLaw e r b R := by
  obtain ⟨b, R, hb, hb1, hR, hs⟩ := separation_of_global he hl hball
    (fun _ ht hu => exact_separated he hball hk hm ht hu (gap_density hu))
  exact ⟨b, R, hb, hb1, hR, hs, exponential_of_rigidity he he1 hr hb hR hball hs.1,
    near_of_one_ball he he1 hr hb hl hball hs.1⟩

end BallRigidity
