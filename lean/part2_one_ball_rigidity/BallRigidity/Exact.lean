-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.FixedProof
public import BallRigidity.HalfReduction

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

/-- Theorems 1 and 2 with a common threshold. This proof does not
use the Gaussian energy comparison or its reduction to gap limits. -/
theorem one_regular_ball (hk : DLMK_Kissing24) :
    ∃ e r : ℝ, 0 < e ∧ e ≤ 1 ∧ 0 < r ∧ LocalLaw e ∧ OneBall e r := by
  obtain ⟨a, ha, ha1, hloc⟩ := local_of_ratio (kissing_from_unit hk) (sharp_ratio hk)
  obtain ⟨u, hu, hhs⟩ := half_space hk
  let e := min a u
  have he : 0 < e := lt_min ha hu
  have he1 : e ≤ 1 := (min_le_left a u).trans ha1
  have hl := hloc e he (min_le_left _ _)
  have ht : HalfSpace e := fun X hb hg v hv hw =>
    hhs X hb hg v hv (fun i hi => (hw i hi).mono (min_le_right _ _))
  obtain ⟨r, hr, hb⟩ := one_ball_of_half he he1 hl.1 ht
  exact ⟨e, r, he, he1, hr, hl, hb⟩

end BallRigidity
