-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.ImproveFit
public import BallRigidity.SampleTelescope
public import BallRigidity.RecoverSquared
public import BallRigidity.RecoverWindow

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

theorem squared_control : SquaredControl := by
  obtain ⟨φ,hp,h⟩ := Sample.recovery_exists
  exact recover_squared hp (recover_window h)

theorem improves_standard : ImprovesStandard := improves_of_squared squared_control

theorem half_from_fixed (hk : DLMK_Kissing24) (ha : FixedRigidity) :
    ∃ e : ℝ, 0 < e ∧ HalfSpace e :=
  half_from_standard hk improves_standard ha

end BallRigidity
