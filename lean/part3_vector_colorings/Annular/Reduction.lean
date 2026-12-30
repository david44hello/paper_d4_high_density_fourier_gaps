-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Planning
public import Annular.PackCells
public import Annular.Periodization
public import Annular.Rigidity
public import Annular.Charts
public import Annular.Cutoff
public import Annular.Detection
public import Annular.Examples

/-!
# Reduction of the quantitative estimates to the corrected test
Version 1.00. The approximating periods restore density exactly and the same
constants enter the inequality for arbitrary minimizing pair limits.
-/
@[expose] public section
noncomputable section
namespace Annular

theorem physical_approximation : PhysicalApproximation :=
  Grid.approximate (Grid.planning Grid.box_count Grid.shift_bound) Grid.pack

theorem periodization {g : Profiles} (hg : Magic g) : Periodization g :=
  periodize_of_physical hg physical_approximation

theorem comparison_given_test {g : Profiles} (hg : Magic g) (hG : HermiteFour)
    {θ : ℝ} (ht : 0 < θ) (hs : SignedBound θ) (hk : TestEstimate g θ) :
    Quantitative ∧ HighDensity ∧ PairCriterion :=
  quantitative hg (shell_zeros hg) (profile_continuity hg.radial) (slice_identities hg)
    reference_modes gaussian_formula ht hs (detection hg hG ht) hk physical_approximation

end Annular
