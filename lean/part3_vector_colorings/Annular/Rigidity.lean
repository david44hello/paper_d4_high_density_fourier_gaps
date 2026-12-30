-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Annular.Exact
public import Annular.Vertical
public import Annular.Theta
public import Annular.SumSchwartz
public import Annular.ShellSigns
public import Annular.Jets

/-!
# The unit-gap assertion and the normalization of the lift
Version 1.00. Neither the values at shell radii nor the derivative at the first
shell are assumptions. Two applications of checkerboard summation suffice.
-/

@[expose] public section
noncomputable section
namespace Annular

variable {g : Profiles}

theorem radial_transform (hg : RadialPair g) : VerticalTransform g :=
  vertical_transform hg (schwartz_sums hg)

theorem shell_identities (hg : Magic g) : DilatedShellSums g := by
  intro s hs
  have h := hg.radial.dilate_pair hs
  exact SumSchwartz.shell_sums_of_identity h (radial_transform h).theta

theorem shell_zeros (hg : Magic g) : VanishesOnShells g :=
  (shell_identities hg).vanishesOnShells hg

theorem slope (hg : Magic g) : HasDerivAt g.direct (-(1 / 120 : ℝ)) 2 :=
  (shell_identities hg).hasDerivAt_direct_two hg

theorem normalization (hg : Magic g) : J g 1 = 0 ∧ HasDerivAt (J g) (-1 / 15) 1 :=
  ⟨J_one (shell_zeros hg), hasDerivAt_J_one hg (shell_zeros hg) (slope hg)⟩

theorem slice_identities (hg : Magic g) : SliceSummation g :=
  sliceSummation hg (radial_transform hg.radial) (summable_vertical hg.radial)

/-- Theorem 1, first assertion. The lower edge of the annulus is included. -/
theorem rigidity (hV : Viazovska) (hG : HermiteFour) (hH : OneBall) : Rigidity := by
  obtain ⟨g, hg⟩ := hV
  exact unit_rigidity hg (shell_zeros hg) (slice_identities hg) hG hH

end Annular
