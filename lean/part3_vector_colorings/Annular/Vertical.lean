-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.VerticalIntegrable
public import Annular.Iterated

/-!
# Vertical Fourier identities for the checkerboard lift

The two Schwartz tests are normalized so that their transforms recover the
dual profile summed over the checkerboard and over the remaining cosets.
-/

@[expose] public section
noncomputable section

namespace Annular

open FourierTransform MeasureTheory Real
open scoped SchwartzMap InnerProductSpace

variable {g : Profiles}

open Vertical

/-- The Fourier transform in the horizontal variable of the two direct tests.
The only input beyond a radial Schwartz pair is the Schwartz realization of
the direct sums. -/
theorem vertical_transform (hg : RadialPair g) (hs : SchwartzSums g) :
    ∃ a b : 𝓢(V, ℂ),
      (∀ x : V, a x = ((F g (‖x‖ ^ 2) + 3 * J g (‖x‖ ^ 2) : ℝ) : ℂ)) ∧
      (∀ x : V, b x = ((F g (‖x‖ ^ 2) - J g (‖x‖ ^ 2) : ℝ) : ℂ)) ∧
      (∀ x : V, (𝓕 a) x = 2 * (vertical g x : ℂ)) ∧
      (∀ x : V, (𝓕 b) x = (2 / 3 : ℂ) * (remaining g x : ℂ)) := by
  have hit := iterated_fourier hg
  exact vertical_transform_of_summable hg hs hit (summable_sections hg hit)

end Annular
