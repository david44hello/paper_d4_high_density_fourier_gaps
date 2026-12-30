-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Lift

/-!
# Analytic inputs for the vertical Fourier identities
-/

@[expose] public section
noncomputable section

namespace Annular.Vertical
open FourierTransform
open scoped SchwartzMap

/-- The two direct lattice sums are Schwartz functions of the horizontal variable. -/
def SchwartzSums (g : Profiles) : Prop :=
  ∃ a b : 𝓢(V, ℂ),
    (∀ x : V, a x = ((F g (‖x‖ ^ 2) + 3 * J g (‖x‖ ^ 2) : ℝ) : ℂ)) ∧
    (∀ x : V, b x = ((F g (‖x‖ ^ 2) - J g (‖x‖ ^ 2) : ℝ) : ℂ))

/-- The full transform evaluated by integrating first in the vertical variable. -/
def IteratedFourier (g : Profiles) : Prop :=
  ∀ x v : V, (𝓕 (fun ξ : V => (𝓕 (fun y : V =>
    (g.direct (‖ξ‖ ^ 2 + ‖y‖ ^ 2) : ℂ))) v)) x =
      (g.dual (‖x‖ ^ 2 + ‖v‖ ^ 2) : ℂ)

end Annular.Vertical
