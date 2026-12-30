-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Annular.ShellSignsDefs

/-! # Radial Schwartz pairs and the squared-length convention -/
@[expose] public section
noncomputable section
namespace Annular
open FourierTransform
open scoped SchwartzMap

structure RadialPair (g : Profiles) : Prop where
  schwartz : ∃ f : 𝓢(W, ℂ), (∀ x, f x = (g.direct (‖x‖ ^ 2) : ℂ)) ∧
    (∀ x, (𝓕 f) x = (g.dual (‖x‖ ^ 2) : ℂ))

theorem Magic.radial {g : Profiles} (hg : Magic g) : RadialPair g := ⟨hg.schwartz⟩

end Annular
