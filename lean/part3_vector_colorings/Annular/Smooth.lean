-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Annular.Jets
public import Annular.Window

/-! # The three cutoff functions used in the pressure correction -/
@[expose] public section
noncomputable section
namespace Annular
open scoped ContDiff Topology SchwartzMap

structure SmoothCuts {g : Profiles} {r : ℝ} (u : Cutoffs g r) : Prop where
  positive : 0 < r
  below : r < 1
  center : ContDiff ℝ ∞ u.χ
  tail : ContDiff ℝ ∞ u.far
  zero : ContDiff ℝ ∞ u.origin
  center_zero : ∀ t, t ≤ 1/2 → u.χ t = 0
  plateau : ∀ᶠ t in 𝓝 (1 : ℝ), u.χ t = 1

def SmoothChoice (g : Profiles) : Prop :=
  ∀ s : ℝ, s < 1 → ∃ r : ℝ, s < r ∧ ∃ u : Cutoffs g r, SmoothCuts u

def SchwartzBound (family : ℝ → 𝓢(V, ℂ)) : Prop :=
  ∀ k n : ℕ, ∃ C : ℝ, ∀ T : ℝ, 1 ≤ T → ∀ x : V,
    (1 + ‖x‖)^k * ‖iteratedFDeriv ℝ n (family T) x‖ ≤ C

end Annular
