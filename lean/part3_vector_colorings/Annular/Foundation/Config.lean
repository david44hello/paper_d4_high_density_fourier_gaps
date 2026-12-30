-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Defs

public import Annular.Foundation.Lattice
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Fourier gaps and Gaussian energy in four dimensions
Version 1.00. Local finiteness, multiplicities, density, the gap and the two comparison classes.
-/

@[expose] public section
noncomputable section

namespace FourierGaps

open D4GaussianOptimality Real Filter MeasureTheory FourierTransform
open scoped InnerProductSpace Matrix SchwartzMap Topology ENNReal Classical

namespace Config

@[simp] theorem mem_window {X : Config} {r : ℝ} {i : X.Site} :
    i ∈ X.window r ↔ ‖X.pos i‖ < r := Set.Finite.mem_toFinset _

def Displaced (X Y : Config) (ε : ℝ) : Prop :=
  ∃ e : X.Site ≃ Y.Site, ∀ i, dist (X.pos i) (Y.pos (e i)) ≤ ε

/-- Vague convergence of the counting measures, tested on real continuous functions. -/
def Vague (X : ℕ → Config) (Y : Config) : Prop :=
  ∀ f : E4 → ℝ, Continuous f → HasCompactSupport f →
    Tendsto (fun n => ∑' i : (X n).Site, f ((X n).pos i)) atTop
      (𝓝 (∑' i : Y.Site, f (Y.pos i)))

end Config

end FourierGaps
