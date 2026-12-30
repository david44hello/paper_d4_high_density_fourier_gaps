-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Annular.Packing

/-! # Data for a sequence of periodic approximations -/
@[expose] public section
noncomputable section
namespace Annular.Grid
open Filter FourierGaps MeasureTheory
open scoped Classical Topology ENNReal

structure Plan (X : Config) (σ : Measure V) where
  r : ℕ → ℝ
  R : ℕ → ℕ
  L : ℕ → ℕ
  s : ℕ → ℕ
  S : ℕ → Finset Label
  b : ℕ → ℝ
  d : ℕ → ℝ
  nonempty : ∀ j, (X.window (r j)).Nonempty
  length : ∀ j, 0 < L j
  pad : ∀ j, 0 < b j
  lower : ∀ j, 1/2 ≤ d j
  width : ∀ j, 2 ≤ d j * b j
  covers : ∀ j, ∀ i ∈ X.window (r j), label (L j) (s j) (X.pos i) ∈ S j
  density : ∀ j, (d j)^4 * ((S j).card * ((L j : ℝ) + b j)^4) =
      2 * ((X.window (r j)).card : ℝ)
  dil : Tendsto d atTop (𝓝 1)
  thick : Tendsto b atTop atTop
  cutoff : Tendsto R atTop atTop
  lost : Tendsto (fun j => loss X (r j) (R j) (L j) (s j)) atTop (𝓝 0)
  bounded : ∃ C : ℝ, ∀ j y, framePairs X (r j) (Metric.ball y 1) ≤ ENNReal.ofReal C
  vague : VagueLimit (fun j => framePairs X (r j)) σ

def Planning : Prop :=
  ∀ (X : Config) (a : ℝ), 0 < a → X.HalfDensity → X.energy a ≠ ∞ →
    ∀ σ η, PairLimit X a σ η → Nonempty (Plan X σ)

end Annular.Grid
