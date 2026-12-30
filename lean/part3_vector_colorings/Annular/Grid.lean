-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Annular.PairLimits

/-!
# Cutting a finite ball into shifted boxes
Version 1.00. A single common integer shift suffices for the four coordinates.
-/

@[expose] public section
noncomputable section
namespace Annular.Grid

open FourierGaps MeasureTheory
open scoped Classical

abbrev Label := Fin 4 → ℤ

def label (L s : ℕ) (x : V) : Label := fun i => ⌊(x i + s) / L⌋

def piece (L s : ℕ) (x : V) : V :=
  WithLp.toLp 2 fun i => x i + (s : ℝ) - (L : ℝ) * (label L s x i : ℝ)

def loss (X : Config) (r : ℝ) (R L s : ℕ) : ℝ :=
  ((X.window r).card : ℝ)⁻¹ * ∑ i ∈ X.window r, ∑ j ∈ X.window r,
    if ‖X.pos j - X.pos i‖ < R ∧ label L s (X.pos j) ≠ label L s (X.pos i)
    then (1 : ℝ) else 0

def ShiftBound : Prop :=
  ∀ (X : Config) (r : ℝ) (R L : ℕ), 0 < R → R ≤ L →
    ∃ s : ℕ, s < L ∧ loss X r R L s ≤
      (4 * R / (L : ℝ)) * (framePairs X r).real (Metric.ball 0 R)

def BoxCount : Prop :=
  ∀ (r : ℝ) (L s : ℕ), 0 < r → 0 < L →
    ∃ S : Finset Label,
      (∀ x : V, ‖x‖ < r → label L s x ∈ S) ∧
      volume.real (Metric.ball (0 : V) r) ≤ S.card * (L : ℝ)^4 ∧
      S.card * (L : ℝ)^4 ≤ volume.real (Metric.ball (0 : V) (r + 2 * L))

end Annular.Grid
