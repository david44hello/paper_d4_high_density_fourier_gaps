-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Defs

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic

/-!
# Vector colorings and finite Gram tests
Version 1.10. Occurrences of the shift or its negative both impose the edge condition.
-/

@[expose] public section
noncomputable section

namespace Annular
open MeasureTheory Filter
open scoped Classical InnerProductSpace Topology

/-- An interpolation target on a finite set of frequencies. -/
def Interpolation : Prop :=
  ∀ (A B : Finset V), B.Nonempty → ∀ M : Matrix B B ℝ, Feasible M →
    ∃ h : V → ℝ, Admissible h ∧
      ∀ x ∈ A, h x = (1 - overlap B x) / 4 + contribution M x

/-- The finite overlap estimate used to exhaust a countable group. -/
def Boxes : Prop :=
  ∀ (A : Finset V) (ε : ℝ), 0 < ε →
    ∃ B : Finset V, B.Nonempty ∧ (↑B : Set V) ⊆ AddSubgroup.closure (↑A : Set V) ∧
      ∀ x ∈ A, 1 - ε ≤ overlap B x

end Annular
