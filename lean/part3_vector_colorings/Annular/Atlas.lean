-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Defs

public import Annular.Charts

/-!
# Retained and discarded pairs in the companion chart construction
Version 1.00. G §§3.1–3.3 provides the local coordinates, the displacement
and reflection estimates, and the decomposition into retained and discarded pairs.
The data used here are displacement measures with moment and metric bounds. The row identity is tested against radial functions.
-/

@[expose] public section
noncomputable section
namespace Annular
open FourierGaps D4GaussianOptimality MeasureTheory
open scoped ENNReal SchwartzMap

def scalarLaw (μ : D4Nonzero → Measure V) (v : D4Nonzero) : Measure ℝ :=
  (μ v).map (squaredError v.val)

/-- The radial energy difference is a sum of label integrals
plus the difference of the two remainder integrals. Radial testing removes the choice of local frame. -/
structure MatchingRows {X : Config} (P : Presentation X) (θ A : ℝ)
    (μ : D4Nonzero → Measure V) (left right : Measure V) : Prop where
  physical : Missed (P.badMass θ) A left
  reference : Missed (P.badMass θ) A right
  matching : ∀ f : 𝓢(V, ℂ), Radial f →
    energyDifference P f =
      (∑' v : D4Nonzero, ∫ u, ((f (v.val + u)).re - (f v.val).re) ∂μ v) +
      (∫ x, (f x).re ∂left) - ∫ x, (f x).re ∂right

/-- Joint version of the geometric data for one matching tolerance. -/
def Atlas (θ : ℝ) : Prop :=
  ∃ (A : ℝ) (k : ℕ), 0 < A ∧ ∀ (X : Config) (P : Presentation X), X.HalfDensity →
    ∃ (μ : D4Nonzero → Measure V) (z₀ : ℝ) (left right : Measure V),
      Coordinates P θ A k μ z₀ ∧ MatchingRows P θ A μ left right

end Annular
