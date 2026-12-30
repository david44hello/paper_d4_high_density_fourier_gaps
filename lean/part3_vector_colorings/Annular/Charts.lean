-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Defs
public import Annular.Smooth
public import Annular.Gaussian
public import Annular.SumSchwartz

/-!
# The retained charts and the dilation coefficient
Version 1.00. For each nonzero label the scalar measure
models a distribution of squared-length errors. Its total
mass is at most one. The zero label is omitted.
-/

@[expose] public section
noncomputable section
namespace Annular
open MeasureTheory Real FourierGaps D4GaussianOptimality FourierTransform
open scoped Classical SchwartzMap ENNReal

def Radial (f : 𝓢(V, ℂ)) : Prop := ∀ x y : V, ‖x‖ = ‖y‖ → f x = f y

def dilationTerm (f : 𝓢(V, ℂ)) (v : V) : ℝ := (fderiv ℝ f v v).re

def pressure (f : 𝓢(V, ℂ)) : ℝ := ∑' v : D4, dilationTerm f v.val

def shellChange (f : 𝓢(V, ℂ)) (v : V) (z : ℝ) : ℝ :=
  (f (√(1 + z / ‖v‖ ^ 2) • v)).re - (f v).re

/-- Scalar moment and support bounds derived from G (5) and (8). The real coefficient z₀ is common to all labels.
The last bound is the discarded-row estimate following G (9). -/
structure ChartData {X : Config} (P : Presentation X) (θ A : ℝ) (N : ℕ)
    (ν : D4Nonzero → Measure ℝ) (z₀ : ℝ) : Prop where
  mass : ∀ v, ν v Set.univ ≤ 1
  metric : ∀ v, ∀ᵐ z ∂ν v, |z| ≤ 3 / 4 * ‖v.val‖ ^ 2
  square : ∀ v, (∫ z, z ^ 2 ∂ν v) ≤ A * (1 + ‖v.val‖) ^ N * P.strain θ
  first : ∀ v, |(∫ z, z ∂ν v) - ‖v.val‖ ^ 2 / 2 * z₀| ≤
    A * (1 + ‖v.val‖) ^ N * (P.strain θ + P.badMass θ)
  tail : ∀ (f : 𝓢(V, ℂ)) (M : ℝ), Radial f → 0 ≤ M →
    (∀ x, (1 + ‖x‖) ^ N * ‖f x‖ ≤ M) →
    |energyDifference P f - ∑' v : D4Nonzero, ∫ z, shellChange f v.val z ∂ν v| ≤
      A * M * P.badMass θ

def ChartBounds (θ : ℝ) : Prop :=
  ∃ (A : ℝ) (N : ℕ), 0 < A ∧ ∀ (X : Config) (P : Presentation X), X.HalfDensity →
    ∃ (ν : D4Nonzero → Measure ℝ) (z₀ : ℝ), ChartData P θ A N ν z₀

/-- Coefficients for one common matching tolerance, as used throughout G §3. -/
def CompanionG : Prop := ∃ θ : ℝ, 0 < θ ∧ SignedBound θ ∧ ChartBounds θ

end Annular
