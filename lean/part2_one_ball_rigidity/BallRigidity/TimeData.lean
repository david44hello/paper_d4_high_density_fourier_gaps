-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.FixedData

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

abbrev Probe1 := 𝓢(ℝ, ℂ)

def lineWave (g : Probe1) (t s : ℝ) : ℂ := (𝓕 g) (-s) * waveFactor (s*t)

def lineFreq : ℂ := -2 * (Real.pi : ℂ) * Complex.I

def momentWave (g : Probe1) (t : ℝ) (m : ℕ) (s : ℝ) : ℂ :=
  (s:ℂ)^m * lineWave g t s

def causal (g : Probe1) (m : ℕ) (t : ℝ) : ℂ :=
  lineFreq^(m+1) * ∫ s in Set.Ioi (0:ℝ), momentWave g t m s

def amplitude (g : Probe1) (m : ℕ) (s : ℝ) : ℂ :=
  lineFreq^(m+1) * (s:ℂ)^m * (𝓕 g) (-s)

def leftKernel (g : Probe1) (m : ℕ) (t : ℝ) : ℂ :=
  ∫ a : ℝ, g a / ((a-t:ℝ) : ℂ)^(m+1)

def Late (g : Probe1) : Prop := tsupport g ⊆ Set.Icc 2 3

structure Source (g : Probe1) : Prop where
  late : Late g
  real : ∀ x, ((g x).re : ℂ) = g x
  nonneg : ∀ x, 0 ≤ (g x).re
  mass : 0 < ∫ x : ℝ, (g x).re

def superpose (A : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ s in Set.Ioi (0:ℝ), A s * waveFactor (s*t)

def amplDeriv (A : ℝ → ℂ) (s : ℝ) : ℂ := (lineFreq * (s:ℂ)) * A s

def rapid (A : ℝ → ℂ) : Prop :=
  Continuous A ∧ IntegrableOn A (Set.Ioi 0) ∧
  IntegrableOn (fun s : ℝ => ‖A s‖ / s^280) (Set.Ioi 0) ∧
  IntegrableOn (fun s : ℝ => ‖A s‖ * s^12) (Set.Ioi 0)

end BallRigidity
