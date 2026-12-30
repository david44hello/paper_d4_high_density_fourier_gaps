-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Annular.Estimate
public import Annular.ConfigLimit
public import Annular.Recenter

/-!
# Local observations for detection
Version 1.00. The low-frequency ball and all Fourier tests stay strictly
inside the unit gap. A fixed countable determining family is sufficient.
-/

@[expose] public section
noncomputable section
namespace Annular
open FourierGaps Real MeasureTheory FourierTransform
open scoped SchwartzMap Classical Topology

structure Probe where
  test : 𝓢(V, ℂ)
  compact : HasCompactSupport test
  support : tsupport test ⊆ Metric.ball (0 : V) 1

def Probe.value (p : Probe) (X : Config) (x : V) : ℂ :=
  (∑' i : X.Site, (𝓕 p.test) (X.pos i + x)) - (1 / 2 : ℂ) * p.test 0

def Probe.observation (p : Probe) (X : Config) : ℝ := ‖p.value X 0‖ ^ 2

def Probe.average (p : Probe) (X : Config) : ℝ :=
  ∫ y : V, (1 + ‖y‖)⁻¹ ^ 8 * ‖p.value X y‖ ^ 2

def Anchor (p : Probe) : Prop :=
  (∀ x, 0 ≤ ((𝓕 p.test) x).re) ∧ ∃ c : ℝ, 0 < c ∧
    ∀ x : V, ‖x‖ ≤ 3 → c ≤ ((𝓕 p.test) x).re

def Determines (p : ℕ → Probe) : Prop :=
  ∀ Y : Config, Y.TranslationBounded → (∀ i, (p i).observation Y = 0) → Y.UnitGap

def Observed (p : ℕ → Probe) (n : ℕ) (Y : Config) :=
  ∑ i ∈ Finset.range (n + 1), (p i).observation Y

def ObservationMean (φ : Config → ℝ) : Prop :=
  ∃ r M : ℝ, r < 1 ∧ 0 < M ∧ ∀ (X : Config) (P : Presentation X), X.HalfDensity →
    IntegrableOn (fun t => φ (X.translate t)) (D4GaussianOptimality.latticeFundDomain P.basis)
      volume ∧ P.mean φ ≤ M * lowMass (diffraction P) r

end Annular
