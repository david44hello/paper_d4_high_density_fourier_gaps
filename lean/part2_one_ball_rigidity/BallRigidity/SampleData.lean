-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.PhaseAt
public import BallRigidity.Telescoping
public import BallRigidity.PatchUniform
public import BallRigidity.PatchControl

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

/-- Positions relative to a selected label. Distinct occurrences may
carry the same label away from the observation center. -/
structure Sample (ι : Type) where
  F : Finset ι
  z : ι → E4
  l : ι → D4

namespace Sample
variable {ι : Type} (P : Sample ι)

def u (x : ι) := P.z x - (P.l x).val

def eval (θ : Probe4) (s : ℝ) (v : E4) : ℝ :=
  ∑ x ∈ P.F, ⟪v,P.u x⟫_ℝ * ((s^4)⁻¹ * kernel θ (s⁻¹ • P.z x))

def energy (s : ℝ) := ∑ x ∈ P.F, ‖P.u x‖^2 * spatialWeight s (P.z x)

def firstMoment (s : ℝ) := ∑ x ∈ P.F, ‖P.u x‖ * spatialWeight s (P.z x)

structure Good (s E : ℝ) : Prop where
  energy_le : P.energy s ≤ E
  residual : ∀ {a : ℝ} {v : E4} {θ : Probe4}, 0 < a → InBand a v θ →
    ∀ {D : ℝ}, 0 < D → ScaledDecay θ D →
    ‖∑ x ∈ P.F, (phase v (P.z x) - 1) * (((s^4 : ℝ)⁻¹ : ℂ) * (𝓕 θ) (s⁻¹ • P.z x))‖ ≤ 2*D*E

def Controlled (φ θ : Probe4) (v : E4) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} (P : Sample ι) {s E t : ℝ} {ψ : Probe4},
    1 ≤ s → 0 ≤ E → P.Good s E → 0 < t → t ≤ 1 → modified θ φ ψ t →
      |P.eval ψ s v| ≤ C * E

end Sample

end BallRigidity
