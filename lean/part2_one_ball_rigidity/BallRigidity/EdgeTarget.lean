-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.KernelData

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

/-- Compare the selected edge to the averaged derivative of the displacement.
Here the averaging scale is large enough that its inverse square is at most
the error but small enough that its product with the gap deficit is small. -/
def EdgeRecovery : Prop :=
  ∃ (φ : Probe4) (C a : ℝ), ProbeAt 1 φ ∧ 0 < C ∧ 0 < a ∧
    ∀ {e δ f : ℝ} {N : ℕ} (D : Normalized e δ f N),
    let S := (2:ℝ)^N
    0 < e → e ≤ a → 0 ≤ δ → δ ≤ e → 10 ≤ S → S⁻¹^2 ≤ e → e*S ≤ a →
    ∀ θ : Probe4, scaledTest φ θ S →
      |⟪D.u D.vertex, D.root.val⟫_ℝ - avg D θ D.root.val| ≤
        C * e^2 * S * ((N:ℝ)+1)^4

end BallRigidity
