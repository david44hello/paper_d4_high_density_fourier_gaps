-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Bands
public import BallRigidity.PointSum
public import BallRigidity.LossBound

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

def modified (θ φ ψ : Probe4) (t : ℝ) : Prop :=
  ∀ k : E4, ψ k = θ k * (1 - φ (t • k))

def ScaledDecay (ψ : Probe4) (C : ℝ) : Prop :=
  ∀ x : E4, ∀ j : ℕ, j ≤ 2 →
    ‖iteratedFDeriv ℝ j (𝓕 ψ : 𝓢(E4, ℂ)) x‖ ≤ C * decay 1 x 12

def deltaAt (ψ : Probe4) (S : ℝ) (r x : E4) : ℝ := (scaledDiff ψ S r x).re

def sumTerm {e δ f : ℝ} {N : ℕ} (D : Normalized e δ f N)
    (v : E4) (ψ : Probe4) (S : ℝ) (r : E4) (x : D4) : ℝ :=
  ⟪v,D.u x⟫_ℝ * deltaAt ψ S r x.val

def PieceControl (a : ℝ) (φ θ : Probe4) (v : E4) : Prop :=
  ∃ C : ℝ, 0 < C ∧
  ∀ {e δ f : ℝ} {N : ℕ} (D : Normalized e δ f N) (j : ℕ) (t : ℝ) (r : E4) (ψ : Probe4),
    let S := (2:ℝ)^j
    0 ≤ e → e ≤ 1/1000 → 0 ≤ δ → δ*S < a/300 → j ≤ 2*N →
    0 < t → t ≤ 1 → ‖r‖ ≤ 2 → modified θ φ ψ t →
    Summable (sumTerm D v ψ S r) ∧
      |∑' x : D4, sumTerm D v ψ S r x| ≤ C * e^2 * ((N:ℝ)+1)^2 * S * t

end BallRigidity
