-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Directions

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

abbrev Probe4 := 𝓢(E4, ℂ)

def kernel (θ : Probe4) (x : E4) : ℝ := ((𝓕 θ) x).re

def grad (θ : Probe4) (x : E4) := fderiv ℝ (kernel θ) x

def decay (S : ℝ) (x : E4) (m : ℕ) := ((1 + ‖x‖/S)^m)⁻¹

def SmoothDecay (S C : ℝ) (K : E4 → ℝ) : Prop :=
  ContDiff ℝ 2 K ∧ ∀ x : E4,
    |K x| ≤ C / S^4 * decay S x 12 ∧
    ‖fderiv ℝ K x‖ ≤ C / S^5 * decay S x 12 ∧
    ‖fderiv ℝ (fderiv ℝ K) x‖ ≤ C / S^6 * decay S x 12

def scaledTest (θ ψ : Probe4) (S : ℝ) : Prop := ∀ k : E4, ψ k = θ (S • k)

def avg {e δ f : ℝ} {N : ℕ} (D : Normalized e δ f N) (θ : Probe4) (v : E4) : ℝ :=
  -2 * ∑' x : D4, ⟪v,D.u x⟫_ℝ * grad θ x.val v

def trAvg {e δ f : ℝ} {N : ℕ} (D : Normalized e δ f N) (θ : Probe4) : ℝ :=
  -2 * ∑' x : D4, grad θ x.val (D.u x)

def pointError {e δ f : ℝ} {N : ℕ} (D : Normalized e δ f N) (S : ℝ) (x : D4) : ℝ :=
  ‖D.u x‖^2 * decay S x.val 12

end BallRigidity
