-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.WindowTail
public import BallRigidity.ScaleDiff
public import BallRigidity.KernelSlope
public import BallRigidity.BandZero

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

namespace MatchedWindow
variable {X : Config} {c : E4} {R η : ℝ}

def field (W : MatchedWindow X c R η) (θ : Probe4) (y w : E4) : ℝ :=
  2 * ∑ x ∈ W.labels, ⟪w, W.u x⟫_ℝ * kernel θ (W.z x - y)

def strain (W : MatchedWindow X c R η) (θ : Probe4) (y w : E4) : ℝ :=
  -2 * ∑ x ∈ W.labels, ⟪w, W.u x⟫_ℝ * grad θ (W.z x - y) w

def divergence (W : MatchedWindow X c R η) (θ : Probe4) (y : E4) : ℝ :=
  -2 * ∑ x ∈ W.labels, grad θ (W.z x - y) (W.u x)

def pairing (W : MatchedWindow X c R η) (θ : Probe4) (s : ℝ) (a b : D4) (w : E4) : ℝ :=
  ∑ x ∈ W.labels, ⟪w, W.u x⟫_ℝ * deltaAt θ s (b.val - a.val) (W.z x - a.val)

structure Bounded (W : MatchedWindow X c R η) (C : ℝ) : Prop where
  mass : ∀ (y : E4) (s : ℝ), 1 ≤ s → (∑ x ∈ W.labels, spatialWeight s (W.z x-y)) ≤ C
  tail : ∀ (y : E4), dist y c ≤ 5*R/8 → ∀ (s : ℝ), 1 ≤ s →
    ∀ (f : X.Site → ℂ) (A : ℝ), 0 ≤ A →
    (∀ i, ‖f i‖ ≤ A * spatialWeight s (X.pos i-y)) →
    Summable f ∧ ‖(∑' i, f i) - ∑ x ∈ W.labels, f (W.site x)‖ ≤ A*C*(s/R)^8
  lattice : ∀ (y : E4), dist y c ≤ 5*R/8 → ∀ (s : ℝ), 1 ≤ s →
    ∀ (f : D4 → ℂ) (A : ℝ), 0 ≤ A →
    (∀ x, ‖f x‖ ≤ A * spatialWeight s (x.val-y)) →
    Summable f ∧ ‖(∑' x, f x) - ∑ x ∈ W.labels, f x‖ ≤ A*C*(s/R)^8

end MatchedWindow

def strainScale (R η S : ℝ) := 1/S^2 + η^2/S + (S/R)^8

end BallRigidity
