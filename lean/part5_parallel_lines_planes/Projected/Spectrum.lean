-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Definitions
public import FourierGaps.ArbitraryArc

/-!
# Transverse Fourier tests
Version 1.00. The hypotheses use products of smooth tests in reciprocal coordinates.
-/
@[expose] public section
noncomputable section
namespace Projected
open D4GaussianOptimality FourierGaps FourierGaps.Line FourierTransform
open scoped SchwartzMap InnerProductSpace Matrix

abbrev Test := 𝓢(ℝ, ℂ)
abbrev Triple := ℤ × ℤ × ℤ

def labels : Triple ≃ (Fin 3 → ℤ) where
  toFun z := ![z.1,z.2.1,z.2.2]
  invFun m := (m 0,m 1,m 2)
  left_inv _ := rfl
  right_inv _ := by funext i; fin_cases i <;> rfl

def atInt (f : Test) (n : ℤ) := (𝓕 f) (n:ℝ)

/-- The squared distance to some reciprocal translate is strictly below R. -/
def Near₂ (a b : E4) (R s t : ℝ) : Prop :=
  ∃ i j : ℤ, ‖(s - i) • a + (t - j) • b‖^2 < R

def Near₃ (a b c : E4) (R s t u : ℝ) : Prop :=
  ∃ i j k : ℤ, ‖(s - i) • a + (t - j) • b + (u - k) • c‖^2 < R

def BoxGap₂ (A : Label → ℂ) (a b : E4) (R : ℝ) : Prop :=
  ∀ f g : Test, HasCompactSupport f → HasCompactSupport g →
    (∀ s ∈ tsupport f, ∀ t ∈ tsupport g, Near₂ a b R s t) →
    HasSum (fun z : Label => A z * (atInt f z.1 * atInt g z.2)) 0

def BoxGap₃ (A : Triple → ℂ) (a b c : E4) (R : ℝ) : Prop :=
  ∀ f g h : Test, HasCompactSupport f → HasCompactSupport g → HasCompactSupport h →
    (∀ s ∈ tsupport f, ∀ t ∈ tsupport g, ∀ u ∈ tsupport h, Near₃ a b c R s t u) →
    HasSum (fun z : Triple => A z * (atInt f z.1 * atInt g z.2.1 * atInt h z.2.2)) 0

def Character₂ (A : Label → ℂ) : Prop :=
  ∃ r s : ℝ, ∀ z, A z = A (0,0) * freq r (z.1:ℂ) * freq s (z.2:ℂ)

def Character₃ (A : Triple → ℂ) : Prop :=
  ∃ r s t : ℝ, ∀ z, A z = A (0,0,0) * freq r (z.1:ℂ) * freq s (z.2.1:ℂ) * freq t (z.2.2:ℂ)

end Projected
