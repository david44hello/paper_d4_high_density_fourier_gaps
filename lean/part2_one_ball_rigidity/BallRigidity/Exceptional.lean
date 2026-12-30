-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Examples

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

def exceptionalCount (X : Config) (e : ℝ) (y : E4) (R : ℝ) : ℕ :=
  (((X.translate (-y)).window R : Finset X.Site).filter fun i => ¬ RegularAt X e i).card

def SparseAt (X : Config) (e R M : ℝ) : Prop :=
  ∀ y : E4, (exceptionalCount X e y R : ℝ) ≤ M

def SupportedAt (X : Config) (e R : ℝ) (H : ℝ → ℝ) : Prop :=
  ∀ i : X.Site, ¬ RegularAt X e i →
    ∃ n : E4, ‖n‖ = 1 ∧ ∀ j : X.Site, j ≠ i → ¬ RegularAt X e j →
      ‖X.pos j - X.pos i‖ < R →
      ⟪X.pos j - X.pos i, n⟫_ℝ ≤ H ‖X.pos j - X.pos i‖ + ‖X.pos j - X.pos i‖^2/R

def gridOffset (r : ℝ) {N : ℕ} (a : Fin 4 → Fin N) : E4 :=
  WithLp.toLp 2 (fun i => 2*r*((a i).val:ℝ))

end BallRigidity
