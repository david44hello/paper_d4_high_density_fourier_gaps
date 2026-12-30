-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.FluxData
public import FourierGaps.Reference

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

/-- A single frequency along the normal, cut off at spatial scale PR. -/
def tone (n : E4) (Q : E4 → ℝ) (P R s : ℝ) (x : E4) : ℂ :=
  waveFactor (s * coord n R x) * (Q (loc P R x) : ℂ)

def Decays (Q : E4 → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x, |Q x| ≤ C * decay 1 x 12

def SmallSum {ι : Type} (f : ι → ℂ) (M : ℝ) : Prop :=
  Summable f ∧ ‖∑' i, f i‖ ≤ M

def spectralError (P R : ℝ) := R^4/P^270

def coneSmall {X : Config} {n : E4} (D : Fixed X n) (B : E4 → ℂ)
    (A : ℝ → ℂ) (Q : E4 → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ P : ℝ in atTop, ∀ R : ℝ, P^64 ≤ R → ∀ y : E4,
    SmallSum (fun i : X.Site => B (D.u i) * packet n A Q P R (X.pos i-y))
      (C * spectralError P R)

def compareSmall {X : Config} {n : E4} (_D : Fixed X n)
    (A : ℝ → ℂ) (Q : E4 → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ P : ℝ in atTop, ∀ R : ℝ, P^64 ≤ R → ∀ y : E4,
    Summable (fun i : X.Site => packet n A Q P R (X.pos i-y)) ∧
    Summable (fun x : D4 => packet n A Q P R (x.val-y)) ∧
    R * ‖(∑' i, packet n A Q P R (X.pos i-y)) -
      (∑' x : D4, packet n A Q P R (x.val-y))‖ ≤ C * spectralError P R

end BallRigidity
