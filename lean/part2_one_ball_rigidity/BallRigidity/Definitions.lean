-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Definitions

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

/-!
# Geometric normalizations
Version 1.10. The comparison predicates are in D4GaussianOptimality.Statements.
-/

/-- de Laat, Leijenhorst and de Muinck Keizer, Theorem 5.3, with the
kissing sphere scaled to radius √2. -/
def Kissing : Prop :=
  ∀ F : Finset E4, 24 ≤ F.card → (∀ v ∈ F, ‖v‖ ^ 2 = 2) →
    (∀ v ∈ F, ∀ w ∈ F, v ≠ w → 2 ≤ dist v w ^ 2) →
    ∃ O : E4 ≃ₗᵢ[ℝ] E4, (F : Set E4) = O '' (↑(d4Shell 1) : Set E4)

/-- The half-density specialization of Goel, steep Gaussian comparison,
Theorem 1.3(1), in coordinates rescaled from density 1/8 by 1/√2.
The density-1/8 parameter is a/2. Only simple configurations are used. -/
def Steep : Prop :=
  ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, a₀ ≤ a → ∀ X : Config,
    X.HalfDensity → Function.Injective X.pos → reference a ≤ X.energy a

theorem gap_zero (X : Config) : Gap X 0 ↔ X.UnitGap := by
  simp only [Gap, Config.UnitGap, sub_zero]

end BallRigidity
