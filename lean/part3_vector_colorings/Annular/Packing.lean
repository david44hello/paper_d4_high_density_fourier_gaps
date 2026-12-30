-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Annular.Grid

/-!
# Periodic packing of the padded boxes
Version 1.00. Boxes can be placed in one row, with a rectangular period
cell. The shape has no influence on tests shorter than the padding.
-/

@[expose] public section
noncomputable section
namespace Annular.Grid
open FourierGaps MeasureTheory
open scoped Classical

/-- The cut pair average after dilation by d. -/
def kept (X : Config) (r : ℝ) (L s : ℕ) (d : ℝ) (f : V → ℝ) : ℝ :=
  ((X.window r).card : ℝ)⁻¹ * ∑ i ∈ X.window r, ∑ j ∈ X.window r,
    if label L s (X.pos j) = label L s (X.pos i)
    then f (d • (X.pos j - X.pos i)) else 0

/-- Short test identity for a finite pattern in padded boxes. P denotes the
actual period presentation, with the original number of labels. -/
def Pack : Prop :=
  ∀ (X : Config) (r : ℝ) (L s : ℕ) (S : Finset Label) (b d : ℝ),
    (X.window r).Nonempty → 0 < L → 0 < b → 0 < d →
    (∀ i ∈ X.window r, label L s (X.pos i) ∈ S) →
    d^4 * (S.card * ((L : ℝ) + b)^4) = 2 * ((X.window r).card : ℝ) →
    ∃ (Y : Config) (P : Presentation Y), Y.HalfDensity ∧ P.size = (X.window r).card ∧
      ∀ f : V → ℝ, (∀ x, d * b ≤ ‖x‖ → f x = 0) →
        Integrable f (rows P) ∧ (∫ x, f x ∂rows P) = kept X r L s d f

end Annular.Grid
