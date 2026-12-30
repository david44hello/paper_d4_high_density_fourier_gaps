-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Defs

public import Annular.Foundation.Config

/-!
# Signed energy and local defects
Version 1.00. Measured quantities in the signed energy lemma, with the Gaussian diagonal retained.
-/

@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality Real MeasureTheory
open scoped Classical

theorem periodic_iff (X : Config) : X.Periodic ↔ Nonempty (Presentation X) := by
  constructor
  · rintro ⟨b, m, p, e, hb, he⟩
    exact ⟨⟨b, m, p, e, hb, he⟩⟩
  · rintro ⟨P⟩
    exact ⟨P.basis, P.size, P.motif, P.label, P.independent, P.sites⟩

/-- Periodic row average including self interaction. -/
def Presentation.rows {X : Config} (P : Presentation X) (f : E4 → ℝ) : ℝ :=
  (P.size : ℝ)⁻¹ * ∑ i, ∑' j : X.Site, f (X.pos j - P.motif i)

theorem checkerboard_good {θ : ℝ} (hθ : 0 < θ) : checkerboard.Good θ := by
  refine ⟨IsometryEquiv.refl E4, Set.univ, Set.univ, Equiv.refl (Set.univ : Set D4),
    fun _ _ => trivial, fun _ _ => trivial, fun i => ?_⟩
  exact (dist_self (checkerboard.pos i.val)).trans_lt hθ

theorem checkerboard_defect {θ : ℝ} (hθ : 0 < θ) : checkerboard.defect θ = 0 :=
  by simp [Config.defect, checkerboard_good hθ]

end FourierGaps
