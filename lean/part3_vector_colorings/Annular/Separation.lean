-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Tent
public import Annular.Graph
public import Annular.Bochner

/-! # An open annular separation from fractional four-coloring -/
@[expose] public section
namespace Annular

/-- The example concerns shift sets. It makes no claim that the set is a spectrum. -/
theorem open_separation :
    ∃ (h : V → ℝ) (A : Set V) (p : Fin 13 → V),
      ByProbability h ∧ Cyclic.Separation h A p := by
  obtain ⟨h, ha, hz⟩ := tent_exists
  exact ⟨h, Cyclic.shifts, Cyclic.point, (admissible_iff_probability h).mp ha,
    Cyclic.separation ha hz⟩

end Annular
