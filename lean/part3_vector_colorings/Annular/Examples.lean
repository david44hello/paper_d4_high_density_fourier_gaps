-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Coloring
public import Annular.Cosets
public import Annular.Separation
public import Annular.Approximation
public import Annular.Transfer

/-! # Witnesses for both annuli and the open shift example -/

@[expose] public section
noncomputable section
namespace Annular
open FourierGaps MeasureTheory

/-- A single infinite configuration meets the hypotheses of both parts of
the main theorem, at every admissible inner radius. -/
theorem checkerboard_witness :
    checkerboard.Periodic ∧ checkerboard.TranslationBounded ∧ checkerboard.UnitGap ∧
    checkerboard.HalfDensity ∧ Colorable (unitShifts checkerboard) ∧
    (∀ β : ℝ, 0 < β → Colorable (spectrum checkerboard ∩ annulus β)) ∧
    (∀ a : ℝ, 0 < a → Comparison checkerboard a) := by
  obtain ⟨c, hc, hp⟩ := exists_measurable_coloring_checkerboard_unitShifts
  refine ⟨checkerboard_periodic, checkerboard_bounded, checkerboard_gap, checkerboard_density,
    four_colorable c (.inl hc.aemeasurable) hp, fun β hβ => ?_, fun a ha => ?_⟩
  · obtain ⟨d, hd, hq⟩ := exists_measurable_coloring_checkerboard_annulus hβ
    exact four_colorable d (.inl hd.aemeasurable) hq
  · exact ⟨reference_energy a ha, (reference_energy a ha).ge, fun _ _ => checkerboard_rigid⟩

/-- A single nonzero frequency is a countable test with positive mass. -/
theorem atom_witness {x : V} (hx : x ≠ 0) :
    SDP.CountablyCarried (Measure.dirac x) ∧
    x ∈ SDP.atoms (Measure.dirac x) ∧ SDP.FiniteApproximation (Measure.dirac x) := by
  have h : SDP.CountablyCarried (Measure.dirac x) :=
    ⟨{x}, Set.countable_singleton x, by simp [Ne.symm hx], by simp⟩
  exact ⟨h, by simp [SDP.atoms, measureReal_def], finite_approximation h⟩

/-- No diffraction realization is asserted. The open shift set admits
a Hilbert coloring and a probability weight while every fractional cover
of the exhibited thirteen vertices has mass at least 13/3. -/
theorem vector_separation :
    ∃ (h : V → ℝ) (A : Set V) (p : Fin 13 → V),
      ByProbability h ∧ Cyclic.Separation h A p ∧ Vectors A := by
  obtain ⟨h, A, p, hp, hs⟩ := open_separation
  exact ⟨h, A, p, hp, hs, vectors_of_admissible hs.admissible hs.vanishes⟩

end Annular
