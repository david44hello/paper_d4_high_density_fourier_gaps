-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Annular.SDP
public import Annular.Gram
public import Annular.Boxes

/-! # Finite approximation on a countable set of nonzero atoms -/
@[expose] public section
namespace Annular
open MeasureTheory

/-- Attainment of every finite minimum, the two error bounds, arbitrarily small
total error, the zero-cost criterion and a finite witness in the positive case. -/
theorem finite_approximation {κ : Measure V} [IsFiniteMeasure κ] (hk : SDP.CountablyCarried κ) :
    SDP.FiniteApproximation κ :=
  SDP.finite_approximation interpolate boxes hk

end Annular
