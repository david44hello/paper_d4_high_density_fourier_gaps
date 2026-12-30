-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Defs

public import Annular.Weights

/-!
# Finite semidefinite bounds for the cost of an admissible weight

A finite list is a finset of positive-mass atoms. Neither the measure nor the
list has to be invariant under negation. The finite minimum imposes only
`Feasible`, with no edge constraints.
-/

@[expose] public section
noncomputable section

namespace Annular.SDP
open MeasureTheory
open scoped Classical

end Annular.SDP
