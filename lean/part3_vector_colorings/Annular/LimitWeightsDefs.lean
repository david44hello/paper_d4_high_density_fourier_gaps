-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Defs

public import Annular.Weights

/-!
# Weights for the lift and the periodic comparison

The cosine transform uses cycles per unit length. The probability can give
negative weights. The periodic comparison imposes a pointwise range condition
on the limiting function alone.
-/

@[expose] public section
noncomputable section

namespace Annular
open Filter MeasureTheory
open scoped InnerProductSpace Topology

end Annular
