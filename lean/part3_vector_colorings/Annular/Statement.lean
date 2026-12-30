-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Defs

public import Annular.Weights
public import Annular.LimitWeightsDefs
public import Annular.Foundation.Defects
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Fourier support, pair limits and the two comparison problems
Version 1.00. The physical pair measure includes the diagonal. The energy omits only pairs
with equal labels. All transforms use cycles and density one half.
-/

@[expose] public section
noncomputable section
namespace Annular

open D4GaussianOptimality FourierGaps Real MeasureTheory Filter FourierTransform
open scoped Classical InnerProductSpace SchwartzMap Topology ENNReal

end Annular
