-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.AxialLength
public import Projected.FullLines

/-!
# Axial period lengths at the closed line threshold
Version 1.00. In a translation-bounded unit-gap limit every line
is occupied. Reduction of the reciprocal basis preserves its covolume.
-/
@[expose] public section
noncomputable section
namespace Projected
open D4GaussianOptimality FourierGaps

theorem axial_length {X : Config} {v : E4} {b : Frame}
    (hg : X.UnitGap) (ht : X.TranslationBounded)
    (hn : NormalFrame v b) (hc : covol b ≤ threshold) (hf : ∀ k, IntegralOn X (b k)) :
    AxialLength X v (covol b) := by
  obtain ⟨d,p,hd,hn',hf',hcomb⟩ := reduced_line_combs hg ht hn hc hf
  rw [← hd.1]
  exact axial_length_of_gap_combs hg ht hn' (hd.1.trans_le hc) hf' hcomb

end Projected
