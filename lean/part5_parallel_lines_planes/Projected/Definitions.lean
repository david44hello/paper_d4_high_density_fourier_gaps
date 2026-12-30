-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import D4GaussianOptimality.Foundation

/-!
# Projected configuration classes
Version 1.10. The common definitions from the checkerboard through
MainThree are together in D4GaussianOptimality.Foundation.
-/
@[expose] public section
namespace Projected
open FourierGaps

/-- The basic plane class is included in the enlarged class at the same bound. -/
theorem Planes.enlarge {X : Config} {σ : ℝ} (h : Planes false σ X) : Planes true σ X := by
  obtain ⟨a,p,f,ha,hd,hf,hb⟩ := h
  refine ⟨a,p,f,ha,hd,hf,fun z => ?_⟩
  rcases hb z with he | hc | ⟨hbad,_⟩
  · exact Or.inl he
  · exact Or.inr (Or.inl hc)
  · contradiction

end Projected
