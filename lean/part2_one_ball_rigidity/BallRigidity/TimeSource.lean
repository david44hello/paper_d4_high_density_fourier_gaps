-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.TimeData

@[expose] public section
noncomputable section

namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ContDiff

/-- A nonnegative smooth source centered at `5/2` with inner radius `1/6`
and outer radius `1/3`. -/
theorem source_exists : ∃ g : Probe1, Source g := by
  let b : ContDiffBump (5 / 2 : ℝ) :=
    { rIn := 1 / 6
      rOut := 1 / 3
      rIn_pos := by norm_num
      rIn_lt_rOut := by norm_num }
  let f : ℝ → ℂ := fun x => ((b x : ℝ) : ℂ)
  have hsub : tsupport f ⊆ Set.Icc (2 : ℝ) 3 := by
    refine closure_minimal (fun x hx => ?_) isClosed_Icc
    change ((b x : ℝ) : ℂ) ≠ 0 at hx
    have hd : dist x (5 / 2 : ℝ) < 1 / 3 := by
      apply lt_of_not_ge
      intro h
      exact hx (Complex.ofReal_eq_zero.mpr (b.zero_of_le_dist h))
    rw [Real.dist_eq] at hd
    obtain ⟨hl, hu⟩ := abs_lt.mp hd
    exact ⟨by linarith only [hl], by linarith only [hu]⟩
  have hc : HasCompactSupport f :=
    IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport f) hsub
  have hs : ContDiff ℝ ∞ f :=
    Complex.ofRealCLM.contDiff.comp b.contDiff
  let g : Probe1 := HasCompactSupport.toSchwartzMap (f := f) hc hs
  have hg (x : ℝ) : g x = ((b x : ℝ) : ℂ) := rfl
  have hn (x : ℝ) : 0 ≤ (g x).re := by
    rw [hg x, Complex.ofReal_re]
    exact b.nonneg
  refine ⟨g, ⟨hsub, ?_, hn, ?_⟩⟩
  · intro x
    rw [hg x, Complex.ofReal_re]
  · have hcont : Continuous (fun x : ℝ => (g x).re) :=
      Complex.continuous_re.comp g.continuous
    have hint : Integrable (fun x : ℝ => (g x).re) volume :=
      (g.integrable (μ := volume)).re
    refine integral_pos_of_integrable_nonneg_ne_zero
      (x := (5 / 2 : ℝ)) hcont hint hn ?_
    have hcenter : b (5 / 2) = 1 :=
      b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
    change (g (5 / 2)).re ≠ 0
    rw [hg, Complex.ofReal_re, hcenter]
    exact one_ne_zero

end BallRigidity

end

end
