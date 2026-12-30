-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.GapDensity
public import BallRigidity.Limits
public import BallRigidity.ZeroChart
public import BallRigidity.Sharpness

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

/-- A single small cutoff suffices. The first use of the sequential bound
at ε = 1 yields the coarse bound 13δ. This enters the eventual neighborhood
of every finer estimate. -/
theorem local_of_ratio (hk : Kissing) (h : RatioBound) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ ∀ e : ℝ, 0 < e → e ≤ a → LocalLaw e := by
  obtain ⟨a, ha, hcoarse⟩ := small_uniform h zero_lt_one
  refine ⟨min a 1, lt_min ha zero_lt_one, min_le_right _ _, ?_⟩
  intro e he hea
  have h13 (X : Config) (δ : ℝ) (hδ : 0 ≤ δ) (hg : Gap X δ) (hr : Regular X e) :
      Regular X (13*δ) := by
    have ha' := hr.mono (hea.trans (min_le_left _ _))
    simpa only [show (12:ℝ)+1 = 13 by norm_num] using hcoarse X δ hδ hg ha'
  refine ⟨?_, ?_, sharp_lattice he⟩
  · intro X hr hg
    apply zero_rigid hk (gap_density ((gap_zero X).mp hg))
    simpa using h13 X 0 le_rfl hg hr
  · intro ε hε
    obtain ⟨b, hb, hu⟩ := small_uniform h hε
    refine ⟨b/13, by positivity, ?_⟩
    intro δ hδ hδ' _ X hr hg
    exact hu X δ hδ.le hg ((h13 X δ hδ.le hg hr).mono (by linarith))

end BallRigidity
