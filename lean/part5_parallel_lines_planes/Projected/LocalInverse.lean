-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Spectrum

/-!
# Local reciprocals of test functions
Version 1.00. A compact plateau localizes division to a neighborhood where the denominator is nonzero.
-/

@[expose] public section
noncomputable section
namespace Projected

open Filter
open scoped ContDiff Topology

private theorem plateau_of_mem_nhds {x : ℝ} {U : Set ℝ} (hU : U ∈ 𝓝 x) :
    ∃ χ : Test, HasCompactSupport χ ∧ tsupport χ ⊆ U ∧ ∀ᶠ y in 𝓝 x, χ y = 1 := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hU
  let b : ContDiffBump x :=
    ⟨δ / 2 / 2, δ / 2, half_pos (half_pos hδ), half_lt_self (half_pos hδ)⟩
  have hc : HasCompactSupport (Complex.ofReal ∘ b) :=
    b.hasCompactSupport.comp_left Complex.ofReal_zero
  refine ⟨hc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp b.contDiff), hc, ?_, ?_⟩
  · exact (tsupport_comp_subset Complex.ofReal_zero b).trans
      (b.tsupport_eq.subset.trans ((Metric.closedBall_subset_ball (half_lt_self hδ)).trans hsub))
  · filter_upwards [b.eventuallyEq_one] with y hy
    change (b y : ℂ) = 1
    rw [show b y = 1 from hy, Complex.ofReal_one]

/-- A compactly supported test equal to one near the center of the given interval. -/
theorem exists_compact_plateau (x : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ χ : Test, HasCompactSupport χ ∧ tsupport χ ⊆ Set.Ioo (x - r) (x + r) ∧
      ∀ᶠ y in 𝓝 x, χ y = 1 := by
  rw [← Real.ball_eq_Ioo]
  exact plateau_of_mem_nhds (Metric.ball_mem_nhds x hr)

/-- Invert `g - c` near `x` with both the inverse and its cutoff supported in the given interval. -/
theorem exists_local_inverse (g : Test) (x : ℝ) (c : ℂ) {r : ℝ} (hg : g x ≠ c) (hr : 0 < r) :
    ∃ R χ : Test, HasCompactSupport R ∧ HasCompactSupport χ ∧
      tsupport R ⊆ Set.Ioo (x - r) (x + r) ∧ tsupport χ ⊆ Set.Ioo (x - r) (x + r) ∧
      (∀ᶠ y in 𝓝 x, χ y = 1) ∧ ∀ y, (g y - c) * R y = χ y := by
  let d : ℝ → ℂ := fun y => g y - c
  have hd : ContDiff ℝ ∞ d := (g.smooth ⊤).sub contDiff_const
  have hn : {y | d y ≠ 0} ∈ 𝓝 x := hd.continuous.continuousAt.eventually_ne (sub_ne_zero.mpr hg)
  rw [← Real.ball_eq_Ioo]
  obtain ⟨χ, hc, hs, hχ⟩ := plateau_of_mem_nhds (inter_mem (Metric.ball_mem_nhds x hr) hn)
  let f : ℝ → ℂ := d⁻¹ * (χ : ℝ → ℂ)
  have hf : tsupport f ⊆ tsupport χ := tsupport_mul_subset_right
  have hfc : HasCompactSupport f := hc.mul_left
  have hfd : ContDiff ℝ ∞ f := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ tsupport χ
    · exact (hd.contDiffAt.inv (hs hy).2).mul (χ.smooth ⊤).contDiffAt
    · have hzero : y ∉ tsupport f := fun h => hy (hf h)
      exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hzero)
  have hball := hs.trans Set.inter_subset_left
  refine ⟨hfc.toSchwartzMap hfd, χ, hfc, hc, hf.trans hball, hball, hχ, fun y => ?_⟩
  change d y * ((d y)⁻¹ * χ y) = χ y
  by_cases hy : y ∈ tsupport χ
  · exact mul_inv_cancel_left₀ (hs hy).2 _
  · rw [image_eq_zero_of_notMem_tsupport hy, mul_zero, mul_zero]

end Projected
