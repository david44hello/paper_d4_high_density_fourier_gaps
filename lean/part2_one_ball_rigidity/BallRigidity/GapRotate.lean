-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Definitions

@[expose] public section
noncomputable section

namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped InnerProductSpace SchwartzMap ContDiff Topology Classical

/-- A linear isometry and a bijective reindexing preserve the Fourier gap. -/
theorem gap_rotate {X Y : Config} {δ : ℝ} (hg : Gap X δ)
    (O : E4 ≃ₗᵢ[ℝ] E4) (e : Y.Site ≃ X.Site) (hp : ∀ j, Y.pos j = O (X.pos (e j))) :
    Gap Y δ := by
  intro f hc hs
  let g : E4 → ℂ := fun y => f (O y)
  have hO : ContDiff ℝ ∞ (fun y : E4 => O y) :=
    O.toLinearIsometry.toContinuousLinearMap.contDiff
  have hpre : tsupport g ⊆ O ⁻¹' tsupport f := by
    refine closure_minimal ?_ ((isClosed_tsupport f).preimage O.continuous)
    intro y hy
    change f (O y) ≠ 0 at hy
    change O y ∈ tsupport f
    exact subset_tsupport f hy
  have hk : HasCompactSupport g := by
    refine IsCompact.of_isClosed_subset (hc.isCompact.image O.symm.continuous)
      (isClosed_tsupport g) ?_
    intro y hy
    exact ⟨O y, hpre hy, O.symm_apply_apply y⟩
  have hsub : tsupport g ⊆ Metric.ball (0 : E4) (1 - δ) := by
    intro y hy
    have h : O y ∈ Metric.ball (0 : E4) (1 - δ) := hs (hpre hy)
    simpa only [Metric.mem_ball, dist_zero_right, O.norm_map] using h
  let ψ : 𝓢(E4, ℂ) :=
    HasCompactSupport.toSchwartzMap (f := g) hk ((f.smooth ⊤).comp hO)
  have hψ (y : E4) : ψ y = f (O y) := rfl
  have hzero : ψ 0 = f 0 := by
    rw [hψ, map_zero]
  have hrot (x : E4) : (𝓕 ψ) x = (𝓕 f) (O x) := by
    rw [SchwartzMap.fourier_coe ψ, SchwartzMap.fourier_coe f,
      Real.fourier_eq', Real.fourier_eq']
    let F : E4 → ℂ := fun y =>
      Complex.exp (((-2 * π * ⟪y, O x⟫_ℝ : ℝ) : ℂ) * Complex.I) • f y
    refine Eq.trans ?_ (O.measurePreserving.integral_comp
      O.toMeasurableEquiv.measurableEmbedding F)
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [F, hψ, O.inner_map_map]
  simpa only [Function.comp_def, hrot, hzero, hp] using
    e.hasSum_iff.mpr (hg ψ hk hsub)

end BallRigidity

end

end
