-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.RampExist
public import BallRigidity.FilteredBound
public import BallRigidity.RampSupport
public import BallRigidity.RampIdentity
public import BallRigidity.MomentBound

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

/-!
# A finite-scale inequality at the boundary of the Fourier gap
Version 1.00. A smooth autocorrelation has an exactly affine portion. This
gives the longitudinal estimate directly on the counting measure, without
passing to a one-dimensional boundary argument.
-/

theorem inward_moment {h δ : ℝ} (hh : 0 < h) (h1 : h ≤ 1/10)
    (hδ : 0 ≤ δ) (hd : δ ≤ h) {X : Config} (hg : Gap X δ)
    (v : E4) (hv : ‖v‖ = 1) (θ : 𝓢(E4, ℂ)) (hc : HasCompactSupport θ)
    (hs : tsupport θ ⊆ Metric.closedBall (0 : E4) h)
    (h0 : θ 0 = 1) (hp : ∀ x, ‖(𝓕 θ) x‖ = ((𝓕 θ) x).re) :
    Summable (fun i : X.Site => phase v (X.pos i) * probeMoment v θ (X.pos i)) ∧
    -(∑' i : X.Site, phase v (X.pos i) * probeMoment v θ (X.pos i)).re ≤
      (δ + h^2)/2 + 10*h*(1/2 - (∑' i : X.Site, phase v (X.pos i) * (𝓕 θ) (X.pos i)).re) := by
  obtain ⟨A, g, hr⟩ := exists_ramp hh h1
  obtain ⟨ψ, hk, hsψ, hz, hid⟩ := ramp_test hr hh h1 hδ hd v hv θ hc hs
  have hzero := hg ψ hk hsψ
  rw [hz, mul_zero] at hzero
  have hs' := hs.trans (Metric.closedBall_subset_ball (show h < 1-δ by linarith))
  obtain ⟨ha, ha'⟩ := phase_mass hg v θ hc hs' h0 hp
  let b (i : X.Site) := phase v (X.pos i) * filtered v (δ+h^2) g θ (X.pos i)
  have hb (F : Finset X.Site) : (∑ i ∈ F, ‖b i‖) ≤ A/2 := by
    simp only [b, norm_mul, phase_norm, one_mul]
    exact filtered_bound hr hg v (δ+h^2) θ hc hs' h0 hp F
  refine moment_estimate ha ha' hb hzero ?_ hr.2.1 (by positivity)
  intro i
  rw [ramp_identity A (δ+h^2) v g θ ψ hc hid]
  unfold b phase
  ring

end BallRigidity
