-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Bands
public import BallRigidity.PatchShift
public import BallRigidity.GapBands
public import BallRigidity.ProbeScale

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ContDiff

/-- Dilation pulls the support of a compactly supported test back by the
same dilation. -/
theorem band_scale_test {θ : Probe4} (hc : HasCompactSupport θ)
    {S : ℝ} (hS : 0 < S) :
    ∃ ψ : Probe4, scaledTest θ ψ S ∧ HasCompactSupport ψ ∧
      ∀ k ∈ tsupport ψ, S • k ∈ tsupport θ := by
  let g : E4 → ℂ := fun k => θ (S • k)
  have hlin : ContDiff ℝ ∞ (fun k : E4 => S • k) :=
    (S • ContinuousLinearMap.id ℝ E4).contDiff
  have hg : ContDiff ℝ ∞ g := (θ.smooth ⊤).comp hlin
  have hinv : Continuous (fun k : E4 => S⁻¹ • k) :=
    (S⁻¹ • ContinuousLinearMap.id ℝ E4).continuous
  have hK : IsCompact ((fun k : E4 => S⁻¹ • k) '' tsupport θ) :=
    hc.isCompact.image hinv
  have hsub : tsupport g ⊆ (fun k : E4 => S⁻¹ • k) '' tsupport θ := by
    refine closure_minimal ?_ hK.isClosed
    intro k hk
    change θ (S • k) ≠ 0 at hk
    exact ⟨S • k, subset_tsupport θ hk, inv_smul_smul₀ hS.ne' k⟩
  have hcompact : HasCompactSupport g :=
    IsCompact.of_isClosed_subset hK (isClosed_tsupport g) hsub
  let ψ : Probe4 :=
    HasCompactSupport.toSchwartzMap (f := g) hcompact hg
  have hψ : scaledTest θ ψ S := fun _ => rfl
  refine ⟨ψ, hψ, hcompact, ?_⟩
  intro k hk
  obtain ⟨y, hy, rfl⟩ := hsub hk
  simpa only [smul_inv_smul₀ hS.ne'] using hy

/-- Fourier change of variables for dilation of a four-dimensional test. -/
theorem band_fourier_scale {θ ψ : Probe4} {S : ℝ}
    (hs : 0 < S) (hψ : scaledTest θ ψ S) (x : E4) :
    (𝓕 ψ) x = (S ^ 4)⁻¹ • (𝓕 θ) (S⁻¹ • x) := by
  have hs0 : 0 ≤ S := hs.le
  have hdim : Module.finrank ℝ E4 = 4 := by
    simp [finrank_euclideanSpace]
  let f : E4 → ℂ := fun y =>
    Complex.exp (((-2 * π * ⟪y, S⁻¹ • x⟫_ℝ : ℝ) : ℂ) * Complex.I) • θ y
  have hscale : (∫ y : E4, f (S • y)) =
      (S ^ 4)⁻¹ • (∫ y : E4, f y) := by
    simpa only [hdim, inv_pow] using
      Measure.integral_comp_smul_of_nonneg (μ := volume) f S (hR := hs0)
  rw [SchwartzMap.fourier_coe ψ, SchwartzMap.fourier_coe θ,
    Real.fourier_eq', Real.fourier_eq']
  refine Eq.trans ?_ hscale
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have hinner : ⟪S • y, S⁻¹ • x⟫_ℝ = ⟪y, x⟫_ℝ := by
    rw [real_inner_smul_left, real_inner_smul_right,
      ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
  simp only [f, hψ y, hinner]

/-- The scaled Fourier difference and its phase modulation have equal
vanishing sums because both frequency tests lie strictly inside the gap
and vanish at the origin. -/
theorem band_zero {a δ S : ℝ} (ha : 0 < a) (hs : 1 ≤ S) (hδ : 0 ≤ δ)
    (hd : δ*S < a/300) {v : E4} {θ : Probe4} (hb : InBand a v θ)
    {X : Config} (hg : Gap X δ) (r : E4) :
    HasSum (fun i : X.Site => (phase v (X.pos i) - 1) * scaledDiff θ S r (X.pos i)) 0 := by
  have hS : 0 < S := lt_of_lt_of_le zero_lt_one hs
  obtain ⟨ψ, hψ, hψc, hψs⟩ := band_scale_test hb.2.1.1 hS
  obtain ⟨φ, hφc, hφs, hdiff⟩ := band_diff ψ hψc r
  obtain ⟨χ, hχc, hχs, _, hshift⟩ := band_shift φ hφc v
  have hin (k : E4) (hk : k ∈ tsupport φ) :
      ‖k‖ < 1 - δ ∧ ‖v + k‖ < 1 - δ :=
    inward_support ha hs hδ hd hb (hψs k (hφs hk))
  have hφball : tsupport φ ⊆ Metric.ball (0 : E4) (1 - δ) := by
    intro k hk
    rw [Metric.mem_ball, dist_zero_right]
    exact (hin k hk).1
  have hχball : tsupport χ ⊆ Metric.ball (0 : E4) (1 - δ) := by
    intro k hk
    rw [Metric.mem_ball, dist_zero_right]
    have h := (hin (k - v) (hχs k hk)).2
    rw [add_comm v, sub_add_cancel] at h
    exact h
  have hφ0 : φ 0 = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hk
    have h := (hb.2.1.2 _ (hψs 0 (hφs hk))).1
    rw [smul_zero, norm_zero] at h
    exact ha.not_ge h
  have hχ0 : χ 0 = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hk
    have h := (hin (0 - v) (hχs 0 hk)).1
    rw [zero_sub, norm_neg, hb.1.1] at h
    exact (sub_le_self (1 : ℝ) hδ).not_gt h
  have hφF (x : E4) : (𝓕 φ) x = scaledDiff θ S r x := by
    rw [hdiff x, band_fourier_scale hS hψ (x - r),
      band_fourier_scale hS hψ x]
    simp [scaledDiff, Complex.real_smul, mul_sub]
  have hsum := (hg χ hχc hχball).sub (hg φ hφc hφball)
  rw [hχ0, hφ0, sub_self] at hsum
  refine hsum.congr_fun ?_
  intro i
  change (phase v (X.pos i) - 1) * scaledDiff θ S r (X.pos i) =
    (𝓕 χ) (X.pos i) - (𝓕 φ) (X.pos i)
  rw [hshift, hφF, sub_mul, one_mul]

end BallRigidity

end

end
