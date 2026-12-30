-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.SampleData

@[expose] public section
noncomputable section
namespace BallRigidity
namespace Sample

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace

theorem band_sum {a s : ℝ} (ha : 0 < a) (hs : 1 ≤ s) {v : E4} {θ : Probe4}
    (hb : InBand a v θ) {X : Config} (hg : Gap X 0) :
    HasSum (fun i : X.Site => (phase v (X.pos i) - 1) *
      (((s^4 : ℝ)⁻¹ : ℂ) * (𝓕 θ) (s⁻¹ • X.pos i))) 0 := by
  have hS : 0 < s := lt_of_lt_of_le zero_lt_one hs
  have hd : 0 * s < a / 300 := by
    rw [zero_mul]
    exact div_pos ha (by norm_num)
  obtain ⟨ψ, hψ, hψc, hψs⟩ := band_scale_test hb.2.1.1 hS
  obtain ⟨χ, hχc, hχs, _, hshift⟩ := band_shift ψ hψc v
  have hin (k : E4) (hk : k ∈ tsupport ψ) :
      ‖k‖ < 1 - 0 ∧ ‖v + k‖ < 1 - 0 :=
    inward_support ha hs le_rfl hd hb (hψs k hk)
  have hψball : tsupport ψ ⊆ Metric.ball (0 : E4) (1 - 0) := by
    intro k hk
    rw [Metric.mem_ball, dist_zero_right]
    exact (hin k hk).1
  have hχball : tsupport χ ⊆ Metric.ball (0 : E4) (1 - 0) := by
    intro k hk
    rw [Metric.mem_ball, dist_zero_right]
    have h := (hin (k - v) (hχs k hk)).2
    rw [add_comm v, sub_add_cancel] at h
    exact h
  have hψ0 : ψ 0 = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hk
    have h := (hb.2.1.2 _ (hψs 0 hk)).1
    rw [smul_zero, norm_zero] at h
    exact ha.not_ge h
  have hχ0 : χ 0 = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hk
    have h := (hin (0 - v) (hχs 0 hk)).1
    rw [zero_sub, norm_neg, hb.1.1, sub_zero] at h
    exact (lt_irrefl (1 : ℝ)) h
  have hsum := (hg χ hχc hχball).sub (hg ψ hψc hψball)
  rw [hχ0, hψ0, sub_self] at hsum
  refine hsum.congr_fun ?_
  intro i
  change (phase v (X.pos i) - 1) *
    (((s^4 : ℝ)⁻¹ : ℂ) * (𝓕 θ) (s⁻¹ • X.pos i)) =
    (𝓕 χ) (X.pos i) - (𝓕 ψ) (X.pos i)
  rw [hshift, band_fourier_scale hS hψ, Complex.real_smul, sub_mul, one_mul]
  simp only [Complex.ofReal_inv]

end Sample
end BallRigidity

end

end
