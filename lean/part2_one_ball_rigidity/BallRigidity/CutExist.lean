-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Telescoping
public import BallRigidity.Cardinal
public import BallRigidity.ProbeScale

@[expose] public section
noncomputable section

namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical SchwartzMap

theorem cut_exists : ∃ (χ η φ : Probe4) (a : ℝ),
    0 < a ∧ a ≤ 1/10 ∧ CutData χ η φ a := by
  obtain ⟨χ, hχ⟩ := cardinal_cut
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hχ.2.2.1
  let a : ℝ := min (r / 4) (1 / 10)
  have ha : 0 < a := lt_min (by positivity) (by norm_num)
  have ha₁ : a ≤ 1 / 10 := min_le_right _ _
  have har : a ≤ r / 4 := min_le_left _ _
  have hflat (x : E4) (hx : ‖x‖ ≤ 3 * a) : χ x = 2 := by
    apply hball x
    rw [Metric.mem_ball, dist_zero_right]
    linarith only [hx, har, hr]
  have hzero (x : E4) (hx : 73 / 100 < ‖x‖) : χ x = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hm
    have hc := hχ.2.1 hm
    rw [Metric.mem_closedBall, dist_zero_right] at hc
    exact hx.not_ge hc
  obtain ⟨ψ, hψ, _⟩ :=
    band_scale_test hχ.1 (show (0 : ℝ) < 2 by norm_num)
  let η : Probe4 := χ - ψ
  have hann : Annulus χ η := by
    intro k
    change χ k - ψ k = χ k - χ ((2 : ℝ) • k)
    rw [hψ k]
  -- Both dilates agree near zero and vanish outside the outer ball.
  have hηs : tsupport η ⊆ (fun k : E4 => ‖k‖) ⁻¹' Set.Icc a (73 / 100) := by
    refine closure_minimal (fun k hk => ?_) (isClosed_Icc.preimage continuous_norm)
    change η k ≠ 0 at hk
    rw [hann k] at hk
    have hnorm : ‖(2 : ℝ) • k‖ = 2 * ‖k‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    change a ≤ ‖k‖ ∧ ‖k‖ ≤ 73 / 100
    constructor
    · apply le_of_not_gt
      intro h
      apply hk
      rw [hflat k (by linarith only [ha, h]),
        hflat ((2 : ℝ) • k) (by linarith only [ha, h, hnorm]), sub_self]
    · apply le_of_not_gt
      intro h
      apply hk
      rw [hzero k h,
        hzero ((2 : ℝ) • k) (by linarith only [h, hnorm]), sub_self]
  have hηc : HasCompactSupport η := by
    refine IsCompact.of_isClosed_subset
      (isCompact_closedBall (0 : E4) (73 / 100)) (isClosed_tsupport η) ?_
    intro k hk
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hηs hk).2
  have hb : Band a η := ⟨hηc, fun _ hk => hηs hk⟩
  -- Contract the normalized probe to radius a/2.
  obtain ⟨θ, hθ⟩ := base_probe
  have hS : 1 ≤ 2 / a := by
    rw [le_div_iff₀ ha]
    linarith only [ha₁]
  obtain ⟨φ, _, hφ⟩ := scale_probe hθ hS
  rw [div_eq_mul_inv, mul_inv_rev, inv_inv, ← div_eq_mul_inv] at hφ
  have hφ₁ : ProbeAt 1 φ := by
    refine ⟨hφ.1, ?_, hφ.2.2⟩
    intro k hk
    have hm := hφ.2.1 hk
    rw [Metric.mem_closedBall] at hm ⊢
    exact hm.trans (by linarith only [ha₁])
  refine ⟨χ, η, φ, a, ha, ha₁, hχ, hann, hb, hφ₁, hφ.2.1, ?_⟩
  intro x hx
  exact hflat x (by linarith only [ha, hx])

end BallRigidity

end

end
